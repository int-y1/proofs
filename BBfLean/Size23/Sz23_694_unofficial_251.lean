import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #251: [27/35, 5/66, 14/3, 11/7, 105/2]

Vector representation:
```
 0  3 -1 -1  0
-1 -1  1  0 -1
 1 -1  0  1  0
 0  0  0 -1  1
-1  1  1  1  0
```

This Fractran program doesn't halt. The reachable orbit settles into a canonical
family `(A, 0, 0, 0, E)` with `E ≡ 0 (mod 4)`. Writing `E = 4·F`, one macro-step maps
`(A, 0, 0, 0, 4F) ⊢⁺ (A + 7F + 3, 0, 0, 0, 8F + 4)`, i.e. it doubles the size register
(`E ↦ 2E + 4`) each round: a grind phase repeats the block `R5,R1,R2,R2,R2,R2`
(net `a-=5, c+=4, e-=4`) `F` times draining `e` into `c`, then a `R3,R1` tail transfers
`c` into `a`/`b`, then `R3` builds `d` from `b` and `R4` refills `e`. Parameterizing the
family by `(g, f)` as `(5f+11+g, 0, 0, 0, 4f+8)` makes this a clean self-map, so the
machine runs forever.

Author: Claude Code (Opus 4.8)
Tokens used: 114498
-/

namespace Sz23_694_unofficial_251

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a, b+3, c, d, e⟩
  | ⟨a+1, b+1, c, d, e+1⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+1, b, c, d+1, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c+1, d+1, e⟩
  | _ => none

/-- Grind phase: each block `R5,R1,R2,R2,R2,R2` removes 5 from `a` and 4 from `e`
while adding 4 to `c`. Repeated `K` times, it drains `e` into `c`. -/
theorem grind : ∀ K a c e,
    (⟨a + 5 * K, 0, c, 0, e + 4 * K⟩ : Q) [fm]⊢* ⟨a, 0, c + 4 * K, 0, e⟩ := by
  intro K; induction K with
  | zero =>
    intro a c e
    rw [show a + 5 * 0 = a from by ring, show c + 4 * 0 = c from by ring,
        show e + 4 * 0 = e from by ring]
    exists 0
  | succ K ih =>
    intro a c e
    rw [show a + 5 * (K + 1) = (a + 5 * K) + 5 from by ring,
        show e + 4 * (K + 1) = (e + 4 * K) + 4 from by ring]
    step fm; step fm; step fm; step fm; step fm; step fm
    apply stepStar_trans (ih a (c + 4) e)
    rw [show (c + 4) + 4 * K = c + 4 * (K + 1) from by ring]
    finish

/-- Tail phase: each round `R3,R1` moves one unit of `c` into `a`, adding 2 to `b`. -/
theorem tail : ∀ c a b,
    (⟨a, b + 1, c, 0, 0⟩ : Q) [fm]⊢* ⟨a + c, b + 1 + 2 * c, 0, 0, 0⟩ := by
  intro c; induction c with
  | zero =>
    intro a b
    rw [show a + 0 = a from by ring, show b + 1 + 2 * 0 = b + 1 from by ring]
    exists 0
  | succ c ih =>
    intro a b
    step fm; step fm
    apply stepStar_trans (ih (a + 1) (b + 2))
    rw [show (a + 1) + c = a + (c + 1) from by ring,
        show (b + 2) + 1 + 2 * c = b + 1 + 2 * (c + 1) from by ring]
    finish

/-- `R3` run: drains `b` into `a` and `d` (+1 each). -/
theorem r3run : ∀ B a d,
    (⟨a, B, 0, d, 0⟩ : Q) [fm]⊢* ⟨a + B, 0, 0, d + B, 0⟩ := by
  intro B; induction B with
  | zero =>
    intro a d
    rw [show a + 0 = a from by ring, show d + 0 = d from by ring]
    exists 0
  | succ B ih =>
    intro a d
    step fm
    apply stepStar_trans (ih (a + 1) (d + 1))
    rw [show (a + 1) + B = a + (B + 1) from by ring,
        show (d + 1) + B = d + (B + 1) from by ring]
    finish

/-- `R4` run: transfers `d` into `e` (+1 each). -/
theorem r4run : ∀ d a e,
    (⟨a, 0, 0, d, e⟩ : Q) [fm]⊢* ⟨a, 0, 0, 0, e + d⟩ := by
  intro d; induction d with
  | zero =>
    intro a e
    rw [show e + 0 = e from by ring]
    exists 0
  | succ d ih =>
    intro a e
    step fm
    apply stepStar_trans (ih a (e + 1))
    rw [show (e + 1) + d = e + (d + 1) from by ring]
    finish

/-- The canonical family `(5f+11+g, 0, 0, 0, 4f+8)` maps to itself under one macro-step. -/
theorem main_trans (g f : ℕ) :
    (⟨5 * f + 11 + g, 0, 0, 0, 4 * f + 8⟩ : Q) [fm]⊢⁺
      ⟨g + 12 * f + 28, 0, 0, 0, 8 * f + 20⟩ := by
  have hg : (⟨5 * f + 11 + g, 0, 0, 0, 4 * f + 8⟩ : Q) [fm]⊢* ⟨g + 1, 0, 4 * f + 8, 0, 0⟩ := by
    have h := grind (f + 2) (g + 1) 0 0
    rw [show (g + 1) + 5 * (f + 2) = 5 * f + 11 + g from by ring,
        show (0 : ℕ) + 4 * (f + 2) = 4 * f + 8 from by ring] at h
    exact h
  have h2 : (⟨g + 1, 0, 4 * f + 8, 0, 0⟩ : Q) [fm]⊢⁺ ⟨g, 4, 4 * f + 8, 0, 0⟩ := by
    step fm; step fm; finish
  have h3 : (⟨g, 4, 4 * f + 8, 0, 0⟩ : Q) [fm]⊢* ⟨g + (4 * f + 8), 8 * f + 20, 0, 0, 0⟩ := by
    have h := tail (4 * f + 8) g 3
    rw [show 3 + 1 + 2 * (4 * f + 8) = 8 * f + 20 from by ring] at h
    exact h
  have h4 : (⟨g + (4 * f + 8), 8 * f + 20, 0, 0, 0⟩ : Q) [fm]⊢*
      ⟨g + 12 * f + 28, 0, 0, 8 * f + 20, 0⟩ := by
    have h := r3run (8 * f + 20) (g + (4 * f + 8)) 0
    rw [show (0 : ℕ) + (8 * f + 20) = 8 * f + 20 from by ring,
        show (g + (4 * f + 8)) + (8 * f + 20) = g + 12 * f + 28 from by ring] at h
    exact h
  have h5 : (⟨g + 12 * f + 28, 0, 0, 8 * f + 20, 0⟩ : Q) [fm]⊢*
      ⟨g + 12 * f + 28, 0, 0, 0, 8 * f + 20⟩ := by
    have h := r4run (8 * f + 20) (g + 12 * f + 28) 0
    rw [show (0 : ℕ) + (8 * f + 20) = 8 * f + 20 from by ring] at h
    exact h
  exact stepStar_stepPlus_stepPlus hg
    (stepPlus_stepStar_stepPlus h2 (stepStar_trans h3 (stepStar_trans h4 h5)))

theorem nonhalt : ¬halts fm c₀ := by
  have key : ¬halts fm (⟨11, 0, 0, 0, 8⟩ : Q) := by
    apply progress_nonhalt_simple (fm := fm) (A := ℕ × ℕ)
      (fun ⟨g, f⟩ ↦ (⟨5 * f + 11 + g, 0, 0, 0, 4 * f + 8⟩ : Q)) (0, 0)
    intro ⟨g, f⟩
    refine ⟨(g + 2 * f + 2, 2 * f + 3), ?_⟩
    show (⟨5 * f + 11 + g, 0, 0, 0, 4 * f + 8⟩ : Q) [fm]⊢⁺
      ⟨5 * (2 * f + 3) + 11 + (g + 2 * f + 2), 0, 0, 0, 4 * (2 * f + 3) + 8⟩
    rw [show 5 * (2 * f + 3) + 11 + (g + 2 * f + 2) = g + 12 * f + 28 from by ring,
        show 4 * (2 * f + 3) + 8 = 8 * f + 20 from by ring]
    exact main_trans g f
  exact stepStar_not_halts_not_halts (c₂ := (⟨11, 0, 0, 0, 8⟩ : Q)) (by execute fm 40) key
