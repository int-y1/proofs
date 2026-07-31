import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #254: [28/15, 3/22, 6125/2, 11/7, 3/5]

Vector representation:
```
 2 -1 -1  1  0
-1  1  0  0 -1
-1  0  3  2  0
 0  0  0 -1  1
 0  1 -1  0  0
```

This Fractran program doesn't halt.

The reachable orbit funnels into the canonical family `C(g,h) = (0,0, g+4+h, 2·g+4+h, 0)`
(states with `a = b = e = 0`), and each macro-step maps `(c,d) ↦ (c+2·d+4, 3·d+5)`, i.e.
`C(g,h) ⊢⁺ C(g+1, 4·g+3·h+11)`. Since `c` and `d` grow without bound the machine runs
forever. Each macro-step decomposes into five phases: (P1) `R4` drains `d` into `e`;
(P2/P3) `R5` then an `R1,R2` zigzag builds `a` while draining the `c` register; (P4) an
`R2` chain drains the leftover `e` into `b`; (P5) a `b`-drain that alternates `R3` (refill
`c` by 3) and `R1` (consume `b`), then a pure `R3` drain of `a`, closing on the next
canonical state. The `b`-drain is proven by strong induction on the measure `a + 3·b`,
which decreases by exactly one on every micro-step.

Author: Claude Code (Opus 4.8)
Tokens used: 134070
-/

namespace Sz23_694_unofficial_254

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+2, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e+1⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+3, d+2, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b+1, c, d, e⟩
  | _ => none

/-- Phase P1 (`R4` repeated): with `a = b = 0`, all of `d` moves into `e`. -/
theorem r4chain : ∀ d c e, (⟨0, 0, c, d, e⟩ : Q) [fm]⊢* ⟨0, 0, c, 0, d + e⟩ := by
  intro d; induction d with
  | zero => intro c e; rw [show (0 : ℕ) + e = e from by ring]; finish
  | succ d ih =>
    intro c e
    step fm
    apply stepStar_trans (ih c (e + 1))
    rw [show (d + 1) + e = d + (e + 1) from by ring]; finish

/-- Phase P3 (`R1,R2` zigzag): each round builds `a` and `d` by one while draining the
`c` register and `e` by one. -/
theorem zig : ∀ k a c d e, (⟨a, 1, c + k, d, e + k⟩ : Q) [fm]⊢* ⟨a + k, 1, c, d + k, e⟩ := by
  intro k; induction k with
  | zero => intro a c d e; simp only [Nat.add_zero]; finish
  | succ k ih =>
    intro a c d e
    rw [show c + (k + 1) = (c + k) + 1 from by ring, show e + (k + 1) = (e + k) + 1 from by ring]
    step fm; step fm
    apply stepStar_trans (ih (a + 1) c (d + 1) e)
    rw [show a + (k + 1) = (a + 1) + k from by ring, show d + (k + 1) = (d + 1) + k from by ring]
    finish

/-- Phase P4 (`R2` chain, `c = 0`): drains `e` into `b`. -/
theorem r2chain : ∀ j a b d e, (⟨a + j, b, 0, d, e + j⟩ : Q) [fm]⊢* ⟨a, b + j, 0, d, e⟩ := by
  intro j; induction j with
  | zero => intro a b d e; simp only [Nat.add_zero]; finish
  | succ j ih =>
    intro a b d e
    rw [show a + (j + 1) = (a + j) + 1 from by ring, show e + (j + 1) = (e + j) + 1 from by ring]
    step fm
    apply stepStar_trans (ih a (b + 1) d e)
    rw [show b + (j + 1) = (b + 1) + j from by ring]; finish

/-- Pure `R3` drain (the `b = 0` base of the `b`-drain): drains `a`, growing `c` and `d`. -/
theorem r3drain : ∀ a c d, (⟨a, 0, c, d, 0⟩ : Q) [fm]⊢* ⟨0, 0, c + 3 * a, d + 2 * a, 0⟩ := by
  intro a; induction a with
  | zero => intro c d; simp only [Nat.mul_zero, Nat.add_zero]; finish
  | succ a ih =>
    intro c d
    step fm
    apply stepStar_trans (ih (c + 3) (d + 2))
    rw [show c + 3 * (a + 1) = (c + 3) + 3 * a from by ring,
        show d + 2 * (a + 1) = (d + 2) + 2 * a from by ring]; finish

/-- Phase P5, the `b`-drain: alternating `R3` (refill `c` by 3) and `R1` (consume one `b`),
finishing with a pure `R3` drain of `a`. Proven by strong induction on `a + 3·b`, which
decreases by exactly one per micro-step. The precondition `¬(a = 0 ∧ b ≥ 1 ∧ c = 0)`
(never stranded) is preserved by every step. -/
theorem bd : ∀ n a b c d, a + 3 * b = n → (1 ≤ a ∨ b = 0 ∨ 1 ≤ c) →
    (⟨a, b, c, d, 0⟩ : Q) [fm]⊢* ⟨0, 0, c + 3 * a + 5 * b, d + 2 * a + 5 * b, 0⟩ := by
  intro n
  induction' n using Nat.strongRecOn with n ih
  intro a b c d hn hpre
  rcases b with _ | b'
  · rw [show c + 3 * a + 5 * 0 = c + 3 * a from by ring,
        show d + 2 * a + 5 * 0 = d + 2 * a from by ring]
    exact r3drain a c d
  · rcases c with _ | c'
    · rcases a with _ | a'
      · exfalso; rcases hpre with h | h | h <;> omega
      · step fm
        apply stepStar_trans
          (ih (a' + 3 * (b' + 1)) (by omega) a' (b' + 1) 3 (d + 2) rfl (by omega))
        rw [show 0 + 3 * (a' + 1) + 5 * (b' + 1) = 3 + 3 * a' + 5 * (b' + 1) from by ring,
            show d + 2 * (a' + 1) + 5 * (b' + 1) = (d + 2) + 2 * a' + 5 * (b' + 1) from by ring]
        finish
    · step fm
      apply stepStar_trans
        (ih (a + 2 + 3 * b') (by omega) (a + 2) b' c' (d + 1) rfl (by omega))
      rw [show (c' + 1) + 3 * a + 5 * (b' + 1) = c' + 3 * (a + 2) + 5 * b' from by ring,
          show d + 2 * a + 5 * (b' + 1) = (d + 1) + 2 * (a + 2) + 5 * b' from by ring]
      finish

/-- The canonical macro-step: `C(g,h) ⊢⁺ C(g+1, 4·g+3·h+11)`. -/
theorem main_trans (g h : ℕ) :
    (⟨0, 0, g + 4 + h, 2 * g + 4 + h, 0⟩ : Q) [fm]⊢⁺
      ⟨0, 0, 5 * g + 3 * h + 16, 6 * g + 3 * h + 17, 0⟩ := by
  have hP1 : (⟨0, 0, g + 4 + h, 2 * g + 4 + h, 0⟩ : Q) [fm]⊢* ⟨0, 0, g + 4 + h, 0, 2 * g + 4 + h⟩ := by
    have h1 := r4chain (2 * g + 4 + h) (g + 4 + h) 0
    rw [show 2 * g + 4 + h + 0 = 2 * g + 4 + h from by ring] at h1
    exact h1
  have hP3 : (⟨0, 0, g + 4 + h, 0, 2 * g + 4 + h⟩ : Q) [fm]⊢⁺ ⟨g + 3 + h, 1, 0, g + 3 + h, g + 1⟩ := by
    rw [show g + 4 + h = (g + 3 + h) + 1 from by ring]
    step fm
    have hz := zig (g + 3 + h) 0 0 0 (g + 1)
    rw [show 0 + (g + 3 + h) = g + 3 + h from by ring,
        show (g + 1) + (g + 3 + h) = 2 * g + 4 + h from by ring] at hz
    exact hz
  have hP4 : (⟨g + 3 + h, 1, 0, g + 3 + h, g + 1⟩ : Q) [fm]⊢* ⟨h + 2, g + 2, 0, g + 3 + h, 0⟩ := by
    have h1 := r2chain (g + 1) (h + 2) 1 (g + 3 + h) 0
    rw [show h + 2 + (g + 1) = g + 3 + h from by ring, show (0 : ℕ) + (g + 1) = g + 1 from by ring,
        show 1 + (g + 1) = g + 2 from by ring] at h1
    exact h1
  have hP5 : (⟨h + 2, g + 2, 0, g + 3 + h, 0⟩ : Q) [fm]⊢*
      ⟨0, 0, 5 * g + 3 * h + 16, 6 * g + 3 * h + 17, 0⟩ := by
    have h1 := bd ((h + 2) + 3 * (g + 2)) (h + 2) (g + 2) 0 (g + 3 + h) rfl (by omega)
    rw [show 0 + 3 * (h + 2) + 5 * (g + 2) = 5 * g + 3 * h + 16 from by ring,
        show (g + 3 + h) + 2 * (h + 2) + 5 * (g + 2) = 6 * g + 3 * h + 17 from by ring] at h1
    exact h1
  exact stepStar_stepPlus_stepPlus hP1 (stepPlus_stepStar_stepPlus hP3 (stepStar_trans hP4 hP5))

/-- The machine does not halt. -/
theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨0, 0, 11, 11, 0⟩ : Q)) (by execute fm 13)
  apply progress_nonhalt_simple (fm := fm) (A := ℕ × ℕ)
    (fun p => (⟨0, 0, p.1 + 4 + p.2, 2 * p.1 + 4 + p.2, 0⟩ : Q)) (0, 7)
  rintro ⟨g, h⟩
  refine ⟨(g + 1, 4 * g + 3 * h + 11), ?_⟩
  show (⟨0, 0, g + 4 + h, 2 * g + 4 + h, 0⟩ : Q) [fm]⊢⁺
    ⟨0, 0, (g + 1) + 4 + (4 * g + 3 * h + 11), 2 * (g + 1) + 4 + (4 * g + 3 * h + 11), 0⟩
  rw [show (g + 1) + 4 + (4 * g + 3 * h + 11) = 5 * g + 3 * h + 16 from by ring,
      show 2 * (g + 1) + 4 + (4 * g + 3 * h + 11) = 6 * g + 3 * h + 17 from by ring]
  exact main_trans g h

end Sz23_694_unofficial_254
