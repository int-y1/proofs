import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #308: [4/15, 1/14, 33/2, 7/3, 1250/77]

Vector representation:
```
 2 -1 -1  0  0
-1  0  0 -1  0
-1  1  0  0  1
 0 -1  0  1  0
 1  0  4 -1 -1
```

This Fractran program doesn't halt.

The reachable orbit passes through canonical states `⟨0, 0, 0, 2*k+1, k+1+g⟩`
(all with `a = b = c = 0` and odd `d`). One macro-step maps the parameters
`(k, g)` to `(2*k+2, g+6*k+6)`. In the macro, register `d` is drained together
with `e` while loading `c` (rules R5/R2), the loaded `c` is transferred back into
`a` while regrowing `e` (rules R3/R1), then `a` is drained into `b` and `b` into
`d` (rules R3, R4), re-establishing an odd `d = 4*k+5`. Since `d` roughly doubles
(`2*k+1 ↦ 4*k+5`) and `e` grows each macro-step, the machine never halts.

Author: Claude
Tokens used: 76623
-/

namespace Sz23_694_unofficial_308

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d+1, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d, e+1⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b, c, d+1, e+1⟩ => some ⟨a+1, b, c+4, d, e⟩
  | _ => none

/-- Drain `n` pairs of (R5,R2): each removes 2 from `d`, 1 from `e`, adds 4 to `c`. -/
theorem drain_pair : ∀ n c d e,
    (⟨0, 0, c, d+2*n, e+n⟩ : Q) [fm]⊢* ⟨0, 0, c+4*n, d, e⟩ := by
  intro n; induction n with
  | zero => intro c d e; exists 0
  | succ n ih =>
    intro c d e
    rw [show d+2*(n+1) = (d+2*n+1)+1 from by ring,
        show e+(n+1) = (e+n)+1 from by ring]
    step fm; step fm
    apply stepStar_trans (ih (c+4) d e)
    rw [show (c+4)+4*n = c+4*(n+1) from by ring]; finish

/-- Transfer `n` from `c` to `a` via (R3,R1) rounds, adding `n` to `e`. -/
theorem transfer : ∀ n a c f,
    (⟨a+1, 0, c+n, 0, f⟩ : Q) [fm]⊢* ⟨a+n+1, 0, c, 0, f+n⟩ := by
  intro n; induction n with
  | zero => intro a c f; exists 0
  | succ n ih =>
    intro a c f
    rw [show c+(n+1) = (c+n)+1 from by ring]
    step fm; step fm
    apply stepStar_trans (ih (a+1) c (f+1))
    rw [show (a+1)+n+1 = a+(n+1)+1 from by ring,
        show (f+1)+n = f+(n+1) from by ring]; finish

/-- Push `n` from `a` into `b` via R3, adding `n` to `e`. -/
theorem pushb : ∀ n a b f,
    (⟨a+n, b, 0, 0, f⟩ : Q) [fm]⊢* ⟨a, b+n, 0, 0, f+n⟩ := by
  intro n; induction n with
  | zero => intro a b f; exists 0
  | succ n ih =>
    intro a b f
    rw [show a+(n+1) = (a+n)+1 from by ring]
    step fm
    apply stepStar_trans (ih a (b+1) (f+1))
    rw [show (b+1)+n = b+(n+1) from by ring,
        show (f+1)+n = f+(n+1) from by ring]; finish

/-- Push `n` from `b` into `d` via R4. -/
theorem pushd : ∀ n b d f,
    (⟨0, b+n, 0, d, f⟩ : Q) [fm]⊢* ⟨0, b, 0, d+n, f⟩ := by
  intro n; induction n with
  | zero => intro b d f; exists 0
  | succ n ih =>
    intro b d f
    rw [show b+(n+1) = (b+n)+1 from by ring]
    step fm
    apply stepStar_trans (ih b (d+1) f)
    rw [show (d+1)+n = d+(n+1) from by ring]; finish

/-- One macro-step maps the canonical family: `(k, g) → (2*k+2, g+6*k+6)`. -/
theorem main_trans (k g : ℕ) :
    (⟨0, 0, 0, 2*k+1, k+1+g⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 4*k+5, g+8*k+9⟩ := by
  have p1 := drain_pair k 0 1 (g+1)
  rw [show (1:ℕ)+2*k = 2*k+1 from by ring, show (g+1)+k = k+1+g from by ring,
      Nat.zero_add] at p1
  have p2 : (⟨0, 0, 4*k, 1, g+1⟩ : Q) [fm]⊢⁺ ⟨0, 1, 4*k+4, 0, g+1⟩ := by
    step fm; step fm; finish
  have p3 : (⟨0, 1, 4*k+4, 0, g+1⟩ : Q) [fm]⊢* ⟨4*k+5, 0, 0, 0, g+4*k+4⟩ := by
    rw [show 4*k+4 = (4*k+3)+1 from by ring]
    step fm
    have h := transfer (4*k+3) 1 0 (g+1)
    rw [Nat.zero_add] at h
    apply stepStar_trans h
    rw [show 1+(4*k+3)+1 = 4*k+5 from by ring,
        show (g+1)+(4*k+3) = g+4*k+4 from by ring]; finish
  have p4 : (⟨4*k+5, 0, 0, 0, g+4*k+4⟩ : Q) [fm]⊢* ⟨0, 4*k+5, 0, 0, g+8*k+9⟩ := by
    have h := pushb (4*k+5) 0 0 (g+4*k+4)
    simp only [Nat.zero_add] at h
    apply stepStar_trans h
    rw [show (g+4*k+4)+(4*k+5) = g+8*k+9 from by ring]; finish
  have p5 : (⟨0, 4*k+5, 0, 0, g+8*k+9⟩ : Q) [fm]⊢* ⟨0, 0, 0, 4*k+5, g+8*k+9⟩ := by
    have h := pushd (4*k+5) 0 0 (g+8*k+9)
    simp only [Nat.zero_add] at h
    exact h
  exact stepStar_stepPlus_stepPlus p1
    (stepPlus_stepStar_stepPlus p2 (stepStar_trans p3 (stepStar_trans p4 p5)))

theorem nonhalt : ¬halts fm c₀ := by
  have key : ¬halts fm (⟨0, 0, 0, 1, 1⟩ : Q) := by
    apply progress_nonhalt_simple (fm := fm) (A := ℕ × ℕ)
      (fun p ↦ ⟨0, 0, 0, 2*p.1+1, p.1+1+p.2⟩) (0, 0)
    rintro ⟨k, g⟩
    refine ⟨(2*k+2, g+6*k+6), ?_⟩
    show (⟨0, 0, 0, 2*k+1, k+1+g⟩ : Q) [fm]⊢⁺
      ⟨0, 0, 0, 2*(2*k+2)+1, (2*k+2)+1+(g+6*k+6)⟩
    rw [show 2*(2*k+2)+1 = 4*k+5 from by ring,
        show (2*k+2)+1+(g+6*k+6) = g+8*k+9 from by ring]
    exact main_trans k g
  exact stepStar_not_halts_not_halts (c₂ := ⟨0, 0, 0, 1, 1⟩) (by execute fm 2) key

end Sz23_694_unofficial_308
