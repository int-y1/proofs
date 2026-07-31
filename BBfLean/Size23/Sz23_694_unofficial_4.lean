import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #4: [1/105, 4/15, 77/3, 9/2, 5/11, 2/7]

Vector representation:
```
 0 -1 -1 -1  0
 2 -1 -1  0  0
 0 -1  0  1  1
-1  2  0  0  0
 0  0  1  0 -1
 1  0  0 -1  0
```

This Fractran program doesn't halt.

Author: Claude
Tokens used: 95000
-/

namespace Sz23_694_unofficial_4

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d+1, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d+1, e+1⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a+1, b, c, d, e⟩
  | _ => none

/-- Phase A (R4, R3, R3 repeated): dump register `a` into `d` and `e`, sending
`(n, 0, 0, d, e)` to `(0, 0, 0, d+2n, e+2n)`. -/
theorem phaseA : ∀ n d e, (⟨n, 0, 0, d, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, d + 2 * n, e + 2 * n⟩ := by
  intro n
  induction n with
  | zero => intro d e; rw [show d + 2 * 0 = d from by ring, show e + 2 * 0 = e from by ring]; exists 0
  | succ n ih =>
    intro d e
    step fm; step fm; step fm
    apply stepStar_trans (ih (d + 2) (e + 2))
    rw [show d + 2 + 2 * n = d + 2 * (n + 1) from by ring,
        show e + 2 + 2 * n = e + 2 * (n + 1) from by ring]
    exists 0

/-- Phase B (R5 repeated): drain register `e` into `c`, sending `(0, 0, c, d, e)`
to `(0, 0, c+e, d, 0)`. -/
theorem phaseB : ∀ e c d, (⟨0, 0, c, d, e⟩ : Q) [fm]⊢* ⟨0, 0, c + e, d, 0⟩ := by
  intro e
  induction e with
  | zero => intro c d; rw [show c + 0 = c from by ring]; exists 0
  | succ e ih =>
    intro c d
    step fm
    apply stepStar_trans (ih (c + 1) d)
    rw [show c + 1 + e = c + (e + 1) from by ring]; exists 0

/-- Phase C (R6, R4, R1, R1 repeated): drain `(c, d)` by `(2, 3)` per round,
sending `(0, 0, c+2k, d+3k, 0)` to `(0, 0, c, d, 0)`. -/
theorem phaseC : ∀ k c d, (⟨0, 0, c + 2 * k, d + 3 * k, 0⟩ : Q) [fm]⊢* ⟨0, 0, c, d, 0⟩ := by
  intro k
  induction k with
  | zero => intro c d; rw [show c + 2 * 0 = c from by ring, show d + 3 * 0 = d from by ring]; exists 0
  | succ k ih =>
    intro c d
    rw [show c + 2 * (k + 1) = c + 2 * k + 2 from by ring,
        show d + 3 * (k + 1) = d + 3 * k + 3 from by ring]
    step fm; step fm; step fm; step fm
    apply stepStar_trans (ih c d); exists 0

/-- Phase D (R4, R2, R2 repeated): convert the remaining even part of `c` into `a`,
sending `(a+1, 0, 2m, 0, 0)` to `(a+1+3m, 0, 0, 0, 0)`. -/
theorem phaseD : ∀ m a, (⟨a + 1, 0, 2 * m, 0, 0⟩ : Q) [fm]⊢* ⟨a + 1 + 3 * m, 0, 0, 0, 0⟩ := by
  intro m
  induction m with
  | zero =>
    intro a
    rw [show 2 * 0 = 0 from by ring, show a + 1 + 3 * 0 = a + 1 from by ring]; exists 0
  | succ m ih =>
    intro a
    rw [show 2 * (m + 1) = 2 * m + 2 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (a + 3))
    rw [show a + 3 + 1 + 3 * m = a + 1 + 3 * (m + 1) from by ring]; exists 0

/-- Boundary for the `d ≡ 2` case: `(0, 0, C+2, 2, 0)` reaches `(2, 0, C, 0, 0)`. -/
theorem boundary1 : ∀ C, (⟨0, 0, C + 2, 2, 0⟩ : Q) [fm]⊢* ⟨2, 0, C, 0, 0⟩ := by
  intro C; step fm; step fm; step fm; step fm; exists 0

/-- Boundary for the `d ≡ 1` case: `(0, 0, C+2, 1, 0)` reaches `(4, 0, C, 0, 0)`. -/
theorem boundary2 : ∀ C, (⟨0, 0, C + 2, 1, 0⟩ : Q) [fm]⊢* ⟨4, 0, C, 0, 0⟩ := by
  intro C; step fm; step fm; step fm; step fm; exists 0

/-- First half of the macro: `(3k+1, 0, 0, 0, 0)` reaches `(3k+2, 0, 0, 0, 0)`. -/
theorem step1 : ∀ k, (⟨3 * k + 1, 0, 0, 0, 0⟩ : Q) [fm]⊢* ⟨3 * k + 2, 0, 0, 0, 0⟩ := by
  intro k
  apply stepStar_trans (phaseA (3 * k + 1) 0 0)
  rw [show (0 : ℕ) + 2 * (3 * k + 1) = 6 * k + 2 from by ring]
  apply stepStar_trans (phaseB (6 * k + 2) 0 (6 * k + 2))
  rw [show (0 : ℕ) + (6 * k + 2) = 6 * k + 2 from by ring]
  nth_rewrite 1 [show (6 * k + 2 : ℕ) = (2 * k + 2) + 2 * (2 * k) from by ring]
  rw [show (6 * k + 2 : ℕ) = 2 + 3 * (2 * k) from by ring]
  apply stepStar_trans (phaseC (2 * k) (2 * k + 2) 2)
  apply stepStar_trans (boundary1 (2 * k))
  apply stepStar_trans (phaseD k 1)
  rw [show 1 + 1 + 3 * k = 3 * k + 2 from by ring]; exists 0

/-- Second half of the macro: `(3k+2, 0, 0, 0, 0)` reaches `(3k+4, 0, 0, 0, 0)`. -/
theorem step2 : ∀ k, (⟨3 * k + 2, 0, 0, 0, 0⟩ : Q) [fm]⊢* ⟨3 * k + 4, 0, 0, 0, 0⟩ := by
  intro k
  apply stepStar_trans (phaseA (3 * k + 2) 0 0)
  rw [show (0 : ℕ) + 2 * (3 * k + 2) = 6 * k + 4 from by ring]
  apply stepStar_trans (phaseB (6 * k + 4) 0 (6 * k + 4))
  rw [show (0 : ℕ) + (6 * k + 4) = 6 * k + 4 from by ring]
  nth_rewrite 1 [show (6 * k + 4 : ℕ) = (2 * k + 2) + 2 * (2 * k + 1) from by ring]
  rw [show (6 * k + 4 : ℕ) = 1 + 3 * (2 * k + 1) from by ring]
  apply stepStar_trans (phaseC (2 * k + 1) (2 * k + 2) 1)
  apply stepStar_trans (boundary2 (2 * k))
  apply stepStar_trans (phaseD k 3)
  rw [show 3 + 1 + 3 * k = 3 * k + 4 from by ring]; exists 0

/-- Full macro transition on the canonical family `(3k+1, 0, 0, 0, 0)`. -/
theorem main : ∀ k, (⟨3 * k + 1, 0, 0, 0, 0⟩ : Q) [fm]⊢⁺ ⟨3 * (k + 1) + 1, 0, 0, 0, 0⟩ := by
  intro k
  rw [show 3 * (k + 1) + 1 = 3 * k + 4 from by ring]
  refine stepStar_stepPlus (stepStar_trans (step1 k) (step2 k)) ?_
  intro heq
  have h1 : (3 * k + 1 : ℕ) = 3 * k + 4 := congrArg Prod.fst heq
  omega

theorem nonhalt : ¬halts fm c₀ := by
  apply progress_nonhalt_simple (fm := fm) (A := ℕ)
    (fun k ↦ (⟨3 * k + 1, 0, 0, 0, 0⟩ : Q)) 0
  intro k; exact ⟨k + 1, main k⟩

end Sz23_694_unofficial_4
