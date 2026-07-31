import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #5: [1/105, 4/15, 9/2, 77/3, 5/11, 2/7]

Vector representation:
```
 0 -1 -1 -1  0
 2 -1 -1  0  0
-1  2  0  0  0
 0 -1  0  1  1
 0  0  1  0 -1
 1  0  0 -1  0
```

This Fractran program doesn't halt.

Author: Claude
Tokens used: 60000
-/

namespace Sz23_694_unofficial_5

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d+1, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d+1, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a+1, b, c, d, e⟩
  | _ => none

/-- Phase A (R3 repeated): drain register `a` into `b`, sending `(a, b, 0, 0, 0)`
to `(0, b+2a, 0, 0, 0)`. -/
theorem phaseA : ∀ a b, (⟨a, b, 0, 0, 0⟩ : Q) [fm]⊢* ⟨0, b + 2 * a, 0, 0, 0⟩ := by
  intro a
  induction a with
  | zero => intro b; rw [show b + 2 * 0 = b from by ring]; exists 0
  | succ a ih =>
    intro b
    step fm
    apply stepStar_trans (ih (b + 2))
    rw [show b + 2 + 2 * a = b + 2 * (a + 1) from by ring]; exists 0

/-- Phase B (R4 repeated): drain register `b` into `d` and `e`, sending
`(0, b, 0, d, e)` to `(0, 0, 0, d+b, e+b)`. -/
theorem phaseB : ∀ b d e, (⟨0, b, 0, d, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, d + b, e + b⟩ := by
  intro b
  induction b with
  | zero => intro d e; rw [show d + 0 = d from by ring, show e + 0 = e from by ring]; exists 0
  | succ b ih =>
    intro d e
    step fm
    apply stepStar_trans (ih (d + 1) (e + 1))
    rw [show d + 1 + b = d + (b + 1) from by ring, show e + 1 + b = e + (b + 1) from by ring]
    exists 0

/-- Phase C (R5 repeated): drain register `e` into `c`, sending `(0, 0, c, d, e)`
to `(0, 0, c+e, d, 0)`. -/
theorem phaseC : ∀ e c d, (⟨0, 0, c, d, e⟩ : Q) [fm]⊢* ⟨0, 0, c + e, d, 0⟩ := by
  intro e
  induction e with
  | zero => intro c d; rw [show c + 0 = c from by ring]; exists 0
  | succ e ih =>
    intro c d
    step fm
    apply stepStar_trans (ih (c + 1) d)
    rw [show c + 1 + e = c + (e + 1) from by ring]; exists 0

/-- Phase D (R6, R3, R1, R1 repeated): drain `(c, d)` by `(2, 3)` per round,
sending `(0, 0, c+2k, d+3k, 0)` to `(0, 0, c, d, 0)`. -/
theorem phaseD : ∀ k c d, (⟨0, 0, c + 2 * k, d + 3 * k, 0⟩ : Q) [fm]⊢* ⟨0, 0, c, d, 0⟩ := by
  intro k
  induction k with
  | zero => intro c d; rw [show c + 2 * 0 = c from by ring, show d + 3 * 0 = d from by ring]; exists 0
  | succ k ih =>
    intro c d
    rw [show c + 2 * (k + 1) = c + 2 * k + 2 from by ring,
        show d + 3 * (k + 1) = d + 3 * k + 3 from by ring]
    step fm; step fm; step fm; step fm
    apply stepStar_trans (ih c d); exists 0

/-- Boundary for the `d ≡ 2` case: `(0, 0, C+2, 2, 0)` reaches `(2, 0, C, 0, 0)`. -/
theorem boundary1 : ∀ C, (⟨0, 0, C + 2, 2, 0⟩ : Q) [fm]⊢* ⟨2, 0, C, 0, 0⟩ := by
  intro C; step fm; step fm; step fm; step fm; exists 0

/-- Boundary for the `d ≡ 1` case: `(0, 0, C+2, 1, 0)` reaches `(4, 0, C, 0, 0)`. -/
theorem boundary2 : ∀ C, (⟨0, 0, C + 2, 1, 0⟩ : Q) [fm]⊢* ⟨4, 0, C, 0, 0⟩ := by
  intro C; step fm; step fm; step fm; step fm; exists 0

/-- Phase E (R3, R2, R2 repeated): convert the remaining even part of `c` into `a`,
sending `(a+1, 0, 2m, 0, 0)` to `(a+1+3m, 0, 0, 0, 0)`. -/
theorem phaseE : ∀ m a, (⟨a + 1, 0, 2 * m, 0, 0⟩ : Q) [fm]⊢* ⟨a + 1 + 3 * m, 0, 0, 0, 0⟩ := by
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

/-- First half of the macro: `(3k+1, 0, 0, 0, 0)` reaches `(3k+2, 0, 0, 0, 0)`. -/
theorem step1 : ∀ k, (⟨3 * k + 1, 0, 0, 0, 0⟩ : Q) [fm]⊢* ⟨3 * k + 2, 0, 0, 0, 0⟩ := by
  intro k
  apply stepStar_trans (phaseA (3 * k + 1) 0)
  rw [show (0 : ℕ) + 2 * (3 * k + 1) = 6 * k + 2 from by ring]
  apply stepStar_trans (phaseB (6 * k + 2) 0 0)
  rw [show (0 : ℕ) + (6 * k + 2) = 6 * k + 2 from by ring]
  apply stepStar_trans (phaseC (6 * k + 2) 0 (6 * k + 2))
  rw [show (0 : ℕ) + (6 * k + 2) = 6 * k + 2 from by ring]
  nth_rewrite 1 [show (6 * k + 2 : ℕ) = (2 * k + 2) + 2 * (2 * k) from by ring]
  rw [show (6 * k + 2 : ℕ) = 2 + 3 * (2 * k) from by ring]
  apply stepStar_trans (phaseD (2 * k) (2 * k + 2) 2)
  apply stepStar_trans (boundary1 (2 * k))
  apply stepStar_trans (phaseE k 1)
  rw [show 1 + 1 + 3 * k = 3 * k + 2 from by ring]; exists 0

/-- Second half of the macro: `(3k+2, 0, 0, 0, 0)` reaches `(3k+4, 0, 0, 0, 0)`. -/
theorem step2 : ∀ k, (⟨3 * k + 2, 0, 0, 0, 0⟩ : Q) [fm]⊢* ⟨3 * k + 4, 0, 0, 0, 0⟩ := by
  intro k
  apply stepStar_trans (phaseA (3 * k + 2) 0)
  rw [show (0 : ℕ) + 2 * (3 * k + 2) = 6 * k + 4 from by ring]
  apply stepStar_trans (phaseB (6 * k + 4) 0 0)
  rw [show (0 : ℕ) + (6 * k + 4) = 6 * k + 4 from by ring]
  apply stepStar_trans (phaseC (6 * k + 4) 0 (6 * k + 4))
  rw [show (0 : ℕ) + (6 * k + 4) = 6 * k + 4 from by ring]
  nth_rewrite 1 [show (6 * k + 4 : ℕ) = (2 * k + 2) + 2 * (2 * k + 1) from by ring]
  rw [show (6 * k + 4 : ℕ) = 1 + 3 * (2 * k + 1) from by ring]
  apply stepStar_trans (phaseD (2 * k + 1) (2 * k + 2) 1)
  apply stepStar_trans (boundary2 (2 * k))
  apply stepStar_trans (phaseE k 3)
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

end Sz23_694_unofficial_5
