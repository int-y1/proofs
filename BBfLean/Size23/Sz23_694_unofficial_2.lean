import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #2: [1/105, 2/3, 45/22, 7/2, 11979/7]

Vector representation:
```
 0 -1 -1 -1  0
 1 -1  0  0  0
-1  2  1  0 -1
-1  0  0  1  0
 0  2  0 -1  3
```

This Fractran program doesn't halt.

Author: Claude
Tokens used: 130000
-/

namespace Sz23_694_unofficial_2

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d+1, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+1, b, c, d, e⟩
  | ⟨a+1, b, c, d, e+1⟩ => some ⟨a, b+2, c+1, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+2, c, d, e+3⟩
  | _ => none

/-- Climb phase: R3,R2,R2 repeated, moving `E` from `e` into `a` and `c`. -/
theorem phaseA : ∀ E a c, (⟨a+1, 0, c, 0, E⟩ : Q) [fm]⊢* ⟨a+1+E, 0, c+E, 0, 0⟩ := by
  intro E
  induction' E with E ih <;> intro a c
  · finish
  · step fm; step fm; step fm
    rw [show a+1+(E+1) = a+1+1+E from by ring, show c+(E+1) = c+1+E from by ring]
    exact ih (a+1) (c+1)

/-- Drain phase: R4 repeated, moving `A` from `a` into `d`. -/
theorem phaseB : ∀ A d c, (⟨A, 0, c, d, 0⟩ : Q) [fm]⊢* ⟨0, 0, c, d+A, 0⟩ := by
  intro A
  induction' A with A ih <;> intro d c
  · finish
  · step fm
    rw [show d+(A+1) = (d+1)+A from by ring]
    exact ih (d+1) c

/-- Round phase: R5,R1,R1 repeated, moving `2r` from `c` and `3r` from `d`, adding `3r` to `e`. -/
theorem phaseC_rounds : ∀ r c d e, (⟨0, 0, c+2*r, d+3*r, e⟩ : Q) [fm]⊢* ⟨0, 0, c, d, e+3*r⟩ := by
  intro r
  induction' r with r ih <;> intro c d e
  · finish
  · rw [show c+2*(r+1) = (c+2*r)+2 from by ring, show d+3*(r+1) = (d+3*r)+3 from by ring]
    step fm; step fm; step fm
    rw [show e+3*(r+1) = (e+3)+3*r from by ring]
    exact ih c d (e+3)

/-- R2 fires when `d = 0`, even when the `c` register is symbolic. -/
theorem R2_d0 (a b c e : ℕ) : (⟨a, b+1, c, 0, e⟩ : Q) [fm]⊢ ⟨a+1, b, c, 0, e⟩ := by
  rcases c with _ | c <;> rfl

/-- D-type canonical state advances to C-type. -/
theorem D_to_C (c m : ℕ) : (⟨2, 0, c, 0, 6*m+3⟩ : Q) [fm]⊢⁺ ⟨1, 0, c+2*m, 0, 6*m+6⟩ := by
  apply stepStar_step_stepPlus (c₂ := ⟨0, 1, c+2*m, 0, 6*m+6⟩)
  · apply stepStar_trans (phaseA (6*m+3) 1 c)
    rw [show 1+1+(6*m+3) = 6*m+5 from by ring]
    apply stepStar_trans (phaseB (6*m+5) 0 (c+(6*m+3)))
    rw [show c+(6*m+3) = (c+2*m+1)+2*(2*m+1) from by ring,
        show (0:ℕ)+(6*m+5) = 2+3*(2*m+1) from by ring]
    apply stepStar_trans (phaseC_rounds (2*m+1) (c+2*m+1) 2 0)
    rw [show (0:ℕ)+3*(2*m+1) = 6*m+3 from by ring]
    step fm; step fm; finish
  · exact R2_d0 0 0 (c+2*m) (6*m+6)

/-- C-type canonical state advances to the next D-type. -/
theorem C_to_D (c m : ℕ) : (⟨1, 0, c, 0, 6*m+6⟩ : Q) [fm]⊢⁺ ⟨2, 0, c+2*m+2, 0, 6*m+9⟩ := by
  apply stepStar_step_stepPlus (c₂ := ⟨1, 1, c+2*m+2, 0, 6*m+9⟩)
  · apply stepStar_trans (phaseA (6*m+6) 0 c)
    rw [show 0+1+(6*m+6) = 6*m+7 from by ring]
    apply stepStar_trans (phaseB (6*m+7) 0 (c+(6*m+6)))
    rw [show c+(6*m+6) = (c+2*m+2)+2*(2*m+2) from by ring,
        show (0:ℕ)+(6*m+7) = 1+3*(2*m+2) from by ring]
    apply stepStar_trans (phaseC_rounds (2*m+2) (c+2*m+2) 1 0)
    rw [show (0:ℕ)+3*(2*m+2) = 6*m+6 from by ring]
    step fm
    exact step_stepStar (R2_d0 0 1 (c+2*m+2) (6*m+9))
  · exact R2_d0 1 0 (c+2*m+2) (6*m+9)

/-- Canonical family: `true` marks D-type states, `false` marks C-type states. -/
def C_fn : Bool × ℕ × ℕ → Q := fun x =>
  match x with
  | (true, c, m) => ⟨2, 0, c, 0, 6*m+3⟩
  | (false, c, m) => ⟨1, 0, c, 0, 6*m+6⟩

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨2, 0, 0, 0, 3⟩)
  · unfold c₀; execute fm 4
  · refine progress_nonhalt_simple C_fn (true, 0, 0) (fun i => ?_)
    obtain ⟨b, c, m⟩ := i
    cases b
    · exact ⟨(true, c+2*m+2, m+1), C_to_D c m⟩
    · exact ⟨(false, c+2*m, m), D_to_C c m⟩

end Sz23_694_unofficial_2
