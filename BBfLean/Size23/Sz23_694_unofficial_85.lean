import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #85: [1/6, 25/2, 4/35, 99/5, 245/33]

Vector representation:
```
-1 -1  0  0  0
-1  0  2  0  0
 2  0 -1 -1  0
 0  2 -1  0  1
 0 -1  1  2 -1
```

This Fractran program doesn't halt.

The reachable orbit passes through canonical states `⟨0, 0, C, 0, E⟩`. Draining `C`
via R4 produces `b = 2C`, which is then processed by an R5/R3/R1/R1 loop and an
R3/R2/R2 loop, doubling `C`. A canonical state halts exactly when `C ≡ 0 (mod 3)`
(the R5/R3/R1/R1 loop would leave `b = 0` with nothing enabled), but the recurrence
keeps `C` alternating between `C ≡ 2` and `C ≡ 1 (mod 3)`, so this never happens.

Author: Claude
Tokens used: 107080
-/

namespace Sz23_694_unofficial_85

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+2, d, e⟩
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b+2, c, d, e+1⟩
  | ⟨a, b+1, c, d, e+1⟩ => some ⟨a, b, c+1, d+2, e⟩
  | _ => none

/-- Drain phase: R4 repeated, moving `C` from `c` into `b` (doubled) and `e`. -/
theorem p1 : ∀ C b e, (⟨0, b, C, 0, e⟩ : Q) [fm]⊢* ⟨0, b+2*C, 0, 0, e+C⟩ := by
  intro C
  induction' C with C ih <;> intro b e
  · finish
  · step fm
    rw [show b+2*(C+1) = (b+2)+2*C from by ring, show e+(C+1) = (e+1)+C from by ring]
    exact ih (b+2) (e+1)

/-- Round phase: R5,R3,R1,R1 repeated, moving `3j` from `b` into `d` (as `j`) and draining `e`. -/
theorem p2 : ∀ j b0 d e, (⟨0, b0+3*j, 0, d, e+j⟩ : Q) [fm]⊢* ⟨0, b0, 0, d+j, e⟩ := by
  intro j
  induction' j with j ih <;> intro b0 d e
  · finish
  · rw [show b0+3*(j+1) = (b0+3*j)+3 from by ring, show e+(j+1) = (e+j)+1 from by ring]
    step fm; step fm; step fm; step fm
    rw [show d+(j+1) = (d+1)+j from by ring]
    exact ih b0 (d+1) e

/-- Climb phase: R3,R2,R2 repeated, draining `d` and adding `3d` to `c`. -/
theorem p3 : ∀ D c e, (⟨0, 0, c+1, D, e⟩ : Q) [fm]⊢* ⟨0, 0, c+1+3*D, 0, e⟩ := by
  intro D
  induction' D with D ih <;> intro c e
  · finish
  · step fm; step fm; step fm
    rw [show c+1+3*(D+1) = (c+3)+1+3*D from by ring]
    exact ih (c+3) e

/-- Canonical transition for `C ≡ 2 (mod 3)`: `C ↦ 2C+6`, `E ↦ E+m`. -/
theorem T1 (m E : ℕ) : (⟨0, 0, 3*m+2, 0, E⟩ : Q) [fm]⊢⁺ ⟨0, 0, 6*m+10, 0, E+m⟩ := by
  refine stepStar_stepPlus_stepPlus (c₂ := ⟨0, 6*m+4, 0, 0, E+3*m+2⟩) ?_ ?_
  · have h := p1 (3*m+2) 0 E
    rw [show (0:ℕ)+2*(3*m+2) = 6*m+4 from by ring, show E+(3*m+2) = E+3*m+2 from by ring] at h
    exact h
  refine stepStar_stepPlus_stepPlus (c₂ := ⟨0, 1, 0, 2*m+1, E+m+1⟩) ?_ ?_
  · have h := p2 (2*m+1) 1 0 (E+m+1)
    rw [show 1+3*(2*m+1) = 6*m+4 from by ring, show (E+m+1)+(2*m+1) = E+3*m+2 from by ring,
        show (0:ℕ)+(2*m+1) = 2*m+1 from by ring] at h
    exact h
  refine stepPlus_stepStar_stepPlus (c₂ := ⟨0, 0, 4, 2*m+2, E+m⟩) ?_ ?_
  · step fm; step fm; step fm; step fm; finish
  · have h := p3 (2*m+2) 3 (E+m)
    rw [show (3:ℕ)+1+3*(2*m+2) = 6*m+10 from by ring] at h
    exact h

/-- Canonical transition for `C ≡ 1 (mod 3)`: `C ↦ 2C+3`, `E ↦ E+m`. -/
theorem T2 (m E : ℕ) : (⟨0, 0, 3*m+1, 0, E⟩ : Q) [fm]⊢⁺ ⟨0, 0, 6*m+5, 0, E+m⟩ := by
  refine stepStar_stepPlus_stepPlus (c₂ := ⟨0, 6*m+2, 0, 0, E+3*m+1⟩) ?_ ?_
  · have h := p1 (3*m+1) 0 E
    rw [show (0:ℕ)+2*(3*m+1) = 6*m+2 from by ring, show E+(3*m+1) = E+3*m+1 from by ring] at h
    exact h
  refine stepStar_stepPlus_stepPlus (c₂ := ⟨0, 2, 0, 2*m, E+m+1⟩) ?_ ?_
  · have h := p2 (2*m) 2 0 (E+m+1)
    rw [show 2+3*(2*m) = 6*m+2 from by ring, show (E+m+1)+(2*m) = E+3*m+1 from by ring,
        show (0:ℕ)+(2*m) = 2*m from by ring] at h
    exact h
  refine stepPlus_stepStar_stepPlus (c₂ := ⟨0, 0, 2, 2*m+1, E+m⟩) ?_ ?_
  · step fm; step fm; step fm; step fm; finish
  · have h := p3 (2*m+1) 1 (E+m)
    rw [show (1:ℕ)+1+3*(2*m+1) = 6*m+5 from by ring] at h
    exact h

/-- Two-step macro on the `C ≡ 2 (mod 3)` family: `(m, E) ↦ (4m+7, E+3m+3)`. -/
theorem macro_step (m E : ℕ) :
    (⟨0, 0, 3*m+2, 0, E⟩ : Q) [fm]⊢⁺ ⟨0, 0, 3*(4*m+7)+2, 0, E+3*m+3⟩ := by
  apply stepPlus_trans (T1 m E)
  have h := T2 (2*m+3) (E+m)
  rw [show 3*(2*m+3)+1 = 6*m+10 from by ring, show 6*(2*m+3)+5 = 3*(4*m+7)+2 from by ring,
      show (E+m)+(2*m+3) = E+3*m+3 from by ring] at h
  exact h

def C_fn : ℕ × ℕ → Q := fun i => ⟨0, 0, 3*i.1+2, 0, i.2⟩

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨0, 0, 2, 0, 0⟩)
  · unfold c₀; execute fm 1
  · refine progress_nonhalt_simple C_fn (0, 0) (fun i => ?_)
    obtain ⟨m, E⟩ := i
    exact ⟨(4*m+7, E+3*m+3), macro_step m E⟩

end Sz23_694_unofficial_85
