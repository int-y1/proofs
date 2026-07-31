import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #86: [1/6, 25/2, 4/35, 99/5, 28/33]

Vector representation:
```
-1 -1  0  0  0
-1  0  2  0  0
 2  0 -1 -1  0
 0  2 -1  0  1
 2 -1  0  1 -1
```

This Fractran program doesn't halt.

Author: Claude Opus 4.8
Tokens used: 82829
-/

namespace Sz23_694_unofficial_86

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+2, d, e⟩
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b+2, c, d, e+1⟩
  | ⟨a, b+1, c, d, e+1⟩ => some ⟨a+2, b, c, d+1, e⟩
  | _ => none

/-- Phase A: rule R4 fired `c` times drains `c` into `b` (×2) and `e`. -/
theorem phaseA : ∀ c b e, (⟨0, b, c, 0, e⟩ : Q) [fm]⊢* ⟨0, b+2*c, 0, 0, e+c⟩ := by
  intro c; induction c with
  | zero => intro b e; rw [show b+2*0 = b from by ring, show e+0 = e from by ring]; finish
  | succ c ih =>
    intro b e
    step fm
    apply stepStar_trans (ih (b+2) (e+1))
    rw [show b+2+2*c = b+2*(c+1) from by ring, show e+1+c = e+(c+1) from by ring]; finish

/-- Phase B: each round R5,R1,R1 moves 3 from `b` and 1 from `e` into `d`. -/
theorem phaseB : ∀ k r d e, (⟨0, 3*k+r, 0, d, e+k⟩ : Q) [fm]⊢* ⟨0, r, 0, d+k, e⟩ := by
  intro k; induction k with
  | zero =>
    intro r d e
    rw [show 3*0+r = r from by ring, show d+0 = d from by ring, show e+0 = e from by ring]; finish
  | succ k ih =>
    intro r d e
    rw [show 3*(k+1)+r = 3*k+r+3 from by ring, show e+(k+1) = e+k+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih r (d+1) e)
    rw [show d+1+k = d+(k+1) from by ring]; finish

/-- Phase C: each round R3,R2,R2 moves 1 from `d` and adds 3 to `c`. -/
theorem phaseC : ∀ D c e, (⟨0, 0, c+1, D, e⟩ : Q) [fm]⊢* ⟨0, 0, c+1+3*D, 0, e⟩ := by
  intro D; induction D with
  | zero => intro c e; rw [show c+1+3*0 = c+1 from by ring]; finish
  | succ D ih =>
    intro c e
    step fm; step fm; step fm
    apply stepStar_trans (ih (c+3) e)
    rw [show c+3+1+3*D = c+1+3*(D+1) from by ring]; finish

/-- One canonical macro from a `c ≡ 1 (mod 3)` state. -/
theorem transA (q E : ℕ) :
    (⟨0, 0, 3*q+1, 0, E⟩ : Q) [fm]⊢⁺ ⟨0, 0, 6*q+5, 0, E+q⟩ := by
  have p1 : (⟨0, 0, 3*q+1, 0, E⟩ : Q) [fm]⊢* ⟨0, 6*q+2, 0, 0, E+3*q+1⟩ := by
    have h := phaseA (3*q+1) 0 E
    rw [show (0:ℕ)+2*(3*q+1) = 6*q+2 from by ring, show E+(3*q+1) = E+3*q+1 from by ring] at h
    exact h
  have p2 : (⟨0, 6*q+2, 0, 0, E+3*q+1⟩ : Q) [fm]⊢* ⟨0, 2, 0, 2*q, E+q+1⟩ := by
    have h := phaseB (2*q) 2 0 (E+q+1)
    rw [show 3*(2*q)+2 = 6*q+2 from by ring, show (E+q+1)+2*q = E+3*q+1 from by ring,
        show 0+2*q = 2*q from by ring] at h
    exact h
  have p3 : (⟨0, 2, 0, 2*q, E+q+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 2, 2*q+1, E+q⟩ := by
    step fm; step fm; step fm; finish
  have p4 : (⟨0, 0, 2, 2*q+1, E+q⟩ : Q) [fm]⊢* ⟨0, 0, 6*q+5, 0, E+q⟩ := by
    have h := phaseC (2*q+1) 1 (E+q)
    rw [show (1:ℕ)+1 = 2 from by ring, show (1:ℕ)+1+3*(2*q+1) = 6*q+5 from by ring] at h
    exact h
  exact stepStar_stepPlus_stepPlus (stepStar_trans p1 p2) (stepPlus_stepStar_stepPlus p3 p4)

/-- One canonical macro from a `c ≡ 2 (mod 3)` state. -/
theorem transB (q E : ℕ) :
    (⟨0, 0, 3*q+2, 0, E⟩ : Q) [fm]⊢⁺ ⟨0, 0, 6*q+10, 0, E+q⟩ := by
  have p1 : (⟨0, 0, 3*q+2, 0, E⟩ : Q) [fm]⊢* ⟨0, 6*q+4, 0, 0, E+3*q+2⟩ := by
    have h := phaseA (3*q+2) 0 E
    rw [show (0:ℕ)+2*(3*q+2) = 6*q+4 from by ring, show E+(3*q+2) = E+3*q+2 from by ring] at h
    exact h
  have p2 : (⟨0, 6*q+4, 0, 0, E+3*q+2⟩ : Q) [fm]⊢* ⟨0, 1, 0, 2*q+1, E+q+1⟩ := by
    have h := phaseB (2*q+1) 1 0 (E+q+1)
    rw [show 3*(2*q+1)+1 = 6*q+4 from by ring, show (E+q+1)+(2*q+1) = E+3*q+2 from by ring,
        show 0+(2*q+1) = 2*q+1 from by ring] at h
    exact h
  have p3 : (⟨0, 1, 0, 2*q+1, E+q+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 4, 2*q+2, E+q⟩ := by
    step fm; step fm; step fm; finish
  have p4 : (⟨0, 0, 4, 2*q+2, E+q⟩ : Q) [fm]⊢* ⟨0, 0, 6*q+10, 0, E+q⟩ := by
    have h := phaseC (2*q+2) 3 (E+q)
    rw [show (3:ℕ)+1 = 4 from by ring, show (3:ℕ)+1+3*(2*q+2) = 6*q+10 from by ring] at h
    exact h
  exact stepStar_stepPlus_stepPlus (stepStar_trans p1 p2) (stepPlus_stepStar_stepPlus p3 p4)

/-- Two canonical macros map the `c ≡ 1 (mod 3)` family to itself. -/
theorem main_trans (m E : ℕ) :
    (⟨0, 0, 3*m+1, 0, E⟩ : Q) [fm]⊢⁺ ⟨0, 0, 12*m+16, 0, E+3*m+1⟩ := by
  have hA := transA m E
  have hB := transB (2*m+1) (E+m)
  rw [show 3*(2*m+1)+2 = 6*m+5 from by ring, show 6*(2*m+1)+10 = 12*m+16 from by ring,
      show (E+m)+(2*m+1) = E+3*m+1 from by ring] at hB
  exact stepPlus_trans hA hB

theorem nonhalt : ¬halts fm c₀ := by
  have key : ¬halts fm (⟨0, 0, 10, 0, 0⟩ : Q) := by
    apply progress_nonhalt_simple (fm := fm) (A := ℕ × ℕ)
      (fun p ↦ ⟨0, 0, 3*p.1+1, 0, p.2⟩) (3, 0)
    intro ⟨m, E⟩
    refine ⟨(4*m+5, E+3*m+1), ?_⟩
    show (⟨0, 0, 3*m+1, 0, E⟩ : Q) [fm]⊢⁺ ⟨0, 0, 3*(4*m+5)+1, 0, E+3*m+1⟩
    rw [show 3*(4*m+5)+1 = 12*m+16 from by ring]
    exact main_trans m E
  exact stepStar_not_halts_not_halts (c₂ := ⟨0, 0, 10, 0, 0⟩) (by execute fm 15) key

end Sz23_694_unofficial_86
