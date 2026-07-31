import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #94: [1/6, 35/2, 16/55, 3/5, 242/21]

Vector representation:
```
-1 -1  0  0  0
-1  0  1  1  0
 4  0 -1  0 -1
 0  1 -1  0  0
 1 -1  0 -1  2
```

This Fractran program doesn't halt.

Author: Claude Opus 4.8
Tokens used: 80242
-/

namespace Sz23_694_unofficial_94

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+1, d+1, e⟩
  | ⟨a, b, c+1, d, e+1⟩ => some ⟨a+4, b, c, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a, b+1, c, d+1, e⟩ => some ⟨a+1, b, c, d, e+2⟩
  | _ => none

/-- Ramp phase: each round `R3` followed by four `R2` steps adds 3 to `c`, 4 to `d`
and removes 1 from `e`.  Iterated `e` times, `c` grows by `3e` and `d` by `4e`. -/
theorem ramp : ∀ e c D, (⟨0, 0, c+1, D, e⟩ : Q) [fm]⊢* ⟨0, 0, c+1+3*e, D+4*e, 0⟩ := by
  intro e; induction e with
  | zero => intro c D; simp only [Nat.mul_zero, Nat.add_zero]; finish
  | succ e ih =>
    intro c D
    step fm; step fm; step fm; step fm; step fm
    apply stepStar_trans (ih (c+3) (D+4))
    rw [show c+1+3*(e+1) = c+3+1+3*e from by ring, show D+4*(e+1) = D+4+4*e from by ring]
    finish

/-- Drain phase 1: rule `R4` moves all of register `c` into register `b`. -/
theorem drainC : ∀ c B D, (⟨0, B, c, D, 0⟩ : Q) [fm]⊢* ⟨0, B+c, 0, D, 0⟩ := by
  intro c; induction c with
  | zero => intro B D; simp only [Nat.add_zero]; finish
  | succ c ih =>
    intro B D
    step fm
    apply stepStar_trans (ih (B+1) D)
    rw [show B+(c+1) = B+1+c from by ring]
    finish

/-- One drain round for phase 2: `R5` then `R1` removes 2 from `b`, 1 from `d`, adds 2 to `e`. -/
theorem roundBD (B D E : ℕ) : (⟨0, B+2, 0, D+1, E⟩ : Q) [fm]⊢* ⟨0, B, 0, D, E+2⟩ := by
  step fm; step fm; finish

/-- Drain phase 2: iterated `R5`/`R1` rounds move `d` and (half of) `b` into `e`. -/
theorem drainBD : ∀ m B D E, (⟨0, B+2*m, 0, D+m, E⟩ : Q) [fm]⊢* ⟨0, B, 0, D, E+2*m⟩ := by
  intro m; induction m with
  | zero => intro B D E; simp only [Nat.mul_zero, Nat.add_zero]; finish
  | succ m ih =>
    intro B D E
    rw [show B+2*(m+1) = B+2+2*m from by ring, show D+(m+1) = D+1+m from by ring,
        show E+2*(m+1) = E+2+2*m from by ring]
    apply stepStar_trans (ih (B+2) (D+1) E)
    rw [show E+2+2*m = E+2*m+2 from by ring]
    exact roundBD B D (E+2*m)

/-- The macro transition: one full cycle maps `(1,0,0,d,2f)` to `(1,0,0,d+5f,6f+2)`. -/
theorem main_trans (d f : ℕ) :
    (⟨1, 0, 0, d, 2*f⟩ : Q) [fm]⊢⁺ ⟨1, 0, 0, d+5*f, 6*f+2⟩ := by
  have hopen : (⟨1, 0, 0, d, 2*f⟩ : Q) [fm]⊢ ⟨0, 0, 1, d+1, 2*f⟩ := by simp [fm]
  have hramp : (⟨0, 0, 1, d+1, 2*f⟩ : Q) [fm]⊢* ⟨0, 0, 1+6*f, d+1+8*f, 0⟩ := by
    have h := ramp (2*f) 0 (d+1)
    simp only [Nat.zero_add] at h
    rw [show 1+3*(2*f) = 1+6*f from by ring, show d+1+4*(2*f) = d+1+8*f from by ring] at h
    exact h
  have hdrainC : (⟨0, 0, 1+6*f, d+1+8*f, 0⟩ : Q) [fm]⊢* ⟨0, 1+6*f, 0, d+1+8*f, 0⟩ := by
    have h := drainC (1+6*f) 0 (d+1+8*f)
    simp only [Nat.zero_add] at h
    exact h
  have hdrainBD : (⟨0, 1+6*f, 0, d+1+8*f, 0⟩ : Q) [fm]⊢* ⟨0, 1, 0, d+5*f+1, 6*f⟩ := by
    have h := drainBD (3*f) 1 (d+5*f+1) 0
    rw [show 1+2*(3*f) = 1+6*f from by ring, show d+5*f+1+3*f = d+1+8*f from by ring,
        show (0:ℕ)+2*(3*f) = 6*f from by ring] at h
    exact h
  have hfin : (⟨0, 1, 0, d+5*f+1, 6*f⟩ : Q) [fm]⊢ ⟨1, 0, 0, d+5*f, 6*f+2⟩ := by simp [fm]
  exact step_stepStar_stepPlus hopen
    (stepStar_trans hramp (stepStar_trans hdrainC (stepStar_trans hdrainBD (step_stepStar hfin))))

theorem nonhalt : ¬halts fm c₀ := by
  apply progress_nonhalt_simple (fm := fm) (A := ℕ × ℕ)
    (fun p ↦ (⟨1, 0, 0, p.1, 2*p.2⟩ : Q)) (0, 0)
  intro p
  refine ⟨(p.1+5*p.2, 3*p.2+1), ?_⟩
  show (⟨1, 0, 0, p.1, 2*p.2⟩ : Q) [fm]⊢⁺ ⟨1, 0, 0, p.1+5*p.2, 2*(3*p.2+1)⟩
  rw [show 2*(3*p.2+1) = 6*p.2+2 from by ring]
  exact main_trans p.1 p.2

end Sz23_694_unofficial_94
