import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #458: [63/10, 847/2, 4/33, 25/7, 3/5]

Vector representation:
```
-1  2 -1  1  0
-1  0  0  1  2
 2 -1  0  0 -1
 0  0  2 -1  0
 0  1 -1  0  0
```

This Fractran program doesn't halt. The reachable orbit passes through canonical
states `(0,0,0,d,e)` (only the primes for `d` and `e` loaded) obeying the clean
affine recurrence `d ↦ 8d-2`, `e ↦ 8d+e-1`, starting from `(0,0,0,1,2)`. Each round
first empties `d` into `c` via rule R4 (`c = 2d`), opens with `R5,R1`, then runs an
interleaved excursion built from two super-rounds: `R3,R1,R1` while `c > 0` (moving
`c` into `b` and `d`) followed by `R3,R2,R2` while `b > 0` (draining `b` back into `d`
and `e`). The whole excursion uses only rules R1/R2/R3, which conserve the two linear
quantities `I₁ = a+2b+4c+d` and `I₂ = e-b-4c-2d`; evaluating them at the entry and exit
of the excursion pins the next canonical state to `(0,0,0,8d-2,8d+e-1)`. Writing
`e = d+f` keeps `e ≥ d` automatic (`f' = d+f+1 ≥ 0`), and `d,e` grow without bound, so
the machine loops forever.

Author: Claude (Opus 4.8)
Tokens used: 93050
-/

namespace Sz23_694_unofficial_458

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b, c+1, d, e⟩ => some ⟨a, b+2, c, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+1, e+2⟩
  | ⟨a, b+1, c, d, e+1⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+2, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b+1, c, d, e⟩
  | _ => none

/-- R1: `a,c ≥ 1`, moves one `a` and one `c` into `b` (×2) and `d`. -/
theorem R1step : ∀ a b c d e, ((a+1, b, c+1, d, e) : Q) [fm]⊢ (a, b+2, c, d+1, e) := by
  intro a b c d e; rfl

/-- R2 with `c = 0` (so R1 cannot fire): `a ≥ 1`, moves one `a` into `d` and `e` (×2). -/
theorem R2step_c0 : ∀ a b d e, ((a+1, b, 0, d, e) : Q) [fm]⊢ (a, b, 0, d+1, e+2) := by
  intro a b d e; rcases b <;> rfl

/-- R3 with `a = 0` (so R1/R2 cannot fire): `b,e ≥ 1`, moves one `b` and one `e` into `a` (×2). -/
theorem R3step : ∀ b c d e, ((0, b+1, c, d, e+1) : Q) [fm]⊢ (2, b, c, d, e) := by
  intro b c d e; rcases c <;> rfl

/-- R4 with `a = b = 0`: `d ≥ 1`, moves one `d` into `c` (×2). -/
theorem R4step : ∀ c d e, ((0, 0, c, d+1, e) : Q) [fm]⊢ (0, 0, c+2, d, e) := by
  intro c d e; rcases c <;> rfl

/-- R5 with `a = b = d = 0`: `c ≥ 1`, moves one `c` into `b`. -/
theorem R5step : ∀ c e, ((0, 0, c+1, 0, e) : Q) [fm]⊢ (0, 1, c, 0, e) := by
  intro c e; rfl

/-- Phase A: empty `d` into `c`. -/
theorem R4chain : ∀ k c e, ((0, 0, c, k, e) : Q) [fm]⊢* (0, 0, c+2*k, 0, e) := by
  intro k; induction' k with k ih <;> intro c e
  · simp only [Nat.mul_zero, Nat.add_zero]; finish
  · refine stepStar_trans (step_stepStar (R4step c k e)) ?_
    rw [show c+2*(k+1) = (c+2)+2*k from by ring]
    exact ih (c+2) e

/-- Super-round chain `R3,R1,R1`, repeated `k` times: pumps `b` and `d`, drains `c` and `e`. -/
theorem B1chain : ∀ k B C D E,
    ((0, B+1, C+2*k, D, E+k) : Q) [fm]⊢* (0, B+1+3*k, C, D+2*k, E) := by
  intro k; induction' k with k ih <;> intro B C D E
  · simp only [Nat.mul_zero, Nat.add_zero]; finish
  · rw [show C+2*(k+1) = (C+2*k)+2 from by ring, show E+(k+1) = (E+k)+1 from by ring]
    refine stepStar_trans (step_stepStar (R3step B ((C+2*k)+2) D (E+k))) ?_
    refine stepStar_trans (step_stepStar (R1step 1 B ((C+2*k)+1) D (E+k))) ?_
    refine stepStar_trans (step_stepStar (R1step 0 (B+2) (C+2*k) (D+1) (E+k))) ?_
    rw [show B+1+3*(k+1) = (B+3)+1+3*k from by ring, show D+2*(k+1) = (D+2)+2*k from by ring]
    exact ih (B+3) C (D+2) E

/-- Boundary between the two super-rounds (`R3,R1,R2` at `c = 1`). -/
theorem transitionB1B2 : ∀ B D E,
    ((0, B+1, 1, D, E+1) : Q) [fm]⊢* (0, B+2, 0, D+2, E+2) := by
  intro B D E
  refine stepStar_trans (step_stepStar (R3step B 1 D E)) ?_
  refine stepStar_trans (step_stepStar (R1step 1 B 0 D E)) ?_
  refine stepStar_trans (step_stepStar (R2step_c0 0 (B+2) (D+1) E)) ?_
  finish

/-- Super-round chain `R3,R2,R2`, repeated `k` times: drains `b` into `d` and `e`. -/
theorem B2chain : ∀ k D E,
    ((0, k, 0, D, E+1) : Q) [fm]⊢* (0, 0, 0, D+2*k, E+1+3*k) := by
  intro k; induction' k with k ih <;> intro D E
  · simp only [Nat.mul_zero, Nat.add_zero]; finish
  · refine stepStar_trans (step_stepStar (R3step k 0 D E)) ?_
    refine stepStar_trans (step_stepStar (R2step_c0 1 k D E)) ?_
    refine stepStar_trans (step_stepStar (R2step_c0 0 k (D+1) (E+2))) ?_
    rw [show D+2*(k+1) = (D+2)+2*k from by ring, show E+1+3*(k+1) = (E+3)+1+3*k from by ring]
    exact ih (D+2) (E+3)

/-- One canonical macro-step for the recurrence `d ↦ 8d-2`, `e ↦ 8d+e-1`, written with
`d = m+1` and `e = m+1+f` (so `e ≥ d ≥ 1` is automatic). -/
theorem macro_step : ∀ m f,
    ((0, 0, 0, m+1, m+1+f) : Q) [fm]⊢⁺ (0, 0, 0, 8*m+6, 9*m+f+8) := by
  intro m f
  have pA : ((0, 0, 0, m+1, m+1+f) : Q) [fm]⊢* (0, 0, 2*m+2, 0, m+1+f) := by
    have h := R4chain (m+1) 0 (m+1+f)
    rw [show (0:ℕ)+2*(m+1) = 2*m+2 from by ring] at h; exact h
  have pR5 : ((0, 0, 2*m+2, 0, m+1+f) : Q) [fm]⊢ (0, 1, 2*m+1, 0, m+1+f) := by
    have h := R5step (2*m+1) (m+1+f)
    rw [show 2*m+1+1 = 2*m+2 from by ring] at h; exact h
  have pB1 : ((0, 1, 2*m+1, 0, m+1+f) : Q) [fm]⊢* (0, 3*m+1, 1, 2*m, f+1) := by
    have h := B1chain m 0 1 0 (f+1)
    rw [show (0:ℕ)+1 = 1 from rfl, show 1+2*m = 2*m+1 from by ring,
        show f+1+m = m+1+f from by ring, show (0:ℕ)+1+3*m = 3*m+1 from by ring,
        show (0:ℕ)+2*m = 2*m from by ring] at h
    exact h
  have pT : ((0, 3*m+1, 1, 2*m, f+1) : Q) [fm]⊢* (0, 3*m+2, 0, 2*m+2, f+2) :=
    transitionB1B2 (3*m) (2*m) f
  have pB2 : ((0, 3*m+2, 0, 2*m+2, f+2) : Q) [fm]⊢* (0, 0, 0, 8*m+6, 9*m+f+8) := by
    have h := B2chain (3*m+2) (2*m+2) (f+1)
    rw [show (f+1)+1 = f+2 from by ring,
        show (2*m+2)+2*(3*m+2) = 8*m+6 from by ring,
        show (f+1)+1+3*(3*m+2) = 9*m+f+8 from by ring] at h
    exact h
  have restStar : ((0, 1, 2*m+1, 0, m+1+f) : Q) [fm]⊢* (0, 0, 0, 8*m+6, 9*m+f+8) :=
    stepStar_trans pB1 (stepStar_trans pT pB2)
  exact stepStar_stepPlus_stepPlus pA (step_stepStar_stepPlus pR5 restStar)

theorem nonhalt : ¬halts fm c₀ := by
  have hboot : c₀ [fm]⊢* ((0, 0, 0, 1, 2) : Q) := ⟨1, rfl⟩
  apply stepStar_not_halts_not_halts hboot
  apply progress_nonhalt_simple (C := fun p : ℕ × ℕ => ((0, 0, 0, p.1+1, p.1+1+p.2) : Q)) (0, 1)
  intro p
  obtain ⟨m, f⟩ := p
  refine ⟨(8*m+5, m+f+2), ?_⟩
  show ((0, 0, 0, m+1, m+1+f) : Q) [fm]⊢⁺ (0, 0, 0, (8*m+5)+1, (8*m+5)+1+(m+f+2))
  rw [show (8*m+5)+1 = 8*m+6 from by ring, show (8*m+5)+1+(m+f+2) = 9*m+f+8 from by ring]
  exact macro_step m f

end Sz23_694_unofficial_458
