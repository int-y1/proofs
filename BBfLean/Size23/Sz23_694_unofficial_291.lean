import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #291: [35/6, 4/605, 9317/2, 3/7, 5/3]

Vector representation:
```
-1 -1  1  1  0
 2  0 -1  0 -2
-1  0  0  1  3
 0  1  0 -1  0
 0 -1  1  0  0
```

This Fractran program doesn't halt.

The orbit is recurrent on the canonical family `C(D,h) = (0, 0, 0, D+1, D+h+3)`, i.e. all
states `(0,0,0,d,e)` with `e ≥ d+2`. Each canonical state runs four phases: an `R4` chain
draining `d` into `b`, one `R5`, an interleaved `R2/R1/R1` block phase that halves `b` while
feeding `c` and `d`, and finally a two-register `R2/R3` competition drain (measure
`4a+7c+e` decreasing by 1 per step, conserving `a+2c` modulo `R3`). The induced map is the
clean affine odometer `d ↦ 2d`, `e ↦ e+d+3`, so `d` doubles forever and the machine never
halts.

Author: Claude Code (Opus 4.8)
Tokens used: 186501
-/

namespace Sz23_694_unofficial_291

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c+1, d+1, e⟩
  | ⟨a, b, c+1, d, e+2⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+1, e+3⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | _ => none

/-! ## Single-step helper lemmas (robust against symbolic discriminating registers). -/

/-- `R4` when `c = 0`: move one unit of `d` to `b`. -/
theorem r4_step0 : ∀ b d e, (⟨0, b, 0, d+1, e⟩ : Q) [fm]⊢ ⟨0, b+1, 0, d, e⟩ := by
  intro b d e; rcases b with _ | b <;> rfl

/-- `R5`: turn one unit of `b` into `c`. -/
theorem r5_step : ∀ b e, (⟨0, b+1, 0, 0, e⟩ : Q) [fm]⊢ ⟨0, b, 1, 0, e⟩ := by
  intro b e; rfl

/-- `R1`: consume one `a` and one `b`, produce one `c` and one `d`. -/
theorem r1_step : ∀ a b c d e, (⟨a+1, b+1, c, d, e⟩ : Q) [fm]⊢ ⟨a, b, c+1, d+1, e⟩ := by
  intro a b c d e; rfl

/-- `R2` with `a = 0`: consume one `c` and two `e`, produce two `a`. -/
theorem r2_stepb : ∀ b C D E, (⟨0, b, C+1, D, E+2⟩ : Q) [fm]⊢ ⟨2, b, C, D, E⟩ := by
  intro b C D E; rcases b with _ | b <;> rfl

/-- `R2` generic in `a` (with `b = 0`). -/
theorem r2_step : ∀ A C D E, (⟨A, 0, C+1, D, E+2⟩ : Q) [fm]⊢ ⟨A+2, 0, C, D, E⟩ := by
  intro A C D E; rcases A with _ | A <;> rfl

/-- `R3` with `c = 0`. -/
theorem r3_c0 : ∀ A D E, (⟨A+1, 0, 0, D, E⟩ : Q) [fm]⊢ ⟨A, 0, 0, D+1, E+3⟩ := by
  intro A D E; rfl

/-- `R3` with `e = 0` (blocks `R2`). -/
theorem r3_e0 : ∀ A C D, (⟨A+1, 0, C, D, 0⟩ : Q) [fm]⊢ ⟨A, 0, C, D+1, 3⟩ := by
  intro A C D; rcases C with _ | C <;> rfl

/-- `R3` with `e = 1` (blocks `R2`). -/
theorem r3_e1 : ∀ A C D, (⟨A+1, 0, C, D, 1⟩ : Q) [fm]⊢ ⟨A, 0, C, D+1, 4⟩ := by
  intro A C D; rcases C with _ | C <;> rfl

/-! ## Phase lemmas. -/

/-- Phase A: `R4` chain draining `d` into `b`. -/
theorem phaseA : ∀ d b e, (⟨0, b, 0, d, e⟩ : Q) [fm]⊢* ⟨0, b+d, 0, 0, e⟩ := by
  intro d; induction d with
  | zero => intro b e; exists 0
  | succ d ih =>
    intro b e
    apply stepStar_trans (step_stepStar (r4_step0 b d e))
    rw [show b+(d+1) = (b+1)+d from by ring]
    exact ih (b+1) e

/-- Block phase: each `R2/R1/R1` block moves 2 out of `b` into (`c`,`d`) and drains 2 of `e`. -/
theorem blockphase : ∀ k b C D E,
    (⟨0, b+2*k, C+1, D, E+2*k⟩ : Q) [fm]⊢* ⟨0, b, C+1+k, D+2*k, E⟩ := by
  intro k; induction k with
  | zero => intro b C D E; exists 0
  | succ k ih =>
    intro b C D E
    rw [show b+2*(k+1) = (b+2*k)+2 from by ring, show E+2*(k+1) = (E+2*k)+2 from by ring]
    apply stepStar_trans (step_stepStar (r2_stepb ((b+2*k)+2) C D (E+2*k)))
    apply stepStar_trans (step_stepStar (r1_step 1 ((b+2*k)+1) C D (E+2*k)))
    apply stepStar_trans (step_stepStar (r1_step 0 (b+2*k) (C+1) (D+1) (E+2*k)))
    rw [show C+1+(k+1) = (C+1)+1+k from by ring, show D+2*(k+1) = (D+2)+2*k from by ring]
    exact ih b (C+1) (D+2) E

/-- Fully drain an even `b = 2*m` via the block phase (clean-form wrapper). -/
theorem drainStart_even (m E : ℕ) :
    (⟨0, 2*m, 1, 0, E+2*m⟩ : Q) [fm]⊢* ⟨0, 0, m+1, 2*m, E⟩ := by
  have h := blockphase m 0 0 0 E
  rw [show (0:ℕ)+2*m = 2*m from by ring, show (0:ℕ)+1+m = m+1 from by ring,
      show (0:ℕ)+1 = 1 from by ring] at h
  exact h

/-- Drain an odd `b = 2*m+1` down to a remainder of `1` via the block phase (clean-form). -/
theorem drainStart_odd (m E : ℕ) :
    (⟨0, 2*m+1, 1, 0, E+2*m⟩ : Q) [fm]⊢* ⟨0, 1, m+1, 2*m, E⟩ := by
  have h := blockphase m 1 0 0 E
  rw [show (1:ℕ)+2*m = 2*m+1 from by ring, show (0:ℕ)+2*m = 2*m from by ring,
      show (0:ℕ)+1+m = m+1 from by ring, show (0:ℕ)+1 = 1 from by ring] at h
  exact h

/-- Bridge step (`R2/R1`) removing the last unit of `b`. -/
theorem partialstep : ∀ C D E, (⟨0, 1, C+1, D, E+2⟩ : Q) [fm]⊢⁺ ⟨1, 0, C+1, D+1, E⟩ := by
  intro C D E
  apply step_stepStar_stepPlus (r2_stepb 1 C D E)
  apply step_stepStar (r1_step 1 0 C D E)

/-- Drain phase: the two-register `R2/R3` competition, run to `(0,0,0,·,·)`.
Measure `A+3*C` strictly decreases; the precondition is preserved along the recursion. -/
theorem drain : ∀ n A C D E, A + 3*C = n → (1 ≤ A ∨ C = 0 ∨ 2 ≤ E) →
    (⟨A, 0, C, D, E⟩ : Q) [fm]⊢* ⟨0, 0, 0, D+A+2*C, E+3*A+4*C⟩ := by
  intro n
  induction' n using Nat.strongRecOn with n ih
  intro A C D E hn hpre
  by_cases hC : 1 ≤ C
  · by_cases hE : 2 ≤ E
    · obtain ⟨C', rfl⟩ : ∃ C', C = C'+1 := ⟨C-1, by omega⟩
      obtain ⟨E', rfl⟩ : ∃ E', E = E'+2 := ⟨E-2, by omega⟩
      apply stepStar_trans (step_stepStar (r2_step A C' D E'))
      have hthis := ih (A+2+3*C') (by omega) (A+2) C' D E' rfl (Or.inl (by omega))
      rw [show D+A+2*(C'+1) = D+(A+2)+2*C' from by ring,
          show (E'+2)+3*A+4*(C'+1) = E'+3*(A+2)+4*C' from by ring]
      exact hthis
    · have hA : 1 ≤ A := by rcases hpre with h | h | h
                            · exact h
                            · omega
                            · omega
      obtain ⟨A', rfl⟩ : ∃ A', A = A'+1 := ⟨A-1, by omega⟩
      rcases E with _ | _ | E'
      · apply stepStar_trans (step_stepStar (r3_e0 A' C D))
        have hthis := ih (A'+3*C) (by omega) A' C (D+1) 3 rfl (Or.inr (Or.inr (by omega)))
        rw [show D+(A'+1)+2*C = (D+1)+A'+2*C from by ring,
            show (0:ℕ)+3*(A'+1)+4*C = 3+3*A'+4*C from by ring]
        exact hthis
      · apply stepStar_trans (step_stepStar (r3_e1 A' C D))
        have hthis := ih (A'+3*C) (by omega) A' C (D+1) 4 rfl (Or.inr (Or.inr (by omega)))
        rw [show D+(A'+1)+2*C = (D+1)+A'+2*C from by ring,
            show (1:ℕ)+3*(A'+1)+4*C = 4+3*A'+4*C from by ring]
        exact hthis
      · omega
  · have hC0 : C = 0 := by omega
    subst hC0
    by_cases hA : 1 ≤ A
    · obtain ⟨A', rfl⟩ : ∃ A', A = A'+1 := ⟨A-1, by omega⟩
      apply stepStar_trans (step_stepStar (r3_c0 A' D E))
      have hthis := ih (A'+3*0) (by omega) A' 0 (D+1) (E+3) rfl (Or.inr (Or.inl rfl))
      rw [show D+(A'+1)+2*0 = (D+1)+A'+2*0 from by ring,
          show E+3*(A'+1)+4*0 = (E+3)+3*A'+4*0 from by ring]
      exact hthis
    · have hA0 : A = 0 := by omega
      subst hA0
      rw [show D+0+2*0 = D from by ring, show E+3*0+4*0 = E from by ring]
      exists 0

/-! ## The canonical macro and the non-halting theorem. -/

/-- One canonical macro step: `d ↦ 2d`, `e ↦ e+d+3`, valid for all `e ≥ d+2`. -/
theorem macroStep (D h : ℕ) :
    (⟨0, 0, 0, D+1, D+h+3⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 2*D+2, 2*D+h+7⟩ := by
  apply stepStar_stepPlus_stepPlus (phaseA (D+1) 0 (D+h+3))
  rw [show (0:ℕ)+(D+1) = D+1 from by ring]
  apply step_stepStar_stepPlus (r5_step D (D+h+3))
  rcases Nat.even_or_odd' D with ⟨m, rfl | rfl⟩
  · -- D = 2*m  (d odd): drain b fully, then the R2/R3 drain
    rw [show 2*m+h+3 = (h+3)+2*m from by ring]
    apply stepStar_trans (drainStart_even m (h+3))
    rw [show 2*(2*m)+2 = 2*m+0+2*(m+1) from by ring,
        show 2*(2*m)+h+7 = (h+3)+3*0+4*(m+1) from by ring]
    exact drain (0+3*(m+1)) 0 (m+1) (2*m) (h+3) rfl (Or.inr (Or.inr (by omega)))
  · -- D = 2*m+1  (d even): drain b to 1, bridge, then the R2/R3 drain
    rw [show 2*m+1+h+3 = (h+4)+2*m from by ring]
    apply stepStar_trans (drainStart_odd m (h+4))
    apply stepStar_trans (stepPlus_stepStar (partialstep m (2*m) (h+2)))
    rw [show 2*(2*m+1)+2 = (2*m+1)+1+2*(m+1) from by ring,
        show 2*(2*m+1)+h+7 = (h+2)+3*1+4*(m+1) from by ring]
    exact drain (1+3*(m+1)) 1 (m+1) (2*m+1) (h+2) rfl (Or.inl (by omega))

/-- Canonical family: `(0,0,0,d,e)` with `d = D+1`, `e = D+h+3` (so `e ≥ d+2`). -/
def Cf : ℕ × ℕ → Q := fun p ↦ ⟨0, 0, 0, p.1+1, p.1+p.2+3⟩

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨0, 0, 0, 1, 3⟩ : Q)) (by execute fm 1)
  apply progress_nonhalt_simple (fm := fm) Cf (0, 0)
  intro i
  obtain ⟨D, h⟩ := i
  refine ⟨(2*D+1, h+3), ?_⟩
  show (⟨0, 0, 0, D+1, D+h+3⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 2*D+1+1, 2*D+1+(h+3)+3⟩
  rw [show 2*D+1+1 = 2*D+2 from by ring, show 2*D+1+(h+3)+3 = 2*D+h+7 from by ring]
  exact macroStep D h

end Sz23_694_unofficial_291
