import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #6: [1/105, 9/143, 242/3, 5/121, 273/2]

Vector representation:
```
 0 -1 -1 -1  0  0
 0  2  0  0 -1 -1
 1 -1  0  0  2  0
 0  0  1  0 -2  0
-1  1  0  1  0  1
```

This Fractran program doesn't halt.

Author: Claude
Tokens used: ~190000
-/

namespace Sz23_694_unofficial_6

def Q := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d+1, e, f⟩ => some ⟨a, b, c, d, e, f⟩
  | ⟨a, b, c, d, e+1, f+1⟩ => some ⟨a, b+2, c, d, e, f⟩
  | ⟨a, b+1, c, d, e, f⟩ => some ⟨a+1, b, c, d, e+2, f⟩
  | ⟨a, b, c, d, e+2, f⟩ => some ⟨a, b, c+1, d, e, f⟩
  | ⟨a+1, b, c, d, e, f⟩ => some ⟨a, b+1, c, d+1, e, f+1⟩
  | _ => none

/-!
## Single-step lemmas

Some steps have a free variable in a register slot that the matcher inspects
before a sibling zero rules the higher-priority rule out, so `rfl` gets stuck and
we split that variable explicitly.
-/

theorem stepR2a (A b D f : ℕ) : (⟨A, b, 0, D, 2, f+1⟩ : Q) [fm]⊢ ⟨A, b+2, 0, D, 1, f⟩ := by
  rcases b with _ | b <;> rfl
theorem stepR2b (A b D f : ℕ) : (⟨A, b, 0, D, 1, f+1⟩ : Q) [fm]⊢ ⟨A, b+2, 0, D, 0, f⟩ := by
  rcases b with _ | b <;> rfl
theorem stepR2c (A b D : ℕ) : (⟨A, b, 0, D, 2, 1⟩ : Q) [fm]⊢ ⟨A, b+2, 0, D, 1, 0⟩ := by
  rcases b with _ | b <;> rfl
theorem stepR3 (A b D f : ℕ) : (⟨A, b+1, 0, D, 0, f⟩ : Q) [fm]⊢ ⟨A+1, b, 0, D, 2, f⟩ := rfl
theorem stepR3c (A b D : ℕ) : (⟨A, b+1, 0, D, 1, 0⟩ : Q) [fm]⊢ ⟨A+1, b, 0, D, 3, 0⟩ := rfl
theorem stepR3d (A b c : ℕ) : (⟨A, b+1, c, 0, 0, 0⟩ : Q) [fm]⊢ ⟨A+1, b, c, 0, 2, 0⟩ := by
  rcases c with _ | c <;> rfl
theorem stepR4 (A c D : ℕ) : (⟨A, 0, c, D, 2, 0⟩ : Q) [fm]⊢ ⟨A, 0, c+1, D, 0, 0⟩ := rfl
theorem stepR5e (A c D : ℕ) : (⟨A+1, 0, c, D, 1, 0⟩ : Q) [fm]⊢ ⟨A, 1, c, D+1, 1, 1⟩ := rfl
theorem stepR1e (A c D : ℕ) : (⟨A, 1, c+1, D+1, 1, 1⟩ : Q) [fm]⊢ ⟨A, 0, c, D, 1, 1⟩ := rfl
theorem stepR2e (A c D : ℕ) : (⟨A, 0, c, D, 1, 1⟩ : Q) [fm]⊢ ⟨A, 2, c, D, 0, 0⟩ := rfl
theorem stepR1_2 (A c D : ℕ) : (⟨A, 2, c+1, D+1, 0, 0⟩ : Q) [fm]⊢ ⟨A, 1, c, D, 0, 0⟩ := rfl
theorem stepR1_1 (A c D : ℕ) : (⟨A, 1, c+1, D+1, 0, 0⟩ : Q) [fm]⊢ ⟨A, 0, c, D, 0, 0⟩ := rfl

/-!
## Phase primitives
-/

/-- Phase A drain: repeated (R5,R1) transfers register `c` into `f`. -/
theorem drain : ∀ k a d f, (⟨a+k, 0, k, d, 0, f⟩ : Q) [fm]⊢* ⟨a, 0, 0, d, 0, f+k⟩ := by
  intro k; induction' k with k ih <;> intro a d f
  · exists 0
  · rw [show f+(k+1) = (f+1)+k from by ring]
    step fm; step fm
    exact ih a d (f+1)

/-- Phase B rounds: repeated (R2,R2,R3). -/
theorem roundB : ∀ g A b D f,
    (⟨A, b, 0, D, 2, f+2*g⟩ : Q) [fm]⊢* ⟨A+g, b+3*g, 0, D, 2, f⟩ := by
  intro g; induction' g with g ih <;> intro A b D f
  · exists 0
  · rw [show f+2*(g+1) = ((f+1+2*g))+1 from by ring,
        show A+(g+1) = (A+1)+g from by ring,
        show b+3*(g+1) = (b+3)+3*g from by ring]
    refine stepStar_trans (step_stepStar (stepR2a A b D (f+1+2*g))) ?_
    rw [show f+1+2*g = (f+2*g)+1 from by ring]
    refine stepStar_trans (step_stepStar (stepR2b A (b+2) D (f+2*g))) ?_
    refine stepStar_trans (step_stepStar (stepR3 A (b+3) D (f+2*g))) ?_
    exact ih (A+1) (b+3) D f

/-- Phase C drain: repeated R3 transfers register `b` into `a` and `e`. -/
theorem drainB : ∀ j A D e, (⟨A, j, 0, D, e, 0⟩ : Q) [fm]⊢* ⟨A+j, 0, 0, D, e+2*j, 0⟩ := by
  intro j; induction' j with j ih <;> intro A D e
  · exists 0
  · rw [show A+(j+1) = (A+1)+j from by ring, show e+2*(j+1) = (e+2)+2*j from by ring]
    step fm
    exact ih (A+1) D (e+2)

/-- Phase D drain: repeated R4 transfers register `e` into `c`. -/
theorem drainE : ∀ i A c D r, (⟨A, 0, c, D, r+2*i, 0⟩ : Q) [fm]⊢* ⟨A, 0, c+i, D, r, 0⟩ := by
  intro i; induction' i with i ih <;> intro A c D r
  · exists 0
  · rw [show r+2*(i+1) = (r+2*i)+2 from by ring, show c+(i+1) = (c+1)+i from by ring]
    step fm
    exact ih A (c+1) D r

/-- Phase A: drain `c` into `f`, then open register `e`. -/
theorem phaseA : ∀ t c d, (⟨(t+2)+c, 0, c, d, 0, 0⟩ : Q) [fm]⊢⁺ ⟨t+2, 0, 0, d+1, 2, c+1⟩ := by
  intro t c d
  apply stepStar_stepPlus_stepPlus (drain c (t+2) d 0)
  rw [Nat.zero_add]
  step fm; step fm; finish

/-!
## Macro transitions between canonical states

A canonical state is `⟨2*c-3*d+1, 0, c, d, 0, 0⟩`, written here additively as
`⟨(t+2)+c, 0, c, d, 0, 0⟩`.  The next canonical state depends on the parity of
`c` (and, when `c` is even, on whether `d = 0`).
-/

/-- `c = 2*g+1` (odd). -/
theorem bigEven (t g d : ℕ) :
    (⟨(t+2)+(2*g+1), 0, 2*g+1, d, 0, 0⟩ : Q) [fm]⊢⁺
      ⟨(t+2)+4*(g+1), 0, 3*(g+1)+1, d+1, 0, 0⟩ := by
  have hA := phaseA t (2*g+1) d
  rw [show (2*g+1)+1 = 2*(g+1) from by ring] at hA
  have hR := roundB (g+1) (t+2) 0 (d+1) 0
  simp only [Nat.zero_add] at hR
  have hB := drainB (3*(g+1)) ((t+2)+(g+1)) (d+1) 2
  rw [show (2:ℕ)+2*(3*(g+1)) = 2*(3*(g+1)+1) from by ring] at hB
  have hE := drainE (3*(g+1)+1) ((t+2)+(g+1)+3*(g+1)) 0 (d+1) 0
  simp only [Nat.zero_add] at hE
  have h := stepPlus_stepStar_stepPlus hA (stepStar_trans hR (stepStar_trans hB hE))
  rw [show (t+2)+(g+1)+3*(g+1) = (t+2)+4*(g+1) from by ring] at h
  exact h

/-- Shared processing for `c = 2*g` (even): reaches the pre-tail state
`⟨(t+2)+4*g+1, 2, 3*g+1, d+1, 0, 0⟩`. -/
theorem oddCommon (t g d : ℕ) :
    (⟨(t+2)+2*g, 0, 2*g, d, 0, 0⟩ : Q) [fm]⊢⁺ ⟨(t+2)+4*g+1, 2, 3*g+1, d+1, 0, 0⟩ := by
  have hA := phaseA t (2*g) d
  rw [show (2*g)+1 = 1+2*g from by ring] at hA
  have hR := roundB g (t+2) 0 (d+1) 1
  simp only [Nat.zero_add] at hR
  have hB := drainB (3*g+1) ((t+2)+g+1) (d+1) 3
  rw [show (3:ℕ)+2*(3*g+1) = 1+2*(3*g+2) from by ring] at hB
  have hE := drainE (3*g+2) ((t+2)+g+1+(3*g+1)) 0 (d+1) 1
  simp only [Nat.zero_add] at hE
  refine stepPlus_stepStar_stepPlus hA ?_
  refine stepStar_trans hR ?_
  refine stepStar_trans (step_stepStar (stepR2c ((t+2)+g) (3*g) (d+1))) ?_
  refine stepStar_trans (step_stepStar (stepR3c ((t+2)+g) (3*g+1) (d+1))) ?_
  refine stepStar_trans hB ?_
  refine stepStar_trans hE ?_
  rw [show (t+2)+g+1+(3*g+1) = (t+2)+4*g+2 from by ring]
  refine stepStar_trans (step_stepStar (stepR5e ((t+2)+4*g+1) (3*g+2) (d+1))) ?_
  refine stepStar_trans (step_stepStar (stepR1e ((t+2)+4*g+1) (3*g+1) (d+1))) ?_
  exact step_stepStar (stepR2e ((t+2)+4*g+1) (3*g+1) (d+1))

/-- `c = 2*g` (even) and `d = 0`. -/
theorem bigOdd0 (t g : ℕ) :
    (⟨(t+2)+2*g, 0, 2*g, 0, 0, 0⟩ : Q) [fm]⊢⁺ ⟨(t+2)+4*g+2, 0, 3*g+1, 0, 0, 0⟩ := by
  refine stepPlus_stepStar_stepPlus (oddCommon t g 0) ?_
  refine stepStar_trans (step_stepStar (stepR1_2 ((t+2)+4*g+1) (3*g) 0)) ?_
  refine stepStar_trans (step_stepStar (stepR3d ((t+2)+4*g+1) 0 (3*g))) ?_
  exact step_stepStar (stepR4 ((t+2)+4*g+2) (3*g) 0)

/-- `c = 2*(h+1)` (even) and `d = e2+1 ≥ 1`. -/
theorem bigOddGe1 (t h e2 : ℕ) :
    (⟨(t+2)+2*(h+1), 0, 2*(h+1), e2+1, 0, 0⟩ : Q) [fm]⊢⁺
      ⟨(t+2)+4*(h+1)+1, 0, 3*h+2, e2, 0, 0⟩ := by
  refine stepPlus_stepStar_stepPlus (oddCommon t (h+1) (e2+1)) ?_
  refine stepStar_trans (step_stepStar (stepR1_2 ((t+2)+4*(h+1)+1) (3*(h+1)) (e2+1))) ?_
  exact step_stepStar (stepR1_1 ((t+2)+4*(h+1)+1) (3*h+2) e2)

/-!
## Non-halting
-/

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨3, 0, 1, 0, 0, 0⟩ : Q)) (by unfold c₀; execute fm 13)
  apply progress_nonhalt (fun q => ∃ c d, q = (⟨2*c-3*d+1, 0, c, d, 0, 0⟩ : Q) ∧ 3*d+1 ≤ c)
  · rintro q ⟨c, d, rfl, hcd⟩
    obtain ⟨t, htc⟩ : ∃ t, c = 3*d+1+t := ⟨c-(3*d+1), by omega⟩
    rw [show 2*c-3*d+1 = (t+2)+c from by omega]
    rcases Nat.even_or_odd c with ⟨g, hg⟩ | ⟨g, hg⟩
    · rw [show g+g = 2*g from (two_mul g).symm] at hg
      rw [hg]
      rcases d with _ | e2
      · exact ⟨⟨(t+2)+4*g+2, 0, 3*g+1, 0, 0, 0⟩,
          ⟨3*g+1, 0, by simp only [Prod.mk.injEq, and_true]; omega, by omega⟩, bigOdd0 t g⟩
      · obtain ⟨h, rfl⟩ : ∃ h, g = h+1 := ⟨g-1, by omega⟩
        exact ⟨⟨(t+2)+4*(h+1)+1, 0, 3*h+2, e2, 0, 0⟩,
          ⟨3*h+2, e2, by simp only [Prod.mk.injEq, and_true]; omega, by omega⟩, bigOddGe1 t h e2⟩
    · rw [hg]
      exact ⟨⟨(t+2)+4*(g+1), 0, 3*(g+1)+1, d+1, 0, 0⟩,
        ⟨3*(g+1)+1, d+1, by simp only [Prod.mk.injEq, and_true]; omega, by omega⟩, bigEven t g d⟩
  · exact ⟨1, 0, rfl, by norm_num⟩

end Sz23_694_unofficial_6
