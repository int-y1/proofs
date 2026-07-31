import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #9: [1/12, 4/35, 25/2, 33/5, 7/11, 2/3]

Vector representation:
```
-2 -1  0  0  0
 2  0 -1 -1  0
-1  0  2  0  0
 0  1 -1  0  1
 0  0  0  1 -1
 1 -1  0  0  0
```

This Fractran program doesn't halt.

Author: Claude Opus 4.8
Tokens used: 101854
-/

namespace Sz23_694_unofficial_9

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+2, b+1, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+2, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b+1, c, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+1, b, c, d, e⟩
  | _ => none

/-- Phase A: rule R3 turns register `a` into twice as much of register `c`. -/
theorem phaseA : ∀ m c, (⟨m, 0, c, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, c + 2*m, 0, 0⟩ := by
  intro m; induction m with
  | zero => intro c; simp only [Nat.mul_zero, Nat.add_zero]; finish
  | succ m ih =>
    intro c
    step fm
    apply stepStar_trans (ih (c+2))
    rw [show (c+2)+2*m = c+2*(m+1) from by ring]; finish

/-- Phase B: rule R4 drains register `c` into both `b` and `e`. -/
theorem phaseB : ∀ c b e, (⟨0, b, c, 0, e⟩ : Q) [fm]⊢* ⟨0, b+c, 0, 0, e+c⟩ := by
  intro c; induction c with
  | zero => intro b e; simp only [Nat.add_zero]; finish
  | succ c ih =>
    intro b e
    step fm
    apply stepStar_trans (ih (b+1) (e+1))
    rw [show (b+1)+c = b+(c+1) from by ring, show (e+1)+c = e+(c+1) from by ring]; finish

/-- Phase C: rule R5 moves register `e` into register `d`. -/
theorem phaseC : ∀ e b d, (⟨0, b, 0, d, e⟩ : Q) [fm]⊢* ⟨0, b, 0, d+e, 0⟩ := by
  intro e; induction e with
  | zero => intro b d; simp only [Nat.add_zero]; finish
  | succ e ih =>
    intro b d
    step fm
    apply stepStar_trans (ih b (d+1))
    rw [show (d+1)+e = d+(e+1) from by ring]; finish

/-- One drain round (R6,R3,R2,R1,R2,R1) removes 3 from `b` and 2 from `d`. -/
theorem round1 (b d : ℕ) : (⟨0, b+3, 0, d+2, 0⟩ : Q) [fm]⊢* ⟨0, b, 0, d, 0⟩ := by
  step fm; step fm; step fm; step fm; step fm; step fm; finish

/-- Repeated drain rounds bring `b` and `d` down together. -/
theorem round1_chain : ∀ m b d, (⟨0, b+3*m, 0, d+2*m, 0⟩ : Q) [fm]⊢* ⟨0, b, 0, d, 0⟩ := by
  intro m; induction m with
  | zero => intro b d; simp only [Nat.mul_zero, Nat.add_zero]; finish
  | succ m ih =>
    intro b d
    rw [show b+3*(m+1) = (b+3*m)+3 from by ring, show d+2*(m+1) = (d+2*m)+2 from by ring]
    apply stepStar_trans (round1 (b+3*m) (d+2*m))
    exact ih b d

/-- One super-round (R3,R2,R2) adds 3 to `a` and removes 2 from `d`. -/
theorem round2 (a d : ℕ) : (⟨a+1, 0, 0, d+2, 0⟩ : Q) [fm]⊢* ⟨a+4, 0, 0, d, 0⟩ := by
  refine stepStar_trans (step_stepStar
    (show (⟨a+1, 0, 0, d+2, 0⟩ : Q) [fm]⊢ ⟨a, 0, 2, d+2, 0⟩ from by simp [fm])) ?_
  refine stepStar_trans (step_stepStar
    (show (⟨a, 0, 2, d+2, 0⟩ : Q) [fm]⊢ ⟨a+2, 0, 1, d+1, 0⟩ from by simp [fm])) ?_
  exact step_stepStar (show (⟨a+2, 0, 1, d+1, 0⟩ : Q) [fm]⊢ ⟨a+4, 0, 0, d, 0⟩ from by simp [fm])

/-- Repeated super-rounds drain `d` into `a`. -/
theorem round2_chain : ∀ m a d, (⟨a+1, 0, 0, d+2*m, 0⟩ : Q) [fm]⊢* ⟨a+1+3*m, 0, 0, d, 0⟩ := by
  intro m; induction m with
  | zero => intro a d; simp only [Nat.mul_zero, Nat.add_zero]; finish
  | succ m ih =>
    intro a d
    rw [show d+2*(m+1) = (d+2*m)+2 from by ring]
    apply stepStar_trans (round2 a (d+2*m))
    rw [show a+4 = (a+3)+1 from by ring]
    apply stepStar_trans (ih (a+3) d)
    rw [show (a+3)+1+3*m = a+1+3*(m+1) from by ring]; finish

/-- The endgame for the `b`-remainder-2 case: `(0,2,0,d+2,0) → (2,0,0,d,0)`. -/
theorem transition1 (d : ℕ) : (⟨0, 2, 0, d+2, 0⟩ : Q) [fm]⊢⁺ ⟨2, 0, 0, d, 0⟩ := by
  execute fm 5

/-- The endgame for the `b`-remainder-1 case: `(0,1,0,d+2,0) → (4,0,0,d,0)`. -/
theorem transition2 (d : ℕ) : (⟨0, 1, 0, d+2, 0⟩ : Q) [fm]⊢⁺ ⟨4, 0, 0, d, 0⟩ := by
  execute fm 4

/-- Canonical step from `a = 3k+1`: increases `a` by 1. -/
theorem transA (k : ℕ) : (⟨3*k+1, 0, 0, 0, 0⟩ : Q) [fm]⊢⁺ ⟨3*k+2, 0, 0, 0, 0⟩ := by
  have p1 : (⟨3*k+1, 0, 0, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, 6*k+2, 0, 0⟩ := by
    have h := phaseA (3*k+1) 0
    rw [show (0:ℕ)+2*(3*k+1) = 6*k+2 from by ring] at h; exact h
  have p2 : (⟨0, 0, 6*k+2, 0, 0⟩ : Q) [fm]⊢* ⟨0, 6*k+2, 0, 0, 6*k+2⟩ := by
    have h := phaseB (6*k+2) 0 0
    simp only [Nat.zero_add] at h; exact h
  have p3 : (⟨0, 6*k+2, 0, 0, 6*k+2⟩ : Q) [fm]⊢* ⟨0, 6*k+2, 0, 6*k+2, 0⟩ := by
    have h := phaseC (6*k+2) (6*k+2) 0
    simp only [Nat.zero_add] at h; exact h
  have p4 : (⟨0, 6*k+2, 0, 6*k+2, 0⟩ : Q) [fm]⊢* ⟨0, 2, 0, 2*k+2, 0⟩ := by
    have h := round1_chain (2*k) 2 (2*k+2)
    rw [show 2+3*(2*k) = 6*k+2 from by ring, show (2*k+2)+2*(2*k) = 6*k+2 from by ring] at h
    exact h
  have p5 : (⟨0, 2, 0, 2*k+2, 0⟩ : Q) [fm]⊢⁺ ⟨2, 0, 0, 2*k, 0⟩ := transition1 (2*k)
  have p6 : (⟨2, 0, 0, 2*k, 0⟩ : Q) [fm]⊢* ⟨3*k+2, 0, 0, 0, 0⟩ := by
    have h := round2_chain k 1 0
    rw [show (1:ℕ)+1 = 2 from rfl, show (0:ℕ)+2*k = 2*k from by ring,
        show (2:ℕ)+3*k = 3*k+2 from by ring] at h
    exact h
  exact stepStar_stepPlus_stepPlus (stepStar_trans p1 (stepStar_trans p2 (stepStar_trans p3 p4)))
    (stepPlus_stepStar_stepPlus p5 p6)

/-- Canonical step from `a = 3k+2`: increases `a` by 2. -/
theorem transB (k : ℕ) : (⟨3*k+2, 0, 0, 0, 0⟩ : Q) [fm]⊢⁺ ⟨3*k+4, 0, 0, 0, 0⟩ := by
  have p1 : (⟨3*k+2, 0, 0, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, 6*k+4, 0, 0⟩ := by
    have h := phaseA (3*k+2) 0
    rw [show (0:ℕ)+2*(3*k+2) = 6*k+4 from by ring] at h; exact h
  have p2 : (⟨0, 0, 6*k+4, 0, 0⟩ : Q) [fm]⊢* ⟨0, 6*k+4, 0, 0, 6*k+4⟩ := by
    have h := phaseB (6*k+4) 0 0
    simp only [Nat.zero_add] at h; exact h
  have p3 : (⟨0, 6*k+4, 0, 0, 6*k+4⟩ : Q) [fm]⊢* ⟨0, 6*k+4, 0, 6*k+4, 0⟩ := by
    have h := phaseC (6*k+4) (6*k+4) 0
    simp only [Nat.zero_add] at h; exact h
  have p4 : (⟨0, 6*k+4, 0, 6*k+4, 0⟩ : Q) [fm]⊢* ⟨0, 1, 0, 2*k+2, 0⟩ := by
    have h := round1_chain (2*k+1) 1 (2*k+2)
    rw [show 1+3*(2*k+1) = 6*k+4 from by ring, show (2*k+2)+2*(2*k+1) = 6*k+4 from by ring] at h
    exact h
  have p5 : (⟨0, 1, 0, 2*k+2, 0⟩ : Q) [fm]⊢⁺ ⟨4, 0, 0, 2*k, 0⟩ := transition2 (2*k)
  have p6 : (⟨4, 0, 0, 2*k, 0⟩ : Q) [fm]⊢* ⟨3*k+4, 0, 0, 0, 0⟩ := by
    have h := round2_chain k 3 0
    rw [show (3:ℕ)+1 = 4 from rfl, show (0:ℕ)+2*k = 2*k from by ring,
        show (4:ℕ)+3*k = 3*k+4 from by ring] at h
    exact h
  exact stepStar_stepPlus_stepPlus (stepStar_trans p1 (stepStar_trans p2 (stepStar_trans p3 p4)))
    (stepPlus_stepStar_stepPlus p5 p6)

/-- Two canonical steps map the canonical family `a = 3k+1` to `a = 3(k+1)+1`. -/
theorem main_trans (k : ℕ) :
    (⟨3*k+1, 0, 0, 0, 0⟩ : Q) [fm]⊢⁺ ⟨3*(k+1)+1, 0, 0, 0, 0⟩ := by
  rw [show 3*(k+1)+1 = 3*k+4 from by ring]
  exact stepPlus_trans (transA k) (transB k)

theorem nonhalt : ¬halts fm c₀ := by
  apply progress_nonhalt_simple (fm := fm) (A := ℕ)
    (fun k ↦ (⟨3*k+1, 0, 0, 0, 0⟩ : Q)) 0
  intro k
  exact ⟨k+1, main_trans k⟩

end Sz23_694_unofficial_9
