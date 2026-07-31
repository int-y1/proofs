import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #1: [1/105, 10/3, 81/22, 7/2, 99/7]

Vector representation:
```
 0 -1 -1 -1  0
 1 -1  1  0  0
-1  4  0  0 -1
-1  0  0  1  0
 0  2  0 -1  1
```

This Fractran program doesn't halt.

Author: Claude Opus 4.8
Tokens used: 90000
-/

namespace Sz23_694_unofficial_1

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d+1, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+1, b, c+1, d, e⟩
  | ⟨a+1, b, c, d, e+1⟩ => some ⟨a, b+4, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+2, c, d, e+1⟩
  | _ => none

/-- Phase A: drain register `a` into `d` using rule R4. -/
theorem r4_chain : ∀ k c d, (⟨k, 0, c, d, 0⟩ : Q) [fm]⊢* ⟨0, 0, c, d+k, 0⟩ := by
  intro k; induction k with
  | zero => intro c d; exists 0
  | succ k ih =>
    intro c d
    step fm
    apply stepStar_trans (ih c (d+1))
    rw [show d+1+k = d+(k+1) from by ring]; finish

/-- Phase B rounds: each round R5,R1,R1 moves 3 from `d` and 2 from `c` into `e`. -/
theorem r5r1r1_chain : ∀ k c d e,
    (⟨0, 0, c+2*k, d+3*k, e⟩ : Q) [fm]⊢* ⟨0, 0, c, d, e+k⟩ := by
  intro k; induction k with
  | zero => intro c d e; exists 0
  | succ k ih =>
    intro c d e
    rw [show c+2*(k+1) = (c+2*k)+2 from by ring,
        show d+3*(k+1) = (d+3*k)+3 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih c d (e+1))
    rw [show e+1+k = e+(k+1) from by ring]; finish

/-- Phase C blocks: each block R2,R2,R2,R2,R3 moves 1 from `e` and adds 3 to `a`, 4 to `c`. -/
theorem block_chain : ∀ k a c e,
    (⟨a, 4, c, 0, e+k⟩ : Q) [fm]⊢* ⟨a+3*k, 4, c+4*k, 0, e⟩ := by
  intro k; induction k with
  | zero => intro a c e; exists 0
  | succ k ih =>
    intro a c e
    rw [show e+(k+1) = (e+k)+1 from by ring]
    step fm; step fm; step fm; step fm; step fm
    apply stepStar_trans (ih (a+3) (c+4) e)
    rw [show a+3+3*k = a+3*(k+1) from by ring,
        show c+4+4*k = c+4*(k+1) from by ring]; finish

/-- One canonical step from an `a ≡ 2 (mod 3)` state. -/
theorem transA_gen (q c : ℕ) :
    (⟨3*q+2, 0, c+2*q+1, 0, 0⟩ : Q) [fm]⊢⁺ ⟨3*q+4, 0, c+4*q+5, 0, 0⟩ := by
  have p1 : (⟨3*q+2, 0, c+2*q+1, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, c+2*q+1, 3*q+2, 0⟩ := by
    have h := r4_chain (3*q+2) (c+2*q+1) 0
    rw [Nat.zero_add] at h; exact h
  have p2 : (⟨0, 0, c+2*q+1, 3*q+2, 0⟩ : Q) [fm]⊢* ⟨0, 0, c+1, 2, q⟩ := by
    have h := r5r1r1_chain q (c+1) 2 0
    rw [show (c+1)+2*q = c+2*q+1 from by ring, show 2+3*q = 3*q+2 from by ring,
        Nat.zero_add] at h
    exact h
  have p3 : (⟨0, 0, c+1, 2, q⟩ : Q) [fm]⊢* ⟨0, 1, c, 0, q+1⟩ := by
    step fm; step fm; finish
  have p4 : (⟨0, 1, c, 0, q+1⟩ : Q) [fm]⊢* ⟨0, 4, c+1, 0, q⟩ := by
    step fm; step fm; finish
  have p5 : (⟨0, 4, c+1, 0, q⟩ : Q) [fm]⊢* ⟨3*q, 4, c+4*q+1, 0, 0⟩ := by
    have h := block_chain q 0 (c+1) 0
    rw [Nat.zero_add, show (0:ℕ)+3*q = 3*q from by ring,
        show (c+1)+4*q = c+4*q+1 from by ring] at h
    exact h
  have p6 : (⟨3*q, 4, c+4*q+1, 0, 0⟩ : Q) [fm]⊢⁺ ⟨3*q+4, 0, c+4*q+5, 0, 0⟩ := by
    step fm; step fm; step fm; step fm; finish
  exact stepStar_stepPlus_stepPlus
    (stepStar_trans p1 (stepStar_trans p2 (stepStar_trans p3 (stepStar_trans p4 p5)))) p6

/-- One canonical step from an `a ≡ 1 (mod 3)` state. -/
theorem transB_gen (q c : ℕ) :
    (⟨3*q+1, 0, c+2*q, 0, 0⟩ : Q) [fm]⊢⁺ ⟨3*q+5, 0, c+4*q+6, 0, 0⟩ := by
  have p1 : (⟨3*q+1, 0, c+2*q, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, c+2*q, 3*q+1, 0⟩ := by
    have h := r4_chain (3*q+1) (c+2*q) 0
    rw [Nat.zero_add] at h; exact h
  have p2 : (⟨0, 0, c+2*q, 3*q+1, 0⟩ : Q) [fm]⊢* ⟨0, 0, c, 1, q⟩ := by
    have h := r5r1r1_chain q c 1 0
    rw [show (1:ℕ)+3*q = 3*q+1 from by ring, Nat.zero_add] at h
    exact h
  have p3 : (⟨0, 0, c, 1, q⟩ : Q) [fm]⊢* ⟨0, 2, c, 0, q+1⟩ := by
    step fm; finish
  have p4 : (⟨0, 2, c, 0, q+1⟩ : Q) [fm]⊢* ⟨1, 4, c+2, 0, q⟩ := by
    step fm; step fm; step fm; finish
  have p5 : (⟨1, 4, c+2, 0, q⟩ : Q) [fm]⊢* ⟨3*q+1, 4, c+4*q+2, 0, 0⟩ := by
    have h := block_chain q 1 (c+2) 0
    rw [Nat.zero_add, show (1:ℕ)+3*q = 3*q+1 from by ring,
        show (c+2)+4*q = c+4*q+2 from by ring] at h
    exact h
  have p6 : (⟨3*q+1, 4, c+4*q+2, 0, 0⟩ : Q) [fm]⊢⁺ ⟨3*q+5, 0, c+4*q+6, 0, 0⟩ := by
    step fm; step fm; step fm; step fm; finish
  exact stepStar_stepPlus_stepPlus
    (stepStar_trans p1 (stepStar_trans p2 (stepStar_trans p3 (stepStar_trans p4 p5)))) p6

/-- Two canonical steps map the canonical family to itself. -/
theorem main_trans (m : ℕ) :
    (⟨6*m+5, 0, 4*m*m+12*m+6, 0, 0⟩ : Q) [fm]⊢⁺
    ⟨6*m+11, 0, 4*m*m+20*m+22, 0, 0⟩ := by
  have hA := transA_gen (2*m+1) (4*m*m+8*m+3)
  have hB := transB_gen (2*m+2) (4*m*m+12*m+8)
  rw [show 3*(2*m+1)+2 = 6*m+5 from by ring,
      show (4*m*m+8*m+3)+2*(2*m+1)+1 = 4*m*m+12*m+6 from by ring,
      show 3*(2*m+1)+4 = 6*m+7 from by ring,
      show (4*m*m+8*m+3)+4*(2*m+1)+5 = 4*m*m+16*m+12 from by ring] at hA
  rw [show 3*(2*m+2)+1 = 6*m+7 from by ring,
      show (4*m*m+12*m+8)+2*(2*m+2) = 4*m*m+16*m+12 from by ring,
      show 3*(2*m+2)+5 = 6*m+11 from by ring,
      show (4*m*m+12*m+8)+4*(2*m+2)+6 = 4*m*m+20*m+22 from by ring] at hB
  exact stepPlus_trans hA hB

theorem nonhalt : ¬halts fm c₀ := by
  have key : ¬halts fm (⟨5, 0, 6, 0, 0⟩ : Q) := by
    apply progress_nonhalt_simple (fm := fm) (A := ℕ)
      (fun m ↦ ⟨6*m+5, 0, 4*m*m+12*m+6, 0, 0⟩) 0
    intro m
    refine ⟨m+1, ?_⟩
    show (⟨6*m+5, 0, 4*m*m+12*m+6, 0, 0⟩ : Q) [fm]⊢⁺
      ⟨6*(m+1)+5, 0, 4*(m+1)*(m+1)+12*(m+1)+6, 0, 0⟩
    rw [show 6*(m+1)+5 = 6*m+11 from by ring,
        show 4*(m+1)*(m+1)+12*(m+1)+6 = 4*m*m+20*m+22 from by ring]
    exact main_trans m
  exact stepStar_not_halts_not_halts (c₂ := ⟨5, 0, 6, 0, 0⟩) (by execute fm 9) key

end Sz23_694_unofficial_1
