import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #83: [1/6, 25/2, 4/35, 11/5, 63/11, 5/3]

Vector representation:
```
-1 -1  0  0  0
-1  0  2  0  0
 2  0 -1 -1  0
 0  0 -1  0  1
 0  2  0  1 -1
 0 -1  1  0  0
```

This Fractran program doesn't halt.

Author: Claude Opus 4.8
Tokens used: 98003
-/

namespace Sz23_694_unofficial_83

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+2, d, e⟩
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b+2, c, d+1, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | _ => none

/-- Phase 1: drain register `c` into `e` via rule R4. -/
theorem r4_chain : ∀ c e, (⟨0, 0, c, 0, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, 0, e+c⟩ := by
  intro c; induction c with
  | zero => intro e; rw [Nat.add_zero]; exists 0
  | succ c ih =>
    intro e
    step fm
    apply stepStar_trans (ih (e+1))
    rw [show e+1+c = e+(c+1) from by ring]; finish

/-- Phase 2: rule R5 moves everything from `e` into `b` (twice) and `d`. -/
theorem r5_chain : ∀ e b d, (⟨0, b, 0, d, e⟩ : Q) [fm]⊢* ⟨0, b+2*e, 0, d+e, 0⟩ := by
  intro e; induction e with
  | zero => intro b d; rw [Nat.mul_zero, Nat.add_zero, Nat.add_zero]; exists 0
  | succ e ih =>
    intro b d
    step fm
    apply stepStar_trans (ih (b+2) (d+1))
    rw [show b+2+2*e = b+2*(e+1) from by ring, show d+1+e = d+(e+1) from by ring]; finish

/-- Phase 3: each round (R6,R3,R1,R1) removes 3 from `b` and 1 from `d`. -/
theorem r6_chain : ∀ k b d, (⟨0, b+3*k, 0, d+k, 0⟩ : Q) [fm]⊢* ⟨0, b, 0, d, 0⟩ := by
  intro k; induction k with
  | zero => intro b d; rw [Nat.mul_zero, Nat.add_zero, Nat.add_zero]; exists 0
  | succ k ih =>
    intro b d
    rw [show b+3*(k+1) = (b+3*k)+3 from by ring, show d+(k+1) = (d+k)+1 from by ring]
    step fm; step fm; step fm; step fm
    exact ih b d

/-- Phase 5: each round (R3,R2,R2) moves 1 from `d`, adding 3 to `c`. -/
theorem r3r2r2_chain : ∀ d c, (⟨0, 0, c+1, d, 0⟩ : Q) [fm]⊢* ⟨0, 0, c+1+3*d, 0, 0⟩ := by
  intro d; induction d with
  | zero => intro c; rw [Nat.mul_zero, Nat.add_zero]; exists 0
  | succ d ih =>
    intro c
    step fm; step fm; step fm
    apply stepStar_trans (ih (c+3))
    rw [show c+3+1+3*d = c+1+3*(d+1) from by ring]; finish

/-- Phase 4 tail for the `c ≡ 2 (mod 3)` case (residual `b = 1`). -/
theorem tail_even : ∀ d, (⟨0, 1, 0, d+1, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 4, d, 0⟩ := by
  intro d; step fm; step fm; step fm; step fm; finish

/-- Phase 4 tail for the `c ≡ 1 (mod 3)` case (residual `b = 2`). -/
theorem tail_odd : ∀ d, (⟨0, 2, 0, d+1, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 2, d, 0⟩ := by
  intro d; step fm; step fm; step fm; step fm; finish

/-- One canonical step from a `c ≡ 2 (mod 3)` state: `3m+2 → 3m+4`. -/
theorem trans_even (m : ℕ) :
    (⟨0, 0, 3*m+2, 0, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 3*m+4, 0, 0⟩ := by
  have p1 : (⟨0, 0, 3*m+2, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, 0, 0, 3*m+2⟩ := by
    have h := r4_chain (3*m+2) 0
    rwa [Nat.zero_add] at h
  have p2 : (⟨0, 0, 0, 0, 3*m+2⟩ : Q) [fm]⊢* ⟨0, 6*m+4, 0, 3*m+2, 0⟩ := by
    have h := r5_chain (3*m+2) 0 0
    rw [Nat.zero_add, Nat.zero_add, show 2*(3*m+2) = 6*m+4 from by ring] at h
    exact h
  have p3 : (⟨0, 6*m+4, 0, 3*m+2, 0⟩ : Q) [fm]⊢* ⟨0, 1, 0, m+1, 0⟩ := by
    have h := r6_chain (2*m+1) 1 (m+1)
    rw [show 1+3*(2*m+1) = 6*m+4 from by ring, show (m+1)+(2*m+1) = 3*m+2 from by ring] at h
    exact h
  have p5 : (⟨0, 0, 4, m, 0⟩ : Q) [fm]⊢* ⟨0, 0, 3*m+4, 0, 0⟩ := by
    have h := r3r2r2_chain m 3
    rw [show (3:ℕ)+1+3*m = 3*m+4 from by ring] at h
    exact h
  exact stepStar_stepPlus_stepPlus (stepStar_trans p1 (stepStar_trans p2 p3))
    (stepPlus_stepStar_stepPlus (tail_even m) p5)

/-- One canonical step from a `c ≡ 1 (mod 3)` state: `3m+4 → 3m+5`. -/
theorem trans_odd (m : ℕ) :
    (⟨0, 0, 3*m+4, 0, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 3*m+5, 0, 0⟩ := by
  have p1 : (⟨0, 0, 3*m+4, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, 0, 0, 3*m+4⟩ := by
    have h := r4_chain (3*m+4) 0
    rwa [Nat.zero_add] at h
  have p2 : (⟨0, 0, 0, 0, 3*m+4⟩ : Q) [fm]⊢* ⟨0, 6*m+8, 0, 3*m+4, 0⟩ := by
    have h := r5_chain (3*m+4) 0 0
    rw [Nat.zero_add, Nat.zero_add, show 2*(3*m+4) = 6*m+8 from by ring] at h
    exact h
  have p3 : (⟨0, 6*m+8, 0, 3*m+4, 0⟩ : Q) [fm]⊢* ⟨0, 2, 0, m+2, 0⟩ := by
    have h := r6_chain (2*m+2) 2 (m+2)
    rw [show 2+3*(2*m+2) = 6*m+8 from by ring, show (m+2)+(2*m+2) = 3*m+4 from by ring] at h
    exact h
  have p5 : (⟨0, 0, 2, m+1, 0⟩ : Q) [fm]⊢* ⟨0, 0, 3*m+5, 0, 0⟩ := by
    have h := r3r2r2_chain (m+1) 1
    rw [show (1:ℕ)+1+3*(m+1) = 3*m+5 from by ring] at h
    exact h
  exact stepStar_stepPlus_stepPlus (stepStar_trans p1 (stepStar_trans p2 p3))
    (stepPlus_stepStar_stepPlus (tail_odd (m+1)) p5)

/-- Two canonical steps advance the family by one index: `3m+2 → 3(m+1)+2`. -/
theorem main_trans (m : ℕ) :
    (⟨0, 0, 3*m+2, 0, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 3*m+5, 0, 0⟩ :=
  stepPlus_trans (trans_even m) (trans_odd m)

theorem nonhalt : ¬halts fm c₀ := by
  have key : ¬halts fm (⟨0, 0, 2, 0, 0⟩ : Q) := by
    apply progress_nonhalt_simple (fm := fm) (A := ℕ)
      (fun m ↦ ⟨0, 0, 3*m+2, 0, 0⟩) 0
    intro m
    refine ⟨m+1, ?_⟩
    show (⟨0, 0, 3*m+2, 0, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 3*(m+1)+2, 0, 0⟩
    rw [show 3*(m+1)+2 = 3*m+5 from by ring]
    exact main_trans m
  exact stepStar_not_halts_not_halts (c₂ := ⟨0, 0, 2, 0, 0⟩) (by execute fm 1) key

end Sz23_694_unofficial_83
