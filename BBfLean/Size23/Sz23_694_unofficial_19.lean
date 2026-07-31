import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #19: [1/15, 4/3, 9/14, 11/2, 175/11, 2/5]

Vector representation:
```
 0 -1 -1  0  0
 2 -1  0  0  0
-1  2  0 -1  0
-1  0  0  0  1
 0  0  2  1 -1
 1  0 -1  0  0
```

This Fractran program doesn't halt.

The orbit settles into canonical states `(a, 0, 0, 0, 0)` whose `a` value runs
through `1, 2, 4, 5, 7, 8, 10, ...` (skipping multiples of 3). From `a = 3k+1`
the machine reaches `a = 3k+2`, and from `a = 3k+2` it reaches `a = 3(k+1)+1`,
so `a` grows without bound.

Author: Claude Opus 4.8
Tokens used: 76724
-/

namespace Sz23_694_unofficial_19

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d+1, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+2, d+1, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+1, b, c, d, e⟩
  | _ => none

/-- Phase A: rule R4 drains register `a` into register `e`. -/
theorem phaseA : ∀ n e, (⟨n, 0, 0, 0, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, 0, e + n⟩ := by
  intro n; induction n with
  | zero => intro e; simp only [Nat.add_zero]; finish
  | succ n ih =>
    intro e
    step fm
    apply stepStar_trans (ih (e+1))
    rw [show (e+1)+n = e+(n+1) from by ring]; finish

/-- Phase B: rule R5 drains register `e` into registers `c` (doubled) and `d`. -/
theorem phaseB : ∀ e c d, (⟨0, 0, c, d, e⟩ : Q) [fm]⊢* ⟨0, 0, c + 2*e, d + e, 0⟩ := by
  intro e; induction e with
  | zero => intro c d; simp only [Nat.mul_zero, Nat.add_zero]; finish
  | succ e ih =>
    intro c d
    step fm
    apply stepStar_trans (ih (c+2) (d+1))
    rw [show (c+2)+2*e = c+2*(e+1) from by ring, show (d+1)+e = d+(e+1) from by ring]; finish

/-- One drain round (R6,R3,R1,R1) removes 3 from `c` and 1 from `d`. -/
theorem roundC (C D : ℕ) : (⟨0, 0, C+3, D+1, 0⟩ : Q) [fm]⊢* ⟨0, 0, C, D, 0⟩ := by
  step fm; step fm; step fm; step fm; finish

/-- Repeated drain rounds bring `c` and `d` down together. -/
theorem roundC_chain : ∀ m C D, (⟨0, 0, C+3*m, D+m, 0⟩ : Q) [fm]⊢* ⟨0, 0, C, D, 0⟩ := by
  intro m; induction m with
  | zero => intro C D; simp only [Nat.mul_zero, Nat.add_zero]; finish
  | succ m ih =>
    intro C D
    rw [show C+3*(m+1) = (C+3*m)+3 from by ring, show D+(m+1) = (D+m)+1 from by ring]
    apply stepStar_trans (roundC (C+3*m) (D+m))
    exact ih C D

/-- One super-round (R3,R2,R2) adds 3 to `a` and removes 1 from `d`. -/
theorem subround (A D : ℕ) : (⟨A+1, 0, 0, D+1, 0⟩ : Q) [fm]⊢* ⟨A+4, 0, 0, D, 0⟩ := by
  step fm; step fm; step fm; finish

/-- Repeated super-rounds drain `d` into `a`. -/
theorem subround_chain : ∀ D A, (⟨A+1, 0, 0, D, 0⟩ : Q) [fm]⊢* ⟨A+1+3*D, 0, 0, 0, 0⟩ := by
  intro D; induction D with
  | zero => intro A; simp only [Nat.mul_zero, Nat.add_zero]; finish
  | succ D ih =>
    intro A
    apply stepStar_trans (subround A D)
    rw [show A+4 = (A+3)+1 from by ring]
    apply stepStar_trans (ih (A+3))
    rw [show (A+3)+1+3*D = A+1+3*(D+1) from by ring]; finish

/-- The endgame for the `a = 3k+1` case: `(0,0,2,D+1,0) → (2,0,0,D,0)`. -/
theorem endgame1 (D : ℕ) : (⟨0, 0, 2, D+1, 0⟩ : Q) [fm]⊢⁺ ⟨2, 0, 0, D, 0⟩ := by
  execute fm 4

/-- The endgame for the `a = 3k+2` case: `(0,0,1,D+1,0) → (4,0,0,D,0)`. -/
theorem endgame2 (D : ℕ) : (⟨0, 0, 1, D+1, 0⟩ : Q) [fm]⊢⁺ ⟨4, 0, 0, D, 0⟩ := by
  execute fm 4

/-- Canonical step from `a = 3k+1`: increases `a` by 1. -/
theorem transA (k : ℕ) : (⟨3*k+1, 0, 0, 0, 0⟩ : Q) [fm]⊢⁺ ⟨3*k+2, 0, 0, 0, 0⟩ := by
  have p1 : (⟨3*k+1, 0, 0, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, 0, 0, 3*k+1⟩ := by
    have h := phaseA (3*k+1) 0
    rw [show (0:ℕ)+(3*k+1) = 3*k+1 from by ring] at h; exact h
  have p2 : (⟨0, 0, 0, 0, 3*k+1⟩ : Q) [fm]⊢* ⟨0, 0, 6*k+2, 3*k+1, 0⟩ := by
    have h := phaseB (3*k+1) 0 0
    rw [show (0:ℕ)+2*(3*k+1) = 6*k+2 from by ring, show (0:ℕ)+(3*k+1) = 3*k+1 from by ring] at h
    exact h
  have p3 : (⟨0, 0, 6*k+2, 3*k+1, 0⟩ : Q) [fm]⊢* ⟨0, 0, 2, k+1, 0⟩ := by
    have h := roundC_chain (2*k) 2 (k+1)
    rw [show 2+3*(2*k) = 6*k+2 from by ring, show (k+1)+2*k = 3*k+1 from by ring] at h
    exact h
  have p4 : (⟨0, 0, 2, k+1, 0⟩ : Q) [fm]⊢⁺ ⟨2, 0, 0, k, 0⟩ := endgame1 k
  have p5 : (⟨2, 0, 0, k, 0⟩ : Q) [fm]⊢* ⟨3*k+2, 0, 0, 0, 0⟩ := by
    have h := subround_chain k 1
    rw [show (1:ℕ)+1 = 2 from rfl, show (1:ℕ)+1+3*k = 3*k+2 from by ring] at h
    exact h
  exact stepStar_stepPlus_stepPlus (stepStar_trans p1 (stepStar_trans p2 p3))
    (stepPlus_stepStar_stepPlus p4 p5)

/-- Canonical step from `a = 3k+2`: increases `a` by 2. -/
theorem transB (k : ℕ) : (⟨3*k+2, 0, 0, 0, 0⟩ : Q) [fm]⊢⁺ ⟨3*k+4, 0, 0, 0, 0⟩ := by
  have p1 : (⟨3*k+2, 0, 0, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, 0, 0, 3*k+2⟩ := by
    have h := phaseA (3*k+2) 0
    rw [show (0:ℕ)+(3*k+2) = 3*k+2 from by ring] at h; exact h
  have p2 : (⟨0, 0, 0, 0, 3*k+2⟩ : Q) [fm]⊢* ⟨0, 0, 6*k+4, 3*k+2, 0⟩ := by
    have h := phaseB (3*k+2) 0 0
    rw [show (0:ℕ)+2*(3*k+2) = 6*k+4 from by ring, show (0:ℕ)+(3*k+2) = 3*k+2 from by ring] at h
    exact h
  have p3 : (⟨0, 0, 6*k+4, 3*k+2, 0⟩ : Q) [fm]⊢* ⟨0, 0, 1, k+1, 0⟩ := by
    have h := roundC_chain (2*k+1) 1 (k+1)
    rw [show 1+3*(2*k+1) = 6*k+4 from by ring, show (k+1)+(2*k+1) = 3*k+2 from by ring] at h
    exact h
  have p4 : (⟨0, 0, 1, k+1, 0⟩ : Q) [fm]⊢⁺ ⟨4, 0, 0, k, 0⟩ := endgame2 k
  have p5 : (⟨4, 0, 0, k, 0⟩ : Q) [fm]⊢* ⟨3*k+4, 0, 0, 0, 0⟩ := by
    have h := subround_chain k 3
    rw [show (3:ℕ)+1 = 4 from rfl, show (3:ℕ)+1+3*k = 3*k+4 from by ring] at h
    exact h
  exact stepStar_stepPlus_stepPlus (stepStar_trans p1 (stepStar_trans p2 p3))
    (stepPlus_stepStar_stepPlus p4 p5)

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

end Sz23_694_unofficial_19
