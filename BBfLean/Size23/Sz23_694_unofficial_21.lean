import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #21: [1/15, 4/3, 9/14, 275/2, 7/11, 2/5]

Vector representation:
```
 0 -1 -1  0  0
 2 -1  0  0  0
-1  2  0 -1  0
-1  0  2  0  1
 0  0  0  1 -1
 1  0 -1  0  0
```

This Fractran program doesn't halt.

The canonical states have the form `(a, 0, 0, 0, 0)`, where `a` ranges over the
positive integers that are not multiples of 3. From such a state the machine
returns to the next canonical state with `a → a+1` when `a ≡ 1 (mod 3)` and
`a → a+2` when `a ≡ 2 (mod 3)`, so `a` grows without bound. Parameterizing the
family by `a = 3k+1` and composing the two residue transitions gives a clean
macro `(3k+1,…) ⊢⁺ (3(k+1)+1,…)`, proving non-halting.

Author: Claude Opus 4.8
Tokens used: 85080
-/

namespace Sz23_694_unofficial_21

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d+1, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+2, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+1, b, c, d, e⟩
  | _ => none

/-- Phase 1: repeatedly fire R4, draining `a` into `c` (×2) and `e`. -/
theorem drain_a : ∀ a c e, (⟨a, 0, c, 0, e⟩ : Q) [fm]⊢* ⟨0, 0, c+2*a, 0, e+a⟩ := by
  intro a; induction a with
  | zero => intro c e; exists 0
  | succ a ih =>
    intro c e
    step fm
    apply stepStar_trans (ih (c+2) (e+1))
    rw [show c+2+2*a = c+2*(a+1) from by ring, show e+1+a = e+(a+1) from by ring]
    finish

/-- Phase 2: repeatedly fire R5, moving `e` into `d`. -/
theorem e_to_d : ∀ e c d, (⟨0, 0, c, d, e⟩ : Q) [fm]⊢* ⟨0, 0, c, d+e, 0⟩ := by
  intro e; induction e with
  | zero => intro c d; exists 0
  | succ e ih =>
    intro c d
    step fm
    apply stepStar_trans (ih c (d+1))
    rw [show d+1+e = d+(e+1) from by ring]
    finish

/-- Phase 3 rounds: each round (R6,R3,R1,R1) removes 3 from `c` and 1 from `d`. -/
theorem rounds : ∀ n c d, (⟨0, 0, c+3*n, d+n, 0⟩ : Q) [fm]⊢* ⟨0, 0, c, d, 0⟩ := by
  intro n; induction n with
  | zero => intro c d; exists 0
  | succ n ih =>
    intro c d
    rw [show c+3*(n+1) = (c+3*n)+3 from by ring, show d+(n+1) = (d+n)+1 from by ring]
    step fm; step fm; step fm; step fm
    exact ih c d

/-- Final drain: each round (R3,R2,R2) adds 3 to `a` and removes 1 from `d`. -/
theorem ad_drain : ∀ d a, (⟨a+1, 0, 0, d, 0⟩ : Q) [fm]⊢* ⟨a+1+3*d, 0, 0, 0, 0⟩ := by
  intro d; induction d with
  | zero => intro a; exists 0
  | succ d ih =>
    intro a
    step fm; step fm; step fm
    apply stepStar_trans (ih (a+3))
    rw [show a+3+1+3*d = a+1+3*(d+1) from by ring]
    finish

/-- Endgame for the `a ≡ 1 (mod 3)` case: `c` runs out at 2. -/
theorem endgame1 (D : ℕ) : (⟨0, 0, 2, D+1, 0⟩ : Q) [fm]⊢⁺ ⟨2, 0, 0, D, 0⟩ := by
  step fm; step fm; step fm; step fm; finish

/-- Endgame for the `a ≡ 2 (mod 3)` case: `c` runs out at 1. -/
theorem endgame2 (D : ℕ) : (⟨0, 0, 1, D+1, 0⟩ : Q) [fm]⊢⁺ ⟨4, 0, 0, D, 0⟩ := by
  step fm; step fm; step fm; step fm; finish

/-- Canonical transition from an `a ≡ 1 (mod 3)` state: `a → a+1`. -/
theorem transA (k : ℕ) :
    (⟨3*k+1, 0, 0, 0, 0⟩ : Q) [fm]⊢⁺ ⟨3*k+2, 0, 0, 0, 0⟩ := by
  have p1 : (⟨3*k+1, 0, 0, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, 6*k+2, 0, 3*k+1⟩ := by
    have h := drain_a (3*k+1) 0 0
    rw [show (0:ℕ)+2*(3*k+1) = 6*k+2 from by ring,
        show (0:ℕ)+(3*k+1) = 3*k+1 from by ring] at h
    exact h
  have p2 : (⟨0, 0, 6*k+2, 0, 3*k+1⟩ : Q) [fm]⊢* ⟨0, 0, 6*k+2, 3*k+1, 0⟩ := by
    have h := e_to_d (3*k+1) (6*k+2) 0
    rw [show (0:ℕ)+(3*k+1) = 3*k+1 from by ring] at h
    exact h
  have p3 : (⟨0, 0, 6*k+2, 3*k+1, 0⟩ : Q) [fm]⊢* ⟨0, 0, 2, k+1, 0⟩ := by
    have h := rounds (2*k) 2 (k+1)
    rw [show 2+3*(2*k) = 6*k+2 from by ring, show (k+1)+2*k = 3*k+1 from by ring] at h
    exact h
  have p5 : (⟨2, 0, 0, k, 0⟩ : Q) [fm]⊢* ⟨3*k+2, 0, 0, 0, 0⟩ := by
    have h := ad_drain k 1
    rw [show 1+1+3*k = 3*k+2 from by ring] at h
    exact h
  exact stepPlus_stepStar_stepPlus
    (stepStar_stepPlus_stepPlus (stepStar_trans p1 (stepStar_trans p2 p3)) (endgame1 k)) p5

/-- Canonical transition from an `a ≡ 2 (mod 3)` state: `a → a+2`. -/
theorem transB (k : ℕ) :
    (⟨3*k+2, 0, 0, 0, 0⟩ : Q) [fm]⊢⁺ ⟨3*k+4, 0, 0, 0, 0⟩ := by
  have p1 : (⟨3*k+2, 0, 0, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, 6*k+4, 0, 3*k+2⟩ := by
    have h := drain_a (3*k+2) 0 0
    rw [show (0:ℕ)+2*(3*k+2) = 6*k+4 from by ring,
        show (0:ℕ)+(3*k+2) = 3*k+2 from by ring] at h
    exact h
  have p2 : (⟨0, 0, 6*k+4, 0, 3*k+2⟩ : Q) [fm]⊢* ⟨0, 0, 6*k+4, 3*k+2, 0⟩ := by
    have h := e_to_d (3*k+2) (6*k+4) 0
    rw [show (0:ℕ)+(3*k+2) = 3*k+2 from by ring] at h
    exact h
  have p3 : (⟨0, 0, 6*k+4, 3*k+2, 0⟩ : Q) [fm]⊢* ⟨0, 0, 1, k+1, 0⟩ := by
    have h := rounds (2*k+1) 1 (k+1)
    rw [show 1+3*(2*k+1) = 6*k+4 from by ring, show (k+1)+(2*k+1) = 3*k+2 from by ring] at h
    exact h
  have p5 : (⟨4, 0, 0, k, 0⟩ : Q) [fm]⊢* ⟨3*k+4, 0, 0, 0, 0⟩ := by
    have h := ad_drain k 3
    rw [show 3+1+3*k = 3*k+4 from by ring] at h
    exact h
  exact stepPlus_stepStar_stepPlus
    (stepStar_stepPlus_stepPlus (stepStar_trans p1 (stepStar_trans p2 p3)) (endgame2 k)) p5

/-- Two canonical steps map the family `(3k+1,…)` to `(3(k+1)+1,…)`. -/
theorem main_trans (k : ℕ) :
    (⟨3*k+1, 0, 0, 0, 0⟩ : Q) [fm]⊢⁺ ⟨3*(k+1)+1, 0, 0, 0, 0⟩ := by
  have h := stepPlus_trans (transA k) (transB k)
  rw [show 3*k+4 = 3*(k+1)+1 from by ring] at h
  exact h

theorem nonhalt : ¬halts fm c₀ := by
  apply progress_nonhalt_simple (fm := fm) (A := ℕ)
    (fun k ↦ (⟨3*k+1, 0, 0, 0, 0⟩ : Q)) 0
  intro k
  exact ⟨k+1, main_trans k⟩

end Sz23_694_unofficial_21
