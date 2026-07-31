import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #84: [1/6, 25/2, 4/35, 33/5, 21/11, 5/3]

Vector representation:
```
-1 -1  0  0  0
-1  0  2  0  0
 2  0 -1 -1  0
 0  1 -1  0  1
 0  1  0  1 -1
 0 -1  1  0  0
```

This Fractran program doesn't halt.

The canonical states have the form `(0, 0, c, 0, 0)` where `c` is never a multiple
of `3`. Each canonical step converts `c` into `b` and `e` (rule R4), then `e` into `d`
and `b` (rule R5), then drains `b`/`d` through the rounds R6,R3,R1,R1 and finishes with
R3,R2,R2 rounds, arriving at the next canonical state. The index map is `c ↦ c+2` when
`c ≡ 2 (mod 3)` and `c ↦ c+1` when `c ≡ 1 (mod 3)`. Parametrizing the `≡ 2` states as
`c = 3*k+2`, two canonical steps send `3*k+2 ↦ 3*(k+1)+2`, so the orbit grows forever.

Author: Claude Opus 4.8
Tokens used: 92128
-/

namespace Sz23_694_unofficial_84

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+2, d, e⟩
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b+1, c, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b+1, c, d+1, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | _ => none

/-- Phase A: rule R4 drains `c` into `b` and `e`. -/
theorem r4_chain : ∀ m b c e, (⟨0, b, c+m, 0, e⟩ : Q) [fm]⊢* ⟨0, b+m, c, 0, e+m⟩ := by
  intro m; induction m with
  | zero => intro b c e; exists 0
  | succ m ih =>
    intro b c e
    rw [show c+(m+1) = (c+m)+1 from by ring]
    step fm
    apply stepStar_trans (ih (b+1) c (e+1))
    rw [show b+1+m = b+(m+1) from by ring, show e+1+m = e+(m+1) from by ring]; finish

/-- Phase B: rule R5 moves `e` into `b` and `d`. -/
theorem r5_chain : ∀ m b d e, (⟨0, b, 0, d, e+m⟩ : Q) [fm]⊢* ⟨0, b+m, 0, d+m, e⟩ := by
  intro m; induction m with
  | zero => intro b d e; exists 0
  | succ m ih =>
    intro b d e
    rw [show e+(m+1) = (e+m)+1 from by ring]
    step fm
    apply stepStar_trans (ih (b+1) (d+1) e)
    rw [show b+1+m = b+(m+1) from by ring, show d+1+m = d+(m+1) from by ring]; finish

/-- Phase C rounds: each round R6,R3,R1,R1 removes 3 from `b` and 1 from `d`. -/
theorem round_chain : ∀ m B D, (⟨0, B+3*m, 0, D+m, 0⟩ : Q) [fm]⊢* ⟨0, B, 0, D, 0⟩ := by
  intro m; induction m with
  | zero => intro B D; exists 0
  | succ m ih =>
    intro B D
    rw [show B+3*(m+1) = (B+3*m)+3 from by ring, show D+(m+1) = (D+m)+1 from by ring]
    step fm; step fm; step fm; step fm
    apply stepStar_trans (ih B D); finish

/-- Phase D rounds: each round R3,R2,R2 adds 3 to `c` and removes 1 from `d`. -/
theorem final_chain : ∀ m C D, (⟨0, 0, C+1, D+m, 0⟩ : Q) [fm]⊢* ⟨0, 0, (C+1)+3*m, D, 0⟩ := by
  intro m; induction m with
  | zero => intro C D; exists 0
  | succ m ih =>
    intro C D
    rw [show D+(m+1) = (D+m)+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (C+3) D)
    rw [show (C+3)+1+3*m = (C+1)+3*(m+1) from by ring]; finish

/-- Canonical step for `c ≡ 2 (mod 3)`: `3*k+2 ↦ 3*k+4`. -/
theorem stepA (k : ℕ) : (⟨0, 0, 3*k+2, 0, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 3*k+4, 0, 0⟩ := by
  have p1 : (⟨0, 0, 3*k+2, 0, 0⟩ : Q) [fm]⊢* ⟨0, 3*k+2, 0, 0, 3*k+2⟩ := by
    have h := r4_chain (3*k+2) 0 0 0
    simp only [Nat.zero_add] at h; exact h
  have p2 : (⟨0, 3*k+2, 0, 0, 3*k+2⟩ : Q) [fm]⊢* ⟨0, 6*k+4, 0, 3*k+2, 0⟩ := by
    have h := r5_chain (3*k+2) (3*k+2) 0 0
    simp only [Nat.zero_add] at h
    rw [show 3*k+2+(3*k+2) = 6*k+4 from by ring] at h; exact h
  have p3 : (⟨0, 6*k+4, 0, 3*k+2, 0⟩ : Q) [fm]⊢* ⟨0, 1, 0, k+1, 0⟩ := by
    have h := round_chain (2*k+1) 1 (k+1)
    rw [show 1+3*(2*k+1) = 6*k+4 from by ring, show (k+1)+(2*k+1) = 3*k+2 from by ring] at h
    exact h
  have p4 : (⟨0, 1, 0, k+1, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 4, k, 0⟩ := by
    step fm; step fm; step fm; step fm; finish
  have p5 : (⟨0, 0, 4, k, 0⟩ : Q) [fm]⊢* ⟨0, 0, 3*k+4, 0, 0⟩ := by
    have h := final_chain k 3 0
    simp only [Nat.zero_add] at h
    rw [show (3+1)+3*k = 3*k+4 from by ring] at h; exact h
  exact stepStar_stepPlus_stepPlus (stepStar_trans p1 (stepStar_trans p2 p3))
    (stepPlus_stepStar_stepPlus p4 p5)

/-- Canonical step for `c ≡ 1 (mod 3)`: `3*k+4 ↦ 3*k+5`. -/
theorem stepB (k : ℕ) : (⟨0, 0, 3*k+4, 0, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 3*k+5, 0, 0⟩ := by
  have p1 : (⟨0, 0, 3*k+4, 0, 0⟩ : Q) [fm]⊢* ⟨0, 3*k+4, 0, 0, 3*k+4⟩ := by
    have h := r4_chain (3*k+4) 0 0 0
    simp only [Nat.zero_add] at h; exact h
  have p2 : (⟨0, 3*k+4, 0, 0, 3*k+4⟩ : Q) [fm]⊢* ⟨0, 6*k+8, 0, 3*k+4, 0⟩ := by
    have h := r5_chain (3*k+4) (3*k+4) 0 0
    simp only [Nat.zero_add] at h
    rw [show 3*k+4+(3*k+4) = 6*k+8 from by ring] at h; exact h
  have p3 : (⟨0, 6*k+8, 0, 3*k+4, 0⟩ : Q) [fm]⊢* ⟨0, 2, 0, k+2, 0⟩ := by
    have h := round_chain (2*k+2) 2 (k+2)
    rw [show 2+3*(2*k+2) = 6*k+8 from by ring, show (k+2)+(2*k+2) = 3*k+4 from by ring] at h
    exact h
  have p4 : (⟨0, 2, 0, k+2, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 2, k+1, 0⟩ := by
    step fm; step fm; step fm; step fm; finish
  have p5 : (⟨0, 0, 2, k+1, 0⟩ : Q) [fm]⊢* ⟨0, 0, 3*k+5, 0, 0⟩ := by
    have h := final_chain (k+1) 1 0
    simp only [Nat.zero_add] at h
    rw [show (1+1)+3*(k+1) = 3*k+5 from by ring] at h; exact h
  exact stepStar_stepPlus_stepPlus (stepStar_trans p1 (stepStar_trans p2 p3))
    (stepPlus_stepStar_stepPlus p4 p5)

/-- Two canonical steps map the `c ≡ 2 (mod 3)` family to itself. -/
theorem main_trans (k : ℕ) : (⟨0, 0, 3*k+2, 0, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 3*k+5, 0, 0⟩ :=
  stepPlus_trans (stepA k) (stepB k)

theorem nonhalt : ¬halts fm c₀ := by
  have key : ¬halts fm (⟨0, 0, 2, 0, 0⟩ : Q) := by
    apply progress_nonhalt_simple (fm := fm) (A := ℕ)
      (fun k ↦ ⟨0, 0, 3*k+2, 0, 0⟩) 0
    intro k
    refine ⟨k+1, ?_⟩
    show (⟨0, 0, 3*k+2, 0, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 3*(k+1)+2, 0, 0⟩
    rw [show 3*(k+1)+2 = 3*k+5 from by ring]
    exact main_trans k
  exact stepStar_not_halts_not_halts (c₂ := ⟨0, 0, 2, 0, 0⟩) (by execute fm 1) key

end Sz23_694_unofficial_84
