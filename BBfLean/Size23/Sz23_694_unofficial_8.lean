import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #8: [1/12, 25/2, 4/35, 33/5, 7/11, 2/3]

Vector representation:
```
-2 -1  0  0  0
-1  0  2  0  0
 2  0 -1 -1  0
 0  1 -1  0  1
 0  0  0  1 -1
 1 -1  0  0  0
```

This Fractran program doesn't halt.

Author: Claude Opus 4.8
Tokens used: 92093
-/

namespace Sz23_694_unofficial_8

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+2, b+1, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+2, d, e⟩
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b+1, c, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+1, b, c, d, e⟩
  | _ => none

/-- Phase A: rule R4 moves `c` into `b` and `e`, one unit at a time. -/
theorem phaseA : ∀ n b e, (⟨0, b, n, 0, e⟩ : Q) [fm]⊢* ⟨0, b+n, 0, 0, e+n⟩ := by
  intro n; induction n with
  | zero => intro b e; simp only [Nat.add_zero]; finish
  | succ n ih =>
    intro b e
    step fm
    apply stepStar_trans (ih (b+1) (e+1))
    rw [show (b+1)+n = b+(n+1) from by ring, show (e+1)+n = e+(n+1) from by ring]; finish

/-- Phase B: rule R5 moves `e` into `d`, one unit at a time. -/
theorem phaseB : ∀ n b d, (⟨0, b, 0, d, n⟩ : Q) [fm]⊢* ⟨0, b, 0, d+n, 0⟩ := by
  intro n; induction n with
  | zero => intro b d; simp only [Nat.add_zero]; finish
  | succ n ih =>
    intro b d
    step fm
    apply stepStar_trans (ih b (d+1))
    rw [show (d+1)+n = d+(n+1) from by ring]; finish

/-- Drain phase 1: each round (R6,R2,R3,R1,R3,R1) removes 3 from `b` and 2 from `d`. -/
theorem drain1 : ∀ j b d, (⟨0, b+3*j, 0, d+2*j, 0⟩ : Q) [fm]⊢* ⟨0, b, 0, d, 0⟩ := by
  intro j; induction j with
  | zero => intro b d; simp only [Nat.mul_zero, Nat.add_zero]; finish
  | succ j ih =>
    intro b d
    rw [show b+3*(j+1) = (b+3*j)+3 from by ring, show d+2*(j+1) = (d+2*j)+2 from by ring]
    step fm; step fm; step fm; step fm; step fm; step fm
    exact ih b d

/-- Drain phase 2: each round (R2,R2,R3) adds 3 to `c` and removes 1 from `d`. -/
theorem drain2 : ∀ m c, (⟨2, 0, c, m, 0⟩ : Q) [fm]⊢* ⟨2, 0, c+3*m, 0, 0⟩ := by
  intro m; induction m with
  | zero => intro c; simp only [Nat.mul_zero, Nat.add_zero]; finish
  | succ m ih =>
    intro c
    step fm; step fm; step fm
    apply stepStar_trans (ih (c+3))
    rw [show (c+3)+3*m = c+3*(m+1) from by ring]; finish

/-- Final drain: (R2,R2) empties `a` into `c`. -/
theorem drainFinal : ∀ c, (⟨2, 0, c, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, c+4, 0, 0⟩ := by
  intro c
  step fm; step fm
  rw [show c+2+2 = c+4 from by ring]; finish

/-- Canonical step from `C = 6k+2`: increases `C` by 2. -/
theorem transA (k : ℕ) :
    (⟨0, 0, 6*k+2, 0, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 6*k+4, 0, 0⟩ := by
  have pA : (⟨0, 0, 6*k+2, 0, 0⟩ : Q) [fm]⊢* ⟨0, 6*k+2, 0, 0, 6*k+2⟩ := by
    have h := phaseA (6*k+2) 0 0
    simp only [Nat.zero_add] at h; exact h
  have pB : (⟨0, 6*k+2, 0, 0, 6*k+2⟩ : Q) [fm]⊢* ⟨0, 6*k+2, 0, 6*k+2, 0⟩ := by
    have h := phaseB (6*k+2) (6*k+2) 0
    simp only [Nat.zero_add] at h; exact h
  have pC : (⟨0, 6*k+2, 0, 6*k+2, 0⟩ : Q) [fm]⊢* ⟨0, 2, 0, 2*k+2, 0⟩ := by
    have h := drain1 (2*k) 2 (2*k+2)
    rw [show 2+3*(2*k) = 6*k+2 from by ring, show (2*k+2)+2*(2*k) = 6*k+2 from by ring] at h
    exact h
  have pBd : (⟨0, 2, 0, 2*k+2, 0⟩ : Q) [fm]⊢⁺ ⟨2, 0, 0, 2*k, 0⟩ := by
    step fm; step fm; step fm; step fm; step fm; finish
  have pD : (⟨2, 0, 0, 2*k, 0⟩ : Q) [fm]⊢* ⟨2, 0, 6*k, 0, 0⟩ := by
    have h := drain2 (2*k) 0
    rw [show 0+3*(2*k) = 6*k from by ring] at h; exact h
  have pF : (⟨2, 0, 6*k, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, 6*k+4, 0, 0⟩ := drainFinal (6*k)
  exact stepStar_stepPlus_stepPlus (stepStar_trans pA (stepStar_trans pB pC))
    (stepPlus_stepStar_stepPlus pBd (stepStar_trans pD pF))

/-- Canonical step from `C = 6k+4`: increases `C` by 4. -/
theorem transB (k : ℕ) :
    (⟨0, 0, 6*k+4, 0, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 6*k+8, 0, 0⟩ := by
  have pA : (⟨0, 0, 6*k+4, 0, 0⟩ : Q) [fm]⊢* ⟨0, 6*k+4, 0, 0, 6*k+4⟩ := by
    have h := phaseA (6*k+4) 0 0
    simp only [Nat.zero_add] at h; exact h
  have pB : (⟨0, 6*k+4, 0, 0, 6*k+4⟩ : Q) [fm]⊢* ⟨0, 6*k+4, 0, 6*k+4, 0⟩ := by
    have h := phaseB (6*k+4) (6*k+4) 0
    simp only [Nat.zero_add] at h; exact h
  have pC : (⟨0, 6*k+4, 0, 6*k+4, 0⟩ : Q) [fm]⊢* ⟨0, 1, 0, 2*k+2, 0⟩ := by
    have h := drain1 (2*k+1) 1 (2*k+2)
    rw [show 1+3*(2*k+1) = 6*k+4 from by ring, show (2*k+2)+2*(2*k+1) = 6*k+4 from by ring] at h
    exact h
  have pBd : (⟨0, 1, 0, 2*k+2, 0⟩ : Q) [fm]⊢⁺ ⟨2, 0, 1, 2*k+1, 0⟩ := by
    step fm; step fm; step fm; finish
  have pD : (⟨2, 0, 1, 2*k+1, 0⟩ : Q) [fm]⊢* ⟨2, 0, 6*k+4, 0, 0⟩ := by
    have h := drain2 (2*k+1) 1
    rw [show 1+3*(2*k+1) = 6*k+4 from by ring] at h; exact h
  have pF : (⟨2, 0, 6*k+4, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, 6*k+8, 0, 0⟩ := by
    have h := drainFinal (6*k+4)
    rw [show (6*k+4)+4 = 6*k+8 from by ring] at h; exact h
  exact stepStar_stepPlus_stepPlus (stepStar_trans pA (stepStar_trans pB pC))
    (stepPlus_stepStar_stepPlus pBd (stepStar_trans pD pF))

/-- Two canonical steps map the canonical family `C = 6k+2` to `C = 6(k+1)+2`. -/
theorem main_trans (k : ℕ) :
    (⟨0, 0, 6*k+2, 0, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 6*(k+1)+2, 0, 0⟩ := by
  rw [show 6*(k+1)+2 = 6*k+8 from by ring]
  exact stepPlus_trans (transA k) (transB k)

theorem nonhalt : ¬halts fm c₀ := by
  have key : ¬halts fm (⟨0, 0, 2, 0, 0⟩ : Q) := by
    apply progress_nonhalt_simple (fm := fm) (A := ℕ)
      (fun k ↦ ⟨0, 0, 6*k+2, 0, 0⟩) 0
    intro k
    exact ⟨k+1, main_trans k⟩
  exact stepStar_not_halts_not_halts (c₂ := ⟨0, 0, 2, 0, 0⟩) (by execute fm 1) key

end Sz23_694_unofficial_8
