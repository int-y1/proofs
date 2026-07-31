import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #74: [1/45, 5/539, 22/5, 7203/2, 11/7]

Vector representation:
```
 0 -2 -1  0  0
 0  0  1 -2 -1
 1  0 -1  0  1
-1  1  0  4  0
 0  0  0 -1  1
```

This Fractran program doesn't halt.

Author: Claude
Tokens used: 161426
-/

namespace Sz23_694_unofficial_74

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+2, c+1, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b, c, d+2, e+1⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+1, b, c, d, e+1⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d+4, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c, d, e+1⟩
  | _ => none

/-- One grind round with `b = 0`: `R2` then `R3`, consuming two `d` and pumping `a`. -/
theorem round0 (A X : ℕ) : (⟨A, 0, 0, X+2, 1⟩ : Q) [fm]⊢* ⟨A+1, 0, 0, X, 1⟩ :=
  stepStar_trans
    (step_stepStar (show (⟨A, 0, 0, X+2, 1⟩ : Q) [fm]⊢ ⟨A, 0, 1, X, 0⟩ from by simp [fm]))
    (step_stepStar (show (⟨A, 0, 1, X, 0⟩ : Q) [fm]⊢ ⟨A+1, 0, 0, X, 1⟩ from by simp [fm]))

/-- One grind round with `b = 1`: `R2` then `R3`, consuming two `d` and pumping `a`. -/
theorem round1 (A X : ℕ) : (⟨A, 1, 0, X+2, 1⟩ : Q) [fm]⊢* ⟨A+1, 1, 0, X, 1⟩ :=
  stepStar_trans
    (step_stepStar (show (⟨A, 1, 0, X+2, 1⟩ : Q) [fm]⊢ ⟨A, 1, 1, X, 0⟩ from by simp [fm]))
    (step_stepStar (show (⟨A, 1, 1, X, 0⟩ : Q) [fm]⊢ ⟨A+1, 1, 0, X, 1⟩ from by simp [fm]))

/-- Grind loop with `b = 0`, draining `d` to `0`: pumps `a`. -/
theorem gA0 : ∀ N A, (⟨A, 0, 0, 2*N, 1⟩ : Q) [fm]⊢* ⟨A+N, 0, 0, 0, 1⟩ := by
  intro N
  induction' N with N ih <;> intro A
  · finish
  · rw [show 2*(N+1) = 2*N+2 from by ring]
    apply stepStar_trans (round0 A (2*N))
    apply stepStar_trans (ih (A+1))
    rw [show (A+1)+N = A+(N+1) from by ring]; finish

/-- Grind loop with `b = 0`, draining `d` to `1`: pumps `a`. -/
theorem gA1 : ∀ N A, (⟨A, 0, 0, 2*N+1, 1⟩ : Q) [fm]⊢* ⟨A+N, 0, 0, 1, 1⟩ := by
  intro N
  induction' N with N ih <;> intro A
  · finish
  · rw [show 2*(N+1)+1 = (2*N+1)+2 from by ring]
    apply stepStar_trans (round0 A (2*N+1))
    apply stepStar_trans (ih (A+1))
    rw [show (A+1)+N = A+(N+1) from by ring]; finish

/-- Grind loop with `b = 1`, draining `d` to `0`: pumps `a`. -/
theorem gB0 : ∀ N A, (⟨A, 1, 0, 2*N, 1⟩ : Q) [fm]⊢* ⟨A+N, 1, 0, 0, 1⟩ := by
  intro N
  induction' N with N ih <;> intro A
  · finish
  · rw [show 2*(N+1) = 2*N+2 from by ring]
    apply stepStar_trans (round1 A (2*N))
    apply stepStar_trans (ih (A+1))
    rw [show (A+1)+N = A+(N+1) from by ring]; finish

/-- Grind loop with `b = 1`, draining `d` to `1`: pumps `a`. -/
theorem gB1 : ∀ N A, (⟨A, 1, 0, 2*N+1, 1⟩ : Q) [fm]⊢* ⟨A+N, 1, 0, 1, 1⟩ := by
  intro N
  induction' N with N ih <;> intro A
  · finish
  · rw [show 2*(N+1)+1 = (2*N+1)+2 from by ring]
    apply stepStar_trans (round1 A (2*N+1))
    apply stepStar_trans (ih (A+1))
    rw [show (A+1)+N = A+(N+1) from by ring]; finish

/-- The `R4` cascade: drains `a` into `b` and `d`. -/
theorem casc : ∀ K b d, (⟨K, b, 0, d, 0⟩ : Q) [fm]⊢* ⟨0, b+K, 0, d+4*K, 0⟩ := by
  intro K
  induction' K with K ih <;> intro b d
  · finish
  · apply stepStar_trans
      (step_stepStar (show (⟨K+1, b, 0, d, 0⟩ : Q) [fm]⊢ ⟨K, b+1, 0, d+4, 0⟩ from by simp [fm]))
    apply stepStar_trans (ih (b+1) (d+4))
    rw [show (b+1)+K = b+(K+1) from by ring, show (d+4)+4*K = d+4*(K+1) from by ring]
    finish

/-- Descent within a block: `(0,b+2,0,d+3,0) ⊢⁺ (0,b,0,d,0)`. -/
theorem descent : ∀ b d, (⟨0, b+2, 0, d+3, 0⟩ : Q) [fm]⊢⁺ ⟨0, b, 0, d, 0⟩ := by
  intro b d
  step fm; step fm; step fm; finish

/-- Boundary macro, `b = 0`, odd `d = 2n+3`. -/
theorem b0odd : ∀ n, (⟨0, 0, 0, 2*n+3, 0⟩ : Q) [fm]⊢⁺ ⟨0, n+1, 0, 4*n+6, 0⟩ := by
  intro n
  step fm
  rw [show 2*n+2 = 2*(n+1) from by ring]
  apply stepStar_trans (gA0 (n+1) 0)
  step fm
  rw [show (4:ℕ) = 2*2 from by ring]
  apply stepStar_trans (gB0 2 (0+n))
  step fm; step fm; step fm
  apply stepStar_trans (casc ((0+n)+1) 0 2)
  rw [show 0+((0+n)+1) = n+1 from by ring, show 2+4*((0+n)+1) = 4*n+6 from by ring]
  finish

/-- Boundary macro, `b = 0`, even `d = 2n+4`. -/
theorem b0even : ∀ n, (⟨0, 0, 0, 2*n+4, 0⟩ : Q) [fm]⊢⁺ ⟨0, n+1, 0, 4*n+7, 0⟩ := by
  intro n
  step fm
  rw [show 2*n+3 = 2*(n+1)+1 from by ring]
  apply stepStar_trans (gA1 (n+1) 0)
  step fm
  rw [show (5:ℕ) = 2*2+1 from by ring]
  apply stepStar_trans (gB1 2 (0+n))
  step fm; step fm; step fm
  apply stepStar_trans (casc ((0+n)+1) 0 3)
  rw [show 0+((0+n)+1) = n+1 from by ring, show 3+4*((0+n)+1) = 4*n+7 from by ring]
  finish

/-- Boundary macro, `b = 1`, odd `d = 2n+3`. -/
theorem b1odd : ∀ n, (⟨0, 1, 0, 2*n+3, 0⟩ : Q) [fm]⊢⁺ ⟨0, n, 0, 4*n+2, 0⟩ := by
  intro n
  step fm
  rw [show 2*n+2 = 2*(n+1) from by ring]
  apply stepStar_trans (gB0 (n+1) 0)
  step fm; step fm; step fm
  apply stepStar_trans (casc (0+n) 0 2)
  rw [show 0+(0+n) = n from by ring, show 2+4*(0+n) = 4*n+2 from by ring]
  finish

/-- Boundary macro, `b = 1`, even `d = 2n+4`. -/
theorem b1even : ∀ n, (⟨0, 1, 0, 2*n+4, 0⟩ : Q) [fm]⊢⁺ ⟨0, n, 0, 4*n+3, 0⟩ := by
  intro n
  step fm
  rw [show 2*n+3 = 2*(n+1)+1 from by ring]
  apply stepStar_trans (gB1 (n+1) 0)
  step fm; step fm; step fm
  apply stepStar_trans (casc (0+n) 0 3)
  rw [show 0+(0+n) = n from by ring, show 3+4*(0+n) = 4*n+3 from by ring]
  finish

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨0, 0, 0, 3, 0⟩ : Q)) (by unfold c₀; execute fm 7)
  apply progress_nonhalt (fun q => ∃ b d, q = (⟨0, b, 0, d, 0⟩ : Q) ∧ 2*d ≥ 3*b+6)
  · rintro q ⟨b, d, rfl, hinv⟩
    rcases b with _ | _ | b
    · -- b = 0
      rcases Nat.even_or_odd d with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · obtain ⟨n, rfl⟩ : ∃ n, t = n + 2 := ⟨t - 2, by omega⟩
        refine ⟨(⟨0, n+1, 0, 4*n+7, 0⟩ : Q), ⟨n+1, 4*n+7, rfl, by omega⟩, ?_⟩
        rw [show (n+2)+(n+2) = 2*n+4 from by ring]
        exact b0even n
      · obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
        refine ⟨(⟨0, n+1, 0, 4*n+6, 0⟩ : Q), ⟨n+1, 4*n+6, rfl, by omega⟩, ?_⟩
        rw [show 2*(n+1)+1 = 2*n+3 from by ring]
        exact b0odd n
    · -- b = 1
      rcases Nat.even_or_odd d with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · obtain ⟨n, rfl⟩ : ∃ n, t = n + 2 := ⟨t - 2, by omega⟩
        refine ⟨(⟨0, n, 0, 4*n+3, 0⟩ : Q), ⟨n, 4*n+3, rfl, by omega⟩, ?_⟩
        rw [show (n+2)+(n+2) = 2*n+4 from by ring]
        exact b1even n
      · obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
        refine ⟨(⟨0, n, 0, 4*n+2, 0⟩ : Q), ⟨n, 4*n+2, rfl, by omega⟩, ?_⟩
        rw [show 2*(n+1)+1 = 2*n+3 from by ring]
        exact b1odd n
    · -- b = b+2, descent
      obtain ⟨e, rfl⟩ : ∃ e, d = e + 3 := ⟨d - 3, by omega⟩
      exact ⟨(⟨0, b, 0, e, 0⟩ : Q), ⟨b, e, rfl, by omega⟩, descent b e⟩
  · exact ⟨0, 3, rfl, by omega⟩

end Sz23_694_unofficial_74
