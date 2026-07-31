import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #51: [1/180, 49/15, 12/7, 25/2, 3/5]

Vector representation:
```
-2 -2 -1  0
 0 -1 -1  2
 2  1  0 -1
-1  0  2  0
 0  1 -1  0
```

This Fractran program doesn't halt.

The reachable canonical states have the form `⟨a, 2, 0, 0⟩` with `a ≥ 9`.  Each
such state runs through the same macro (open, staircase `a` into `c`, phase-1
ramp, drain `b` in steps of `4`, small tails) and returns to a canonical state
whose `a` grows by roughly a factor of `11/2`.  The exact successor depends on
the parity of `a`: `a = 2t+9 ↦ 11t+41` and `a = 2t+10 ↦ 11t+42`.  Both
successors are again `≥ 9`, so the family is closed and `a` increases without
bound.

Author: Claude
Tokens used: 140339
-/

namespace Sz23_694_unofficial_51

def Q := ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+2, b+2, c+1, d⟩ => some ⟨a, b, c, d⟩
  | ⟨a, b+1, c+1, d⟩ => some ⟨a, b, c, d+2⟩
  | ⟨a, b, c, d+1⟩ => some ⟨a+2, b+1, c, d⟩
  | ⟨a+1, b, c, d⟩ => some ⟨a, b, c+2, d⟩
  | ⟨a, b, c+1, d⟩ => some ⟨a, b+1, c, d⟩
  | _ => none

/-!
## Phase primitives
-/

/-- Open a `b = 2` state: `R4` then `R1`. -/
theorem b2open : ∀ a, (⟨a+3, 2, 0, 0⟩ : Q) [fm]⊢⁺ ⟨a, 0, 1, 0⟩ := by
  intro a
  step fm
  step fm
  finish

/-- Staircase: `R4` carries `a` into `c`. -/
theorem staircase : ∀ a c, (⟨a, 0, c, 0⟩ : Q) [fm]⊢* ⟨0, 0, c+2*a, 0⟩ := by
  intro a; induction' a with a ih <;> intro c
  · rw [show c+2*0 = c from by ring]; exists 0
  · step fm
    rw [show c+2*(a+1) = (c+2)+2*a from by ring]
    exact ih (c+2)

/-- Ramp chain: repeated `R2,R3` rounds carry `c` into `a` and `d`. -/
theorem chain : ∀ m A B, (⟨A, 1, m+1, B⟩ : Q) [fm]⊢* ⟨A+2*m, 1, 1, B+m⟩ := by
  intro m; induction' m with m ih <;> intro A B
  · rw [show A+2*0 = A from by ring, show B+0 = B from by ring]; exists 0
  · step fm
    step fm
    rw [show A+2*(m+1) = (A+2)+2*m from by ring, show B+(m+1) = (B+1)+m from by ring]
    exact ih (A+2) (B+1)

/-- Drain `d`: repeated `R3` carries `d` into `a` and `b`. -/
theorem ddrain : ∀ D A b, (⟨A, b, 0, D⟩ : Q) [fm]⊢* ⟨A+2*D, b+D, 0, 0⟩ := by
  intro D; induction' D with D ih <;> intro A b
  · rw [show A+2*0 = A from by ring, show b+0 = b from by ring]; exists 0
  · step fm
    rw [show A+2*(D+1) = (A+2)+2*D from by ring, show b+(D+1) = (b+1)+D from by ring]
    exact ih (A+2) (b+1)

/-- A single `R2` step (kept generic in the first coordinate to enable reduction). -/
theorem r2step : ∀ A B, (⟨A, 1, 1, B⟩ : Q) [fm]⊢⁺ ⟨A, 0, 0, B+2⟩ := by
  intro A B; step fm; finish

/-- Phase 1: `(0,0,C+2,0) ↦ (4C+4, C+2, 0, 0)`. -/
theorem phase1 : ∀ C, (⟨0, 0, C+2, 0⟩ : Q) [fm]⊢⁺ ⟨4*C+4, C+2, 0, 0⟩ := by
  intro C
  have hopen : (⟨0, 0, C+2, 0⟩ : Q) [fm]⊢⁺ ⟨0, 1, C+1, 0⟩ := by step fm; finish
  have hchain : (⟨0, 1, C+1, 0⟩ : Q) [fm]⊢* ⟨2*C, 1, 1, C⟩ := by
    have h := chain C 0 0
    rw [show (0:ℕ)+2*C = 2*C from by ring, show (0:ℕ)+C = C from by ring] at h
    exact h
  have hr2 : (⟨2*C, 1, 1, C⟩ : Q) [fm]⊢⁺ ⟨2*C, 0, 0, C+2⟩ := r2step (2*C) C
  have hdrain : (⟨2*C, 0, 0, C+2⟩ : Q) [fm]⊢* ⟨4*C+4, C+2, 0, 0⟩ := by
    have h := ddrain (C+2) (2*C) 0
    rw [show 2*C+2*(C+2) = 4*C+4 from by ring, show (0:ℕ)+(C+2) = C+2 from by ring] at h
    exact h
  exact stepPlus_stepStar_stepPlus
    (stepPlus_trans (stepPlus_stepStar_stepPlus hopen hchain) hr2) hdrain

/-- Drain `b`: repeated `R4,R1,R1` rounds reduce `a` by `5` and `b` by `4`. -/
theorem reduce : ∀ k a b, (⟨a+5*k, b+4*k, 0, 0⟩ : Q) [fm]⊢* ⟨a, b, 0, 0⟩ := by
  intro k; induction' k with k ih <;> intro a b
  · rw [show a+5*0 = a from by ring, show b+4*0 = b from by ring]; exists 0
  · rw [show a+5*(k+1) = (a+5*k)+5 from by ring, show b+4*(k+1) = (b+4*k)+4 from by ring]
    step fm
    step fm
    step fm
    exact ih a b

/-- Tail for `b = 1`. -/
theorem tail_odd : ∀ a, (⟨a+1, 1, 0, 0⟩ : Q) [fm]⊢⁺ ⟨a+8, 3, 0, 0⟩ := by
  intro a
  step fm; step fm; step fm; step fm; step fm; step fm; step fm
  finish

/-- Tail for `b = 3`. -/
theorem tail_even : ∀ a, (⟨a+3, 3, 0, 0⟩ : Q) [fm]⊢⁺ ⟨a+4, 2, 0, 0⟩ := by
  intro a
  step fm; step fm; step fm; step fm; step fm
  finish

/-!
## Macro transitions between canonical states
-/

/-- `a = 2t+9 ↦ 11t+41`. -/
theorem macro_odd : ∀ t, (⟨2*t+9, 2, 0, 0⟩ : Q) [fm]⊢⁺ ⟨11*t+41, 2, 0, 0⟩ := by
  intro t
  have h1 : (⟨2*t+9, 2, 0, 0⟩ : Q) [fm]⊢⁺ ⟨2*t+6, 0, 1, 0⟩ := by
    have h := b2open (2*t+6)
    rw [show 2*t+6+3 = 2*t+9 from by ring] at h
    exact h
  have h2 : (⟨2*t+6, 0, 1, 0⟩ : Q) [fm]⊢* ⟨0, 0, 4*t+13, 0⟩ := by
    have h := staircase (2*t+6) 1
    rw [show 1+2*(2*t+6) = 4*t+13 from by ring] at h
    exact h
  have h3 : (⟨0, 0, 4*t+13, 0⟩ : Q) [fm]⊢⁺ ⟨16*t+48, 4*t+13, 0, 0⟩ := by
    have h := phase1 (4*t+11)
    rw [show 4*t+11+2 = 4*t+13 from by ring, show 4*(4*t+11)+4 = 16*t+48 from by ring] at h
    exact h
  have h4 : (⟨16*t+48, 4*t+13, 0, 0⟩ : Q) [fm]⊢* ⟨11*t+33, 1, 0, 0⟩ := by
    have h := reduce (t+3) (11*t+33) 1
    rw [show 11*t+33+5*(t+3) = 16*t+48 from by ring, show 1+4*(t+3) = 4*t+13 from by ring] at h
    exact h
  have h5 : (⟨11*t+33, 1, 0, 0⟩ : Q) [fm]⊢⁺ ⟨11*t+40, 3, 0, 0⟩ := by
    have h := tail_odd (11*t+32)
    rw [show 11*t+32+1 = 11*t+33 from by ring, show 11*t+32+8 = 11*t+40 from by ring] at h
    exact h
  have h6 : (⟨11*t+40, 3, 0, 0⟩ : Q) [fm]⊢⁺ ⟨11*t+41, 2, 0, 0⟩ := by
    have h := tail_even (11*t+37)
    rw [show 11*t+37+3 = 11*t+40 from by ring, show 11*t+37+4 = 11*t+41 from by ring] at h
    exact h
  exact stepPlus_trans
    (stepPlus_trans
      (stepPlus_stepStar_stepPlus
        (stepPlus_trans (stepPlus_stepStar_stepPlus h1 h2) h3) h4) h5) h6

/-- `a = 2t+10 ↦ 11t+42`. -/
theorem macro_even : ∀ t, (⟨2*t+10, 2, 0, 0⟩ : Q) [fm]⊢⁺ ⟨11*t+42, 2, 0, 0⟩ := by
  intro t
  have h1 : (⟨2*t+10, 2, 0, 0⟩ : Q) [fm]⊢⁺ ⟨2*t+7, 0, 1, 0⟩ := by
    have h := b2open (2*t+7)
    rw [show 2*t+7+3 = 2*t+10 from by ring] at h
    exact h
  have h2 : (⟨2*t+7, 0, 1, 0⟩ : Q) [fm]⊢* ⟨0, 0, 4*t+15, 0⟩ := by
    have h := staircase (2*t+7) 1
    rw [show 1+2*(2*t+7) = 4*t+15 from by ring] at h
    exact h
  have h3 : (⟨0, 0, 4*t+15, 0⟩ : Q) [fm]⊢⁺ ⟨16*t+56, 4*t+15, 0, 0⟩ := by
    have h := phase1 (4*t+13)
    rw [show 4*t+13+2 = 4*t+15 from by ring, show 4*(4*t+13)+4 = 16*t+56 from by ring] at h
    exact h
  have h4 : (⟨16*t+56, 4*t+15, 0, 0⟩ : Q) [fm]⊢* ⟨11*t+41, 3, 0, 0⟩ := by
    have h := reduce (t+3) (11*t+41) 3
    rw [show 11*t+41+5*(t+3) = 16*t+56 from by ring, show 3+4*(t+3) = 4*t+15 from by ring] at h
    exact h
  have h5 : (⟨11*t+41, 3, 0, 0⟩ : Q) [fm]⊢⁺ ⟨11*t+42, 2, 0, 0⟩ := by
    have h := tail_even (11*t+38)
    rw [show 11*t+38+3 = 11*t+41 from by ring, show 11*t+38+4 = 11*t+42 from by ring] at h
    exact h
  exact stepPlus_trans
    (stepPlus_stepStar_stepPlus
      (stepPlus_trans (stepPlus_stepStar_stepPlus h1 h2) h3) h4) h5

/-!
## Non-halting
-/

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨9, 2, 0, 0⟩ : Q)) (by unfold c₀; execute fm 20)
  apply progress_nonhalt (fun q => ∃ a, q = (⟨a, 2, 0, 0⟩ : Q) ∧ 9 ≤ a)
  · rintro q ⟨a, rfl, ha⟩
    rcases Nat.even_or_odd a with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · obtain ⟨s, rfl⟩ : ∃ s, t = s + 5 := ⟨t - 5, by omega⟩
      refine ⟨(⟨11*s+42, 2, 0, 0⟩ : Q), ⟨11*s+42, rfl, by omega⟩, ?_⟩
      have h := macro_even s
      rw [show (s+5)+(s+5) = 2*s+10 from by ring]
      exact h
    · obtain ⟨s, rfl⟩ : ∃ s, t = s + 4 := ⟨t - 4, by omega⟩
      refine ⟨(⟨11*s+41, 2, 0, 0⟩ : Q), ⟨11*s+41, rfl, by omega⟩, ?_⟩
      have h := macro_odd s
      rw [show 2*(s+4)+1 = 2*s+9 from by ring]
      exact h
  · exact ⟨9, rfl, by omega⟩

end Sz23_694_unofficial_51
