import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #66: [1/315, 15/22, 4/5, 7/2, 6655/7]

Vector representation:
```
 0 -2 -1 -1  0
-1  1  1  0 -1
 2  0 -1  0  0
-1  0  0  1  0
 0  0  1 -1  3
```

This Fractran program doesn't halt.

The reachable canonical states have the form `⟨0, B, 0, B+r, 0⟩` with `B ≥ 3` and
carry `r ∈ {1, 2}`.  Each such state runs the same macro (drain `b`/`d` into `e`,
accumulate `b`/`c`, then drain back into `d`) and returns to a canonical state.
Writing the successor `B'` in terms of `B` and `r`, the map is affine per parity:
`B` even ↦ `3B/2 + 3` (r=1) or `3B/2 + 1` (r=2), and `B` odd ↦ `(3B+1)/2` (r=1)
or `(3B-3)/2` (r=2); the new carry is `2` when `B` is even and `1` when `B` is
odd.  Every successor is again `≥ 3`, so the family is closed and `B` grows
without bound.

Author: Claude
Tokens used: 156315
-/

namespace Sz23_694_unofficial_66

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+2, c+1, d+1, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a+1, b, c, d, e+1⟩ => some ⟨a, b+1, c+1, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+1, d, e+3⟩
  | _ => none

/-!
## Phase primitives
-/

/-- Drain `c` into `a` via repeated `R3`. -/
theorem drainC : ∀ c a b, (⟨a, b, c, 0, 0⟩ : Q) [fm]⊢* ⟨a+2*c, b, 0, 0, 0⟩ := by
  intro c; induction' c with c ih <;> intro a b
  · rw [show a+2*0 = a from by ring]; exists 0
  · step fm
    rw [show a+2*(c+1) = (a+2)+2*c from by ring]
    exact ih (a+2) b

/-- Drain `a` into `d` via repeated `R4`. -/
theorem drainA : ∀ a b d, (⟨a, b, 0, d, 0⟩ : Q) [fm]⊢* ⟨0, b, 0, d+a, 0⟩ := by
  intro a; induction' a with a ih <;> intro b d
  · rw [show d+0 = d from by ring]; exists 0
  · step fm
    rw [show d+(a+1) = (d+1)+a from by ring]
    exact ih b (d+1)

/-- Close a `(a, b, c, 0, 0)` state: drain `c` then `a` into `d`. -/
theorem close : ∀ c a b, (⟨a, b, c, 0, 0⟩ : Q) [fm]⊢* ⟨0, b, 0, a+2*c, 0⟩ := by
  intro c a b
  have h1 := drainC c a b
  have h2 := drainA (a+2*c) b 0
  rw [show (0:ℕ)+(a+2*c) = a+2*c from by ring] at h2
  exact stepStar_trans h1 h2

/-- `R5,R1` pairs: each pair moves two units each of `b` and `d` into `3` of `e`. -/
theorem phaseA : ∀ k b d e, (⟨0, b+2*k, 0, d+2*k, e⟩ : Q) [fm]⊢* ⟨0, b, 0, d, e+3*k⟩ := by
  intro k; induction' k with k ih <;> intro b d e
  · rw [show b+2*0 = b from by ring, show d+2*0 = d from by ring, show e+3*0 = e from by ring]
    exists 0
  · rw [show b+2*(k+1) = (b+2*k)+2 from by ring, show d+2*(k+1) = (d+2*k)+2 from by ring,
        show e+3*(k+1) = (e+3)+3*k from by ring]
    step fm
    step fm
    exact ih b d (e+3)

/-- Accumulation: `n` rounds of `R3,R2,R2` raise `b` by `2n`, `c` by `n`, spending `2n` of `e`. -/
theorem accBlocks : ∀ n b c e, (⟨0, b, c+1, 0, e+2*n⟩ : Q) [fm]⊢* ⟨0, b+2*n, c+1+n, 0, e⟩ := by
  intro n; induction' n with n ih <;> intro b c e
  · rw [show e+2*0 = e from by ring, show b+2*0 = b from by ring, show c+1+0 = c+1 from by ring]
    exists 0
  · rw [show e+2*(n+1) = (e+2*n)+2 from by ring]
    step fm
    step fm
    step fm
    rw [show b+2*(n+1) = (b+2)+2*n from by ring, show c+1+(n+1) = (c+1)+1+n from by ring]
    exact ih (b+2) (c+1) e

/-- Middle `d`-drain when `b = 1`: each round of `R3,R2,R1,R2` drops `d` by `1` and `e` by `2`. -/
theorem phaseBdrain : ∀ d e, (⟨0, 1, 1, d, e+2*d⟩ : Q) [fm]⊢* ⟨0, 1, 1, 0, e⟩ := by
  intro d; induction' d with d ih <;> intro e
  · rw [show e+2*0 = e from by ring]; exists 0
  · rw [show e+2*(d+1) = (e+2*d)+2 from by ring]
    step fm
    step fm
    step fm
    step fm
    exact ih e

/-- Prelude for the even carry-`2` case: clears the leftover `d = 1`. -/
theorem pre2 : ∀ e, (⟨0, 0, 1, 1, e+2⟩ : Q) [fm]⊢⁺ ⟨0, 0, 1, 0, e⟩ := by
  intro e
  step fm
  step fm
  step fm
  step fm
  finish

/-- Accumulate then close: `(0, b0, 1, 0, E) ⊢* (0, b0+E, 0, E+2, 0)`. -/
theorem lacc : ∀ E b0, (⟨0, b0, 1, 0, E⟩ : Q) [fm]⊢* ⟨0, b0+E, 0, E+2, 0⟩ := by
  intro E b0
  rcases Nat.even_or_odd E with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hacc := accBlocks m b0 0 0
    rw [show (0:ℕ)+1 = 1 from rfl, show (0:ℕ)+2*m = 2*m from by ring,
        show (0:ℕ)+1+m = m+1 from by ring] at hacc
    have hc := close (m+1) 0 (b0+2*m)
    rw [show (0:ℕ)+2*(m+1) = 2*m+2 from by ring] at hc
    have hcomb := stepStar_trans hacc hc
    rw [show m+m = 2*m from by ring]
    exact hcomb
  · have hacc := accBlocks m b0 0 1
    rw [show (0:ℕ)+1 = 1 from rfl, show (1:ℕ)+2*m = 2*m+1 from by ring,
        show (0:ℕ)+1+m = m+1 from by ring] at hacc
    have hc := close (m+1) 1 (b0+2*m+1)
    rw [show (1:ℕ)+2*(m+1) = 2*m+3 from by ring] at hc
    refine stepStar_trans hacc ?_
    have s1 : (⟨0, b0+2*m, m+1, 0, 1⟩ : Q) [fm]⊢ ⟨2, b0+2*m, m, 0, 1⟩ := by simp [fm]
    have s2 : (⟨2, b0+2*m, m, 0, 1⟩ : Q) [fm]⊢ ⟨1, b0+2*m+1, m+1, 0, 0⟩ := by simp [fm]
    rw [show b0+(2*m+1) = b0+2*m+1 from by ring, show (2*m+1)+2 = 2*m+3 from by ring]
    exact stepStar_trans (step_stepStar s1) (stepStar_trans (step_stepStar s2) hc)

/-!
## Macro transitions between canonical states
-/

/-- `B = 2m`, carry `1`: `B ↦ 3m+3` with new carry `2`. -/
theorem macroEven1 : ∀ m, (⟨0, 2*m, 0, 2*m+1, 0⟩ : Q) [fm]⊢⁺ ⟨0, 3*m+3, 0, 3*m+5, 0⟩ := by
  intro m
  have hA : (⟨0, 2*m, 0, 2*m+1, 0⟩ : Q) [fm]⊢* ⟨0, 0, 0, 1, 3*m⟩ := by
    have h := phaseA m 0 1 0
    rw [show (0:ℕ)+2*m = 2*m from by ring, show (1:ℕ)+2*m = 2*m+1 from by ring,
        show (0:ℕ)+3*m = 3*m from by ring] at h
    exact h
  have hL : (⟨0, 0, 1, 0, 3*m+3⟩ : Q) [fm]⊢* ⟨0, 3*m+3, 0, 3*m+5, 0⟩ := by
    have h := lacc (3*m+3) 0
    rw [show (0:ℕ)+(3*m+3) = 3*m+3 from by ring, show (3*m+3)+2 = 3*m+5 from by ring] at h
    exact h
  refine stepStar_stepPlus_stepPlus hA ?_
  step fm
  exact hL

/-- `B = 2m`, carry `2`: `B ↦ 3m+1` with new carry `2`. -/
theorem macroEven2 : ∀ m, (⟨0, 2*m, 0, 2*m+2, 0⟩ : Q) [fm]⊢⁺ ⟨0, 3*m+1, 0, 3*m+3, 0⟩ := by
  intro m
  have hA : (⟨0, 2*m, 0, 2*m+2, 0⟩ : Q) [fm]⊢* ⟨0, 0, 0, 2, 3*m⟩ := by
    have h := phaseA m 0 2 0
    rw [show (0:ℕ)+2*m = 2*m from by ring, show (2:ℕ)+2*m = 2*m+2 from by ring,
        show (0:ℕ)+3*m = 3*m from by ring] at h
    exact h
  have hP : (⟨0, 0, 1, 1, 3*m+3⟩ : Q) [fm]⊢⁺ ⟨0, 0, 1, 0, 3*m+1⟩ := by
    have h := pre2 (3*m+1)
    rw [show (3*m+1)+2 = 3*m+3 from by ring] at h
    exact h
  have hL : (⟨0, 0, 1, 0, 3*m+1⟩ : Q) [fm]⊢* ⟨0, 3*m+1, 0, 3*m+3, 0⟩ := by
    have h := lacc (3*m+1) 0
    rw [show (0:ℕ)+(3*m+1) = 3*m+1 from by ring, show (3*m+1)+2 = 3*m+3 from by ring] at h
    exact h
  refine stepStar_stepPlus_stepPlus hA ?_
  step fm
  exact stepStar_trans (stepPlus_stepStar hP) hL

/-- `B = 2m+1`, carry `1`: `B ↦ 3m+2` with new carry `1`. -/
theorem macroOdd1 : ∀ m, (⟨0, 2*m+1, 0, 2*m+2, 0⟩ : Q) [fm]⊢⁺ ⟨0, 3*m+2, 0, 3*m+3, 0⟩ := by
  intro m
  have hA : (⟨0, 2*m+1, 0, 2*m+2, 0⟩ : Q) [fm]⊢* ⟨0, 1, 0, 2, 3*m⟩ := by
    have h := phaseA m 1 2 0
    rw [show (1:ℕ)+2*m = 2*m+1 from by ring, show (2:ℕ)+2*m = 2*m+2 from by ring,
        show (0:ℕ)+3*m = 3*m from by ring] at h
    exact h
  have hB : (⟨0, 1, 1, 1, 3*m+3⟩ : Q) [fm]⊢* ⟨0, 1, 1, 0, 3*m+1⟩ := by
    have h := phaseBdrain 1 (3*m+1)
    rw [show (3*m+1)+2*1 = 3*m+3 from by ring] at h
    exact h
  have hL : (⟨0, 1, 1, 0, 3*m+1⟩ : Q) [fm]⊢* ⟨0, 3*m+2, 0, 3*m+3, 0⟩ := by
    have h := lacc (3*m+1) 1
    rw [show (1:ℕ)+(3*m+1) = 3*m+2 from by ring, show (3*m+1)+2 = 3*m+3 from by ring] at h
    exact h
  refine stepStar_stepPlus_stepPlus hA ?_
  step fm
  exact stepStar_trans hB hL

/-- `B = 2m+3`, carry `2`: `B ↦ 3m+3` with new carry `1`. -/
theorem macroOdd2 : ∀ m, (⟨0, 2*m+3, 0, 2*m+5, 0⟩ : Q) [fm]⊢⁺ ⟨0, 3*m+3, 0, 3*m+4, 0⟩ := by
  intro m
  have hA : (⟨0, 2*m+3, 0, 2*m+5, 0⟩ : Q) [fm]⊢* ⟨0, 1, 0, 3, 3*m+3⟩ := by
    have h := phaseA (m+1) 1 3 0
    rw [show (1:ℕ)+2*(m+1) = 2*m+3 from by ring, show (3:ℕ)+2*(m+1) = 2*m+5 from by ring,
        show (0:ℕ)+3*(m+1) = 3*m+3 from by ring] at h
    exact h
  have hB : (⟨0, 1, 1, 2, 3*m+6⟩ : Q) [fm]⊢* ⟨0, 1, 1, 0, 3*m+2⟩ := by
    have h := phaseBdrain 2 (3*m+2)
    rw [show (3*m+2)+2*2 = 3*m+6 from by ring] at h
    exact h
  have hL : (⟨0, 1, 1, 0, 3*m+2⟩ : Q) [fm]⊢* ⟨0, 3*m+3, 0, 3*m+4, 0⟩ := by
    have h := lacc (3*m+2) 1
    rw [show (1:ℕ)+(3*m+2) = 3*m+3 from by ring, show (3*m+2)+2 = 3*m+4 from by ring] at h
    exact h
  refine stepStar_stepPlus_stepPlus hA ?_
  step fm
  exact stepStar_trans hB hL

/-!
## Non-halting
-/

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨0, 3, 0, 5, 0⟩ : Q)) (by unfold c₀; execute fm 14)
  apply progress_nonhalt
    (fun q => ∃ B, 3 ≤ B ∧ (q = (⟨0, B, 0, B+1, 0⟩ : Q) ∨ q = (⟨0, B, 0, B+2, 0⟩ : Q)))
  · rintro q ⟨B, hB, hq⟩
    rcases Nat.even_or_odd B with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rcases hq with rfl | rfl
      · refine ⟨(⟨0, 3*m+3, 0, 3*m+5, 0⟩ : Q), ⟨3*m+3, by omega, Or.inr rfl⟩, ?_⟩
        rw [show m+m = 2*m from by ring]
        exact macroEven1 m
      · refine ⟨(⟨0, 3*m+1, 0, 3*m+3, 0⟩ : Q), ⟨3*m+1, by omega, Or.inr rfl⟩, ?_⟩
        rw [show m+m = 2*m from by ring]
        exact macroEven2 m
    · rcases hq with rfl | rfl
      · refine ⟨(⟨0, 3*m+2, 0, 3*m+3, 0⟩ : Q), ⟨3*m+2, by omega, Or.inl rfl⟩, ?_⟩
        exact macroOdd1 m
      · obtain ⟨m', rfl⟩ : ∃ m', m = m'+1 := ⟨m-1, by omega⟩
        refine ⟨(⟨0, 3*m'+3, 0, 3*m'+4, 0⟩ : Q), ⟨3*m'+3, by omega, Or.inl rfl⟩, ?_⟩
        rw [show 2*(m'+1)+1 = 2*m'+3 from by ring, show 2*m'+3+2 = 2*m'+5 from by ring]
        exact macroOdd2 m'
  · exact ⟨3, by omega, Or.inr rfl⟩

end Sz23_694_unofficial_66
