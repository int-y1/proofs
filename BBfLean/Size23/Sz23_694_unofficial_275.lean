import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #275: [35/6, 1/1925, 4/7, 11/2, 189/11]

Vector representation:
```
-1 -1  1  1  0
 0  0 -2 -1 -1
 2  0  0 -1  0
-1  0  0  0  1
 0  3  0  1 -1
```

This Fractran program doesn't halt.

The reachable canonical states have the form `⟨0, 0, c, 0, e⟩` with `c ≥ 3` and
carry `r = e - c ∈ {1, 2}`.  Each such state runs the same macro: an `R5,R2` loop
drains `c` in pairs (accumulating `b`), a short turn plus an `R1,R1,R2,R3` loop
absorbs the leftover carry, an `R1,R1,R3` build loop rebuilds `c` from `b`, and
finally `R3`/`R4` drains return to a canonical state.  Writing the successor `c'`
in terms of `c` and `r`, the map is affine per parity: `c` even ↦ `3c/2 + 3`
(r=1) or `3c/2 + 1` (r=2), and `c` odd ↦ `(3c+1)/2` (r=1) or `(3c-3)/2` (r=2);
the new carry is `2` when `c` is even and `1` when `c` is odd.  Every successor is
again `≥ 3`, so the family is closed and `c` grows without bound.

Author: Claude
Tokens used: 143427
-/

namespace Sz23_694_unofficial_275

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c+1, d+1, e⟩
  | ⟨a, b, c+2, d+1, e+1⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b+3, c, d+1, e⟩
  | _ => none

/-!
## Phase primitives
-/

/-- `R5,R2` pairs: each pair moves two units of `c` and `e` into three of `b`. -/
theorem phaseA : ∀ k b c e, (⟨0, b, c+2*k, 0, e+2*k⟩ : Q) [fm]⊢* ⟨0, b+3*k, c, 0, e⟩ := by
  intro k; induction' k with k ih <;> intro b c e
  · rw [show c+2*0 = c from by ring, show e+2*0 = e from by ring, show b+3*0 = b from by ring]
    exists 0
  · rw [show c+2*(k+1) = (c+2*k)+2 from by ring, show e+2*(k+1) = (e+2*k)+2 from by ring]
    step fm
    step fm
    rw [show b+3*(k+1) = (b+3)+3*k from by ring]
    exact ih (b+3) c e

/-- Single `R3` step draining one unit of `d` into two of `a`. -/
theorem stepR3 : ∀ a c d, (⟨a, 0, c, d+1, 0⟩ : Q) [fm]⊢ ⟨a+2, 0, c, d, 0⟩ := by
  intro a c d; rcases a with _ | a <;> rcases c with _ | _ | c <;> rfl

/-- Single `R4` step draining one unit of `a` into one of `e`. -/
theorem stepR4 : ∀ a c e, (⟨a+1, 0, c, 0, e⟩ : Q) [fm]⊢ ⟨a, 0, c, 0, e+1⟩ := by
  intro a c e; rcases c with _ | _ | c <;> rfl

/-- Drain `d` into `a` via repeated `R3`. -/
theorem drainD : ∀ k a c, (⟨a, 0, c, k, 0⟩ : Q) [fm]⊢* ⟨a+2*k, 0, c, 0, 0⟩ := by
  intro k; induction' k with k ih <;> intro a c
  · rw [show a+2*0 = a from by ring]; exists 0
  · have s := stepR3 a c k
    rw [show a+2*(k+1) = (a+2)+2*k from by ring]
    exact stepStar_trans (step_stepStar s) (ih (a+2) c)

/-- Drain `a` into `e` via repeated `R4`. -/
theorem drainA : ∀ a c e, (⟨a, 0, c, 0, e⟩ : Q) [fm]⊢* ⟨0, 0, c, 0, e+a⟩ := by
  intro a; induction' a with a ih <;> intro c e
  · rw [show e+0 = e from by ring]; exists 0
  · have s := stepR4 a c e
    rw [show e+(a+1) = (e+1)+a from by ring]
    exact stepStar_trans (step_stepStar s) (ih c (e+1))

/-- `R1,R1,R3` build loop: each round moves two units of `b` into `c`, one into `d`. -/
theorem phaseBuild : ∀ n b c d, (⟨2, b+2*n, c, d, 0⟩ : Q) [fm]⊢* ⟨2, b, c+2*n, d+n, 0⟩ := by
  intro n; induction' n with n ih <;> intro b c d
  · rw [show b+2*0 = b from by ring, show c+2*0 = c from by ring, show d+0 = d from by ring]
    exists 0
  · rw [show b+2*(n+1) = (b+2*n)+2 from by ring]
    step fm
    step fm
    step fm
    rw [show c+2*(n+1) = (c+2)+2*n from by ring, show d+(n+1) = (d+1)+n from by ring]
    exact ih b (c+2) (d+1)

/-- `R1,R1,R2,R3` carry-drain loop with leftover `c = 0`. -/
theorem phaseEdrain0 : ∀ E b, (⟨2, b+2*E, 0, 0, E⟩ : Q) [fm]⊢* ⟨2, b, 0, 0, 0⟩ := by
  intro E; induction' E with E ih <;> intro b
  · rw [show b+2*0 = b from by ring]; exists 0
  · rw [show b+2*(E+1) = (b+2*E)+2 from by ring]
    step fm
    step fm
    step fm
    step fm
    exact ih b

/-- `R1,R1,R2,R3` carry-drain loop with leftover `c = 1`. -/
theorem phaseEdrain1 : ∀ E b, (⟨2, b+2*E, 1, 0, E⟩ : Q) [fm]⊢* ⟨2, b, 1, 0, 0⟩ := by
  intro E; induction' E with E ih <;> intro b
  · rw [show b+2*0 = b from by ring]; exists 0
  · rw [show b+2*(E+1) = (b+2*E)+2 from by ring]
    step fm
    step fm
    step fm
    step fm
    exact ih b

/-- Build then drain: `(2, B, c0, 0, 0) ⊢* (0, 0, B+c0, 0, B+2)`. -/
theorem buildDrain : ∀ B c0, (⟨2, B, c0, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, B+c0, 0, B+2⟩ := by
  intro B c0
  rcases Nat.even_or_odd B with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hB := phaseBuild m 0 c0 0
    rw [show (0:ℕ)+2*m = m+m from by ring, show (0:ℕ)+m = m from by ring] at hB
    have hD := drainD m 2 (c0+2*m)
    have hA := drainA (2+2*m) (c0+2*m) 0
    rw [show (m+m)+c0 = c0+2*m from by ring, show (m+m)+2 = 0+(2+2*m) from by ring]
    exact stepStar_trans hB (stepStar_trans hD hA)
  · have hB := phaseBuild m 1 c0 0
    rw [show (1:ℕ)+2*m = 2*m+1 from by ring, show (0:ℕ)+m = m from by ring] at hB
    have s : (⟨2, 1, c0+2*m, m, 0⟩ : Q) [fm]⊢ ⟨1, 0, c0+2*m+1, m+1, 0⟩ := by simp [fm]
    have hD := drainD (m+1) 1 (c0+2*m+1)
    have hA := drainA (1+2*(m+1)) (c0+2*m+1) 0
    rw [show (2*m+1)+c0 = c0+2*m+1 from by ring, show (2*m+1)+2 = 0+(1+2*(m+1)) from by ring]
    exact stepStar_trans hB (stepStar_trans (step_stepStar s) (stepStar_trans hD hA))

/-!
## Macro transitions between canonical states
-/

/-- `c = 2m`, carry `1`: `c ↦ 3m+3` with new carry `2`. -/
theorem macroEven1 : ∀ m, (⟨0, 0, 2*m, 0, 2*m+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 3*m+3, 0, 3*m+5⟩ := by
  intro m
  have hA : (⟨0, 0, 2*m, 0, 2*m+1⟩ : Q) [fm]⊢* ⟨0, 3*m, 0, 0, 1⟩ := by
    have h := phaseA m 0 0 1
    rw [show (0:ℕ)+2*m = 2*m from by ring, show (1:ℕ)+2*m = 2*m+1 from by ring,
        show (0:ℕ)+3*m = 3*m from by ring] at h
    exact h
  have hD : (⟨2, 3*m+3, 0, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, 3*m+3, 0, 3*m+5⟩ := by
    have h := buildDrain (3*m+3) 0
    rw [show 3*m+3+0 = 3*m+3 from by ring, show 3*m+3+2 = 3*m+5 from by ring] at h
    exact h
  refine stepStar_stepPlus_stepPlus hA ?_
  step fm
  step fm
  exact hD

/-- `c = 2m`, carry `2`: `c ↦ 3m+1` with new carry `2`. -/
theorem macroEven2 : ∀ m, (⟨0, 0, 2*m, 0, 2*m+2⟩ : Q) [fm]⊢⁺ ⟨0, 0, 3*m+1, 0, 3*m+3⟩ := by
  intro m
  have hA : (⟨0, 0, 2*m, 0, 2*m+2⟩ : Q) [fm]⊢* ⟨0, 3*m, 0, 0, 2⟩ := by
    have h := phaseA m 0 0 2
    rw [show (0:ℕ)+2*m = 2*m from by ring, show (2:ℕ)+2*m = 2*m+2 from by ring,
        show (0:ℕ)+3*m = 3*m from by ring] at h
    exact h
  have hE : (⟨2, 3*m+3, 0, 0, 1⟩ : Q) [fm]⊢* ⟨2, 3*m+1, 0, 0, 0⟩ := by
    have h := phaseEdrain0 1 (3*m+1)
    rw [show (3*m+1)+2*1 = 3*m+3 from by ring] at h
    exact h
  have hD : (⟨2, 3*m+1, 0, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, 3*m+1, 0, 3*m+3⟩ := by
    have h := buildDrain (3*m+1) 0
    rw [show 3*m+1+0 = 3*m+1 from by ring, show 3*m+1+2 = 3*m+3 from by ring] at h
    exact h
  refine stepStar_stepPlus_stepPlus hA ?_
  step fm
  step fm
  exact stepStar_trans hE hD

/-- `c = 2m+1`, carry `1`: `c ↦ 3m+2` with new carry `1`. -/
theorem macroOdd1 : ∀ m, (⟨0, 0, 2*m+1, 0, 2*m+2⟩ : Q) [fm]⊢⁺ ⟨0, 0, 3*m+2, 0, 3*m+3⟩ := by
  intro m
  have hA : (⟨0, 0, 2*m+1, 0, 2*m+2⟩ : Q) [fm]⊢* ⟨0, 3*m, 1, 0, 2⟩ := by
    have h := phaseA m 0 1 2
    rw [show (1:ℕ)+2*m = 2*m+1 from by ring, show (2:ℕ)+2*m = 2*m+2 from by ring,
        show (0:ℕ)+3*m = 3*m from by ring] at h
    exact h
  have hE : (⟨2, 3*m+3, 1, 0, 1⟩ : Q) [fm]⊢* ⟨2, 3*m+1, 1, 0, 0⟩ := by
    have h := phaseEdrain1 1 (3*m+1)
    rw [show (3*m+1)+2*1 = 3*m+3 from by ring] at h
    exact h
  have hD : (⟨2, 3*m+1, 1, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, 3*m+2, 0, 3*m+3⟩ := by
    have h := buildDrain (3*m+1) 1
    rw [show 3*m+1+1 = 3*m+2 from by ring, show 3*m+1+2 = 3*m+3 from by ring] at h
    exact h
  refine stepStar_stepPlus_stepPlus hA ?_
  step fm
  step fm
  exact stepStar_trans hE hD

/-- `c = 2m+3`, carry `2`: `c ↦ 3m+3` with new carry `1`. -/
theorem macroOdd2 : ∀ m, (⟨0, 0, 2*m+3, 0, 2*m+5⟩ : Q) [fm]⊢⁺ ⟨0, 0, 3*m+3, 0, 3*m+4⟩ := by
  intro m
  have hA : (⟨0, 0, 2*m+3, 0, 2*m+5⟩ : Q) [fm]⊢* ⟨0, 3*m+3, 1, 0, 3⟩ := by
    have h := phaseA (m+1) 0 1 3
    rw [show (1:ℕ)+2*(m+1) = 2*m+3 from by ring, show (3:ℕ)+2*(m+1) = 2*m+5 from by ring,
        show (0:ℕ)+3*(m+1) = 3*m+3 from by ring] at h
    exact h
  have hE : (⟨2, 3*m+6, 1, 0, 2⟩ : Q) [fm]⊢* ⟨2, 3*m+2, 1, 0, 0⟩ := by
    have h := phaseEdrain1 2 (3*m+2)
    rw [show (3*m+2)+2*2 = 3*m+6 from by ring] at h
    exact h
  have hD : (⟨2, 3*m+2, 1, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, 3*m+3, 0, 3*m+4⟩ := by
    have h := buildDrain (3*m+2) 1
    rw [show 3*m+2+1 = 3*m+3 from by ring, show 3*m+2+2 = 3*m+4 from by ring] at h
    exact h
  refine stepStar_stepPlus_stepPlus hA ?_
  step fm
  step fm
  exact stepStar_trans hE hD

/-!
## Non-halting
-/

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨0, 0, 3, 0, 5⟩ : Q)) (by unfold c₀; execute fm 14)
  apply progress_nonhalt
    (fun q => ∃ B, 3 ≤ B ∧ (q = (⟨0, 0, B, 0, B+1⟩ : Q) ∨ q = (⟨0, 0, B, 0, B+2⟩ : Q)))
  · rintro q ⟨B, hB, hq⟩
    rcases Nat.even_or_odd B with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rcases hq with rfl | rfl
      · refine ⟨(⟨0, 0, 3*m+3, 0, 3*m+5⟩ : Q), ⟨3*m+3, by omega, Or.inr rfl⟩, ?_⟩
        rw [show m+m = 2*m from by ring]
        exact macroEven1 m
      · refine ⟨(⟨0, 0, 3*m+1, 0, 3*m+3⟩ : Q), ⟨3*m+1, by omega, Or.inr rfl⟩, ?_⟩
        rw [show m+m = 2*m from by ring]
        exact macroEven2 m
    · rcases hq with rfl | rfl
      · refine ⟨(⟨0, 0, 3*m+2, 0, 3*m+3⟩ : Q), ⟨3*m+2, by omega, Or.inl rfl⟩, ?_⟩
        exact macroOdd1 m
      · obtain ⟨m', rfl⟩ : ∃ m', m = m'+1 := ⟨m-1, by omega⟩
        refine ⟨(⟨0, 0, 3*m'+3, 0, 3*m'+4⟩ : Q), ⟨3*m'+3, by omega, Or.inl rfl⟩, ?_⟩
        rw [show 2*(m'+1)+1 = 2*m'+3 from by ring, show 2*m'+3+2 = 2*m'+5 from by ring]
        exact macroOdd2 m'
  · exact ⟨3, by omega, Or.inr rfl⟩

end Sz23_694_unofficial_275
