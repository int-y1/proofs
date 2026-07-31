import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #234: [25/126, 6/55, 121/2, 7/11, 10/7]

Vector representation:
```
-1 -2  2 -1  0
 1  1 -1  0 -1
-1  0  0  0  2
 0  0  0  1 -1
 1  0  1 -1  0
```

This Fractran program doesn't halt.

The orbit is organized around "peak" states `(0, B, 0, 0, B+s)` carrying a small
carry `s ∈ {1, 2}`. This machine is matrix-similar to the already-proven #233 (and
#173): the peaks coincide and the induced map is the same clean base-2 odometer
multiplying the "size" `B` by `3/2`, dispatched only on `B mod 2`:
`B even → B' = (3B+2)/2, s' = 2`; `B odd → B' = (3B+1)/2, s' = 1`. #234's own
micro-trajectory differs from #233's, however: each macro first drains `e` into `d`
(an `R4` chain), then runs `R5,R1` rounds converting the `(b,d)` pair into `c` until
`b` is exhausted, disposes of the small leftover `d` in a fixed-length middle segment,
and finally runs an `R2,R2,R3` escalator that transfers `c` into `b` while `R3` refills
`e`, landing on the next peak. The quantity `2a - 3b - 2c + e` is conserved by every
rule except `R4`, which fires exactly `B+s` times per macro and thereby pins down `B'`.
The map is total and `B` strictly grows from the starting peak `(0,2,0,0,3)`, so the
machine never halts.

Author: Claude (Opus 4.8)
Tokens used: 115018
-/

namespace Sz23_694_unofficial_234

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+2, c, d+1, e⟩ => some ⟨a, b, c+2, d, e⟩
  | ⟨a, b, c+1, d, e+1⟩ => some ⟨a+1, b+1, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d, e+2⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a+1, b, c+1, d, e⟩
  | _ => none

/-- The carry-widened "peak" family: `(0, B, 0, 0, B+1)` or `(0, B, 0, 0, B+2)`, `B ≥ 2`. -/
def peakP (q : Q) : Prop :=
  ∃ B, 2 ≤ B ∧ (q = ⟨0, B, 0, 0, B+1⟩ ∨ q = ⟨0, B, 0, 0, B+2⟩)

/-! ## Reusable phase lemmas -/

/-- Phase A: drain register `e` into `d` via repeated `R4`. -/
theorem phaseA : ∀ E b d, (⟨0, b, 0, d, E⟩ : Q) [fm]⊢* ⟨0, b, 0, d+E, 0⟩ := by
  intro E
  induction' E with E ih <;> intro b d
  · simp only [Nat.add_zero]; finish
  · apply stepStar_trans (step_stepStar
      (show (⟨0, b, 0, d, E+1⟩ : Q) [fm]⊢ ⟨0, b, 0, d+1, E⟩ from by simp [fm]))
    have h := ih b (d+1)
    rw [show d+(E+1) = (d+1)+E from by ring]
    exact h

/-- Phase B: `k` rounds of `R5,R1`, each removing `2` from `b` and `d` and adding `3`
to `c`. -/
theorem phaseB : ∀ k b c d, (⟨0, b+2*k, c, d+2*k, 0⟩ : Q) [fm]⊢* ⟨0, b, c+3*k, d, 0⟩ := by
  intro k
  induction' k with k ih <;> intro b c d
  · simp only [Nat.mul_zero, Nat.add_zero]; finish
  · rw [show b+2*(k+1) = (b+2*k)+2 from by ring,
        show d+2*(k+1) = (d+2*k)+2 from by ring,
        show c+3*(k+1) = (c+3)+3*k from by ring]
    apply stepStar_trans (step_stepStar
      (show (⟨0, (b+2*k)+2, c, (d+2*k)+2, 0⟩ : Q) [fm]⊢
        ⟨1, (b+2*k)+2, c+1, (d+2*k)+1, 0⟩ from by simp [fm]))
    apply stepStar_trans (step_stepStar
      (show (⟨1, (b+2*k)+2, c+1, (d+2*k)+1, 0⟩ : Q) [fm]⊢
        ⟨0, b+2*k, c+3, d+2*k, 0⟩ from by simp [fm]))
    exact ih b (c+3) d

/-- Phase R3: drain register `a` into `e` via repeated `R3`. -/
theorem phaseR3 : ∀ a b e, (⟨a, b, 0, 0, e⟩ : Q) [fm]⊢* ⟨0, b, 0, 0, e+2*a⟩ := by
  intro a
  induction' a with a ih <;> intro b e
  · simp only [Nat.mul_zero, Nat.add_zero]; finish
  · apply stepStar_trans (step_stepStar
      (show (⟨a+1, b, 0, 0, e⟩ : Q) [fm]⊢ ⟨a, b, 0, 0, e+2⟩ from by simp [fm]))
    have h := ih b (e+2)
    rw [show e+2*(a+1) = (e+2)+2*a from by ring]
    exact h

/-- The escalator: repeated `R2,R2,R3` transfers `c` into `b` (two per round) while `a`
grows and `R3` keeps `e` at `2`, then an `R3` chain drains `a` into `e`. Handles both
`c`-parities by strong recursion. -/
theorem escal : ∀ c a b, (⟨a, b, c, 0, 2⟩ : Q) [fm]⊢* ⟨0, b+c, 0, 0, 2*a+c+2⟩ := by
  intro c
  induction' c using Nat.strongRecOn with c ih
  intro a b
  rcases c with _ | _ | c
  · have h := phaseR3 a b 2
    rw [show (⟨0, b, 0, 0, 2+2*a⟩ : Q) = ⟨0, b+0, 0, 0, 2*a+0+2⟩ from by
      simp only [Prod.mk.injEq]; and_intros <;> first | trivial | omega] at h
    exact h
  · apply stepStar_trans (step_stepStar
      (show (⟨a, b, 1, 0, 2⟩ : Q) [fm]⊢ ⟨a+1, b+1, 0, 0, 1⟩ from by simp [fm]))
    have h := phaseR3 (a+1) (b+1) 1
    rw [show (⟨0, b+1, 0, 0, 1+2*(a+1)⟩ : Q) = ⟨0, b+1, 0, 0, 2*a+1+2⟩ from by
      simp only [Prod.mk.injEq]; and_intros <;> first | trivial | omega] at h
    exact h
  · apply stepStar_trans (step_stepStar
      (show (⟨a, b, c+2, 0, 2⟩ : Q) [fm]⊢ ⟨a+1, b+1, c+1, 0, 1⟩ from by simp [fm]))
    apply stepStar_trans (step_stepStar
      (show (⟨a+1, b+1, c+1, 0, 1⟩ : Q) [fm]⊢ ⟨a+2, b+2, c, 0, 0⟩ from by simp [fm]))
    apply stepStar_trans (step_stepStar
      (show (⟨a+2, b+2, c, 0, 0⟩ : Q) [fm]⊢ ⟨a+1, b+2, c, 0, 2⟩ from by simp [fm]))
    have h := ih c (by omega) (a+1) (b+2)
    rw [show (⟨0, (b+2)+c, 0, 0, 2*(a+1)+c+2⟩ : Q) = ⟨0, b+(c+2), 0, 0, 2*a+(c+2)+2⟩ from by
      simp only [Prod.mk.injEq]; and_intros <;> first | trivial | omega] at h
    exact h

/-- Odd-end escalator start: from `(0,0,c+1,0,1)`, run `R2,R3` then the escalator. -/
theorem escalOdd : ∀ c, (⟨0, 0, c+1, 0, 1⟩ : Q) [fm]⊢* ⟨0, c+1, 0, 0, c+2⟩ := by
  intro c
  apply stepStar_trans (step_stepStar
    (show (⟨0, 0, c+1, 0, 1⟩ : Q) [fm]⊢ ⟨1, 1, c, 0, 0⟩ from by simp [fm]))
  apply stepStar_trans (step_stepStar
    (show (⟨1, 1, c, 0, 0⟩ : Q) [fm]⊢ ⟨0, 1, c, 0, 2⟩ from by simp [fm]))
  have h := escal c 0 1
  rw [show (⟨0, 1+c, 0, 0, 2*0+c+2⟩ : Q) = ⟨0, c+1, 0, 0, c+2⟩ from by
    simp only [Prod.mk.injEq]; and_intros <;> first | trivial | omega] at h
  exact h

/-! ## Fixed-length middle segments (dispose of the leftover `d`) -/

/-- Middle for `s = 2`, even `b`: from `(0,0,c+1,2,0)` reach `(1,0,c+2,0,0)`. -/
theorem midEvenS2 : ∀ c, (⟨0, 0, c+1, 2, 0⟩ : Q) [fm]⊢* ⟨1, 0, c+2, 0, 0⟩ := by
  intro c
  apply stepStar_trans (step_stepStar
    (show (⟨0, 0, c+1, 2, 0⟩ : Q) [fm]⊢ ⟨1, 0, c+2, 1, 0⟩ from by simp [fm]))
  apply stepStar_trans (step_stepStar
    (show (⟨1, 0, c+2, 1, 0⟩ : Q) [fm]⊢ ⟨0, 0, c+2, 1, 2⟩ from by simp [fm]))
  apply stepStar_trans (step_stepStar
    (show (⟨0, 0, c+2, 1, 2⟩ : Q) [fm]⊢ ⟨1, 1, c+1, 1, 1⟩ from by simp [fm]))
  apply stepStar_trans (step_stepStar
    (show (⟨1, 1, c+1, 1, 1⟩ : Q) [fm]⊢ ⟨2, 2, c, 1, 0⟩ from by simp [fm]))
  apply stepStar_trans (step_stepStar
    (show (⟨2, 2, c, 1, 0⟩ : Q) [fm]⊢ ⟨1, 0, c+2, 0, 0⟩ from by simp [fm]))
  finish

/-- Middle for `s = 1`, odd `b`: from `(0,1,c,2,0)` reach `(0,0,c+2,0,1)`. -/
theorem midOddS1 : ∀ c, (⟨0, 1, c, 2, 0⟩ : Q) [fm]⊢* ⟨0, 0, c+2, 0, 1⟩ := by
  intro c
  apply stepStar_trans (step_stepStar
    (show (⟨0, 1, c, 2, 0⟩ : Q) [fm]⊢ ⟨1, 1, c+1, 1, 0⟩ from by simp [fm]))
  apply stepStar_trans (step_stepStar
    (show (⟨1, 1, c+1, 1, 0⟩ : Q) [fm]⊢ ⟨0, 1, c+1, 1, 2⟩ from by simp [fm]))
  apply stepStar_trans (step_stepStar
    (show (⟨0, 1, c+1, 1, 2⟩ : Q) [fm]⊢ ⟨1, 2, c, 1, 1⟩ from by simp [fm]))
  apply stepStar_trans (step_stepStar
    (show (⟨1, 2, c, 1, 1⟩ : Q) [fm]⊢ ⟨0, 0, c+2, 0, 1⟩ from by simp [fm]))
  finish

/-- Middle for `s = 2`, odd `b`: from `(0,1,c,3,0)` reach `(0,0,c+2,0,1)`. -/
theorem midOddS2 : ∀ c, (⟨0, 1, c, 3, 0⟩ : Q) [fm]⊢* ⟨0, 0, c+2, 0, 1⟩ := by
  intro c
  apply stepStar_trans (step_stepStar
    (show (⟨0, 1, c, 3, 0⟩ : Q) [fm]⊢ ⟨1, 1, c+1, 2, 0⟩ from by simp [fm]))
  apply stepStar_trans (step_stepStar
    (show (⟨1, 1, c+1, 2, 0⟩ : Q) [fm]⊢ ⟨0, 1, c+1, 2, 2⟩ from by simp [fm]))
  apply stepStar_trans (step_stepStar
    (show (⟨0, 1, c+1, 2, 2⟩ : Q) [fm]⊢ ⟨1, 2, c, 2, 1⟩ from by simp [fm]))
  apply stepStar_trans (step_stepStar
    (show (⟨1, 2, c, 2, 1⟩ : Q) [fm]⊢ ⟨0, 0, c+2, 1, 1⟩ from by simp [fm]))
  apply stepStar_trans (step_stepStar
    (show (⟨0, 0, c+2, 1, 1⟩ : Q) [fm]⊢ ⟨1, 1, c+1, 1, 0⟩ from by simp [fm]))
  apply stepStar_trans (step_stepStar
    (show (⟨1, 1, c+1, 1, 0⟩ : Q) [fm]⊢ ⟨0, 1, c+1, 1, 2⟩ from by simp [fm]))
  apply stepStar_trans (step_stepStar
    (show (⟨0, 1, c+1, 1, 2⟩ : Q) [fm]⊢ ⟨1, 2, c, 1, 1⟩ from by simp [fm]))
  apply stepStar_trans (step_stepStar
    (show (⟨1, 2, c, 1, 1⟩ : Q) [fm]⊢ ⟨0, 0, c+2, 0, 1⟩ from by simp [fm]))
  finish

/-! ## Canonical→canonical macros (one per `(B mod 2, s)` class) -/

/-- `B = 2m+2`, `s = 1`. -/
theorem macroEvenS1 (m : ℕ) :
    (⟨0, 2*m+2, 0, 0, 2*m+3⟩ : Q) [fm]⊢⁺ ⟨0, 3*m+4, 0, 0, 3*m+6⟩ := by
  apply step_stepStar_stepPlus (show (⟨0, 2*m+2, 0, 0, 2*m+3⟩ : Q) [fm]⊢
    ⟨0, 2*m+2, 0, 1, 2*m+2⟩ from by simp [fm])
  apply stepStar_trans (phaseA (2*m+2) (2*m+2) 1)
  rw [show (⟨0, 2*m+2, 0, 1+(2*m+2), 0⟩ : Q) = ⟨0, 0+2*(m+1), 0, 1+2*(m+1), 0⟩ from by
    simp only [Prod.mk.injEq]; and_intros <;> first | trivial | omega]
  apply stepStar_trans (phaseB (m+1) 0 0 1)
  rw [show (⟨0, 0, 0+3*(m+1), 1, 0⟩ : Q) = ⟨0, 0, 3*m+3, 1, 0⟩ from by
    simp only [Prod.mk.injEq]; and_intros <;> first | trivial | omega]
  apply stepStar_trans (step_stepStar
    (show (⟨0, 0, 3*m+3, 1, 0⟩ : Q) [fm]⊢ ⟨1, 0, 3*m+4, 0, 0⟩ from by simp [fm]))
  apply stepStar_trans (step_stepStar
    (show (⟨1, 0, 3*m+4, 0, 0⟩ : Q) [fm]⊢ ⟨0, 0, 3*m+4, 0, 2⟩ from by simp [fm]))
  have h := escal (3*m+4) 0 0
  rw [show (⟨0, 0+(3*m+4), 0, 0, 2*0+(3*m+4)+2⟩ : Q) = ⟨0, 3*m+4, 0, 0, 3*m+6⟩ from by
    simp only [Prod.mk.injEq]; and_intros <;> first | trivial | omega] at h
  exact h

/-- `B = 2m+2`, `s = 2`. -/
theorem macroEvenS2 (m : ℕ) :
    (⟨0, 2*m+2, 0, 0, 2*m+4⟩ : Q) [fm]⊢⁺ ⟨0, 3*m+4, 0, 0, 3*m+6⟩ := by
  apply step_stepStar_stepPlus (show (⟨0, 2*m+2, 0, 0, 2*m+4⟩ : Q) [fm]⊢
    ⟨0, 2*m+2, 0, 1, 2*m+3⟩ from by simp [fm])
  apply stepStar_trans (phaseA (2*m+3) (2*m+2) 1)
  rw [show (⟨0, 2*m+2, 0, 1+(2*m+3), 0⟩ : Q) = ⟨0, 0+2*(m+1), 0, 2+2*(m+1), 0⟩ from by
    simp only [Prod.mk.injEq]; and_intros <;> first | trivial | omega]
  apply stepStar_trans (phaseB (m+1) 0 0 2)
  rw [show (⟨0, 0, 0+3*(m+1), 2, 0⟩ : Q) = ⟨0, 0, (3*m+2)+1, 2, 0⟩ from by
    simp only [Prod.mk.injEq]; and_intros <;> first | trivial | omega]
  apply stepStar_trans (midEvenS2 (3*m+2))
  apply stepStar_trans (step_stepStar
    (show (⟨1, 0, 3*m+4, 0, 0⟩ : Q) [fm]⊢ ⟨0, 0, 3*m+4, 0, 2⟩ from by simp [fm]))
  have h := escal (3*m+4) 0 0
  rw [show (⟨0, 0+(3*m+4), 0, 0, 2*0+(3*m+4)+2⟩ : Q) = ⟨0, 3*m+4, 0, 0, 3*m+6⟩ from by
    simp only [Prod.mk.injEq]; and_intros <;> first | trivial | omega] at h
  exact h

/-- `B = 2m+3`, `s = 1`. -/
theorem macroOddS1 (m : ℕ) :
    (⟨0, 2*m+3, 0, 0, 2*m+4⟩ : Q) [fm]⊢⁺ ⟨0, 3*m+5, 0, 0, 3*m+6⟩ := by
  apply step_stepStar_stepPlus (show (⟨0, 2*m+3, 0, 0, 2*m+4⟩ : Q) [fm]⊢
    ⟨0, 2*m+3, 0, 1, 2*m+3⟩ from by simp [fm])
  apply stepStar_trans (phaseA (2*m+3) (2*m+3) 1)
  rw [show (⟨0, 2*m+3, 0, 1+(2*m+3), 0⟩ : Q) = ⟨0, 1+2*(m+1), 0, 2+2*(m+1), 0⟩ from by
    simp only [Prod.mk.injEq]; and_intros <;> first | trivial | omega]
  apply stepStar_trans (phaseB (m+1) 1 0 2)
  rw [show (⟨0, 1, 0+3*(m+1), 2, 0⟩ : Q) = ⟨0, 1, 3*m+3, 2, 0⟩ from by
    simp only [Prod.mk.injEq]; and_intros <;> first | trivial | omega]
  apply stepStar_trans (midOddS1 (3*m+3))
  exact escalOdd (3*m+4)

/-- `B = 2m+3`, `s = 2`. -/
theorem macroOddS2 (m : ℕ) :
    (⟨0, 2*m+3, 0, 0, 2*m+5⟩ : Q) [fm]⊢⁺ ⟨0, 3*m+5, 0, 0, 3*m+6⟩ := by
  apply step_stepStar_stepPlus (show (⟨0, 2*m+3, 0, 0, 2*m+5⟩ : Q) [fm]⊢
    ⟨0, 2*m+3, 0, 1, 2*m+4⟩ from by simp [fm])
  apply stepStar_trans (phaseA (2*m+4) (2*m+3) 1)
  rw [show (⟨0, 2*m+3, 0, 1+(2*m+4), 0⟩ : Q) = ⟨0, 1+2*(m+1), 0, 3+2*(m+1), 0⟩ from by
    simp only [Prod.mk.injEq]; and_intros <;> first | trivial | omega]
  apply stepStar_trans (phaseB (m+1) 1 0 3)
  rw [show (⟨0, 1, 0+3*(m+1), 3, 0⟩ : Q) = ⟨0, 1, 3*m+3, 3, 0⟩ from by
    simp only [Prod.mk.injEq]; and_intros <;> first | trivial | omega]
  apply stepStar_trans (midOddS2 (3*m+3))
  exact escalOdd (3*m+4)

/-! ## Non-halting -/

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨0, 2, 0, 0, 3⟩) (by execute fm 26)
  apply progress_nonhalt (P := peakP)
  · rintro q ⟨B, hB, hq | hq⟩
    · subst hq
      obtain ⟨m, hm | hm⟩ : ∃ m, B = 2*m+2 ∨ B = 2*m+3 := ⟨(B-2)/2, by omega⟩
      · subst hm
        exact ⟨⟨0,3*m+4,0,0,3*m+6⟩, ⟨3*m+4, by omega, Or.inr rfl⟩, macroEvenS1 m⟩
      · subst hm
        exact ⟨⟨0,3*m+5,0,0,3*m+6⟩, ⟨3*m+5, by omega, Or.inl rfl⟩, macroOddS1 m⟩
    · subst hq
      obtain ⟨m, hm | hm⟩ : ∃ m, B = 2*m+2 ∨ B = 2*m+3 := ⟨(B-2)/2, by omega⟩
      · subst hm
        exact ⟨⟨0,3*m+4,0,0,3*m+6⟩, ⟨3*m+4, by omega, Or.inr rfl⟩, macroEvenS2 m⟩
      · subst hm
        exact ⟨⟨0,3*m+5,0,0,3*m+6⟩, ⟨3*m+5, by omega, Or.inl rfl⟩, macroOddS2 m⟩
  · exact ⟨2, by omega, Or.inl rfl⟩

end Sz23_694_unofficial_234
