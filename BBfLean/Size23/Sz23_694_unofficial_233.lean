import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #233: [25/126, 21/55, 121/7, 2/11, 35/2]

Vector representation:
```
-1 -2  2 -1  0
 0  1 -1  1 -1
 0  0  0 -1  2
 1  0  0  0 -1
-1  0  1  1  0
```

This Fractran program doesn't halt.

The orbit is organized around "peak" states `(0, B, 0, 0, B+s)` carrying a small
carry `s ∈ {1, 2}`. This machine is matrix-similar to the already-proven #173: under
the register relabeling `(a,b,c,d,e) ↦ (e,d,b,a,c)` the peaks match #173's and the
induced map is the same clean base-2 odometer multiplying the "size" `B` by `3/2`,
dispatched only on `B mod 2`: `B even → B' = (3B+2)/2, s' = 2`; `B odd → B' = (3B+1)/2,
s' = 1`. Concretely each macro drains `e` into `a` (an `R4` chain), converts `a`/`b`
into `c` via `R5,R1` pairs, disposes of the small `≤ 2` leftover in `a`, then runs an
`R2,R2,R3` drain that transfers `c` into `b` while an `R3` chain refills `e`, landing on
the next peak. The quantity `-3b - 2c + 2d + e` is conserved by every rule except `R4`,
which pins down `B'`. The map is total and `B` strictly grows from the starting peak
`(0,2,0,0,3)`, so the machine never halts.

Author: Claude (Opus 4.8)
Tokens used: 155471
-/

namespace Sz23_694_unofficial_233

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+2, c, d+1, e⟩ => some ⟨a, b, c+2, d, e⟩
  | ⟨a, b, c+1, d, e+1⟩ => some ⟨a, b+1, c, d+1, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c, d, e+2⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a+1, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+1, d+1, e⟩
  | _ => none

/-- The carry-widened "peak" family: `(0, B, 0, 0, B+1)` or `(0, B, 0, 0, B+2)`, `B ≥ 2`. -/
def peakP (q : Q) : Prop :=
  ∃ B, 2 ≤ B ∧ (q = ⟨0, B, 0, 0, B+1⟩ ∨ q = ⟨0, B, 0, 0, B+2⟩)

/-! ## Reusable phase lemmas -/

/-- Phase A: drain register `e` into `a` via repeated `R4`. -/
theorem phaseA : ∀ E a b, (⟨a, b, 0, 0, E⟩ : Q) [fm]⊢* ⟨a+E, b, 0, 0, 0⟩ := by
  intro E
  induction' E with E ih <;> intro a b
  · simp only [Nat.add_zero]; finish
  · apply stepStar_trans (step_stepStar
      (show (⟨a, b, 0, 0, E+1⟩ : Q) [fm]⊢ ⟨a+1, b, 0, 0, E⟩ from by simp [fm]))
    have h := ih (a+1) b
    rw [show a+(E+1) = (a+1)+E from by ring]
    exact h

/-- Phase B: `k` rounds of `R5,R1`, each removing `2` from `a` and `b` and adding `3`
to `c`. -/
theorem phaseB : ∀ k a b c, (⟨a+2*k, b+2*k, c, 0, 0⟩ : Q) [fm]⊢* ⟨a, b, c+3*k, 0, 0⟩ := by
  intro k
  induction' k with k ih <;> intro a b c
  · simp only [Nat.mul_zero, Nat.add_zero]; finish
  · rw [show a+2*(k+1) = (a+2*k)+1+1 from by ring,
        show b+2*(k+1) = (b+2*k)+2 from by ring,
        show c+3*(k+1) = (c+3)+3*k from by ring]
    apply stepStar_trans (step_stepStar
      (show (⟨(a+2*k)+1+1, (b+2*k)+2, c, 0, 0⟩ : Q) [fm]⊢
        ⟨(a+2*k)+1, (b+2*k)+2, c+1, 1, 0⟩ from by simp [fm]))
    apply stepStar_trans (step_stepStar
      (show (⟨(a+2*k)+1, (b+2*k)+2, c+1, 1, 0⟩ : Q) [fm]⊢
        ⟨a+2*k, b+2*k, c+3, 0, 0⟩ from by simp [fm]))
    exact ih a b (c+3)

/-- Phase D: drain register `d` into `e` via repeated `R3`. -/
theorem phaseD : ∀ d b e, (⟨0, b, 0, d, e⟩ : Q) [fm]⊢* ⟨0, b, 0, 0, e+2*d⟩ := by
  intro d
  induction' d with d ih <;> intro b e
  · simp only [Nat.mul_zero, Nat.add_zero]; finish
  · apply stepStar_trans (step_stepStar
      (show (⟨0, b, 0, d+1, e⟩ : Q) [fm]⊢ ⟨0, b, 0, d, e+2⟩ from by simp [fm]))
    have h := ih b (e+2)
    rw [show e+2*(d+1) = (e+2)+2*d from by ring]
    exact h

/-- The main drain: repeated `R2,R2,R3` transfers `c` into `b` (two per round) while `d`
grows, then an `R3` chain refills `e`. Handles both `c`-parities by strong recursion. -/
theorem drainMain : ∀ c b d, (⟨0, b, c, d, 2⟩ : Q) [fm]⊢* ⟨0, b+c, 0, 0, c+2*d+2⟩ := by
  intro c
  induction' c using Nat.strongRecOn with c ih
  intro b d
  rcases c with _ | _ | c
  · have h := phaseD d b 2
    rw [show (⟨0, b, 0, 0, 2+2*d⟩ : Q) = ⟨0, b+0, 0, 0, 0+2*d+2⟩ from by
      simp only [Prod.mk.injEq]; and_intros <;> first | trivial | omega] at h
    exact h
  · apply stepStar_trans (step_stepStar
      (show (⟨0, b, 1, d, 2⟩ : Q) [fm]⊢ ⟨0, b+1, 0, d+1, 1⟩ from by simp [fm]))
    have h := phaseD (d+1) (b+1) 1
    rw [show (⟨0, b+1, 0, 0, 1+2*(d+1)⟩ : Q) = ⟨0, b+1, 0, 0, 1+2*d+2⟩ from rfl] at h
    exact h
  · apply stepStar_trans (step_stepStar
      (show (⟨0, b, c+2, d, 2⟩ : Q) [fm]⊢ ⟨0, b+1, c+1, d+1, 1⟩ from by simp [fm]))
    apply stepStar_trans (step_stepStar
      (show (⟨0, b+1, c+1, d+1, 1⟩ : Q) [fm]⊢ ⟨0, b+2, c, d+2, 0⟩ from by simp [fm]))
    apply stepStar_trans (step_stepStar
      (show (⟨0, b+2, c, d+2, 0⟩ : Q) [fm]⊢ ⟨0, b+2, c, d+1, 2⟩ from by simp [fm]))
    have h := ih c (by omega) (b+2) (d+1)
    rw [show (⟨0, (b+2)+c, 0, 0, c+2*(d+1)+2⟩ : Q) = ⟨0, b+(c+2), 0, 0, (c+2)+2*d+2⟩ from by
      simp only [Prod.mk.injEq]; and_intros <;> first | trivial | omega] at h
    exact h

/-! ## Canonical→canonical macros (one per `(B mod 2, s)` class) -/

/-- `B = 2m+2`, `s = 1`. -/
theorem macroEvenS1 (m : ℕ) :
    (⟨0, 2*m+2, 0, 0, 2*m+3⟩ : Q) [fm]⊢⁺ ⟨0, 3*m+4, 0, 0, 3*m+6⟩ := by
  apply step_stepStar_stepPlus (show (⟨0, 2*m+2, 0, 0, 2*m+3⟩ : Q) [fm]⊢
    ⟨1, 2*m+2, 0, 0, 2*m+2⟩ from by simp [fm])
  apply stepStar_trans (phaseA (2*m+2) 1 (2*m+2))
  rw [show (⟨1+(2*m+2), 2*m+2, 0, 0, 0⟩ : Q) = ⟨1+2*(m+1), 0+2*(m+1), 0, 0, 0⟩ from by
    simp only [Prod.mk.injEq]; and_intros <;> first | trivial | omega]
  apply stepStar_trans (phaseB (m+1) 1 0 0)
  rw [show (⟨1, 0, 0+3*(m+1), 0, 0⟩ : Q) = ⟨1, 0, 3*m+3, 0, 0⟩ from by
    simp only [Prod.mk.injEq]; and_intros <;> first | trivial | omega]
  apply stepStar_trans (step_stepStar
    (show (⟨1, 0, 3*m+3, 0, 0⟩ : Q) [fm]⊢ ⟨0, 0, 3*m+4, 1, 0⟩ from by simp [fm]))
  apply stepStar_trans (step_stepStar
    (show (⟨0, 0, 3*m+4, 1, 0⟩ : Q) [fm]⊢ ⟨0, 0, 3*m+4, 0, 2⟩ from by simp [fm]))
  have h := drainMain (3*m+4) 0 0
  rw [show (⟨0, 0+(3*m+4), 0, 0, (3*m+4)+2*0+2⟩ : Q) = ⟨0, 3*m+4, 0, 0, 3*m+6⟩ from by
    simp only [Prod.mk.injEq]; and_intros <;> first | trivial | omega] at h
  exact h

/-- `B = 2m+2`, `s = 2`. -/
theorem macroEvenS2 (m : ℕ) :
    (⟨0, 2*m+2, 0, 0, 2*m+4⟩ : Q) [fm]⊢⁺ ⟨0, 3*m+4, 0, 0, 3*m+6⟩ := by
  apply step_stepStar_stepPlus (show (⟨0, 2*m+2, 0, 0, 2*m+4⟩ : Q) [fm]⊢
    ⟨1, 2*m+2, 0, 0, 2*m+3⟩ from by simp [fm])
  apply stepStar_trans (phaseA (2*m+3) 1 (2*m+2))
  rw [show (⟨1+(2*m+3), 2*m+2, 0, 0, 0⟩ : Q) = ⟨2+2*(m+1), 0+2*(m+1), 0, 0, 0⟩ from by
    simp only [Prod.mk.injEq]; and_intros <;> first | trivial | omega]
  apply stepStar_trans (phaseB (m+1) 2 0 0)
  rw [show (⟨2, 0, 0+3*(m+1), 0, 0⟩ : Q) = ⟨2, 0, 3*m+3, 0, 0⟩ from by
    simp only [Prod.mk.injEq]; and_intros <;> first | trivial | omega]
  apply stepStar_trans (step_stepStar
    (show (⟨2, 0, 3*m+3, 0, 0⟩ : Q) [fm]⊢ ⟨1, 0, 3*m+4, 1, 0⟩ from by simp [fm]))
  apply stepStar_trans (step_stepStar
    (show (⟨1, 0, 3*m+4, 1, 0⟩ : Q) [fm]⊢ ⟨1, 0, 3*m+4, 0, 2⟩ from by simp [fm]))
  apply stepStar_trans (step_stepStar
    (show (⟨1, 0, 3*m+4, 0, 2⟩ : Q) [fm]⊢ ⟨1, 1, 3*m+3, 1, 1⟩ from by simp [fm]))
  apply stepStar_trans (step_stepStar
    (show (⟨1, 1, 3*m+3, 1, 1⟩ : Q) [fm]⊢ ⟨1, 2, 3*m+2, 2, 0⟩ from by simp [fm]))
  apply stepStar_trans (step_stepStar
    (show (⟨1, 2, 3*m+2, 2, 0⟩ : Q) [fm]⊢ ⟨0, 0, 3*m+4, 1, 0⟩ from by simp [fm]))
  apply stepStar_trans (step_stepStar
    (show (⟨0, 0, 3*m+4, 1, 0⟩ : Q) [fm]⊢ ⟨0, 0, 3*m+4, 0, 2⟩ from by simp [fm]))
  have h := drainMain (3*m+4) 0 0
  rw [show (⟨0, 0+(3*m+4), 0, 0, (3*m+4)+2*0+2⟩ : Q) = ⟨0, 3*m+4, 0, 0, 3*m+6⟩ from by
    simp only [Prod.mk.injEq]; and_intros <;> first | trivial | omega] at h
  exact h

/-- `B = 2m+3`, `s = 1`. -/
theorem macroOddS1 (m : ℕ) :
    (⟨0, 2*m+3, 0, 0, 2*m+4⟩ : Q) [fm]⊢⁺ ⟨0, 3*m+5, 0, 0, 3*m+6⟩ := by
  apply step_stepStar_stepPlus (show (⟨0, 2*m+3, 0, 0, 2*m+4⟩ : Q) [fm]⊢
    ⟨1, 2*m+3, 0, 0, 2*m+3⟩ from by simp [fm])
  apply stepStar_trans (phaseA (2*m+3) 1 (2*m+3))
  rw [show (⟨1+(2*m+3), 2*m+3, 0, 0, 0⟩ : Q) = ⟨2+2*(m+1), 1+2*(m+1), 0, 0, 0⟩ from by
    simp only [Prod.mk.injEq]; and_intros <;> first | trivial | omega]
  apply stepStar_trans (phaseB (m+1) 2 1 0)
  rw [show (⟨2, 1, 0+3*(m+1), 0, 0⟩ : Q) = ⟨2, 1, 3*m+3, 0, 0⟩ from by
    simp only [Prod.mk.injEq]; and_intros <;> first | trivial | omega]
  apply stepStar_trans (step_stepStar
    (show (⟨2, 1, 3*m+3, 0, 0⟩ : Q) [fm]⊢ ⟨1, 1, 3*m+4, 1, 0⟩ from by simp [fm]))
  apply stepStar_trans (step_stepStar
    (show (⟨1, 1, 3*m+4, 1, 0⟩ : Q) [fm]⊢ ⟨1, 1, 3*m+4, 0, 2⟩ from by simp [fm]))
  apply stepStar_trans (step_stepStar
    (show (⟨1, 1, 3*m+4, 0, 2⟩ : Q) [fm]⊢ ⟨1, 2, 3*m+3, 1, 1⟩ from by simp [fm]))
  apply stepStar_trans (step_stepStar
    (show (⟨1, 2, 3*m+3, 1, 1⟩ : Q) [fm]⊢ ⟨0, 0, 3*m+5, 0, 1⟩ from by simp [fm]))
  apply stepStar_trans (step_stepStar
    (show (⟨0, 0, 3*m+5, 0, 1⟩ : Q) [fm]⊢ ⟨0, 1, 3*m+4, 1, 0⟩ from by simp [fm]))
  apply stepStar_trans (step_stepStar
    (show (⟨0, 1, 3*m+4, 1, 0⟩ : Q) [fm]⊢ ⟨0, 1, 3*m+4, 0, 2⟩ from by simp [fm]))
  have h := drainMain (3*m+4) 1 0
  rw [show (⟨0, 1+(3*m+4), 0, 0, (3*m+4)+2*0+2⟩ : Q) = ⟨0, 3*m+5, 0, 0, 3*m+6⟩ from by
    simp only [Prod.mk.injEq]; and_intros <;> first | trivial | omega] at h
  exact h

/-- `B = 2m+3`, `s = 2`. -/
theorem macroOddS2 (m : ℕ) :
    (⟨0, 2*m+3, 0, 0, 2*m+5⟩ : Q) [fm]⊢⁺ ⟨0, 3*m+5, 0, 0, 3*m+6⟩ := by
  apply step_stepStar_stepPlus (show (⟨0, 2*m+3, 0, 0, 2*m+5⟩ : Q) [fm]⊢
    ⟨1, 2*m+3, 0, 0, 2*m+4⟩ from by simp [fm])
  apply stepStar_trans (phaseA (2*m+4) 1 (2*m+3))
  rw [show (⟨1+(2*m+4), 2*m+3, 0, 0, 0⟩ : Q) = ⟨3+2*(m+1), 1+2*(m+1), 0, 0, 0⟩ from by
    simp only [Prod.mk.injEq]; and_intros <;> first | trivial | omega]
  apply stepStar_trans (phaseB (m+1) 3 1 0)
  rw [show (⟨3, 1, 0+3*(m+1), 0, 0⟩ : Q) = ⟨3, 1, 3*m+3, 0, 0⟩ from by
    simp only [Prod.mk.injEq]; and_intros <;> first | trivial | omega]
  apply stepStar_trans (step_stepStar
    (show (⟨3, 1, 3*m+3, 0, 0⟩ : Q) [fm]⊢ ⟨2, 1, 3*m+4, 1, 0⟩ from by simp [fm]))
  apply stepStar_trans (step_stepStar
    (show (⟨2, 1, 3*m+4, 1, 0⟩ : Q) [fm]⊢ ⟨2, 1, 3*m+4, 0, 2⟩ from by simp [fm]))
  apply stepStar_trans (step_stepStar
    (show (⟨2, 1, 3*m+4, 0, 2⟩ : Q) [fm]⊢ ⟨2, 2, 3*m+3, 1, 1⟩ from by simp [fm]))
  apply stepStar_trans (step_stepStar
    (show (⟨2, 2, 3*m+3, 1, 1⟩ : Q) [fm]⊢ ⟨1, 0, 3*m+5, 0, 1⟩ from by simp [fm]))
  apply stepStar_trans (step_stepStar
    (show (⟨1, 0, 3*m+5, 0, 1⟩ : Q) [fm]⊢ ⟨1, 1, 3*m+4, 1, 0⟩ from by simp [fm]))
  apply stepStar_trans (step_stepStar
    (show (⟨1, 1, 3*m+4, 1, 0⟩ : Q) [fm]⊢ ⟨1, 1, 3*m+4, 0, 2⟩ from by simp [fm]))
  apply stepStar_trans (step_stepStar
    (show (⟨1, 1, 3*m+4, 0, 2⟩ : Q) [fm]⊢ ⟨1, 2, 3*m+3, 1, 1⟩ from by simp [fm]))
  apply stepStar_trans (step_stepStar
    (show (⟨1, 2, 3*m+3, 1, 1⟩ : Q) [fm]⊢ ⟨0, 0, 3*m+5, 0, 1⟩ from by simp [fm]))
  apply stepStar_trans (step_stepStar
    (show (⟨0, 0, 3*m+5, 0, 1⟩ : Q) [fm]⊢ ⟨0, 1, 3*m+4, 1, 0⟩ from by simp [fm]))
  apply stepStar_trans (step_stepStar
    (show (⟨0, 1, 3*m+4, 1, 0⟩ : Q) [fm]⊢ ⟨0, 1, 3*m+4, 0, 2⟩ from by simp [fm]))
  have h := drainMain (3*m+4) 1 0
  rw [show (⟨0, 1+(3*m+4), 0, 0, (3*m+4)+2*0+2⟩ : Q) = ⟨0, 3*m+5, 0, 0, 3*m+6⟩ from by
    simp only [Prod.mk.injEq]; and_intros <;> first | trivial | omega] at h
  exact h

/-! ## Non-halting -/

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨0, 2, 0, 0, 3⟩) (by execute fm 19)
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

end Sz23_694_unofficial_233
