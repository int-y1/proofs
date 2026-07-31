import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #298: [35/6, 9/1925, 4/7, 11/2, 21/11]

Vector representation:
```
-1 -1  1  1  0
 0  2 -2 -1 -1
 2  0  0 -1  0
-1  0  0  0  1
 0  1  0  1 -1
```

This Fractran program doesn't halt.

This machine is matrix-similar to the already-proven #238: swapping registers `b` and
`c` maps #238's rules onto #298's (the two "transfer" rules also swap priority, so the
micro-trajectory differs, but the macro structure is identical). The orbit is organized
around "peak" states `(B+s, 0, B, 0, 0)` carrying a small carry `s ∈ {1, 2}`. The induced
map on this carry-widened family is a clean base-2 odometer that multiplies the "size" `B`
by `3/2`, dispatched only on `B mod 2`: `B even → B' = (3B+2)/2, s' = 2`;
`B odd → B' = (3B+1)/2, s' = 1`. Each macro drains `a` into `e` (an `R4` chain), runs
rounds of `R5,R2` that convert `c`/`e` into `b` while leaving a small `≤ 1` residue in
`c` and `≤ 2` in `e`, grinds that residue away with `R1,R1,R2,R3` rounds, then runs an
`R1,R1,R3` drain that transfers `b` into `c` while an `R3` chain refills `a`, landing on
the next peak. The map is total and `B` strictly grows from the starting peak
`(3, 0, 2, 0, 0)`, so the machine never halts.

Author: Claude (Opus 4.8)
Tokens used: 119068
-/

namespace Sz23_694_unofficial_298

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c+1, d+1, e⟩
  | ⟨a, b, c+2, d+1, e+1⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b+1, c, d+1, e⟩
  | _ => none

/-- The carry-widened "peak" family: `(B+1, 0, B, 0, 0)` or `(B+2, 0, B, 0, 0)`, `B ≥ 2`. -/
def peakP (q : Q) : Prop :=
  ∃ B, 2 ≤ B ∧ (q = ⟨B+1, 0, B, 0, 0⟩ ∨ q = ⟨B+2, 0, B, 0, 0⟩)

/-! ## Reusable phase lemmas -/

/-- Phase A: drain register `a` into `e` via repeated `R4`. -/
theorem phaseA : ∀ a c e, (⟨a, 0, c, 0, e⟩ : Q) [fm]⊢* ⟨0, 0, c, 0, e+a⟩ := by
  intro a
  induction' a with a ih <;> intro c e
  · simp only [Nat.add_zero]; finish
  · apply stepStar_trans (step_stepStar
      (show (⟨a+1, 0, c, 0, e⟩ : Q) [fm]⊢ ⟨a, 0, c, 0, e+1⟩ from by simp [fm]))
    rw [show e+(a+1) = (e+1)+a from by ring]
    exact ih c (e+1)

/-- Phase B: `k` rounds of `R5,R2`, each removing `2` from `c` and `e` and adding `3`
to `b`. -/
theorem phaseB : ∀ k b c e, (⟨0, b, c+2*k, 0, e+2*k⟩ : Q) [fm]⊢* ⟨0, b+3*k, c, 0, e⟩ := by
  intro k
  induction' k with k ih <;> intro b c e
  · simp only [Nat.mul_zero, Nat.add_zero]; finish
  · rw [show c+2*(k+1) = (c+2*k)+2 from by ring,
        show e+2*(k+1) = (e+2*k)+1+1 from by ring,
        show b+3*(k+1) = (b+3)+3*k from by ring]
    apply stepStar_trans (step_stepStar
      (show (⟨0, b, (c+2*k)+2, 0, (e+2*k)+1+1⟩ : Q) [fm]⊢
        ⟨0, b+1, (c+2*k)+2, 1, (e+2*k)+1⟩ from by simp [fm]))
    apply stepStar_trans (step_stepStar
      (show (⟨0, b+1, (c+2*k)+2, 1, (e+2*k)+1⟩ : Q) [fm]⊢
        ⟨0, b+3, c+2*k, 0, e+2*k⟩ from by simp [fm]))
    exact ih (b+3) c e

/-- Glue when a `c = 0` residue remains: repeated `R1,R1,R2,R3` grinds `e` to `0`,
preserving `b`. -/
theorem glueE0 : ∀ e g, (⟨2, g+2, 0, 0, e⟩ : Q) [fm]⊢* ⟨2, g+2, 0, 0, 0⟩ := by
  intro e
  induction' e with e ih <;> intro g
  · finish
  · apply stepStar_trans (step_stepStar
      (show (⟨2, g+2, 0, 0, e+1⟩ : Q) [fm]⊢ ⟨1, g+1, 1, 1, e+1⟩ from by simp [fm]))
    apply stepStar_trans (step_stepStar
      (show (⟨1, g+1, 1, 1, e+1⟩ : Q) [fm]⊢ ⟨0, g, 2, 2, e+1⟩ from by simp [fm]))
    apply stepStar_trans (step_stepStar
      (show (⟨0, g, 2, 2, e+1⟩ : Q) [fm]⊢ ⟨0, g+2, 0, 1, e⟩ from by simp [fm]))
    apply stepStar_trans (step_stepStar
      (show (⟨0, g+2, 0, 1, e⟩ : Q) [fm]⊢ ⟨2, g+2, 0, 0, e⟩ from by simp [fm]))
    exact ih g

/-- Glue when a `c = 1` residue remains: repeated `R1,R1,R2,R3` grinds `e` to `0`,
preserving `b` and the `c = 1`. -/
theorem glueC1 : ∀ e g, (⟨2, g+2, 1, 0, e⟩ : Q) [fm]⊢* ⟨2, g+2, 1, 0, 0⟩ := by
  intro e
  induction' e with e ih <;> intro g
  · finish
  · apply stepStar_trans (step_stepStar
      (show (⟨2, g+2, 1, 0, e+1⟩ : Q) [fm]⊢ ⟨1, g+1, 2, 1, e+1⟩ from by simp [fm]))
    apply stepStar_trans (step_stepStar
      (show (⟨1, g+1, 2, 1, e+1⟩ : Q) [fm]⊢ ⟨0, g, 3, 2, e+1⟩ from by simp [fm]))
    apply stepStar_trans (step_stepStar
      (show (⟨0, g, 3, 2, e+1⟩ : Q) [fm]⊢ ⟨0, g+2, 1, 1, e⟩ from by simp [fm]))
    apply stepStar_trans (step_stepStar
      (show (⟨0, g+2, 1, 1, e⟩ : Q) [fm]⊢ ⟨2, g+2, 1, 0, e⟩ from by simp [fm]))
    exact ih g

/-- Phase D: drain register `d` into `a` via repeated `R3`. -/
theorem chainD : ∀ d a c, (⟨a, 0, c, d, 0⟩ : Q) [fm]⊢* ⟨a+2*d, 0, c, 0, 0⟩ := by
  intro d
  induction' d with d ih <;> intro a c
  · simp only [Nat.mul_zero, Nat.add_zero]; finish
  · apply stepStar_trans (step_stepStar
      (show (⟨a, 0, c, d+1, 0⟩ : Q) [fm]⊢ ⟨a+2, 0, c, d, 0⟩ from by simp [fm]))
    rw [show a+2*(d+1) = (a+2)+2*d from by ring]
    exact ih (a+2) c

/-- The main drain: repeated `R1,R1,R3` transfers `b` into `c` (two per round) while `d`
grows, then an `R3` chain refills `a`. Handles both `b`-parities by strong recursion. -/
theorem drainMain : ∀ b c d, (⟨2, b, c, d, 0⟩ : Q) [fm]⊢* ⟨b+2*d+2, 0, c+b, 0, 0⟩ := by
  intro b
  induction' b using Nat.strongRecOn with b ih
  intro c d
  rcases b with _ | _ | b
  · have h := chainD d 2 c
    rw [show (⟨2+2*d, 0, c, 0, 0⟩ : Q) = ⟨0+2*d+2, 0, c+0, 0, 0⟩ from by
      simp only [Prod.mk.injEq, and_true, true_and]; omega] at h
    exact h
  · apply stepStar_trans (step_stepStar
      (show (⟨2, 1, c, d, 0⟩ : Q) [fm]⊢ ⟨1, 0, c+1, d+1, 0⟩ from by simp [fm]))
    have h := chainD (d+1) 1 (c+1)
    rw [show (⟨1+2*(d+1), 0, c+1, 0, 0⟩ : Q) = ⟨1+2*d+2, 0, c+1, 0, 0⟩ from by
      simp only [Prod.mk.injEq, and_true]; omega] at h
    exact h
  · apply stepStar_trans (step_stepStar
      (show (⟨2, b+2, c, d, 0⟩ : Q) [fm]⊢ ⟨1, b+1, c+1, d+1, 0⟩ from by simp [fm]))
    apply stepStar_trans (step_stepStar
      (show (⟨1, b+1, c+1, d+1, 0⟩ : Q) [fm]⊢ ⟨0, b, c+2, d+2, 0⟩ from by simp [fm]))
    apply stepStar_trans (step_stepStar
      (show (⟨0, b, c+2, d+2, 0⟩ : Q) [fm]⊢ ⟨2, b, c+2, d+1, 0⟩ from by simp [fm]))
    have h := ih b (by omega) (c+2) (d+1)
    rw [show (⟨b+2*(d+1)+2, 0, (c+2)+b, 0, 0⟩ : Q) = ⟨(b+2)+2*d+2, 0, c+(b+2), 0, 0⟩ from by
      simp only [Prod.mk.injEq, and_true, true_and]; omega] at h
    exact h

/-! ## Canonical→canonical macros (one per `(B mod 2, s)` class) -/

/-- `B = 2m+2`, `s = 1`. -/
theorem macroEvenS1 (m : ℕ) :
    (⟨2*m+3, 0, 2*m+2, 0, 0⟩ : Q) [fm]⊢⁺ ⟨3*m+6, 0, 3*m+4, 0, 0⟩ := by
  apply step_stepStar_stepPlus (show (⟨2*m+3, 0, 2*m+2, 0, 0⟩ : Q) [fm]⊢
    ⟨2*m+2, 0, 2*m+2, 0, 1⟩ from by simp [fm])
  apply stepStar_trans (phaseA (2*m+2) (2*m+2) 1)
  rw [show (⟨0, 0, 2*m+2, 0, 1+(2*m+2)⟩ : Q) = ⟨0, 0, 0+2*(m+1), 0, 1+2*(m+1)⟩ from by
    simp only [Prod.mk.injEq, true_and]; omega]
  apply stepStar_trans (phaseB (m+1) 0 0 1)
  rw [show (⟨0, 0+3*(m+1), 0, 0, 1⟩ : Q) = ⟨0, 3*m+3, 0, 0, 1⟩ from by
    first | rfl | (simp only [Prod.mk.injEq, and_true, true_and]; omega)]
  apply stepStar_trans (step_stepStar
    (show (⟨0, 3*m+3, 0, 0, 1⟩ : Q) [fm]⊢ ⟨0, 3*m+4, 0, 1, 0⟩ from by simp [fm]))
  apply stepStar_trans (step_stepStar
    (show (⟨0, 3*m+4, 0, 1, 0⟩ : Q) [fm]⊢ ⟨2, 3*m+4, 0, 0, 0⟩ from by simp [fm]))
  have h := drainMain (3*m+4) 0 0
  rw [show (⟨(3*m+4)+2*0+2, 0, 0+(3*m+4), 0, 0⟩ : Q) = ⟨3*m+6, 0, 3*m+4, 0, 0⟩ from by
    simp only [Prod.mk.injEq, and_true, true_and]; omega] at h
  exact h

/-- `B = 2m+2`, `s = 2`. -/
theorem macroEvenS2 (m : ℕ) :
    (⟨2*m+4, 0, 2*m+2, 0, 0⟩ : Q) [fm]⊢⁺ ⟨3*m+6, 0, 3*m+4, 0, 0⟩ := by
  apply step_stepStar_stepPlus (show (⟨2*m+4, 0, 2*m+2, 0, 0⟩ : Q) [fm]⊢
    ⟨2*m+3, 0, 2*m+2, 0, 1⟩ from by simp [fm])
  apply stepStar_trans (phaseA (2*m+3) (2*m+2) 1)
  rw [show (⟨0, 0, 2*m+2, 0, 1+(2*m+3)⟩ : Q) = ⟨0, 0, 0+2*(m+1), 0, 2+2*(m+1)⟩ from by
    simp only [Prod.mk.injEq, true_and]; omega]
  apply stepStar_trans (phaseB (m+1) 0 0 2)
  rw [show (⟨0, 0+3*(m+1), 0, 0, 2⟩ : Q) = ⟨0, 3*m+3, 0, 0, 2⟩ from by
    first | rfl | (simp only [Prod.mk.injEq, and_true, true_and]; omega)]
  apply stepStar_trans (step_stepStar
    (show (⟨0, 3*m+3, 0, 0, 2⟩ : Q) [fm]⊢ ⟨0, 3*m+4, 0, 1, 1⟩ from by simp [fm]))
  apply stepStar_trans (step_stepStar
    (show (⟨0, 3*m+4, 0, 1, 1⟩ : Q) [fm]⊢ ⟨2, 3*m+4, 0, 0, 1⟩ from by simp [fm]))
  rw [show (⟨2, 3*m+4, 0, 0, 1⟩ : Q) = ⟨2, (3*m+2)+2, 0, 0, 1⟩ from rfl]
  apply stepStar_trans (glueE0 1 (3*m+2))
  rw [show (⟨2, (3*m+2)+2, 0, 0, 0⟩ : Q) = ⟨2, 3*m+4, 0, 0, 0⟩ from rfl]
  have h := drainMain (3*m+4) 0 0
  rw [show (⟨(3*m+4)+2*0+2, 0, 0+(3*m+4), 0, 0⟩ : Q) = ⟨3*m+6, 0, 3*m+4, 0, 0⟩ from by
    simp only [Prod.mk.injEq, and_true, true_and]; omega] at h
  exact h

/-- `B = 2m+3`, `s = 1`. -/
theorem macroOddS1 (m : ℕ) :
    (⟨2*m+4, 0, 2*m+3, 0, 0⟩ : Q) [fm]⊢⁺ ⟨3*m+6, 0, 3*m+5, 0, 0⟩ := by
  apply step_stepStar_stepPlus (show (⟨2*m+4, 0, 2*m+3, 0, 0⟩ : Q) [fm]⊢
    ⟨2*m+3, 0, 2*m+3, 0, 1⟩ from by simp [fm])
  apply stepStar_trans (phaseA (2*m+3) (2*m+3) 1)
  rw [show (⟨0, 0, 2*m+3, 0, 1+(2*m+3)⟩ : Q) = ⟨0, 0, 1+2*(m+1), 0, 2+2*(m+1)⟩ from by
    simp only [Prod.mk.injEq, true_and]; omega]
  apply stepStar_trans (phaseB (m+1) 0 1 2)
  rw [show (⟨0, 0+3*(m+1), 1, 0, 2⟩ : Q) = ⟨0, 3*m+3, 1, 0, 2⟩ from by
    first | rfl | (simp only [Prod.mk.injEq, and_true, true_and]; omega)]
  apply stepStar_trans (step_stepStar
    (show (⟨0, 3*m+3, 1, 0, 2⟩ : Q) [fm]⊢ ⟨0, 3*m+4, 1, 1, 1⟩ from by simp [fm]))
  apply stepStar_trans (step_stepStar
    (show (⟨0, 3*m+4, 1, 1, 1⟩ : Q) [fm]⊢ ⟨2, 3*m+4, 1, 0, 1⟩ from by simp [fm]))
  rw [show (⟨2, 3*m+4, 1, 0, 1⟩ : Q) = ⟨2, (3*m+2)+2, 1, 0, 1⟩ from rfl]
  apply stepStar_trans (glueC1 1 (3*m+2))
  rw [show (⟨2, (3*m+2)+2, 1, 0, 0⟩ : Q) = ⟨2, 3*m+4, 1, 0, 0⟩ from rfl]
  have h := drainMain (3*m+4) 1 0
  rw [show (⟨(3*m+4)+2*0+2, 0, 1+(3*m+4), 0, 0⟩ : Q) = ⟨3*m+6, 0, 3*m+5, 0, 0⟩ from by
    simp only [Prod.mk.injEq, and_true, true_and]; omega] at h
  exact h

/-- `B = 2m+3`, `s = 2`. -/
theorem macroOddS2 (m : ℕ) :
    (⟨2*m+5, 0, 2*m+3, 0, 0⟩ : Q) [fm]⊢⁺ ⟨3*m+6, 0, 3*m+5, 0, 0⟩ := by
  apply step_stepStar_stepPlus (show (⟨2*m+5, 0, 2*m+3, 0, 0⟩ : Q) [fm]⊢
    ⟨2*m+4, 0, 2*m+3, 0, 1⟩ from by simp [fm])
  apply stepStar_trans (phaseA (2*m+4) (2*m+3) 1)
  rw [show (⟨0, 0, 2*m+3, 0, 1+(2*m+4)⟩ : Q) = ⟨0, 0, 1+2*(m+1), 0, 3+2*(m+1)⟩ from by
    simp only [Prod.mk.injEq, true_and]; omega]
  apply stepStar_trans (phaseB (m+1) 0 1 3)
  rw [show (⟨0, 0+3*(m+1), 1, 0, 3⟩ : Q) = ⟨0, 3*m+3, 1, 0, 3⟩ from by
    first | rfl | (simp only [Prod.mk.injEq, and_true, true_and]; omega)]
  apply stepStar_trans (step_stepStar
    (show (⟨0, 3*m+3, 1, 0, 3⟩ : Q) [fm]⊢ ⟨0, 3*m+4, 1, 1, 2⟩ from by simp [fm]))
  apply stepStar_trans (step_stepStar
    (show (⟨0, 3*m+4, 1, 1, 2⟩ : Q) [fm]⊢ ⟨2, 3*m+4, 1, 0, 2⟩ from by simp [fm]))
  rw [show (⟨2, 3*m+4, 1, 0, 2⟩ : Q) = ⟨2, (3*m+2)+2, 1, 0, 2⟩ from rfl]
  apply stepStar_trans (glueC1 2 (3*m+2))
  rw [show (⟨2, (3*m+2)+2, 1, 0, 0⟩ : Q) = ⟨2, 3*m+4, 1, 0, 0⟩ from rfl]
  have h := drainMain (3*m+4) 1 0
  rw [show (⟨(3*m+4)+2*0+2, 0, 1+(3*m+4), 0, 0⟩ : Q) = ⟨3*m+6, 0, 3*m+5, 0, 0⟩ from by
    simp only [Prod.mk.injEq, and_true, true_and]; omega] at h
  exact h

/-! ## Non-halting -/

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨3, 0, 2, 0, 0⟩) (by execute fm 20)
  apply progress_nonhalt (P := peakP)
  · rintro q ⟨B, hB, hq | hq⟩
    · subst hq
      obtain ⟨m, hm | hm⟩ : ∃ m, B = 2*m+2 ∨ B = 2*m+3 := ⟨(B-2)/2, by omega⟩
      · subst hm
        exact ⟨⟨3*m+6,0,3*m+4,0,0⟩, ⟨3*m+4, by omega, Or.inr rfl⟩, macroEvenS1 m⟩
      · subst hm
        exact ⟨⟨3*m+6,0,3*m+5,0,0⟩, ⟨3*m+5, by omega, Or.inl rfl⟩, macroOddS1 m⟩
    · subst hq
      obtain ⟨m, hm | hm⟩ : ∃ m, B = 2*m+2 ∨ B = 2*m+3 := ⟨(B-2)/2, by omega⟩
      · subst hm
        exact ⟨⟨3*m+6,0,3*m+4,0,0⟩, ⟨3*m+4, by omega, Or.inr rfl⟩, macroEvenS2 m⟩
      · subst hm
        exact ⟨⟨3*m+6,0,3*m+5,0,0⟩, ⟨3*m+5, by omega, Or.inl rfl⟩, macroOddS2 m⟩
  · exact ⟨2, by omega, Or.inl rfl⟩

end Sz23_694_unofficial_298
