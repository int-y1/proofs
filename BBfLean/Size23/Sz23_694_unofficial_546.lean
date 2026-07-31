import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #546: [7/90, 6/77, 121/2, 5/11, 98/5]

Vector representation:
```
-1 -2 -1  1  0
 1  1  0 -1 -1
-1  0  0  0  2
 0  0  1  0 -1
 1  0 -1  2  0
```

This Fractran program doesn't halt.

This machine is a register-relabelling of the proven #545 under the transposition
`σ(a,b,c,d,e) = (c,b,a,d,e)` (verified `fm₅₄₆ ∘ σ = σ ∘ fm₅₄₅`), so the whole
non-halting argument transfers (only the bootstrap is re-derived, since `c₀` is not
fixed by `σ`). The orbit is organized around "peak" states `(0, b, 0, 0, b+s)`
with a carry `s ∈ {1, 2}`. From each peak the machine drains `e` into `c` (repeated
`R4`), grinds `c` and `b` down while pumping `d` (rounds of `R5,R1`), then grinds
`d` back into `b`/`a` while pumping `e` (an `R2,R2,R3` loop), and finally converts
`a` into `e` (an `R3` chain), landing on the next peak. The induced map on the
carry-widened family is a clean base-2 odometer that multiplies `b` by `3/2`,
dispatched on `(b mod 2, s)`:
`b even → b' = (3b+2s)/2, s' = 2`; `b odd → b' = (3b+3-2s)/2, s' = 1`.
The map is total and `b` strictly grows, so the machine never halts.

Author: Claude (Opus 4.8)
Tokens used: 66020
-/

namespace Sz23_694_unofficial_546

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+2, c+1, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b, c, d+1, e+1⟩ => some ⟨a+1, b+1, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d, e+2⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+1, b, c, d+2, e⟩
  | _ => none

/-- The carry-widened "peak" family: `(0, b, 0,0, b+1)` or `(0, b, 0,0, b+2)`. -/
def peakP (q : Q) : Prop :=
  ∃ b, 2 ≤ b ∧ (q = ⟨0, b, 0, 0, b+1⟩ ∨ q = ⟨0, b, 0, 0, b+2⟩)

/-! ## Reusable phase lemmas -/

/-- Phase A: drain register `e` into `c` via repeated `R4`. -/
theorem drainA : ∀ a d b, (⟨0, b, d, 0, a⟩ : Q) [fm]⊢* ⟨0, b, d + a, 0, 0⟩ := by
  intro a
  induction' a with a ih <;> intro d b
  · finish
  · step fm
    rw [show d + (a + 1) = (d + 1) + a from by ring]
    exact ih (d + 1) b

/-- Phase B: `k` rounds of `R5,R1`, each removing `2` from `c` and `b` and
adding `3` to `d`. -/
theorem roundsB : ∀ k B1 t E,
    (⟨0, 2*k+B1, 2*k+t, E, 0⟩ : Q) [fm]⊢* ⟨0, B1, t, E + 3*k, 0⟩ := by
  intro k
  induction' k with k ih <;> intro B1 t E
  · simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero]; finish
  · rw [show 2*(k+1)+B1 = (2*k+B1)+1+1 from by ring,
        show 2*(k+1)+t = (2*k+t)+1+1 from by ring,
        show E + 3*(k+1) = (E+3) + 3*k from by ring]
    step fm
    step fm
    exact ih B1 t (E+3)

/-- Explicit `R3` step (`a → e`) generic over symbolic `d` (avoids a `step fm`
stall when the match compiler splits on the symbolic `d` column first). -/
theorem stepR3z (B C D : ℕ) : (⟨C+1, B, 0, D, 0⟩ : Q) [fm]⊢ ⟨C, B, 0, D, 2⟩ := by
  rcases D with _ | D <;> simp [fm]

/-- Explicit `R3` step generic over symbolic `c, d` (used inside `drain1`). -/
theorem stepR3' (a d : ℕ) : (⟨1, 1, a, d, 0⟩ : Q) [fm]⊢ ⟨0, 1, a, d, 2⟩ := by
  rcases a with _ | a <;> rcases d with _ | d <;> simp [fm]

/-- Phase C clean loop: `j` rounds of `R2,R2,R3`, each adding `2` to `b`, `1` to
`a` and removing `2` from `d`. -/
theorem loopC : ∀ j B C E,
    (⟨C, B, 0, 2*j + E, 2⟩ : Q) [fm]⊢* ⟨j + C, B + 2*j, 0, E, 2⟩ := by
  intro j
  induction' j with j ih <;> intro B C E
  · simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero]; finish
  · rw [show 2*(j+1) + E = (2*j + E) + 1 + 1 from by ring]
    step fm
    step fm
    apply stepStar_trans (step_stepStar (stepR3z (B+2) (C+1) (2*j+E)))
    rw [show B + 2*(j+1) = (B+2) + 2*j from by ring,
        show (j+1) + C = j + (C+1) from by ring]
    exact ih (B+2) (C+1) E

/-- Phase C tail: convert `a` into `e` via an `R3` chain. -/
theorem chainD : ∀ C a B, (⟨C, B, 0, 0, a⟩ : Q) [fm]⊢* ⟨0, B, 0, 0, a + 2*C⟩ := by
  intro C
  induction' C with C ih <;> intro a B
  · finish
  · step fm
    rw [show a + 2*(C+1) = (a+2) + 2*C from by ring]
    exact ih (a+2) B

/-- Drain the residual `c`/`d` when `b = 1`, via repeated `R2,R1,R2,R3`. -/
theorem drain1 : ∀ D E, (⟨0, 1, D, E + D, 2⟩ : Q) [fm]⊢* ⟨0, 1, 0, E, 2⟩ := by
  intro D
  induction' D with D ih <;> intro E
  · finish
  · rw [show E + (D+1) = (E+D) + 1 from by ring]
    step fm
    step fm
    step fm
    apply stepStar_trans (step_stepStar (stepR3' D (E+D)))
    exact ih E

/-- A single `R2` step from `(C, B, 0, 1, 2)` (generic over `B, C`). -/
theorem stepR2 (B C : ℕ) : (⟨C, B, 0, 1, 2⟩ : Q) [fm]⊢ ⟨C+1, B+1, 0, 0, 1⟩ := by
  simp [fm]

/-- Finish from a clean-loop start `(0, b0, 0, E, 2)` to the next peak. -/
theorem finishLoop : ∀ E b0, (⟨0, b0, 0, E, 2⟩ : Q) [fm]⊢* ⟨0, b0+E, 0, 0, E+2⟩ := by
  intro E b0
  obtain ⟨u, hu | hu⟩ : ∃ u, E = 2*u ∨ E = 2*u+1 := ⟨E/2, by omega⟩
  · subst hu
    apply stepStar_trans (loopC u b0 0 0)
    apply stepStar_trans (chainD u 2 (b0+2*u))
    rw [show (2:ℕ)+2*u = 2*u+2 from by ring]
    finish
  · subst hu
    apply stepStar_trans (loopC u b0 0 1)
    apply stepStar_trans (step_stepStar (stepR2 (b0+2*u) (u+0)))
    apply stepStar_trans (chainD (u+1) 1 (b0+2*u+1))
    rw [show (1:ℕ)+2*(u+1) = 2*u+1+2 from by ring,
        show b0+2*u+1 = b0+(2*u+1) from by ring]
    finish

/-- `(0, 0, 0, E, 2)` reaches the next peak with carry `s = 2`. -/
theorem finishLoop0 (E : ℕ) (h : 2 ≤ E) :
    ∃ c', (⟨0, 0, 0, E, 2⟩ : Q) [fm]⊢* c' ∧ peakP c' := by
  refine ⟨⟨0, 0+E, 0, 0, E+2⟩, finishLoop E 0, E, h, Or.inr ?_⟩
  rw [Nat.zero_add]

/-- `(0, 1, 0, E, 2)` reaches the next peak with carry `s = 1`. -/
theorem finishLoop1 (E : ℕ) (h : 1 ≤ E) :
    ∃ c', (⟨0, 1, 0, E, 2⟩ : Q) [fm]⊢* c' ∧ peakP c' := by
  refine ⟨⟨0, 1+E, 0, 0, E+2⟩, finishLoop E 1, 1+E, by omega, Or.inl ?_⟩
  rw [show E+2 = (1+E)+1 from by ring]

/-! ## Canonical→canonical macros (one per `(b mod 2, s)` class) -/

/-- `b = 2k+2`, `s = 1`. -/
theorem macroEvenS1 (k : ℕ) :
    ∃ c', (⟨0, 2*k+2, 0, 0, 2*k+3⟩ : Q) [fm]⊢⁺ c' ∧ peakP c' := by
  obtain ⟨c', hstep, hP⟩ := finishLoop0 (3*(k+1)+2) (by omega)
  refine ⟨c', ?_, hP⟩
  step fm
  apply stepStar_trans (drainA (2*k+2) 1 (2*k+2))
  rw [show (1:ℕ)+(2*k+2) = 2*(k+1)+1 from by ring]
  apply stepStar_trans (roundsB (k+1) 0 1 0)
  rw [Nat.zero_add]
  step fm
  step fm
  exact hstep

/-- `b = 2k+2`, `s = 2`. -/
theorem macroEvenS2 (k : ℕ) :
    ∃ c', (⟨0, 2*k+2, 0, 0, 2*k+4⟩ : Q) [fm]⊢⁺ c' ∧ peakP c' := by
  obtain ⟨c', hstep, hP⟩ := finishLoop0 (3*(k+1)+1) (by omega)
  refine ⟨c', ?_, hP⟩
  step fm
  apply stepStar_trans (drainA (2*k+3) 1 (2*k+2))
  rw [show (1:ℕ)+(2*k+3) = 2*(k+1)+2 from by ring]
  apply stepStar_trans (roundsB (k+1) 0 2 0)
  rw [Nat.zero_add]
  step fm
  step fm
  step fm
  step fm
  step fm
  step fm
  exact hstep

/-- `b = 2k+3`, `s = 1`. -/
theorem macroOddS1 (k : ℕ) :
    ∃ c', (⟨0, 2*k+3, 0, 0, 2*k+4⟩ : Q) [fm]⊢⁺ c' ∧ peakP c' := by
  obtain ⟨c', hstep, hP⟩ := finishLoop1 (3*(k+1)+1) (by omega)
  refine ⟨c', ?_, hP⟩
  step fm
  apply stepStar_trans (drainA (2*k+3) 1 (2*k+3))
  rw [show (1:ℕ)+(2*k+3) = 2*(k+1)+2 from by ring]
  apply stepStar_trans (roundsB (k+1) 1 2 0)
  rw [Nat.zero_add]
  step fm
  step fm
  apply stepStar_trans (drain1 1 (3*(k+1)+1))
  exact hstep

/-- `b = 2k+3`, `s = 2`. -/
theorem macroOddS2 (k : ℕ) :
    ∃ c', (⟨0, 2*k+3, 0, 0, 2*k+5⟩ : Q) [fm]⊢⁺ c' ∧ peakP c' := by
  obtain ⟨c', hstep, hP⟩ := finishLoop1 (3*(k+1)) (by omega)
  refine ⟨c', ?_, hP⟩
  step fm
  apply stepStar_trans (drainA (2*k+4) 1 (2*k+3))
  rw [show (1:ℕ)+(2*k+4) = 2*(k+1)+3 from by ring]
  apply stepStar_trans (roundsB (k+1) 1 3 0)
  rw [Nat.zero_add]
  step fm
  step fm
  apply stepStar_trans (drain1 2 (3*(k+1)))
  exact hstep

/-! ## Non-halting -/

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨0, 2, 0, 0, 3⟩) (by execute fm 34)
  apply progress_nonhalt (P := peakP)
  · rintro q ⟨b, hb, hq | hq⟩
    · subst hq
      obtain ⟨u, hu | hu⟩ : ∃ u, b = 2*u ∨ b = 2*u+1 := ⟨b/2, by omega⟩
      · obtain ⟨k, rfl⟩ : ∃ k, u = k + 1 := ⟨u-1, by omega⟩
        subst hu
        obtain ⟨c', hstep, hP⟩ := macroEvenS1 k
        exact ⟨c', hP, hstep⟩
      · obtain ⟨k, rfl⟩ : ∃ k, u = k + 1 := ⟨u-1, by omega⟩
        subst hu
        obtain ⟨c', hstep, hP⟩ := macroOddS1 k
        exact ⟨c', hP, hstep⟩
    · subst hq
      obtain ⟨u, hu | hu⟩ : ∃ u, b = 2*u ∨ b = 2*u+1 := ⟨b/2, by omega⟩
      · obtain ⟨k, rfl⟩ : ∃ k, u = k + 1 := ⟨u-1, by omega⟩
        subst hu
        obtain ⟨c', hstep, hP⟩ := macroEvenS2 k
        exact ⟨c', hP, hstep⟩
      · obtain ⟨k, rfl⟩ : ∃ k, u = k + 1 := ⟨u-1, by omega⟩
        subst hu
        obtain ⟨c', hstep, hP⟩ := macroOddS2 k
        exact ⟨c', hP, hstep⟩
  · exact ⟨2, by omega, Or.inl rfl⟩

end Sz23_694_unofficial_546
