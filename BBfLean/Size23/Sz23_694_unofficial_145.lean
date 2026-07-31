import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #145: [11/315, 15/22, 4/5, 7/2, 605/7]

Vector representation:
```
 0 -2 -1 -1  1
-1  1  1  0 -1
 2  0 -1  0  0
-1  0  0  1  0
 0  0  1 -1  2
```

This Fractran program doesn't halt.

The orbit is organized around "peak" states `(b+s, b, 0, 0, 0)` with a carry
`s = a - b ∈ {1, 2}`. From each peak the machine drains `a` into `d`, grinds `b`
and `d` down while pumping `e` (rounds of `R5,R1`), then grinds `e` back into
`b`/`c`/`a` (a `R2,R2,R3` loop) and finally converts `c` into `a` (an `R3`
chain), landing on the next peak `(b'+s', b', 0, 0, 0)`. The induced map on the
carry-widened family is a clean base-2 odometer that multiplies `b` by `3/2`,
dispatched on `(b mod 2, s)`:
`b even → b' = (3b+2s)/2, s' = 2`; `b odd → b' = (3b+3-2s)/2, s' = 1`.
The map is total and `b` strictly grows, so the machine never halts.

Author: Claude (Opus 4.8)
Tokens used: 220611
-/

namespace Sz23_694_unofficial_145

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+2, c+1, d+1, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a+1, b, c, d, e+1⟩ => some ⟨a, b+1, c+1, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+1, d, e+2⟩
  | _ => none

/-- The carry-widened "peak" family: `(b+1, b, 0,0,0)` or `(b+2, b, 0,0,0)`. -/
def peakP (q : Q) : Prop :=
  ∃ b, 2 ≤ b ∧ (q = ⟨b+1, b, 0, 0, 0⟩ ∨ q = ⟨b+2, b, 0, 0, 0⟩)

/-! ## Reusable phase lemmas -/

/-- Phase A: drain register `a` into `d` via repeated `R4`. -/
theorem drainA : ∀ a d b, (⟨a, b, 0, d, 0⟩ : Q) [fm]⊢* ⟨0, b, 0, d + a, 0⟩ := by
  intro a
  induction' a with a ih <;> intro d b
  · finish
  · step fm
    rw [show d + (a + 1) = (d + 1) + a from by ring]
    exact ih (d + 1) b

/-- Phase B: `k` rounds of `R5,R1`, each removing `2` from `b` and `d` and
adding `3` to `e`. -/
theorem roundsB : ∀ k B1 t E,
    (⟨0, 2*k+B1, 0, 2*k+t, E⟩ : Q) [fm]⊢* ⟨0, B1, 0, t, E + 3*k⟩ := by
  intro k
  induction' k with k ih <;> intro B1 t E
  · simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero]; finish
  · rw [show 2*(k+1)+B1 = (2*k+B1)+1+1 from by ring,
        show 2*(k+1)+t = (2*k+t)+1+1 from by ring,
        show E + 3*(k+1) = (E+3) + 3*k from by ring]
    step fm
    step fm
    exact ih B1 t (E+3)

/-- Phase C clean loop: `j` rounds of `R2,R2,R3`, each adding `2` to `b`, `1` to
`c` and removing `2` from `e`. -/
theorem loopC : ∀ j B C E,
    (⟨2, B, C, 0, 2*j + E⟩ : Q) [fm]⊢* ⟨2, B + 2*j, j + C, 0, E⟩ := by
  intro j
  induction' j with j ih <;> intro B C E
  · simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero]; finish
  · rw [show 2*(j+1) + E = (2*j + E) + 1 + 1 from by ring]
    step fm
    step fm
    step fm
    rw [show B + 2*(j+1) = (B+2) + 2*j from by ring,
        show (j+1) + C = j + (C+1) from by ring]
    exact ih (B+2) (C+1) E

/-- Phase C tail: convert `c` into `a` via an `R3` chain. -/
theorem chainD : ∀ C a B, (⟨a, B, C, 0, 0⟩ : Q) [fm]⊢* ⟨a + 2*C, B, 0, 0, 0⟩ := by
  intro C
  induction' C with C ih <;> intro a B
  · finish
  · step fm
    rw [show a + 2*(C+1) = (a+2) + 2*C from by ring]
    exact ih (a+2) B

/-- Drain the residual `d` when `b = 1`, via repeated `R2,R1,R2,R3`. -/
theorem drain1 : ∀ D E, (⟨2, 1, 0, D, E + D⟩ : Q) [fm]⊢* ⟨2, 1, 0, 0, E⟩ := by
  intro D
  induction' D with D ih <;> intro E
  · finish
  · rw [show E + (D+1) = (E+D) + 1 from by ring]
    step fm
    step fm
    step fm
    step fm
    exact ih E

/-- A single `R2` step from `(2, B, C, 0, 1)` (generic over `B, C`). -/
theorem stepR2 (B C : ℕ) : (⟨2, B, C, 0, 1⟩ : Q) [fm]⊢ ⟨1, B+1, C+1, 0, 0⟩ := by
  simp [fm]

/-- Finish from a clean-loop start `(2, b0, 0, 0, E)` to the next peak. -/
theorem finishLoop : ∀ E b0, (⟨2, b0, 0, 0, E⟩ : Q) [fm]⊢* ⟨E+2, b0+E, 0, 0, 0⟩ := by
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

/-- `(2, 0, 0, 0, E)` reaches the next peak with carry `s = 2`. -/
theorem finishLoop0 (E : ℕ) (h : 2 ≤ E) :
    ∃ c', (⟨2, 0, 0, 0, E⟩ : Q) [fm]⊢* c' ∧ peakP c' := by
  refine ⟨⟨E+2, 0+E, 0, 0, 0⟩, finishLoop E 0, E, h, Or.inr ?_⟩
  rw [Nat.zero_add]

/-- `(2, 1, 0, 0, E)` reaches the next peak with carry `s = 1`. -/
theorem finishLoop1 (E : ℕ) (h : 1 ≤ E) :
    ∃ c', (⟨2, 1, 0, 0, E⟩ : Q) [fm]⊢* c' ∧ peakP c' := by
  refine ⟨⟨E+2, 1+E, 0, 0, 0⟩, finishLoop E 1, 1+E, by omega, Or.inl ?_⟩
  rw [show E+2 = (1+E)+1 from by ring]

/-! ## Canonical→canonical macros (one per `(b mod 2, s)` class) -/

/-- `b = 2k+2`, `s = 1`. -/
theorem macroEvenS1 (k : ℕ) :
    ∃ c', (⟨2*k+3, 2*k+2, 0, 0, 0⟩ : Q) [fm]⊢⁺ c' ∧ peakP c' := by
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
    ∃ c', (⟨2*k+4, 2*k+2, 0, 0, 0⟩ : Q) [fm]⊢⁺ c' ∧ peakP c' := by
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
    ∃ c', (⟨2*k+4, 2*k+3, 0, 0, 0⟩ : Q) [fm]⊢⁺ c' ∧ peakP c' := by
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
    ∃ c', (⟨2*k+5, 2*k+3, 0, 0, 0⟩ : Q) [fm]⊢⁺ c' ∧ peakP c' := by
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
  apply stepStar_not_halts_not_halts (c₂ := ⟨4, 2, 0, 0, 0⟩) (by execute fm 7)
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
  · exact ⟨2, by omega, Or.inr rfl⟩

end Sz23_694_unofficial_145
