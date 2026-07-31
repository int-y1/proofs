import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #173: [14/15, 9/1078, 25/2, 11/5, 6/11]

Vector representation:
```
 1 -1 -1  1  0
-1  2  0 -2 -1
-1  0  2  0  0
 0  0 -1  0  1
 1  1  0  0 -1
```

This Fractran program doesn't halt.

The orbit is organized around "peak" states `(0, 0, b+s, b, 0)` carrying a small
carry `s = c - d ∈ {1, 2}`. From each peak the machine drains `c` into `e` (an `R4`
chain), then runs rounds of `R5,R2` that remove `2` from `d` and `e` while pumping `b`
by `3`, then converts `b` back into `a`/`c`/`d` (an `R1,R1,R3` loop finished by an `R3`
chain), landing on the next peak. The induced map on the carry-widened family is a
clean base-2 odometer that multiplies `b` by `3/2`, dispatched only on `b mod 2`:
`b even → b' = (3b+2)/2, s' = 2`; `b odd → b' = (3b+1)/2, s' = 1` (the exact carry `s`
does not affect the next peak). The map is total and `b` strictly grows from the
starting peak `(0,0,3,2,0)`, so the machine never halts.

Author: Claude (Opus 4.8)
Tokens used: 146075
-/

namespace Sz23_694_unofficial_173

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+1, b, c, d+1, e⟩
  | ⟨a+1, b, c, d+2, e+1⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+2, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a+1, b+1, c, d, e⟩
  | _ => none

/-- The carry-widened "peak" family: `(0,0,b+1,b,0)` or `(0,0,b+2,b,0)`, `b ≥ 2`. -/
def peakP (q : Q) : Prop :=
  ∃ b, 2 ≤ b ∧ (q = ⟨0, 0, b+1, b, 0⟩ ∨ q = ⟨0, 0, b+2, b, 0⟩)

/-! ## Reusable phase lemmas -/

/-- Phase A: drain register `c` into `e` via repeated `R4`. -/
theorem drainC : ∀ C D E, (⟨0, 0, C, D, E⟩ : Q) [fm]⊢* ⟨0, 0, 0, D, E + C⟩ := by
  intro C
  induction' C with C ih <;> intro D E
  · finish
  · step fm
    rw [show E + (C + 1) = (E + 1) + C from by ring]
    exact ih D (E + 1)

/-- Phase B: `k` rounds of `R5,R2`, each removing `2` from `d` and `e` and adding
`3` to `b`. -/
theorem roundsB : ∀ k B D E,
    (⟨0, B, 0, 2*k+D, 2*k+E⟩ : Q) [fm]⊢* ⟨0, B + 3*k, 0, D, E⟩ := by
  intro k
  induction' k with k ih <;> intro B D E
  · simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero]; finish
  · rw [show 2*(k+1)+D = (2*k+D)+1+1 from by ring,
        show 2*(k+1)+E = (2*k+E)+1+1 from by ring,
        show B + 3*(k+1) = (B+3) + 3*k from by ring]
    step fm
    step fm
    exact ih (B+3) D E

/-- Phase C tail: convert `a` into `c` via an `R3` chain. -/
theorem chainR3 : ∀ A C D, (⟨A, 0, C, D, 0⟩ : Q) [fm]⊢* ⟨0, 0, C + 2*A, D, 0⟩ := by
  intro A
  induction' A with A ih <;> intro C D
  · finish
  · step fm
    rw [show C + 2*(A+1) = (C+2) + 2*A from by ring]
    exact ih (C+2) D

/-- The main `R1,R1,R3` loop finished by the `R3` chain: from `(A, n+1, 2, D, 0)`
land on the next peak. -/
theorem tailPhase : ∀ n A D,
    (⟨A, n+1, 2, D, 0⟩ : Q) [fm]⊢* ⟨0, 0, 2*A + n + 3, D + n + 1, 0⟩ := by
  intro n
  induction' n using Nat.strongRecOn with n ih
  intro A D
  rcases n with _ | _ | k
  · step fm
    rw [show 2*A + 0 + 3 = 1 + 2*(A+1) from by ring,
        show D + 0 + 1 = D + 1 from by ring]
    exact chainR3 (A+1) 1 (D+1)
  · step fm
    step fm
    rw [show 2*A + 1 + 3 = 0 + 2*(A+2) from by ring,
        show D + 1 + 1 = D + 2 from by ring]
    exact chainR3 (A+2) 0 (D+2)
  · step fm
    step fm
    step fm
    have h := ih k (by omega) (A+1) (D+2)
    have e : (⟨0, 0, 2*(A+1) + k + 3, (D+2) + k + 1, 0⟩ : Q)
        = ⟨0, 0, 2*A + (k+2) + 3, D + (k+2) + 1, 0⟩ := by
      first | rfl | (simp only [Prod.mk.injEq, and_true, true_and]; omega)
    rw [e] at h
    exact h

/-- Grind the residual `e` back into `b` when `d = 1`, via repeated `R1,R1,R2,R3`
(`b` is preserved each round). -/
theorem roundE : ∀ E g, (⟨0, g+2, 2, 1, E⟩ : Q) [fm]⊢* ⟨0, g+2, 2, 1, 0⟩ := by
  intro E
  induction' E with E ih <;> intro g
  · finish
  · apply stepStar_trans (step_stepStar
      (show (⟨0,g+2,2,1,E+1⟩:Q) [fm]⊢ ⟨1,g+1,1,2,E+1⟩ from by simp [fm]))
    apply stepStar_trans (step_stepStar
      (show (⟨1,g+1,1,2,E+1⟩:Q) [fm]⊢ ⟨2,g,0,3,E+1⟩ from by simp [fm]))
    apply stepStar_trans (step_stepStar
      (show (⟨2,g,0,3,E+1⟩:Q) [fm]⊢ ⟨1,g+2,0,1,E⟩ from by simp [fm]))
    apply stepStar_trans (step_stepStar
      (show (⟨1,g+2,0,1,E⟩:Q) [fm]⊢ ⟨0,g+2,2,1,E⟩ from by simp [fm]))
    exact ih g

/-- Grind the single residual `e` when `d = 0`, via one `R1,R1,R2,R3` round. -/
theorem glueEven : ∀ g, (⟨0, g+2, 2, 0, 1⟩ : Q) [fm]⊢* ⟨0, g+2, 2, 0, 0⟩ := by
  intro g
  apply stepStar_trans (step_stepStar
    (show (⟨0,g+2,2,0,1⟩:Q) [fm]⊢ ⟨1,g+1,1,1,1⟩ from by simp [fm]))
  apply stepStar_trans (step_stepStar
    (show (⟨1,g+1,1,1,1⟩:Q) [fm]⊢ ⟨2,g,0,2,1⟩ from by simp [fm]))
  apply stepStar_trans (step_stepStar
    (show (⟨2,g,0,2,1⟩:Q) [fm]⊢ ⟨1,g+2,0,0,0⟩ from by simp [fm]))
  apply stepStar_trans (step_stepStar
    (show (⟨1,g+2,0,0,0⟩:Q) [fm]⊢ ⟨0,g+2,2,0,0⟩ from by simp [fm]))
  finish

/-- The `R1,R1,R3` loop tail landing on the next even peak. -/
theorem tailEven (m : ℕ) :
    (⟨0, 3*m+4, 2, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, 3*m+6, 3*m+4, 0⟩ := by
  have h := tailPhase (3*m+3) 0 0
  have e1 : (⟨0, (3*m+3)+1, 2, 0, 0⟩:Q) = ⟨0, 3*m+4, 2, 0, 0⟩ := by
    rfl
  have e2 : (⟨0, 0, 2*0+(3*m+3)+3, 0+(3*m+3)+1, 0⟩:Q) = ⟨0, 0, 3*m+6, 3*m+4, 0⟩ := by
    first | rfl | (simp only [Prod.mk.injEq, and_true, true_and]; omega)
  rw [e1, e2] at h; exact h

/-- The `R1,R1,R3` loop tail landing on the next odd peak. -/
theorem tailOdd (m : ℕ) :
    (⟨0, 3*m+4, 2, 1, 0⟩ : Q) [fm]⊢* ⟨0, 0, 3*m+6, 3*m+5, 0⟩ := by
  have h := tailPhase (3*m+3) 0 1
  have e1 : (⟨0, (3*m+3)+1, 2, 1, 0⟩:Q) = ⟨0, 3*m+4, 2, 1, 0⟩ := by
    rfl
  have e2 : (⟨0, 0, 2*0+(3*m+3)+3, 1+(3*m+3)+1, 0⟩:Q) = ⟨0, 0, 3*m+6, 3*m+5, 0⟩ := by
    first | rfl | (simp only [Prod.mk.injEq, and_true, true_and]; omega)
  rw [e1, e2] at h; exact h

/-! ## Canonical→canonical macros (one per `(b mod 2, s)` class) -/

/-- `b = 2m+2`, `s = 1`. -/
theorem macroEvenS1 (m : ℕ) :
    (⟨0, 0, 2*m+3, 2*m+2, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 3*m+6, 3*m+4, 0⟩ := by
  step fm
  apply stepStar_trans (drainC (2*m+2) (2*m+2) 1)
  rw [show (⟨0,0,0,2*m+2, 1+(2*m+2)⟩:Q) = ⟨0,0,0,2*(m+1)+0, 2*(m+1)+1⟩ from by
    simp only [Prod.mk.injEq, true_and]; omega]
  apply stepStar_trans (roundsB (m+1) 0 0 1)
  rw [show (⟨0, 0+3*(m+1), 0, 0, 1⟩:Q) = ⟨0, 3*m+3, 0, 0, 1⟩ from by
    first | rfl | (simp only [Prod.mk.injEq, and_true, true_and]; omega)]
  apply stepStar_trans (step_stepStar
    (show (⟨0,3*m+3,0,0,1⟩:Q) [fm]⊢ ⟨1,3*m+4,0,0,0⟩ from by simp [fm]))
  apply stepStar_trans (step_stepStar
    (show (⟨1,3*m+4,0,0,0⟩:Q) [fm]⊢ ⟨0,3*m+4,2,0,0⟩ from by simp [fm]))
  exact tailEven m

/-- `b = 2m+2`, `s = 2`. -/
theorem macroEvenS2 (m : ℕ) :
    (⟨0, 0, 2*m+4, 2*m+2, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 3*m+6, 3*m+4, 0⟩ := by
  step fm
  apply stepStar_trans (drainC (2*m+3) (2*m+2) 1)
  rw [show (⟨0,0,0,2*m+2, 1+(2*m+3)⟩:Q) = ⟨0,0,0,2*(m+1)+0, 2*(m+1)+2⟩ from by
    simp only [Prod.mk.injEq, true_and]; omega]
  apply stepStar_trans (roundsB (m+1) 0 0 2)
  rw [show (⟨0, 0+3*(m+1), 0, 0, 2⟩:Q) = ⟨0, 3*m+3, 0, 0, 2⟩ from by
    first | rfl | (simp only [Prod.mk.injEq, and_true, true_and]; omega)]
  apply stepStar_trans (step_stepStar
    (show (⟨0,3*m+3,0,0,2⟩:Q) [fm]⊢ ⟨1,3*m+4,0,0,1⟩ from by simp [fm]))
  apply stepStar_trans (step_stepStar
    (show (⟨1,3*m+4,0,0,1⟩:Q) [fm]⊢ ⟨0,3*m+4,2,0,1⟩ from by simp [fm]))
  rw [show (⟨0,3*m+4,2,0,1⟩:Q) = ⟨0,(3*m+2)+2,2,0,1⟩ from by
    rfl]
  apply stepStar_trans (glueEven (3*m+2))
  rw [show (⟨0,(3*m+2)+2,2,0,0⟩:Q) = ⟨0,3*m+4,2,0,0⟩ from by
    rfl]
  exact tailEven m

/-- `b = 2m+3`, `s = 1`. -/
theorem macroOddS1 (m : ℕ) :
    (⟨0, 0, 2*m+4, 2*m+3, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 3*m+6, 3*m+5, 0⟩ := by
  step fm
  apply stepStar_trans (drainC (2*m+3) (2*m+3) 1)
  rw [show (⟨0,0,0,2*m+3, 1+(2*m+3)⟩:Q) = ⟨0,0,0,2*(m+1)+1, 2*(m+1)+2⟩ from by
    simp only [Prod.mk.injEq, true_and]; omega]
  apply stepStar_trans (roundsB (m+1) 0 1 2)
  rw [show (⟨0, 0+3*(m+1), 0, 1, 2⟩:Q) = ⟨0, 3*m+3, 0, 1, 2⟩ from by
    first | rfl | (simp only [Prod.mk.injEq, and_true, true_and]; omega)]
  apply stepStar_trans (step_stepStar
    (show (⟨0,3*m+3,0,1,2⟩:Q) [fm]⊢ ⟨1,3*m+4,0,1,1⟩ from by simp [fm]))
  apply stepStar_trans (step_stepStar
    (show (⟨1,3*m+4,0,1,1⟩:Q) [fm]⊢ ⟨0,3*m+4,2,1,1⟩ from by simp [fm]))
  rw [show (⟨0,3*m+4,2,1,1⟩:Q) = ⟨0,(3*m+2)+2,2,1,1⟩ from by
    rfl]
  apply stepStar_trans (roundE 1 (3*m+2))
  rw [show (⟨0,(3*m+2)+2,2,1,0⟩:Q) = ⟨0,3*m+4,2,1,0⟩ from by
    rfl]
  exact tailOdd m

/-- `b = 2m+3`, `s = 2`. -/
theorem macroOddS2 (m : ℕ) :
    (⟨0, 0, 2*m+5, 2*m+3, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 3*m+6, 3*m+5, 0⟩ := by
  step fm
  apply stepStar_trans (drainC (2*m+4) (2*m+3) 1)
  rw [show (⟨0,0,0,2*m+3, 1+(2*m+4)⟩:Q) = ⟨0,0,0,2*(m+1)+1, 2*(m+1)+3⟩ from by
    simp only [Prod.mk.injEq, true_and]; omega]
  apply stepStar_trans (roundsB (m+1) 0 1 3)
  rw [show (⟨0, 0+3*(m+1), 0, 1, 3⟩:Q) = ⟨0, 3*m+3, 0, 1, 3⟩ from by
    first | rfl | (simp only [Prod.mk.injEq, and_true, true_and]; omega)]
  apply stepStar_trans (step_stepStar
    (show (⟨0,3*m+3,0,1,3⟩:Q) [fm]⊢ ⟨1,3*m+4,0,1,2⟩ from by simp [fm]))
  apply stepStar_trans (step_stepStar
    (show (⟨1,3*m+4,0,1,2⟩:Q) [fm]⊢ ⟨0,3*m+4,2,1,2⟩ from by simp [fm]))
  rw [show (⟨0,3*m+4,2,1,2⟩:Q) = ⟨0,(3*m+2)+2,2,1,2⟩ from by
    rfl]
  apply stepStar_trans (roundE 2 (3*m+2))
  rw [show (⟨0,(3*m+2)+2,2,1,0⟩:Q) = ⟨0,3*m+4,2,1,0⟩ from by
    rfl]
  exact tailOdd m

/-! ## Non-halting -/

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨0, 0, 3, 2, 0⟩) (by execute fm 26)
  apply progress_nonhalt (P := peakP)
  · rintro q ⟨b, hb, hq | hq⟩
    · subst hq
      obtain ⟨m, hm | hm⟩ : ∃ m, b = 2*m+2 ∨ b = 2*m+3 := ⟨(b-2)/2, by omega⟩
      · subst hm
        exact ⟨⟨0,0,3*m+6,3*m+4,0⟩, ⟨3*m+4, by omega, Or.inr rfl⟩, macroEvenS1 m⟩
      · subst hm
        exact ⟨⟨0,0,3*m+6,3*m+5,0⟩, ⟨3*m+5, by omega, Or.inl rfl⟩, macroOddS1 m⟩
    · subst hq
      obtain ⟨m, hm | hm⟩ : ∃ m, b = 2*m+2 ∨ b = 2*m+3 := ⟨(b-2)/2, by omega⟩
      · subst hm
        exact ⟨⟨0,0,3*m+6,3*m+4,0⟩, ⟨3*m+4, by omega, Or.inr rfl⟩, macroEvenS2 m⟩
      · subst hm
        exact ⟨⟨0,0,3*m+6,3*m+5,0⟩, ⟨3*m+5, by omega, Or.inl rfl⟩, macroOddS2 m⟩
  · exact ⟨2, by omega, Or.inl rfl⟩

end Sz23_694_unofficial_173
