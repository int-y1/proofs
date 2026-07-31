import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #287: [35/6, 3/1925, 4/7, 11/2, 63/11]

Vector representation:
```
-1 -1  1  1  0
 0  1 -2 -1 -1
 2  0  0 -1  0
-1  0  0  0  1
 0  2  0  1 -1
```

This Fractran program doesn't halt.

The orbit is organized around "peak" states `(b+s, 0, b, 0, 0)` carrying a small
carry `s = a - c ∈ {1, 2}`. From each peak the machine drains `a` into `e` (an `R4`
chain), grinds `c` and `e` down while pumping `b` (rounds of `R5,R2`), then converts
`b` back into `a`/`c`/`d` (an `R1,R1,R3` loop finished by an `R3` chain that converts
`d` into `a`), landing on the next peak `(b'+s', 0, b', 0, 0)`. The induced map on the
carry-widened family is a clean base-2 odometer that multiplies `b` by `3/2`,
dispatched on `(b mod 2, s)`:
`b even → b' = (3b+6-2s)/2, s' = 2`; `b odd → b' = (3b+3-2s)/2, s' = 1`. The map is
total and `b` strictly grows, so the machine never halts.

Author: Claude (Opus 4.8)
Tokens used: 108918
-/

namespace Sz23_694_unofficial_287

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c+1, d+1, e⟩
  | ⟨a, b, c+2, d+1, e+1⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b+2, c, d+1, e⟩
  | _ => none

/-- The carry-widened "peak" family: `(b+1,0,b,0,0)` or `(b+2,0,b,0,0)`. -/
def peakP (q : Q) : Prop :=
  ∃ b, 1 ≤ b ∧ (q = ⟨ b+1, 0, b,0, 0⟩ ∨ q = ⟨ b+2, 0, b,0, 0⟩)

/-! ## Reusable phase lemmas -/

/-- Phase A: drain register `a` into `e` via repeated `R4`. -/
theorem drainC : ∀ C D E, (⟨ C, 0, D,0, E⟩ : Q) [fm]⊢* ⟨ 0, 0, D,0, E + C⟩ := by
  intro C
  induction' C with C ih <;> intro D E
  · finish
  · step fm
    rw [show E + (C + 1) = (E + 1) + C from by ring]
    exact ih D (E + 1)

/-- Phase B: `k` rounds of `R5,R2`, each removing `2` from `c` and `e` and adding
`3` to `b`. -/
theorem roundsB : ∀ k B D E,
    (⟨ 0, B, 2*k+D,0, 2*k+E⟩ : Q) [fm]⊢* ⟨ 0, B + 3*k, D,0, E⟩ := by
  intro k
  induction' k with k ih <;> intro B D E
  · simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero]; finish
  · rw [show 2*(k+1)+D = (2*k+D)+1+1 from by ring,
        show 2*(k+1)+E = (2*k+E)+1+1 from by ring,
        show B + 3*(k+1) = (B+3) + 3*k from by ring]
    step fm
    step fm
    exact ih (B+3) D E

/-- Phase C tail: convert `d` into `a` via an `R3` chain. -/
theorem chainR3 : ∀ A C D, (⟨ C, 0, D,A, 0⟩ : Q) [fm]⊢* ⟨ C + 2*A, 0, D,0, 0⟩ := by
  intro A
  induction' A with A ih <;> intro C D
  · finish
  · step fm
    rw [show C + 2*(A+1) = (C+2) + 2*A from by ring]
    exact ih (C+2) D

/-- The main `R1,R1,R3` loop finished by the `R3` chain: from `(2, n+1, D, A, 0)`
land on the next peak. -/
theorem tailPhase : ∀ n A D,
    (⟨ 2, n+1, D,A, 0⟩ : Q) [fm]⊢* ⟨ 2*A + n + 3, 0, D + n + 1,0, 0⟩ := by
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
    have e : (⟨ 2*(A+1) + k + 3, 0, (D+2) + k + 1,0, 0⟩ : Q)
        = ⟨ 2*A + (k+2) + 3, 0, D + (k+2) + 1,0, 0⟩ := by
      simp only [Prod.mk.injEq, and_true, true_and]; omega
    rw [e] at h
    exact h

/-- Grind the residual `e` back into `b` when `c = 1`, via repeated `R1,R1,R2,R3`. -/
theorem roundE : ∀ E g, (⟨ 2, g+E+1, 1,0, E⟩ : Q) [fm]⊢* ⟨ 2, g+1, 1,0, 0⟩ := by
  intro E
  induction' E with E ih <;> intro g
  · finish
  · rw [show g + (E+1) + 1 = (g+E) + 2 from by ring]
    apply stepStar_trans (step_stepStar
      (show (⟨2,(g+E)+2,1,0,E+1⟩:Q) [fm]⊢ ⟨1,(g+E)+1,2,1,E+1⟩ from by simp [fm]))
    apply stepStar_trans (step_stepStar
      (show (⟨1,(g+E)+1,2,1,E+1⟩:Q) [fm]⊢ ⟨0,g+E,3,2,E+1⟩ from by simp [fm]))
    apply stepStar_trans (step_stepStar
      (show (⟨0,g+E,3,2,E+1⟩:Q) [fm]⊢ ⟨0,(g+E)+1,1,1,E⟩ from by simp [fm]))
    apply stepStar_trans (step_stepStar
      (show (⟨0,(g+E)+1,1,1,E⟩:Q) [fm]⊢ ⟨2,(g+E)+1,1,0,E⟩ from by simp [fm]))
    exact ih g

/-- Grind the single residual `e` when `c = 0`, via one `R1,R1,R2,R3` round. -/
theorem glueS2even : ∀ g, (⟨ 2, g+2, 0,0, 1⟩ : Q) [fm]⊢* ⟨ 2, g+1, 0,0, 0⟩ := by
  intro g
  apply stepStar_trans (step_stepStar
    (show (⟨2,g+2,0,0,1⟩:Q) [fm]⊢ ⟨1,g+1,1,1,1⟩ from by simp [fm]))
  apply stepStar_trans (step_stepStar
    (show (⟨1,g+1,1,1,1⟩:Q) [fm]⊢ ⟨0,g,2,2,1⟩ from by simp [fm]))
  apply stepStar_trans (step_stepStar
    (show (⟨0,g,2,2,1⟩:Q) [fm]⊢ ⟨0,g+1,0,1,0⟩ from by simp [fm]))
  apply stepStar_trans (step_stepStar
    (show (⟨0,g+1,0,1,0⟩:Q) [fm]⊢ ⟨2,g+1,0,0,0⟩ from by simp [fm]))
  finish

/-- Single `R5` step (generic over the growing register `b`). -/
theorem sR5 (b d e : ℕ) : (⟨ 0, b, d,0, e+1⟩ : Q) [fm]⊢ ⟨ 0, b+2, d,1, e⟩ := by simp [fm]

/-- Single `R3` step from `c = 0` (generic over `b`). -/
theorem sR3d0 (b e : ℕ) : (⟨ 0, b, 0,1, e⟩ : Q) [fm]⊢ ⟨ 2, b, 0,0, e⟩ := by simp [fm]

/-- Single `R3` step from `c = 1` (generic over `b`). -/
theorem sR3d1 (b e : ℕ) : (⟨ 0, b, 1,1, e⟩ : Q) [fm]⊢ ⟨ 2, b, 1,0, e⟩ := by simp [fm]

/-! ## Reaching the next peak from the tail entry -/

/-- From `(2, n+1, 0, 0, 0)` reach the next peak with carry `s = 2`. -/
theorem finishTail0 (n : ℕ) :
    ∃ c', (⟨ 2, n+1, 0,0, 0⟩ : Q) [fm]⊢* c' ∧ peakP c' := by
  refine ⟨⟨ 2*0 + n + 3, 0, 0 + n + 1,0, 0⟩, tailPhase n 0 0, ?_⟩
  refine ⟨n+1, by omega, Or.inr ?_⟩
  simp only [Prod.mk.injEq, and_true, true_and]; omega

/-- From `(2, n+1, 1, 0, 0)` reach the next peak with carry `s = 1`. -/
theorem finishTail1 (n : ℕ) :
    ∃ c', (⟨ 2, n+1, 1,0, 0⟩ : Q) [fm]⊢* c' ∧ peakP c' := by
  refine ⟨⟨ 2*0 + n + 3, 0, 1 + n + 1,0, 0⟩, tailPhase n 0 1, ?_⟩
  refine ⟨n+2, by omega, Or.inl ?_⟩
  simp only [Prod.mk.injEq, and_true, true_and]; omega

/-! ## Canonical→canonical macros (one per `(b mod 2, s)` class) -/

/-- `b = 2m`, `s = 1`. -/
theorem macroEvenS1 (m : ℕ) :
    ∃ c', (⟨ 2*m+1, 0, 2*m,0, 0⟩ : Q) [fm]⊢⁺ c' ∧ peakP c' := by
  obtain ⟨c', hstep, hP⟩ := finishTail0 (3*m+1)
  refine ⟨c', ?_, hP⟩
  apply step_stepStar_stepPlus
    (show (⟨2*m+1, 0, 2*m, 0, 0⟩ : Q) [fm]⊢ ⟨2*m, 0, 2*m, 0, 1⟩ from by simp [fm])
  apply stepStar_trans (drainC (2*m) (2*m) 1)
  rw [show (1:ℕ) + 2*m = 2*m + 1 from by ring]
  apply stepStar_trans (roundsB m 0 0 1)
  rw [Nat.zero_add]
  apply stepStar_trans (step_stepStar (sR5 (3*m) 0 0))
  apply stepStar_trans (step_stepStar (sR3d0 (3*m+2) 0))
  exact hstep

/-- `b = 2m`, `s = 2`. -/
theorem macroEvenS2 (m : ℕ) :
    ∃ c', (⟨ 2*m+2, 0, 2*m,0, 0⟩ : Q) [fm]⊢⁺ c' ∧ peakP c' := by
  obtain ⟨c', hstep, hP⟩ := finishTail0 (3*m)
  refine ⟨c', ?_, hP⟩
  apply step_stepStar_stepPlus
    (show (⟨2*m+2, 0, 2*m, 0, 0⟩ : Q) [fm]⊢ ⟨2*m+1, 0, 2*m, 0, 1⟩ from by simp [fm])
  apply stepStar_trans (drainC (2*m+1) (2*m) 1)
  rw [show (1:ℕ) + (2*m+1) = 2*m + 2 from by ring]
  apply stepStar_trans (roundsB m 0 0 2)
  rw [Nat.zero_add]
  apply stepStar_trans (step_stepStar (sR5 (3*m) 0 1))
  apply stepStar_trans (step_stepStar (sR3d0 (3*m+2) 1))
  apply stepStar_trans (glueS2even (3*m))
  exact hstep

/-- `b = 2m+1`, `s = 1`. -/
theorem macroOddS1 (m : ℕ) :
    ∃ c', (⟨ 2*m+2, 0, 2*m+1,0, 0⟩ : Q) [fm]⊢⁺ c' ∧ peakP c' := by
  obtain ⟨c', hstep, hP⟩ := finishTail1 (3*m)
  refine ⟨c', ?_, hP⟩
  apply step_stepStar_stepPlus
    (show (⟨2*m+2, 0, 2*m+1, 0, 0⟩ : Q) [fm]⊢ ⟨2*m+1, 0, 2*m+1, 0, 1⟩ from by simp [fm])
  apply stepStar_trans (drainC (2*m+1) (2*m+1) 1)
  rw [show (1:ℕ) + (2*m+1) = 2*m + 2 from by ring]
  apply stepStar_trans (roundsB m 0 1 2)
  rw [Nat.zero_add]
  apply stepStar_trans (step_stepStar (sR5 (3*m) 1 1))
  apply stepStar_trans (step_stepStar (sR3d1 (3*m+2) 1))
  apply stepStar_trans (roundE 1 (3*m))
  exact hstep

/-- `b = 2m+3`, `s = 2`. -/
theorem macroOddS2 (m : ℕ) :
    ∃ c', (⟨ 2*m+5, 0, 2*m+3,0, 0⟩ : Q) [fm]⊢⁺ c' ∧ peakP c' := by
  obtain ⟨c', hstep, hP⟩ := finishTail1 (3*m+2)
  refine ⟨c', ?_, hP⟩
  step fm
  apply stepStar_trans (drainC (2*m+4) (2*m+3) 1)
  rw [show (1:ℕ) + (2*m+4) = 2*m + 5 from by ring]
  apply stepStar_trans (roundsB (m+1) 0 1 3)
  rw [Nat.zero_add]
  apply stepStar_trans (step_stepStar (sR5 (3*(m+1)) 1 2))
  apply stepStar_trans (step_stepStar (sR3d1 (3*(m+1)+2) 2))
  apply stepStar_trans (roundE 2 (3*m+2))
  exact hstep

/-- The exceptional `b = 1`, `s = 2` peak drains to the `b = 1`, `s = 1` peak. -/
theorem macroB1S2 :
    ∃ c', (⟨ 3, 0, 1,0, 0⟩ : Q) [fm]⊢⁺ c' ∧ peakP c' := by
  refine ⟨⟨ 2, 0, 1,0, 0⟩, ?_, ⟨1, by omega, Or.inl rfl⟩⟩
  execute fm 13

/-! ## Non-halting -/

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨ 4, 0, 2,0, 0⟩) (by execute fm 7)
  apply progress_nonhalt (P := peakP)
  · rintro q ⟨b, hb, hq | hq⟩
    · subst hq
      obtain ⟨u, hu | hu⟩ : ∃ u, b = 2*u ∨ b = 2*u+1 := ⟨b/2, by omega⟩
      · subst hu
        obtain ⟨c', hstep, hP⟩ := macroEvenS1 u
        exact ⟨c', hP, hstep⟩
      · subst hu
        obtain ⟨c', hstep, hP⟩ := macroOddS1 u
        exact ⟨c', hP, hstep⟩
    · subst hq
      obtain ⟨u, hu | hu⟩ : ∃ u, b = 2*u ∨ b = 2*u+1 := ⟨b/2, by omega⟩
      · subst hu
        obtain ⟨c', hstep, hP⟩ := macroEvenS2 u
        exact ⟨c', hP, hstep⟩
      · subst hu
        rcases u with _ | k
        · obtain ⟨c', hstep, hP⟩ := macroB1S2
          exact ⟨c', hP, hstep⟩
        · obtain ⟨c', hstep, hP⟩ := macroOddS2 k
          exact ⟨c', hP, hstep⟩
  · exact ⟨2, by omega, Or.inr rfl⟩

end Sz23_694_unofficial_287
