import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #512: [7/30, 1089/5, 5/77, 2/11, 175/2]

Vector representation:
```
-1 -1 -1  1  0
 0  2 -1  0  2
 0  0  1 -1 -1
 1  0  0  0 -1
-1  0  2  1  0
```

This Fractran program doesn't halt. The orbit is a clean deterministic escalator that
returns infinitely often to "peak" states `(a, b, 0, 0, 0)`, where `a` grows linearly
and `b` grows quadratically. From a peak the super-round `R5,R1,R1` (which removes
`(3,2)` from `(a,b)` and adds `3` to `d`) drains `a` down to its residue mod 3; a short
residue-specific turn then converts the remainder into register `e`, after which the
`R3,R2` alternation drains `d` into `(b,e)` and finally `R4` empties `e` back into `a`,
building the next larger peak. Peaks alternate between two half-period forms
`E_k = (6k+5, 8k²+15k+6, 0,0,0)` and `O_k = (6k+7, 8k²+23k+15, 0,0,0)`; parameterizing
them by a `Bool × ℕ` index makes the recurrence autonomous, so a single pair of
canonical→canonical macros proves non-halting.

Author: Claude (Opus 4.8)
Tokens used: 69028
-/

namespace Sz23_694_unofficial_512

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c+1, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b+2, c, d, e+2⟩
  | ⟨a, b, c, d+1, e+1⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a+1, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+2, d+1, e⟩
  | _ => none

/-- Phase P1: the super-round `R5,R1,R1` removes `(3,2)` from `(a,b)` and adds `3` to
`d`, per round. -/
theorem phaseP1 : ∀ r a b d, ((a + 3 * r, b + 2 * r, 0, d, 0) : Q) [fm]⊢* (a, b, 0, d + 3 * r, 0) := by
  intro r
  induction' r with r ih <;> intro a b d
  · finish
  · rw [show a + 3 * (r + 1) = (a + 3 * r) + 3 from by ring,
        show b + 2 * (r + 1) = (b + 2 * r) + 2 from by ring,
        show d + 3 * (r + 1) = (d + 3) + 3 * r from by ring]
    step fm; step fm; step fm
    exact ih a b (d + 3)

/-- Phase P2: the `R3,R2` alternation drains `d` into `(b,e)`, adding `2` to `b` and `1`
to `e` per unit of `d`. -/
theorem phaseP2 : ∀ D b e, ((0, b, 0, D, e + 1) : Q) [fm]⊢* (0, b + 2 * D, 0, 0, e + 1 + D) := by
  intro D
  induction' D with D ih <;> intro b e
  · finish
  · step fm; step fm
    rw [show b + 2 * (D + 1) = (b + 2) + 2 * D from by ring,
        show e + 1 + (D + 1) = e + 1 + 1 + D from by ring]
    exact ih (b + 2) (e + 1)

/-- Phase P3: rule `R4` empties `e` back into `a`. -/
theorem phaseP3 : ∀ e a b, ((a, b, 0, 0, e) : Q) [fm]⊢* (a + e, b, 0, 0, 0) := by
  intro e
  induction' e with e ih <;> intro a b
  · finish
  · step fm
    rw [show a + (e + 1) = (a + 1) + e from by ring]
    exact ih (a + 1) b

/-- Turn for the `E ⊢⁺ O` half-period (`a ≡ 2 mod 3`): `R5,R1,R2`. -/
theorem turnEO : ∀ b D, ((2, b + 1, 0, D, 0) : Q) [fm]⊢* (0, b + 2, 0, D + 2, 2) := by
  intro b D; step fm; step fm; step fm; finish

/-- Turn for the `O ⊢⁺ E` half-period (`a ≡ 1 mod 3`): `R5,R2,R2`. -/
theorem turnOE : ∀ b D, ((1, b, 0, D, 0) : Q) [fm]⊢* (0, b + 4, 0, D + 1, 4) := by
  intro b D; step fm; step fm; step fm; finish

/-- Macro over the first half-period: `E k ⊢⁺ O k`. -/
theorem macroEO (k : ℕ) :
    ((6 * k + 5, 8 * k ^ 2 + 15 * k + 6, 0, 0, 0) : Q) [fm]⊢⁺
      (6 * k + 7, 8 * k ^ 2 + 23 * k + 15, 0, 0, 0) := by
  refine stepStar_stepPlus ?_ (by intro h; simp only [Prod.mk.injEq] at h; omega)
  rw [show 6 * k + 5 = 2 + 3 * (2 * k + 1) from by ring,
      show 8 * k ^ 2 + 15 * k + 6 = (8 * k ^ 2 + 11 * k + 4) + 2 * (2 * k + 1) from by ring]
  apply stepStar_trans (phaseP1 (2 * k + 1) 2 (8 * k ^ 2 + 11 * k + 4) 0)
  rw [show 8 * k ^ 2 + 11 * k + 4 = (8 * k ^ 2 + 11 * k + 3) + 1 from by ring]
  apply stepStar_trans (turnEO (8 * k ^ 2 + 11 * k + 3) (0 + 3 * (2 * k + 1)))
  rw [show (8 * k ^ 2 + 11 * k + 3) + 2 = 8 * k ^ 2 + 11 * k + 5 from by ring,
      show (0 + 3 * (2 * k + 1)) + 2 = 6 * k + 5 from by ring,
      show (2 : ℕ) = 1 + 1 from by ring]
  apply stepStar_trans (phaseP2 (6 * k + 5) (8 * k ^ 2 + 11 * k + 5) 1)
  rw [show (8 * k ^ 2 + 11 * k + 5) + 2 * (6 * k + 5) = 8 * k ^ 2 + 23 * k + 15 from by ring,
      show 1 + 1 + (6 * k + 5) = 6 * k + 7 from by ring]
  have := phaseP3 (6 * k + 7) 0 (8 * k ^ 2 + 23 * k + 15)
  rwa [show (0 : ℕ) + (6 * k + 7) = 6 * k + 7 from by ring] at this

/-- Macro over the second half-period: `O k ⊢⁺ E (k+1)`. -/
theorem macroOE (k : ℕ) :
    ((6 * k + 7, 8 * k ^ 2 + 23 * k + 15, 0, 0, 0) : Q) [fm]⊢⁺
      (6 * (k + 1) + 5, 8 * (k + 1) ^ 2 + 15 * (k + 1) + 6, 0, 0, 0) := by
  refine stepStar_stepPlus ?_ (by intro h; simp only [Prod.mk.injEq] at h; omega)
  rw [show 6 * k + 7 = 1 + 3 * (2 * k + 2) from by ring,
      show 8 * k ^ 2 + 23 * k + 15 = (8 * k ^ 2 + 19 * k + 11) + 2 * (2 * k + 2) from by ring]
  apply stepStar_trans (phaseP1 (2 * k + 2) 1 (8 * k ^ 2 + 19 * k + 11) 0)
  apply stepStar_trans (turnOE (8 * k ^ 2 + 19 * k + 11) (0 + 3 * (2 * k + 2)))
  rw [show (8 * k ^ 2 + 19 * k + 11) + 4 = 8 * k ^ 2 + 19 * k + 15 from by ring,
      show (0 + 3 * (2 * k + 2)) + 1 = 6 * k + 7 from by ring,
      show (4 : ℕ) = 3 + 1 from by ring]
  apply stepStar_trans (phaseP2 (6 * k + 7) (8 * k ^ 2 + 19 * k + 15) 3)
  rw [show (8 * k ^ 2 + 19 * k + 15) + 2 * (6 * k + 7) = 8 * (k + 1) ^ 2 + 15 * (k + 1) + 6 from by ring,
      show 3 + 1 + (6 * k + 7) = 6 * (k + 1) + 5 from by ring]
  have := phaseP3 (6 * (k + 1) + 5) 0 (8 * (k + 1) ^ 2 + 15 * (k + 1) + 6)
  rwa [show (0 : ℕ) + (6 * (k + 1) + 5) = 6 * (k + 1) + 5 from by ring] at this

/-- Canonical family: `(false, k)` are the `E` peaks, `(true, k)` the `O` peaks. -/
def Cf : Bool × ℕ → Q
  | (false, k) => (6 * k + 5, 8 * k ^ 2 + 15 * k + 6, 0, 0, 0)
  | (true, k)  => (6 * k + 7, 8 * k ^ 2 + 23 * k + 15, 0, 0, 0)

theorem hstep : ∀ i : Bool × ℕ, ∃ i', (Cf i) [fm]⊢⁺ Cf i' := by
  intro i
  obtain ⟨b, k⟩ := i
  cases b
  · exact ⟨(true, k), macroEO k⟩
  · exact ⟨(false, k + 1), macroOE k⟩

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ((5, 6, 0, 0, 0) : Q)) (by execute fm 10)
  exact progress_nonhalt_simple Cf (false, 0) hstep

end Sz23_694_unofficial_512
