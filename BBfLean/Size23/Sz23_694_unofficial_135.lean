import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #135: [11/105, 20/3, 3/22, 7/2, 99/7]

Vector representation:
```
 0 -1 -1 -1  1
 2 -1  1  0  0
-1  1  0  0 -1
-1  0  0  1  0
 0  2  0 -1  1
```

This Fractran program doesn't halt. The orbit is a clean deterministic escalator: it
returns infinitely often to "peak" states `(a, 0, c, 0, 0)`, where `a` grows linearly
and `c` grows quadratically. Each peak first transfers `a` into register `d` (rule R4),
then drains `(c, d)` by `(2, 3)` per round via the interleaved super-round `R5,R1,R1`
(this preserves `3c - 2d`), and finally rebuilds a larger peak through the clean
`R3,R2` alternation. Parameterizing the peaks by a pair index `m` (with a `Bool`
selecting the two half-period forms) makes the recurrence autonomous, so a single pair
of canonical→canonical macros proves non-halting.

Author: Claude (Opus 4.8)
Tokens used: 106747
-/

namespace Sz23_694_unofficial_135

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d+1, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+2, b, c+1, d, e⟩
  | ⟨a+1, b, c, d, e+1⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+2, c, d, e+1⟩
  | _ => none

/-- Phase A: transfer `a` into `d` via rule R4. -/
theorem phaseA : ∀ a c d, ((a, 0, c, d, 0) : Q) [fm]⊢* (0, 0, c, d + a, 0) := by
  intro a
  induction' a with a ih <;> intro c d
  · finish
  · step fm
    rw [show d + (a + 1) = (d + 1) + a from by ring]
    exact ih c (d + 1)

/-- Phase B (drain): the super-round `R5,R1,R1` removes `(2,3)` from `(c,d)` per round. -/
theorem drain : ∀ r c d e, ((0, 0, c + 2 * r, d + 3 * r, e) : Q) [fm]⊢* (0, 0, c, d, e + 3 * r) := by
  intro r
  induction' r with r ih <;> intro c d e
  · finish
  · rw [show c + 2 * (r + 1) = (c + 2 * r) + 2 from by ring,
        show d + 3 * (r + 1) = (d + 3 * r) + 3 from by ring,
        show e + 3 * (r + 1) = (e + 3) + 3 * r from by ring]
    step fm; step fm; step fm
    exact ih c d (e + 3)

/-- Phase B tail when the drain stops with `d = 2`. -/
theorem tail2 : ∀ c e, ((0, 0, c + 1, 2, e) : Q) [fm]⊢* (0, 1, c, 0, e + 2) := by
  intro c e; step fm; step fm; finish

/-- Phase B tail when the drain stops with `d = 1`. -/
theorem tail1 : ∀ c e, ((0, 0, c, 1, e) : Q) [fm]⊢* (0, 2, c, 0, e + 1) := by
  intro c e; step fm; finish

/-- Phase D: flush a single `b` via rule R2. -/
theorem phaseD1 : ∀ c e, ((0, 1, c, 0, e) : Q) [fm]⊢* (2, 0, c + 1, 0, e) := by
  intro c e; step fm; finish

/-- Phase D: flush two `b`'s via rule R2. -/
theorem phaseD2 : ∀ c e, ((0, 2, c, 0, e) : Q) [fm]⊢* (4, 0, c + 2, 0, e) := by
  intro c e; step fm; step fm; finish

/-- Phase C: the `R3,R2` alternation rebuilds the peak. -/
theorem phaseC : ∀ e a c, ((a + 1, 0, c, 0, e) : Q) [fm]⊢* (a + 1 + e, 0, c + e, 0, 0) := by
  intro e
  induction' e with e ih <;> intro a c
  · finish
  · step fm; step fm
    rw [show a + 1 + (e + 1) = (a + 1) + 1 + e from by ring,
        show c + (e + 1) = (c + 1) + e from by ring]
    exact ih (a + 1) (c + 1)

/-- Macro over the first half-period: `E m ⊢⁺ O m`. -/
theorem macroEO (m : ℕ) :
    ((6 * m + 5, 0, 2 * m ^ 2 + 6 * m + 3, 0, 0) : Q) [fm]⊢⁺
      (6 * m + 7, 0, 2 * m ^ 2 + 8 * m + 6, 0, 0) := by
  refine stepStar_stepPlus ?_ (by intro h; simp only [Prod.mk.injEq] at h; omega)
  apply stepStar_trans (phaseA (6 * m + 5) (2 * m ^ 2 + 6 * m + 3) 0)
  simp only [Nat.zero_add]
  rw [show 2 * m ^ 2 + 6 * m + 3 = (2 * m ^ 2 + 2 * m + 1) + 2 * (2 * m + 1) from by ring,
      show 6 * m + 5 = 2 + 3 * (2 * m + 1) from by ring]
  apply stepStar_trans (drain (2 * m + 1) (2 * m ^ 2 + 2 * m + 1) 2 0)
  simp only [Nat.zero_add]
  apply stepStar_trans (tail2 (2 * m ^ 2 + 2 * m) (3 * (2 * m + 1)))
  apply stepStar_trans (phaseD1 (2 * m ^ 2 + 2 * m) (3 * (2 * m + 1) + 2))
  rw [show 6 * m + 7 = 1 + 1 + (3 * (2 * m + 1) + 2) from by ring,
      show 2 * m ^ 2 + 8 * m + 6
        = ((2 * m ^ 2 + 2 * m) + 1) + (3 * (2 * m + 1) + 2) from by ring]
  exact phaseC (3 * (2 * m + 1) + 2) 1 ((2 * m ^ 2 + 2 * m) + 1)

/-- Macro over the second half-period: `O m ⊢⁺ E (m+1)`. -/
theorem macroOE (m : ℕ) :
    ((6 * m + 7, 0, 2 * m ^ 2 + 8 * m + 6, 0, 0) : Q) [fm]⊢⁺
      (6 * (m + 1) + 5, 0, 2 * (m + 1) ^ 2 + 6 * (m + 1) + 3, 0, 0) := by
  refine stepStar_stepPlus ?_ (by intro h; simp only [Prod.mk.injEq] at h; omega)
  apply stepStar_trans (phaseA (6 * m + 7) (2 * m ^ 2 + 8 * m + 6) 0)
  simp only [Nat.zero_add]
  rw [show 2 * m ^ 2 + 8 * m + 6 = (2 * m ^ 2 + 4 * m + 2) + 2 * (2 * m + 2) from by ring,
      show 6 * m + 7 = 1 + 3 * (2 * m + 2) from by ring]
  apply stepStar_trans (drain (2 * m + 2) (2 * m ^ 2 + 4 * m + 2) 1 0)
  simp only [Nat.zero_add]
  apply stepStar_trans (tail1 (2 * m ^ 2 + 4 * m + 2) (3 * (2 * m + 2)))
  apply stepStar_trans (phaseD2 (2 * m ^ 2 + 4 * m + 2) (3 * (2 * m + 2) + 1))
  rw [show 6 * (m + 1) + 5 = 3 + 1 + (3 * (2 * m + 2) + 1) from by ring,
      show 2 * (m + 1) ^ 2 + 6 * (m + 1) + 3
        = ((2 * m ^ 2 + 4 * m + 2) + 2) + (3 * (2 * m + 2) + 1) from by ring]
  exact phaseC (3 * (2 * m + 2) + 1) 3 ((2 * m ^ 2 + 4 * m + 2) + 2)

/-- Canonical family: `(false, m)` are the `E` peaks, `(true, m)` the `O` peaks. -/
def Cf : Bool × ℕ → Q
  | (false, m) => (6 * m + 5, 0, 2 * m ^ 2 + 6 * m + 3, 0, 0)
  | (true, m)  => (6 * m + 7, 0, 2 * m ^ 2 + 8 * m + 6, 0, 0)

theorem hstep : ∀ i : Bool × ℕ, ∃ i', (Cf i) [fm]⊢⁺ Cf i' := by
  intro i
  obtain ⟨b, m⟩ := i
  cases b
  · exact ⟨(true, m), macroEO m⟩
  · exact ⟨(false, m + 1), macroOE m⟩

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ((5, 0, 3, 0, 0) : Q)) (by execute fm 6)
  exact progress_nonhalt_simple Cf (false, 0) hstep
