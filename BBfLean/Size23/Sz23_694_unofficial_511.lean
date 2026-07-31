import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #511: [7/30, 1089/2, 2/77, 5/11, 28/5]

Vector representation:
```
-1 -1 -1  1  0
-1  2  0  0  2
 1  0  0 -1 -1
 0  0  1  0 -1
 2  0 -1  1  0
```

This Fractran program doesn't halt. The orbit is a clean deterministic escalator that
returns infinitely often to "peak" states `(0, b, c, 0, 0)`, where `b` grows
quadratically and `c` grows linearly (alternating `c ≡ 2` and `c ≡ 1 (mod 3)`). From a
peak the machine drains `c` in super-rounds `R5,R1,R1` (each removing `3` from `c` and
`2` from `b` while adding `3` to `d`), runs a short residue tail (`R5,R1,R2` when the
drain stops at `c=2`, `R5,R2,R2` when it stops at `c=1`) that empties `c` and seeds `e`,
then drains `d` by the `R3,R2` alternation (each round moving one unit of `d` into `b`
and `e`), and finally rebuilds a larger `c` from `e` via the `R4` chain. Parameterizing
the peaks by a pair index `m` with a `Bool` selecting the two half-period residue forms
makes the recurrence autonomous, so a single pair of canonical→canonical macros proves
non-halting.

Author: Claude (Opus 4.8)
Tokens used: 67113
-/

namespace Sz23_694_unofficial_511

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c+1, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+2, c, d, e+2⟩
  | ⟨a, b, c, d+1, e+1⟩ => some ⟨a+1, b, c, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+2, b, c, d+1, e⟩
  | _ => none

/-- Drain: the super-round `R5,R1,R1` removes `(2,3)` from `(b,c)` per round,
adding `3` to `d`. -/
theorem drain : ∀ k b c d, ((0, b + 2 * k, c + 3 * k, d, 0) : Q) [fm]⊢* (0, b, c, d + 3 * k, 0) := by
  intro k
  induction' k with k ih <;> intro b c d
  · finish
  · rw [show b + 2 * (k + 1) = (b + 2 * k) + 2 from by ring,
        show c + 3 * (k + 1) = (c + 3 * k) + 3 from by ring,
        show d + 3 * (k + 1) = (d + 3) + 3 * k from by ring]
    step fm; step fm; step fm
    exact ih b c (d + 3)

/-- Tail when the drain stops with `c = 2`: `R5,R1,R2`. -/
theorem tail2 : ∀ b d, ((0, b + 1, 2, d, 0) : Q) [fm]⊢* (0, b + 2, 0, d + 2, 2) := by
  intro b d; step fm; step fm; step fm; finish

/-- Tail when the drain stops with `c = 1`: `R5,R2,R2`. -/
theorem tail1 : ∀ b d, ((0, b, 1, d, 0) : Q) [fm]⊢* (0, b + 4, 0, d + 1, 4) := by
  intro b d; step fm; step fm; step fm; finish

/-- The `R3,R2` alternation moves one unit of `d` into `b` and `e` per round. -/
theorem altRound : ∀ d b e, ((0, b, 0, d, e + 1) : Q) [fm]⊢* (0, b + 2 * d, 0, 0, e + 1 + d) := by
  intro d
  induction' d with d ih <;> intro b e
  · finish
  · step fm; step fm
    rw [show b + 2 * (d + 1) = (b + 2) + 2 * d from by ring,
        show e + 1 + (d + 1) = (e + 1) + 1 + d from by ring]
    exact ih (b + 2) (e + 1)

/-- The `R4` chain rebuilds `c` from `e`. -/
theorem phaseR4 : ∀ e c b, ((0, b, c, 0, e) : Q) [fm]⊢* (0, b, c + e, 0, 0) := by
  intro e
  induction' e with e ih <;> intro c b
  · finish
  · step fm
    rw [show c + (e + 1) = (c + 1) + e from by ring]
    exact ih (c + 1) b

/-- Canonical family: `(false, m)` are the `c ≡ 2 (mod 3)` peaks, `(true, m)` the
`c ≡ 1 (mod 3)` peaks. -/
def Cf : Bool × ℕ → Q
  | (false, m) => (0, 8 * m ^ 2 + 7 * m + 2, 6 * m + 2, 0, 0)
  | (true, m)  => (0, 8 * m ^ 2 + 15 * m + 7, 6 * m + 4, 0, 0)

/-- Macro over the first half-period: `false m ⊢⁺ true m`. -/
theorem macroFalse (m : ℕ) :
    ((0, 8 * m ^ 2 + 7 * m + 2, 6 * m + 2, 0, 0) : Q) [fm]⊢⁺
      (0, 8 * m ^ 2 + 15 * m + 7, 6 * m + 4, 0, 0) := by
  refine stepStar_stepPlus ?_ (by intro h; simp only [Prod.mk.injEq] at h; omega)
  rw [show 8 * m ^ 2 + 7 * m + 2 = (8 * m ^ 2 + 3 * m + 2) + 2 * (2 * m) from by ring,
      show 6 * m + 2 = 2 + 3 * (2 * m) from by ring]
  apply stepStar_trans (drain (2 * m) (8 * m ^ 2 + 3 * m + 2) 2 0)
  simp only [Nat.zero_add]
  rw [show 8 * m ^ 2 + 3 * m + 2 = (8 * m ^ 2 + 3 * m + 1) + 1 from by ring,
      show (3 : ℕ) * (2 * m) = 6 * m from by ring]
  apply stepStar_trans (tail2 (8 * m ^ 2 + 3 * m + 1) (6 * m))
  rw [show (8 * m ^ 2 + 3 * m + 1) + 2 = (8 * m ^ 2 + 3 * m + 3) from by ring,
      show 6 * m + 2 = (6 * m + 2) from by ring]
  apply stepStar_trans (altRound (6 * m + 2) (8 * m ^ 2 + 3 * m + 3) 1)
  rw [show (8 * m ^ 2 + 3 * m + 3) + 2 * (6 * m + 2) = 8 * m ^ 2 + 15 * m + 7 from by ring,
      show 1 + 1 + (6 * m + 2) = 6 * m + 4 from by ring]
  have := phaseR4 (6 * m + 4) 0 (8 * m ^ 2 + 15 * m + 7)
  simpa using this

/-- Macro over the second half-period: `true m ⊢⁺ false (m+1)`. -/
theorem macroTrue (m : ℕ) :
    ((0, 8 * m ^ 2 + 15 * m + 7, 6 * m + 4, 0, 0) : Q) [fm]⊢⁺
      (0, 8 * (m + 1) ^ 2 + 7 * (m + 1) + 2, 6 * (m + 1) + 2, 0, 0) := by
  refine stepStar_stepPlus ?_ (by intro h; simp only [Prod.mk.injEq] at h; omega)
  rw [show 8 * m ^ 2 + 15 * m + 7 = (8 * m ^ 2 + 11 * m + 5) + 2 * (2 * m + 1) from by ring,
      show 6 * m + 4 = 1 + 3 * (2 * m + 1) from by ring]
  apply stepStar_trans (drain (2 * m + 1) (8 * m ^ 2 + 11 * m + 5) 1 0)
  simp only [Nat.zero_add]
  rw [show (3 : ℕ) * (2 * m + 1) = 6 * m + 3 from by ring]
  apply stepStar_trans (tail1 (8 * m ^ 2 + 11 * m + 5) (6 * m + 3))
  rw [show (8 * m ^ 2 + 11 * m + 5) + 4 = (8 * m ^ 2 + 11 * m + 9) from by ring,
      show 6 * m + 3 + 1 = 6 * m + 4 from by ring]
  apply stepStar_trans (altRound (6 * m + 4) (8 * m ^ 2 + 11 * m + 9) 3)
  rw [show (8 * m ^ 2 + 11 * m + 9) + 2 * (6 * m + 4) = 8 * (m + 1) ^ 2 + 7 * (m + 1) + 2 from by ring,
      show 3 + 1 + (6 * m + 4) = 6 * (m + 1) + 2 from by ring]
  have := phaseR4 (6 * (m + 1) + 2) 0 (8 * (m + 1) ^ 2 + 7 * (m + 1) + 2)
  simpa using this

theorem hstep : ∀ i : Bool × ℕ, ∃ i', (Cf i) [fm]⊢⁺ Cf i' := by
  intro i
  obtain ⟨b, m⟩ := i
  cases b
  · exact ⟨(true, m), macroFalse m⟩
  · exact ⟨(false, m + 1), macroTrue m⟩

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ((0, 2, 2, 0, 0) : Q)) (by execute fm 3)
  exact progress_nonhalt_simple Cf (false, 0) hstep
