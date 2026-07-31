import BBfLean.FM
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# sz23_694_unofficial #525: [7/30, 33/2, 16/35, 5/11, 4/3]

Vector representation:
```
-1 -1 -1  1  0
-1  1  0  0  1
 4  0 -1 -1  0
 0  0  1  0 -1
 2 -1  0  0  0
```

This Fractran program does NOT halt.

## Orbit structure

The reachable orbit runs through the canonical family `(0, b, 0, 0, e)` (registers
`a`, `c`, `d` empty). A one-dimensional analysis of `e` alone looks Collatz-like
(`e' ≈ (9/5) e` with residue-dependent rounding), but on the *two*-dimensional
family `(0, b, 0, 0, e)` the machine advances by a clean affine map dispatched on
`e mod 5`. Writing `e = 5k + j` and `b = 4k + w + 4`, every canonical state with
`b ≥ e + 4` steps to another canonical state whose `b'` and `e'` are affine in
`(k, w)`; the invariant `e ≥ 1 ∧ b ≥ e + 4` is preserved, so `e` grows without
bound (factor `≈ 9/5` per macro-step) and the machine never reaches a dead state.
This machine is the fraction-order (`b ↔ c`) mirror of #521; the priority flip
reorders the micro-steps inside each phase (`R3` now fires only once `a` drains to
zero), but the canonical macro table is identical.

## Proof structure

Each canonical macro-step `(0,b,0,0,e) ⊢⁺ (0,b',0,0,e')` decomposes into reusable
phases: **`dump`** (`R4` repeated) moves `e` into `c`; a single **`R5`** primes the
grind; **`grind`** (super-round `R1,R1,R3,R1,R1`) drains four units of `b` and five
of `c` per round; a short residue-specific **tail** (per `j = e mod 5`) reaches a
`d`-drain state; and **`drain`** (super-round `R4,R3,R2,R2,R2,R2`) empties `d` back
into `b` and `e`. `macro_j0…macro_j4` assemble these for each residue, `advance`
dispatches on `e mod 5`, and `progress_nonhalt` turns the covered transition table
into `¬halts`.

Author: Claude
Tokens used: 108291
-/

namespace Sz23_694_unofficial_525

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c+1, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d, e+1⟩
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a+4, b, c, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | _ => none

/-- Explicit `R4` step (generic over the symbolic accumulator `c`): with `a = d = 0`
and `e ≥ 1`, one `R4` fires, moving a unit of `e` into `c`. -/
theorem r4step (b c e : ℕ) : (⟨0, b, c, 0, e + 1⟩ : Q) [fm]⊢ ⟨0, b, c + 1, 0, e⟩ := by
  rcases c with _ | c <;> rfl

/-- `dump` (`R4` repeated): with `a = d = 0`, all of `e` moves into `c`. -/
theorem dump : ∀ e b, (⟨0, b, 0, 0, e⟩ : Q) [fm]⊢* ⟨0, b, e, 0, 0⟩ := by
  have gen : ∀ e b c, (⟨0, b, c, 0, e⟩ : Q) [fm]⊢* ⟨0, b, c + e, 0, 0⟩ := by
    intro e
    induction' e with e ih
    · intro b c; simp only [Nat.add_zero]; finish
    · intro b c
      apply stepStar_trans (step_stepStar (r4step b c e))
      apply stepStar_trans (ih b (c + 1))
      rw [show c + 1 + e = c + (e + 1) from by ring]; finish
  intro e b
  have h := gen e b 0
  rw [Nat.zero_add] at h
  exact h

/-- Explicit `R5` step (generic over the symbolic register `c`): with `a = d = e = 0`
and `b ≥ 1`, one `R5` fires. -/
theorem r5step (b c : ℕ) : (⟨0, b + 1, c, 0, 0⟩ : Q) [fm]⊢ ⟨2, b, c, 0, 0⟩ := by
  rcases c with _ | c <;> rfl

/-- `grind` super-round (`R1,R1,R3,R1,R1`): each round drains four units of `b` and
five units of `c` while raising `d` by three, keeping `a = 2`. -/
theorem grind : ∀ k t r d, (⟨2, 4 * k + t, 5 * k + r, d, 0⟩ : Q) [fm]⊢* ⟨2, t, r, d + 3 * k, 0⟩ := by
  intro k
  induction' k with k ih
  · intro t r d
    simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add]; finish
  · intro t r d
    rw [show 4 * (k + 1) + t = (4 * k + t) + 4 from by ring,
        show 5 * (k + 1) + r = (5 * k + r) + 5 from by ring]
    step fm; step fm; step fm; step fm; step fm
    apply stepStar_trans (ih t r (d + 3))
    rw [show d + 3 + 3 * k = d + 3 * (k + 1) from by ring]; finish

/-- `drain` super-round (`R4,R3,R2,R2,R2,R2`): each round empties one unit of `d`,
adding four to `b` and three to `e`. -/
theorem drain : ∀ D B E, (⟨0, B, 0, D, E + 1⟩ : Q) [fm]⊢* ⟨0, B + 4 * D, 0, 0, E + 1 + 3 * D⟩ := by
  intro D
  induction' D with D ih
  · intro B E
    simp only [Nat.mul_zero, Nat.add_zero]; finish
  · intro B E
    step fm; step fm; step fm; step fm; step fm; step fm
    apply stepStar_trans (ih (B + 4) (E + 3))
    rw [show B + 4 + 4 * D = B + 4 * (D + 1) from by ring,
        show E + 3 + 1 + 3 * D = E + 1 + 3 * (D + 1) from by ring]; finish

/-- Canonical advance for `e ≡ 0 (mod 5)`. -/
theorem macro_j0 (k w : ℕ) :
    (⟨0, 4 * k + w + 4, 0, 0, 5 * k⟩ : Q) [fm]⊢⁺ ⟨0, 12 * k + w + 5, 0, 0, 9 * k + 2⟩ := by
  apply stepStar_stepPlus_stepPlus (dump (5 * k) (4 * k + w + 4))
  apply step_stepStar_stepPlus (r5step (4 * k + w + 3) (5 * k))
  apply stepStar_trans (grind k (w + 3) 0 0)
  rw [show (0 : ℕ) + 3 * k = 3 * k from by ring]
  step fm; step fm
  apply stepStar_trans (drain (3 * k) (w + 5) 1)
  rw [show w + 5 + 4 * (3 * k) = 12 * k + w + 5 from by ring,
      show 1 + 1 + 3 * (3 * k) = 9 * k + 2 from by ring]; finish

/-- Canonical advance for `e ≡ 1 (mod 5)`. -/
theorem macro_j1 (k w : ℕ) :
    (⟨0, 4 * k + w + 4, 0, 0, 5 * k + 1⟩ : Q) [fm]⊢⁺ ⟨0, 12 * k + w + 7, 0, 0, 9 * k + 4⟩ := by
  apply stepStar_stepPlus_stepPlus (dump (5 * k + 1) (4 * k + w + 4))
  apply step_stepStar_stepPlus (r5step (4 * k + w + 3) (5 * k + 1))
  apply stepStar_trans (grind k (w + 3) 1 0)
  rw [show (0 : ℕ) + 3 * k = 3 * k from by ring]
  step fm; step fm
  apply stepStar_trans (drain (3 * k + 1) (w + 3) 0)
  rw [show w + 3 + 4 * (3 * k + 1) = 12 * k + w + 7 from by ring,
      show 0 + 1 + 3 * (3 * k + 1) = 9 * k + 4 from by ring]; finish

/-- Canonical advance for `e ≡ 2 (mod 5)`. -/
theorem macro_j2 (k w : ℕ) :
    (⟨0, 4 * k + w + 4, 0, 0, 5 * k + 2⟩ : Q) [fm]⊢⁺ ⟨0, 12 * k + w + 10, 0, 0, 9 * k + 8⟩ := by
  apply stepStar_stepPlus_stepPlus (dump (5 * k + 2) (4 * k + w + 4))
  apply step_stepStar_stepPlus (r5step (4 * k + w + 3) (5 * k + 2))
  apply stepStar_trans (grind k (w + 3) 2 0)
  rw [show (0 : ℕ) + 3 * k = 3 * k from by ring]
  step fm; step fm; step fm; step fm; step fm
  apply stepStar_trans (drain (3 * k + 2) (w + 2) 1)
  rw [show w + 2 + 4 * (3 * k + 2) = 12 * k + w + 10 from by ring,
      show 1 + 1 + 3 * (3 * k + 2) = 9 * k + 8 from by ring]; finish

/-- Canonical advance for `e ≡ 3 (mod 5)`. -/
theorem macro_j3 (k w : ℕ) :
    (⟨0, 4 * k + w + 4, 0, 0, 5 * k + 3⟩ : Q) [fm]⊢⁺ ⟨0, 12 * k + w + 9, 0, 0, 9 * k + 7⟩ := by
  apply stepStar_stepPlus_stepPlus (dump (5 * k + 3) (4 * k + w + 4))
  apply step_stepStar_stepPlus (r5step (4 * k + w + 3) (5 * k + 3))
  apply stepStar_trans (grind k (w + 3) 3 0)
  rw [show (0 : ℕ) + 3 * k = 3 * k from by ring]
  step fm; step fm; step fm; step fm; step fm; step fm; step fm
  apply stepStar_trans (drain (3 * k + 1) (w + 5) 3)
  rw [show w + 5 + 4 * (3 * k + 1) = 12 * k + w + 9 from by ring,
      show 3 + 1 + 3 * (3 * k + 1) = 9 * k + 7 from by ring]; finish

/-- Canonical advance for `e ≡ 4 (mod 5)`. -/
theorem macro_j4 (k w : ℕ) :
    (⟨0, 4 * k + w + 4, 0, 0, 5 * k + 4⟩ : Q) [fm]⊢⁺ ⟨0, 12 * k + w + 11, 0, 0, 9 * k + 9⟩ := by
  apply stepStar_stepPlus_stepPlus (dump (5 * k + 4) (4 * k + w + 4))
  apply step_stepStar_stepPlus (r5step (4 * k + w + 3) (5 * k + 4))
  apply stepStar_trans (grind k (w + 3) 4 0)
  rw [show (0 : ℕ) + 3 * k = 3 * k from by ring]
  step fm; step fm; step fm; step fm; step fm; step fm; step fm
  apply stepStar_trans (drain (3 * k + 2) (w + 3) 2)
  rw [show w + 3 + 4 * (3 * k + 2) = 12 * k + w + 11 from by ring,
      show 2 + 1 + 3 * (3 * k + 2) = 9 * k + 9 from by ring]; finish

/-- Every canonical state `(0,b,0,0,e)` with `e ≥ 1`, `b ≥ e + 4` advances to
another such canonical state. -/
theorem advance (B E : ℕ) (hE : 1 ≤ E) (hB : E + 4 ≤ B) :
    ∃ B' E', 1 ≤ E' ∧ E' + 4 ≤ B' ∧ (⟨0, B, 0, 0, E⟩ : Q) [fm]⊢⁺ ⟨0, B', 0, 0, E'⟩ := by
  obtain ⟨k, j, hj, rfl⟩ : ∃ k j, j < 5 ∧ E = 5 * k + j :=
    ⟨E / 5, E % 5, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod E 5).symm⟩
  obtain ⟨w, rfl⟩ : ∃ w, B = 4 * k + w + 4 := ⟨B - 4 * k - 4, by omega⟩
  interval_cases j
  · exact ⟨12 * k + w + 5, 9 * k + 2, by omega, by omega, macro_j0 k w⟩
  · exact ⟨12 * k + w + 7, 9 * k + 4, by omega, by omega, macro_j1 k w⟩
  · exact ⟨12 * k + w + 10, 9 * k + 8, by omega, by omega, macro_j2 k w⟩
  · exact ⟨12 * k + w + 9, 9 * k + 7, by omega, by omega, macro_j3 k w⟩
  · exact ⟨12 * k + w + 11, 9 * k + 9, by omega, by omega, macro_j4 k w⟩

/-- Opening: `c₀` reaches the first canonical state `(0,26,0,0,18)`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 26, 0, 0, 18⟩ : Q) := by
  execute fm 87

/-- The machine does not halt. -/
theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts bootstrap
  apply progress_nonhalt (fun q => ∃ B E, 1 ≤ E ∧ E + 4 ≤ B ∧ q = (⟨0, B, 0, 0, E⟩ : Q))
  · rintro q ⟨B, E, hE, hB, rfl⟩
    obtain ⟨B', E', hE', hB', htr⟩ := advance B E hE hB
    exact ⟨⟨0, B', 0, 0, E'⟩, ⟨B', E', hE', hB', rfl⟩, htr⟩
  · exact ⟨26, 18, by norm_num, by norm_num, rfl⟩

end Sz23_694_unofficial_525
