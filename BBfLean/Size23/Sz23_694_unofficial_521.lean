import BBfLean.FM
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# sz23_694_unofficial #521: [7/30, 16/21, 55/2, 3/11, 4/5]

Vector representation:
```
-1 -1 -1  1  0
 4 -1  0 -1  0
-1  0  1  0  1
 0  1  0  0 -1
 2  0 -1  0  0
```

This Fractran program does NOT halt.

## Orbit structure

The reachable orbit runs through the canonical family `(0, 0, c, 0, e)` (registers
`a`, `b`, `d` empty). A one-dimensional analysis of `e` alone looks Collatz-like
(`e' ≈ (9/5) e` with residue-dependent rounding), but on the *two*-dimensional
family `(0, 0, c, 0, e)` the machine advances by a clean affine map dispatched on
`e mod 5`. Writing `e = 5k + j` and `c = 4k + w + 4`, every canonical state with
`c ≥ e + 4` steps to another canonical state whose `c'` and `e'` are affine in
`(k, w)`; the invariant `e ≥ 1 ∧ c ≥ e + 4` is preserved, so `e` grows without
bound (factor `≈ 9/5` per macro-step) and the machine never reaches a dead state.

## Proof structure

Each canonical macro-step `(0,0,c,0,e) ⊢⁺ (0,0,c',0,e')` decomposes into reusable
phases: **`dump`** (`R4` repeated) moves `e` into `b`; a single **`R5`** primes the
grind; **`grind`** (super-round `R1,R1,R2,R1,R1`) drains five units of `b` per
round; a short residue-specific **tail** (per `j = e mod 5`) reaches a `d`-drain
state; and **`drain`** (super-round `R4,R2,R3,R3,R3,R3`) empties `d` back into `c`
and `e`. `macro_j0…macro_j4` assemble these for each residue, `advance` dispatches
on `e mod 5`, and `progress_nonhalt` turns the covered transition table into
`¬halts`.

Author: Claude
Tokens used: 189750
-/

namespace Sz23_694_unofficial_521

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c+1, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b+1, c, d+1, e⟩ => some ⟨a+4, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+1, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | _ => none

/-- `dump` (`R4` repeated): with `a = d = 0`, all of `e` moves into `b`. -/
theorem dump : ∀ e c, (⟨0, 0, c, 0, e⟩ : Q) [fm]⊢* ⟨0, e, c, 0, 0⟩ := by
  have gen : ∀ e b c, (⟨0, b, c, 0, e⟩ : Q) [fm]⊢* ⟨0, b + e, c, 0, 0⟩ := by
    intro e
    induction' e with e ih
    · intro b c; simp only [Nat.add_zero]; finish
    · intro b c
      step fm
      apply stepStar_trans (ih (b + 1) c)
      rw [show b + 1 + e = b + (e + 1) from by ring]; finish
  intro e c
  have h := gen e 0 c
  rw [Nat.zero_add] at h
  exact h

/-- Explicit `R5` step (generic over `b`, which the match compiler cannot reduce
symbolically): with `a = d = e = 0` and `c ≥ 1`, one `R5` fires. -/
theorem r5step (b c : ℕ) : (⟨0, b, c + 1, 0, 0⟩ : Q) [fm]⊢ ⟨2, b, c, 0, 0⟩ := by
  rcases b with _ | b <;> rfl

/-- `grind` super-round (`R1,R1,R2,R1,R1`): each round drains five units of `b` and
four units of `c` while raising `d` by three. -/
theorem grind : ∀ k t c d, (⟨2, 5 * k + t, c + 4 * k, d, 0⟩ : Q) [fm]⊢* ⟨2, t, c, d + 3 * k, 0⟩ := by
  intro k
  induction' k with k ih
  · intro t c d
    simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add]; finish
  · intro t c d
    rw [show 5 * (k + 1) + t = (5 * k + t) + 5 from by ring,
        show c + 4 * (k + 1) = (c + 4 * k) + 4 from by ring]
    step fm; step fm; step fm; step fm; step fm
    apply stepStar_trans (ih t c (d + 3))
    rw [show d + 3 + 3 * k = d + 3 * (k + 1) from by ring]; finish

/-- `drain` super-round (`R4,R2,R3,R3,R3,R3`): each round empties one unit of `d`,
adding four to `c` and three to `e`. -/
theorem drain : ∀ D C E, (⟨0, 0, C, D, E + 1⟩ : Q) [fm]⊢* ⟨0, 0, C + 4 * D, 0, E + 1 + 3 * D⟩ := by
  intro D
  induction' D with D ih
  · intro C E
    simp only [Nat.mul_zero, Nat.add_zero]; finish
  · intro C E
    step fm; step fm; step fm; step fm; step fm; step fm
    apply stepStar_trans (ih (C + 4) (E + 3))
    rw [show C + 4 + 4 * D = C + 4 * (D + 1) from by ring,
        show E + 3 + 1 + 3 * D = E + 1 + 3 * (D + 1) from by ring]; finish

/-- Canonical advance for `e ≡ 0 (mod 5)`. -/
theorem macro_j0 (k w : ℕ) :
    (⟨0, 0, 4 * k + w + 4, 0, 5 * k⟩ : Q) [fm]⊢⁺ ⟨0, 0, 12 * k + w + 5, 0, 9 * k + 2⟩ := by
  apply stepStar_stepPlus_stepPlus (dump (5 * k) (4 * k + w + 4))
  apply step_stepStar_stepPlus (r5step (5 * k) (4 * k + w + 3))
  rw [show 4 * k + w + 3 = (w + 3) + 4 * k from by ring]
  apply stepStar_trans (grind k 0 (w + 3) 0)
  rw [show (0 : ℕ) + 3 * k = 3 * k from by ring]
  step fm; step fm
  apply stepStar_trans (drain (3 * k) (w + 5) 1)
  rw [show w + 5 + 4 * (3 * k) = 12 * k + w + 5 from by ring,
      show 1 + 1 + 3 * (3 * k) = 9 * k + 2 from by ring]; finish

/-- Canonical advance for `e ≡ 1 (mod 5)`. -/
theorem macro_j1 (k w : ℕ) :
    (⟨0, 0, 4 * k + w + 4, 0, 5 * k + 1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 12 * k + w + 7, 0, 9 * k + 4⟩ := by
  apply stepStar_stepPlus_stepPlus (dump (5 * k + 1) (4 * k + w + 4))
  apply step_stepStar_stepPlus (r5step (5 * k + 1) (4 * k + w + 3))
  rw [show 4 * k + w + 3 = (w + 3) + 4 * k from by ring]
  apply stepStar_trans (grind k 1 (w + 3) 0)
  rw [show (0 : ℕ) + 3 * k = 3 * k from by ring]
  step fm; step fm
  apply stepStar_trans (drain (3 * k + 1) (w + 3) 0)
  rw [show w + 3 + 4 * (3 * k + 1) = 12 * k + w + 7 from by ring,
      show 0 + 1 + 3 * (3 * k + 1) = 9 * k + 4 from by ring]; finish

/-- Canonical advance for `e ≡ 2 (mod 5)`. -/
theorem macro_j2 (k w : ℕ) :
    (⟨0, 0, 4 * k + w + 4, 0, 5 * k + 2⟩ : Q) [fm]⊢⁺ ⟨0, 0, 12 * k + w + 10, 0, 9 * k + 8⟩ := by
  apply stepStar_stepPlus_stepPlus (dump (5 * k + 2) (4 * k + w + 4))
  apply step_stepStar_stepPlus (r5step (5 * k + 2) (4 * k + w + 3))
  rw [show 4 * k + w + 3 = (w + 3) + 4 * k from by ring]
  apply stepStar_trans (grind k 2 (w + 3) 0)
  rw [show (0 : ℕ) + 3 * k = 3 * k from by ring]
  step fm; step fm; step fm; step fm; step fm
  apply stepStar_trans (drain (3 * k + 2) (w + 2) 1)
  rw [show w + 2 + 4 * (3 * k + 2) = 12 * k + w + 10 from by ring,
      show 1 + 1 + 3 * (3 * k + 2) = 9 * k + 8 from by ring]; finish

/-- Canonical advance for `e ≡ 3 (mod 5)`. -/
theorem macro_j3 (k w : ℕ) :
    (⟨0, 0, 4 * k + w + 4, 0, 5 * k + 3⟩ : Q) [fm]⊢⁺ ⟨0, 0, 12 * k + w + 9, 0, 9 * k + 7⟩ := by
  apply stepStar_stepPlus_stepPlus (dump (5 * k + 3) (4 * k + w + 4))
  apply step_stepStar_stepPlus (r5step (5 * k + 3) (4 * k + w + 3))
  rw [show 4 * k + w + 3 = (w + 3) + 4 * k from by ring]
  apply stepStar_trans (grind k 3 (w + 3) 0)
  rw [show (0 : ℕ) + 3 * k = 3 * k from by ring]
  step fm; step fm; step fm; step fm; step fm; step fm; step fm
  apply stepStar_trans (drain (3 * k + 1) (w + 5) 3)
  rw [show w + 5 + 4 * (3 * k + 1) = 12 * k + w + 9 from by ring,
      show 3 + 1 + 3 * (3 * k + 1) = 9 * k + 7 from by ring]; finish

/-- Canonical advance for `e ≡ 4 (mod 5)`. -/
theorem macro_j4 (k w : ℕ) :
    (⟨0, 0, 4 * k + w + 4, 0, 5 * k + 4⟩ : Q) [fm]⊢⁺ ⟨0, 0, 12 * k + w + 11, 0, 9 * k + 9⟩ := by
  apply stepStar_stepPlus_stepPlus (dump (5 * k + 4) (4 * k + w + 4))
  apply step_stepStar_stepPlus (r5step (5 * k + 4) (4 * k + w + 3))
  rw [show 4 * k + w + 3 = (w + 3) + 4 * k from by ring]
  apply stepStar_trans (grind k 4 (w + 3) 0)
  rw [show (0 : ℕ) + 3 * k = 3 * k from by ring]
  step fm; step fm; step fm; step fm; step fm; step fm; step fm
  apply stepStar_trans (drain (3 * k + 2) (w + 3) 2)
  rw [show w + 3 + 4 * (3 * k + 2) = 12 * k + w + 11 from by ring,
      show 2 + 1 + 3 * (3 * k + 2) = 9 * k + 9 from by ring]; finish

/-- Every canonical state `(0,0,c,0,e)` with `e ≥ 1`, `c ≥ e + 4` advances to
another such canonical state. -/
theorem advance (C E : ℕ) (hE : 1 ≤ E) (hC : E + 4 ≤ C) :
    ∃ C' E', 1 ≤ E' ∧ E' + 4 ≤ C' ∧ (⟨0, 0, C, 0, E⟩ : Q) [fm]⊢⁺ ⟨0, 0, C', 0, E'⟩ := by
  obtain ⟨k, j, hj, rfl⟩ : ∃ k j, j < 5 ∧ E = 5 * k + j :=
    ⟨E / 5, E % 5, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod E 5).symm⟩
  obtain ⟨w, rfl⟩ : ∃ w, C = 4 * k + w + 4 := ⟨C - 4 * k - 4, by omega⟩
  interval_cases j
  · exact ⟨12 * k + w + 5, 9 * k + 2, by omega, by omega, macro_j0 k w⟩
  · exact ⟨12 * k + w + 7, 9 * k + 4, by omega, by omega, macro_j1 k w⟩
  · exact ⟨12 * k + w + 10, 9 * k + 8, by omega, by omega, macro_j2 k w⟩
  · exact ⟨12 * k + w + 9, 9 * k + 7, by omega, by omega, macro_j3 k w⟩
  · exact ⟨12 * k + w + 11, 9 * k + 9, by omega, by omega, macro_j4 k w⟩

/-- Opening: `c₀` reaches the first canonical state `(0,0,26,0,18)`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 26, 0, 18⟩ : Q) := by
  execute fm 87

/-- The machine does not halt. -/
theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts bootstrap
  apply progress_nonhalt (fun q => ∃ C E, 1 ≤ E ∧ E + 4 ≤ C ∧ q = (⟨0, 0, C, 0, E⟩ : Q))
  · rintro q ⟨C, E, hE, hC, rfl⟩
    obtain ⟨C', E', hE', hC', htr⟩ := advance C E hE hC
    exact ⟨⟨0, 0, C', 0, E'⟩, ⟨C', E', hE', hC', rfl⟩, htr⟩
  · exact ⟨26, 18, by norm_num, by norm_num, rfl⟩

end Sz23_694_unofficial_521
