import Mathlib.Data.ENat.Basic
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Rat.Defs

/-!
# Fractran busy beaver: basic definitions

A *Fractran program* is a list of positive rational numbers ("fractions").
The machine starts in state `2`. At each step it applies the first fraction
`q` in the list such that `currentState * q` is a natural number, replacing
the state by that product; if no fraction applies, the machine has halted.

For a fraction `q = a / b` in lowest terms, `currentState * q` is a natural
number iff `b ∣ currentState` (see `den_dvd_iff_exists` in
`AI.Fractran.Lemmas`), so the step function is defined directly in terms of
divisibility by denominators.

The *primes used* by a program is the sum, over all its fractions, of the
total number of prime factors (with multiplicity) of the numerator plus the
denominator — i.e. `Ω(num) + Ω(den)` summed over the list.

`BBFractran p f` is the supremum (in `ℕ∞`) of the runtimes of halting
programs with `p` primes used and `f` fractions, matching the entries of
the Fractran champions table.

This file contains only definitions; lemmas are in `AI.Fractran.Lemmas`.
-/

namespace Fractran

/-- The total number of prime factors of `n`, counted with multiplicity (`Ω n`). -/
def omega (n : ℕ) : ℕ :=
  n.factorization.sum fun _ e => e

/-- The number of primes used by a list of fractions:
`Ω(num) + Ω(den)`, summed over all fractions in the list. -/
def primesUsed (prog : List ℚ) : ℕ :=
  (prog.map fun q => omega q.num.natAbs + omega q.den).sum

/-- One Fractran step: apply the first fraction whose denominator divides
the current state `s`, replacing `s` by `s * num / den`. -/
def step (prog : List ℚ) (s : ℕ) : Option ℕ :=
  (prog.find? fun q => decide (q.den ∣ s)).map fun q => s * q.num.natAbs / q.den

/-- Run a program for `n` steps (with `n` as fuel), starting from state `s`. -/
def run (prog : List ℚ) : ℕ → ℕ → Option ℕ
  | 0, s => some s
  | n + 1, s => (step prog s).bind (run prog n)

/-- `HaltsIn prog n` means: starting from state `2`, the program halts
after exactly `n` steps. -/
def HaltsIn (prog : List ℚ) (n : ℕ) : Prop :=
  ∃ t, run prog n 2 = some t ∧ step prog t = none

/-- `Attains p f n` means some halting program with `p` primes used and
`f` fractions halts in exactly `n` steps (starting from state `2`). -/
def Attains (p f n : ℕ) : Prop :=
  ∃ prog : List ℚ, prog.length = f ∧ primesUsed prog = p ∧
    (∀ q ∈ prog, 0 < q) ∧ HaltsIn prog n

/-- The Fractran busy-beaver value for programs with `p` primes used and
`f` fractions: the supremum, in `ℕ∞`, of the runtimes of halting programs. -/
noncomputable def BBFractran (p f : ℕ) : ℕ∞ :=
  ⨆ n, ⨆ _ : Attains p f n, (n : ℕ∞)

end Fractran
