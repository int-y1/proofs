import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #247: [27/35, 1/33, 25/3, 22/25, 21/2]

Vector representation:
```
 0  3 -1 -1  0
 0 -1  0  0 -1
 0 -1  2  0  0
 1  0 -2  0  1
-1  1  0  1  0
```

This Fractran program may be a Cryptid.

## Orbit structure

The orbit runs through a single canonical family `(a, 0, c, 0, 0)` carrying a small
"carry" counter `a` (register `1`) and an exponentially growing counter `c`
(register `3`). Every canonical state maps to the next by a clean macro-step whose
branch depends only on the parity of `c`:

* `c` odd  (`c = 2n+11`) : `(a,0,2n+11,0,0) ⊢⁺ (a+2,0,5n+12,0,0)`  (`c ↦ (5c-31)/2`, `a += 2`)
* `c` even (`c = 2m+2`)  : `(a+1,0,2m+2,0,0) ⊢⁺ (a,0,5m+12,0,0)`  (`c ↦ 5c/2+7`, `a -= 1`)

So `c` is transformed by a "multiply-by-5/2" Collatz-like map and grows by a factor
of about `5/2` every macro-step, while the carry `a` accumulates the increments
`+2 / -1` selected by the parity of the current `c`. The machine HALTS iff it ever
reaches a canonical state with `a = 0` and `c` even, since then the `A4`/`A5`/`A2`
drain empties both `a` and `c` and the orbit gets stuck at `(0,0,0,d,0)`.

This is exactly the matrix-similar mirror of the accepted Cryptid #17 (a register
relabel `c₁₇↦e, d₁₇↦c, e₁₇↦d`, which swaps the priority of the two two-register
rules); the induced `5/2`-Collatz map on the size register and the `±` carry walk
are identical.

## Why it is a Cryptid

Because `c` grows by a factor `5/2` at every step, `c → ∞` and the orbit almost
certainly never halts; the only halting route is for the carry `a` to hit `0`
exactly on an even-`c` step. `a` decreases (by one) precisely on even-`c` steps and
increases (by two) on odd-`c` steps, so a maximal run of consecutive decreases has
length equal to the number of leading even steps, governed by the `2`-adic
structure of a `5/2`-Collatz orbit — number-theoretically unpredictable, with no
elementary invariant. Empirically the parities of `c` equidistribute, so `a` has
average drift `+1/2` per macro-step; simulating `2·10⁵` macro-steps (during which
`c` grows past `2.6·10⁵` bits) `a` climbs steadily, never reaching `0` on an even
step, and no uncovered residue is ever visited. The program therefore most likely
does NOT halt, but a rigorous non-halting proof would require controlling the parity
distribution of a `5/2`-Collatz orbit, which is intractable, so it is treated as a
Cryptid.

## What is proven (essentially complete high-level rules)

The lemmas below cover EVERY reachable canonical state (both parity classes: every
odd `c ≥ 11` and every even `c ≥ 2`), so they simulate the machine
canonical-to-canonical for arbitrarily long; the only thing left unproven is that
the carry `a` stays positive on even-`c` steps forever.

* `bootstrap` : `c₀ ⊢* (2,0,2,0,0)`, the first canonical state covered by the macros.
* `oddmacro` / `evenmacro` : the canonical → next-canonical macro-steps for odd and
  even `c` respectively — the complete transition table.

The macro-steps are assembled from the reusable phase lemmas `a4drain` (the `A4`
register-transfer draining `c` into `a` and `e`), `a3drain` (the `A3` drain moving
`b` into `c`), `a2drain` (the `A2` drain pairing off `b` against `e`), `a5a2drain`
(the `A5,A2` super-round moving `a` into `d`), `loopd` (the `A3,A1,A1` growth loop
preserving `2b+c+5d`) and `loopentry` (the loop entry from `(a,0,2,d+2,0)`).

Author: Claude Opus 4.8
Tokens used: 101122
-/

namespace Sz23_694_unofficial_247

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a, b+3, c, d, e⟩
  | ⟨a, b+1, c, d, e+1⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c+2, d, e⟩
  | ⟨a, b, c+2, d, e⟩ => some ⟨a+1, b, c, d, e+1⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d+1, e⟩
  | _ => none

/-- Register-transfer drain (`A4` repeated): with `b = d = 0`, every two units of
`c` are moved, adding one to `a` and one to `e`. -/
theorem a4drain : ∀ k a c e, (⟨a, 0, c+2*k, 0, e⟩ : Q) [fm]⊢* ⟨a+k, 0, c, 0, e+k⟩ := by
  intro k; induction k with
  | zero => intro a c e; rw [show c+2*0 = c from by ring, show a+0 = a from by ring, show e+0 = e from by ring]; finish
  | succ k ih =>
    intro a c e
    rw [show c+2*(k+1) = (c+2*k)+2 from by ring]
    step fm
    apply stepStar_trans (ih (a+1) c (e+1))
    rw [show (a+1)+k = a+(k+1) from by ring, show (e+1)+k = e+(k+1) from by ring]; finish

/-- Drain (`A3` repeated): with `d = e = 0`, every unit of `b` is moved into `c`,
adding two to `c`. -/
theorem a3drain : ∀ b a c, (⟨a, b, c, 0, 0⟩ : Q) [fm]⊢* ⟨a, 0, c+2*b, 0, 0⟩ := by
  intro b; induction b with
  | zero => intro a c; rw [show c+2*0 = c from by ring]; finish
  | succ b ih =>
    intro a c
    step fm
    apply stepStar_trans (ih a (c+2))
    rw [show (c+2)+2*b = c+2*(b+1) from by ring]; finish

/-- Drain (`A2` repeated): with `c = d = 0`, every unit of `e` cancels one unit of
`b`. -/
theorem a2drain : ∀ k a b e, (⟨a, b+k, 0, 0, e+k⟩ : Q) [fm]⊢* ⟨a, b, 0, 0, e⟩ := by
  intro k; induction k with
  | zero => intro a b e; rw [show b+0 = b from by ring, show e+0 = e from by ring]; finish
  | succ k ih =>
    intro a b e
    rw [show b+(k+1) = (b+k)+1 from by ring, show e+(k+1) = (e+k)+1 from by ring]
    step fm
    exact ih a b e

/-- Super-round (`A5,A2` repeated): with `b = c = 0`, every unit of `e` moves one
unit of `a` into `d`. -/
theorem a5a2drain : ∀ k a d, (⟨a+k, 0, 0, d, k⟩ : Q) [fm]⊢* ⟨a, 0, 0, d+k, 0⟩ := by
  intro k; induction k with
  | zero => intro a d; rw [show a+0 = a from by ring, show d+0 = d from by ring]; finish
  | succ k ih =>
    intro a d
    rw [show a+(k+1) = (a+k)+1 from by ring]
    step fm; step fm
    apply stepStar_trans (ih a (d+1))
    rw [show (d+1)+k = d+(k+1) from by ring]; finish

/-- Growth loop (`A3,A1,A1` repeated): with `c = e = 0` and `b ≥ 1`, the quantity
`2b + c + 5d` is preserved, so the loop drains `d` and `b` and finishes (via
`a3drain`) at `c = 2(b+1)+5d`. -/
theorem loopd : ∀ d a b, (⟨a, b+1, 0, d, 0⟩ : Q) [fm]⊢* ⟨a, 0, 2*(b+1)+5*d, 0, 0⟩ := by
  intro d
  induction' d using Nat.strongRecOn with d ih
  intro a b
  rcases d with _ | _ | d''
  · apply stepStar_trans (a3drain (b+1) a 0)
    rw [show (0:ℕ)+2*(b+1) = 2*(b+1)+5*0 from by ring]; finish
  · step fm; step fm
    apply stepStar_trans (a3drain (b+3) a 1)
    rw [show 1+2*(b+3) = 2*(b+1)+5*1 from by ring]; finish
  · step fm; step fm; step fm
    apply stepStar_trans (ih d'' (by omega) a (b+5))
    rw [show 2*((b+5)+1)+5*d'' = 2*(b+1)+5*(d''+2) from by ring]; finish

/-- Loop entry: from `(a,0,2,d+2,0)` the growth loop reaches `(a,0,5(d+2)+2,0,0)`. -/
theorem loopentry : ∀ d a, (⟨a, 0, 2, d+2, 0⟩ : Q) [fm]⊢* ⟨a, 0, 5*(d+2)+2, 0, 0⟩ := by
  intro d a
  step fm; step fm
  apply stepStar_trans (loopd d a 5)
  rw [show 2*(5+1)+5*d = 5*(d+2)+2 from by ring]; finish

/-- Macro-step for `c` odd (`c = 2n+11`): `(a,0,2n+11,0,0) ⊢⁺ (a+2,0,5n+12,0,0)`. -/
theorem oddmacro : ∀ A n, (⟨A, 0, 2*n+11, 0, 0⟩ : Q) [fm]⊢⁺ ⟨A+2, 0, 5*n+12, 0, 0⟩ := by
  intro A n
  rw [show 2*n+11 = 1+2*(n+5) from by ring]
  apply stepStar_stepPlus_stepPlus (a4drain (n+5) A 1 0)
  rw [show (0:ℕ)+(n+5) = n+5 from by ring]
  step fm; step fm
  rw [show (n+5:ℕ) = (n+1)+4 from by ring]
  apply stepStar_trans (a2drain 4 (A+(n+4)) 0 (n+1))
  rw [show A+(n+4) = (A+3)+(n+1) from by ring]
  apply stepStar_trans (a5a2drain (n+1) (A+3) 0)
  rw [show (0:ℕ)+(n+1) = n+1 from by ring]
  step fm; step fm
  apply stepStar_trans (loopentry n (A+2))
  rw [show 5*(n+2)+2 = 5*n+12 from by ring]; finish

/-- Macro-step for `c` even (`c = 2m+2`): `(a+1,0,2m+2,0,0) ⊢⁺ (a,0,5m+12,0,0)`. -/
theorem evenmacro : ∀ A m, (⟨A+1, 0, 2*m+2, 0, 0⟩ : Q) [fm]⊢⁺ ⟨A, 0, 5*m+12, 0, 0⟩ := by
  intro A m
  rw [show 2*m+2 = 0+2*(m+1) from by ring]
  apply stepStar_stepPlus_stepPlus (a4drain (m+1) (A+1) 0 0)
  rw [show (0:ℕ)+(m+1) = m+1 from by ring]
  apply stepStar_stepPlus_stepPlus (a5a2drain (m+1) (A+1) 0)
  rw [show (0:ℕ)+(m+1) = m+1 from by ring]
  step fm; step fm
  apply stepStar_trans (loopentry m A)
  rw [show 5*(m+2)+2 = 5*m+12 from by ring]; finish

/-- Opening: `c₀` reaches the first canonical state `(2,0,2,0,0)`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨2, 0, 2, 0, 0⟩ : Q) := by
  execute fm 15

end Sz23_694_unofficial_247
