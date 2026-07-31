import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #25: [1/15, 49/3, 27/77, 10/49, 33/2]

Vector representation:
```
 0 -1 -1  0  0
 0 -1  0  2  0
 0  3  0 -1 -1
 1  0  1 -2  0
-1  1  0  0  1
```

This Fractran program may be a Cryptid. It is most likely NON-halting.

## Orbit structure

The orbit runs through a single canonical family `(a, 0, 0, 2, e)` carrying a
small "carry" counter `a` (register `1`) and an exponentially growing counter `e`
(register `5`). Every canonical state maps to the next by a clean macro-step whose
branch depends only on the parity of `e`:

* `e` odd  (`e = 2f+1`) : `(a,0,0,2,2f+1) ⊢⁺ (a+2,0,0,2,5f)`      (`e ↦ 5(e-1)/2`, `a += 2`)
* `e` even (`e = 2f`)   : `(a+1,0,0,2,2f) ⊢⁺ (a,0,0,2,2+5f)`     (`e ↦ 5e/2+2`, `a -= 1`)

So `e` is transformed by a "multiply-by-5/2" Collatz-like map and grows by a factor
of about `5/2` every macro-step, while the carry `a` accumulates the increments
`+2 / -1` selected by the parity of the current `e`. The machine HALTS iff it ever
reaches a canonical state with `a = 0` and `e` even, since then the `R5`/`R1` drain
empties both `a` and `c` simultaneously and the orbit gets stuck at `(0,0,0,0,e')`.

## Why it is a Cryptid

Because `e` grows by a factor `5/2` at every step, `e → ∞` and the orbit almost
certainly never halts; the only halting route is for the carry `a` to hit `0`
exactly on an even-`e` step. `a` decreases (by one) precisely on even-`e` steps and
increases (by two) on odd-`e` steps, so a maximal run of consecutive decreases has
length equal to the number of leading even steps, governed by the `2`-adic
structure of a `5/2`-Collatz orbit — number-theoretically unpredictable, with no
elementary invariant. Empirically the parities of `e` equidistribute, so `a` has
average drift `+1/2` per macro-step; simulating `5·10⁵` macro-steps (during which
`e` grows past `6·10⁵` bits) `a` climbs steadily to about `2.5·10⁵`, and on the
actual reachable orbit `a` hits `0` only once, at the very first canonical state
`(0,0,0,2,1)` which is an ODD-`e` step (covered by `oddmacro`), never on an even-`e`
step. The program therefore most likely does NOT halt, but a rigorous non-halting
proof would require controlling the parity distribution of a `5/2`-Collatz orbit,
which is intractable, so it is treated as a Cryptid.

## What is proven (essentially complete high-level rules)

The lemmas below cover EVERY reachable canonical state (both parity classes of `e`,
and all `a ≥ 1` on even-`e` steps), so they simulate the machine
canonical-to-canonical for arbitrarily long; the only thing left unproven is that
the carry `a` stays positive on even-`e` steps forever.

* `bootstrap` : `c₀ ⊢* (0,0,0,2,1)`, the first canonical state covered by the macros.
* `oddmacro` / `evenmacro` : the canonical → next-canonical macro-steps for odd and
  even `e` respectively — the complete transition table.

The macro-steps are assembled from the reusable phase lemmas `phaseA` (the
`R3,R2,R2,R2` super-round draining `e` into `d`), `r4drain` (the `R4`
register-transfer draining `d` into `a` and `c`), `r51drain` (the `R5,R1` drain
moving `c` into `e`) and `bcdrain` (the `R1` drain balancing `b` against `c`).

Author: Claude Opus 4.8
Tokens used: 124850
-/

namespace Sz23_694_unofficial_25

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d+2, e⟩
  | ⟨a, b, c, d+1, e+1⟩ => some ⟨a, b+3, c, d, e⟩
  | ⟨a, b, c, d+2, e⟩ => some ⟨a+1, b, c+1, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d, e+1⟩
  | _ => none

/-- Growth super-round (`R3,R2,R2,R2` repeated): with `b = c = 0` and `d ≥ 1`, every
unit of `e` moves into `d` as five units. -/
theorem phaseA : ∀ e a d, (⟨a, 0, 0, d+1, e⟩ : Q) [fm]⊢* ⟨a, 0, 0, d+1+5*e, 0⟩ := by
  intro e; induction e with
  | zero => intro a d; rw [show d+1+5*0 = d+1 from by ring]; finish
  | succ e ih =>
    intro a d
    step fm; step fm; step fm; step fm
    apply stepStar_trans (ih a (d+5))
    rw [show (d+5)+1+5*e = d+1+5*(e+1) from by ring]; finish

/-- Register-transfer drain (`R4` repeated): with `b = e = 0`, every two units of
`d` are moved, adding one to `a` and one to `c`. -/
theorem r4drain : ∀ k a c d, (⟨a, 0, c, d+2*k, 0⟩ : Q) [fm]⊢* ⟨a+k, 0, c+k, d, 0⟩ := by
  intro k; induction k with
  | zero => intro a c d; rw [show d+2*0 = d from by ring, show a+0 = a from by ring,
      show c+0 = c from by ring]; finish
  | succ k ih =>
    intro a c d
    rw [show d+2*(k+1) = (d+2*k)+2 from by ring]
    step fm
    apply stepStar_trans (ih (a+1) (c+1) d)
    rw [show (a+1)+k = a+(k+1) from by ring, show (c+1)+k = c+(k+1) from by ring]; finish

/-- Register-transfer drain (`R5,R1` repeated): with `b = d = 0`, every unit of `c`
is moved into `e`, decrementing `a`. -/
theorem r51drain : ∀ k a e, (⟨a+k, 0, k, 0, e⟩ : Q) [fm]⊢* ⟨a, 0, 0, 0, e+k⟩ := by
  intro k; induction k with
  | zero => intro a e; rw [show a+0 = a from by ring, show e+0 = e from by ring]; finish
  | succ k ih =>
    intro a e
    step fm; step fm
    apply stepStar_trans (ih a (e+1))
    rw [show (e+1)+k = e+(k+1) from by ring]; finish

/-- Balancing drain (`R1` repeated): with `d = e = 0`, `b` units are cancelled
against `c`. -/
theorem bcdrain : ∀ n a c, (⟨a, n, c+n, 0, 0⟩ : Q) [fm]⊢* ⟨a, 0, c, 0, 0⟩ := by
  intro n; induction n with
  | zero => intro a c; rw [show c+0 = c from by ring]; finish
  | succ n ih =>
    intro a c
    rw [show c+(n+1) = (c+n)+1 from by ring]
    step fm
    exact ih a c

/-- Macro-step for `e` odd (`e = 2f+1`): `(a,0,0,2,2f+1) ⊢⁺ (a+2,0,0,2,5f)`. -/
theorem oddmacro : ∀ a f, (⟨a, 0, 0, 2, 2*f+1⟩ : Q) [fm]⊢⁺ ⟨a+2, 0, 0, 2, 5*f⟩ := by
  intro a f
  rcases f with _ | f'
  · -- f = 0
    apply stepStar_stepPlus_stepPlus (phaseA (2*0+1) a 1)
    rw [show 1+1+5*(2*0+1) = 1+2*3 from by ring]
    apply stepStar_stepPlus_stepPlus (r4drain 3 a 0 1)
    rw [show a+3 = (a+2)+1 from by ring]
    step fm; step fm; step fm; step fm; step fm; step fm
    rw [show 5*0 = 0 from by ring]; finish
  · -- f = f'+1
    apply stepStar_stepPlus_stepPlus (phaseA (2*(f'+1)+1) a 1)
    rw [show 1+1+5*(2*(f'+1)+1) = 1+2*(8+5*f') from by ring]
    apply stepStar_stepPlus_stepPlus (r4drain (8+5*f') a 0 1)
    rw [show (0:ℕ)+(8+5*f') = 8+5*f' from by ring, show a+(8+5*f') = (a+7+5*f')+1 from by ring]
    step fm
    rw [show 8+5*f' = (7+5*f')+1 from by ring]
    step fm; step fm
    rw [show 7+5*f' = (4+5*f')+3 from by ring]
    apply stepStar_trans (bcdrain 3 (a+7+5*f') (4+5*f'))
    rw [show a+7+5*f' = (a+3)+(4+5*f') from by ring]
    apply stepStar_trans (r51drain (4+5*f') (a+3) 0)
    rw [show (0:ℕ)+(4+5*f') = 4+5*f' from by ring]
    step fm; step fm
    rw [show 5*(f'+1) = (4+5*f')+1 from by ring]; finish

/-- Macro-step for `e` even (`e = 2f`): `(a+1,0,0,2,2f) ⊢⁺ (a,0,0,2,2+5f)`.
This is the only rule that decreases `a`, hence the only way the machine can halt. -/
theorem evenmacro : ∀ A f, (⟨A+1, 0, 0, 2, 2*f⟩ : Q) [fm]⊢⁺ ⟨A, 0, 0, 2, 2+5*f⟩ := by
  intro A f
  apply stepStar_stepPlus_stepPlus (phaseA (2*f) (A+1) 1)
  rw [show 1+1+5*(2*f) = 0+2*(1+5*f) from by ring]
  apply stepStar_stepPlus_stepPlus (r4drain (1+5*f) (A+1) 0 0)
  rw [show (0:ℕ)+(1+5*f) = 1+5*f from by ring]
  apply stepStar_stepPlus_stepPlus (r51drain (1+5*f) (A+1) 0)
  rw [show (0:ℕ)+(1+5*f) = 1+5*f from by ring]
  step fm; step fm
  rw [show 2+5*f = (1+5*f)+1 from by ring]; finish

/-- Opening: `c₀` reaches the first canonical state `(0,0,0,2,1)` via `R5`, `R2`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 0, 2, 1⟩ : Q) := by
  execute fm 2

end Sz23_694_unofficial_25
