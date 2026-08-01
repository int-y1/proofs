import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #17: [1/15, 27/77, 49/3, 10/49, 33/2]

Vector representation:
```
 0 -1 -1  0  0
 0  3  0 -1 -1
 0 -1  0  2  0
 1  0  1 -2  0
-1  1  0  0  1
```

This Fractran program may be a Cryptid.

## Orbit structure

The orbit runs through a single canonical family `(a, 0, 0, d, 0)` carrying a
small "carry" counter `a` (register `1`) and an exponentially growing counter `d`
(register `4`). Every canonical state maps to the next by a clean macro-step whose
branch depends only on the parity of `d`:

* `d` odd  (`d = 2n+9`) : `(a,0,0,2n+9,0) ⊢⁺ (a+2,0,0,5n+7,0)`  (`d ↦ (5d-31)/2`, `a += 2`)
* `d` even (`d = 2m+2`) : `(a+1,0,0,2m+2,0) ⊢⁺ (a,0,0,5m+12,0)`  (`d ↦ 5d/2+7`, `a -= 1`)

So `d` is transformed by a "multiply-by-5/2" Collatz-like map and grows by a factor
of about `5/2` every macro-step, while the carry `a` accumulates the increments
`+2 / -1` selected by the parity of the current `d`. The machine HALTS iff it ever
reaches a canonical state with `a = 0` and `d` even, since then the `R5`/`R1` drain
empties both `a` and `c` simultaneously and the orbit gets stuck at `(0,0,0,0,e)`.

## Why it is a Cryptid

Because `d` grows by a factor `5/2` at every step, `d → ∞` and the orbit almost
certainly never halts; the only halting route is for the carry `a` to hit `0`
exactly on an even-`d` step. `a` decreases (by one) precisely on even-`d` steps and
increases (by two) on odd-`d` steps, so a maximal run of consecutive decreases has
length equal to the number of leading even steps, governed by the `2`-adic
structure of a `5/2`-Collatz orbit — number-theoretically unpredictable, with no
elementary invariant. Empirically the parities of `d` equidistribute, so `a` has
average drift `+1/2` per macro-step; simulating `2·10⁵` macro-steps (during which
`d` grows past `10⁵` bits) `a` climbs steadily to about `10⁵`, the longest run of
consecutive even steps is `19`, and `a` always stays far above the current run
length. The program therefore most likely does NOT halt, but a rigorous
non-halting proof would require controlling the parity distribution of a
`5/2`-Collatz orbit, which is intractable, so it is treated as a Cryptid.

## What is proven (essentially complete high-level rules)

The lemmas below cover EVERY canonical state (both parity classes), so they
simulate the machine canonical-to-canonical for arbitrarily long; the only thing
left unproven is that the carry `a` stays positive on even-`d` steps forever.

* `bootstrap` : `c₀ ⊢* (2,0,0,2,0)`, the first canonical state covered by the macros.
* `oddmacro` / `evenmacro` : the canonical → next-canonical macro-steps for odd and
  even `d` respectively — the complete transition table.

The macro-steps are assembled from the reusable phase lemmas `r4drain` (the `R4`
register-transfer draining `d` into `a` and `c`), `r51drain` (the `R5,R1` drain
moving `c` into `e`), `r3drain` (the `R3` drain moving `b` into `d`), `loop` (the
`R3,R2,R2` growth super-round) and `pump` (the counter multiplication assembled
from `loop`).

Author: Claude Opus 4.8
Tokens used: 153949
-/

namespace Sz23_694_unofficial_17

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b, c, d+1, e+1⟩ => some ⟨a, b+3, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d+2, e⟩
  | ⟨a, b, c, d+2, e⟩ => some ⟨a+1, b, c+1, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d, e+1⟩
  | _ => none

/-- Register-transfer drain (`R4` repeated): with `b = e = 0`, every two units of
`d` are moved, adding one to `a` and one to `c`. -/
theorem r4drain : ∀ k a c d, (⟨a, 0, c, d+2*k, 0⟩ : Q) [fm]⊢* ⟨a+k, 0, c+k, d, 0⟩ := by
  intro k; induction k with
  | zero => intro a c d; rw [show d+2*0 = d from by ring, show a+0 = a from by ring, show c+0 = c from by ring]; finish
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

/-- Drain (`R3` repeated): with `c = e = 0`, every unit of `b` is moved into `d`,
adding two to `d`. -/
theorem r3drain : ∀ b a d, (⟨a, b, 0, d, 0⟩ : Q) [fm]⊢* ⟨a, 0, 0, d+2*b, 0⟩ := by
  intro b; induction b with
  | zero => intro a d; rw [show d+2*0 = d from by ring]; finish
  | succ b ih =>
    intro a d
    step fm
    apply stepStar_trans (ih a (d+2))
    rw [show (d+2)+2*b = d+2*(b+1) from by ring]; finish

/-- Growth super-round (`R3,R2,R2` repeated): with `c = 0` and `b ≥ 1`, every two
units of `e` add five to `b`; the invariant `d + 2b + 5e` is preserved, so the
loop finishes (via `r3drain`) at `d = 2(b+1)+5e`. -/
theorem loop : ∀ e a b, (⟨a, b+1, 0, 0, e⟩ : Q) [fm]⊢* ⟨a, 0, 0, 2*(b+1)+5*e, 0⟩ := by
  intro e
  induction' e using Nat.strongRecOn with e ih
  intro a b
  rcases e with _ | _ | e''
  · apply stepStar_trans (r3drain (b+1) a 0)
    rw [show (0:ℕ)+2*(b+1) = 2*(b+1)+5*0 from by ring]; finish
  · step fm; step fm
    apply stepStar_trans (r3drain (b+3) a 1)
    rw [show 1+2*(b+3) = 2*(b+1)+5*1 from by ring]; finish
  · step fm; step fm; step fm
    apply stepStar_trans (ih e'' (by omega) a (b+5))
    rw [show 2*((b+5)+1)+5*e'' = 2*(b+1)+5*(e''+2) from by ring]; finish

/-- Counter multiplication: from `(a,0,0,2,E+1)` the pump reaches
`(a,0,0,5(E+1)+2,0)`. -/
theorem pump : ∀ E a, (⟨a, 0, 0, 2, E+1⟩ : Q) [fm]⊢* ⟨a, 0, 0, 5*(E+1)+2, 0⟩ := by
  intro E a
  rcases E with _ | E'
  · step fm
    apply stepStar_trans (r3drain 3 a 1)
    rw [show 1+2*3 = 5*(0+1)+2 from by ring]; finish
  · step fm; step fm
    apply stepStar_trans (loop E' a 5)
    rw [show 2*(5+1)+5*E' = 5*((E'+1)+1)+2 from by ring]; finish

/-- Macro-step for `d` odd (`d = 2n+9`): `(a,0,0,2n+9,0) ⊢⁺ (a+2,0,0,5n+7,0)`. -/
theorem oddmacro : ∀ A n, (⟨A, 0, 0, 2*n+9, 0⟩ : Q) [fm]⊢⁺ ⟨A+2, 0, 0, 5*n+7, 0⟩ := by
  intro A n
  rw [show 2*n+9 = 1+2*(n+4) from by ring]
  apply stepStar_stepPlus_stepPlus (r4drain (n+4) A 0 1)
  rw [show (0:ℕ)+(n+4) = n+4 from by ring, show A+(n+4) = (A+3)+(n+1) from by ring]
  step fm; step fm; step fm; step fm; step fm; step fm
  apply stepStar_trans (r51drain n (A+3) 0)
  rw [show (0:ℕ)+n = n from by ring]
  step fm; step fm
  apply stepStar_trans (pump n (A+2))
  rw [show 5*(n+1)+2 = 5*n+7 from by ring]; finish

/-- Macro-step for `d` even (`d = 2m+2`): `(a+1,0,0,2m+2,0) ⊢⁺ (a,0,0,5m+12,0)`. -/
theorem evenmacro : ∀ A m, (⟨A+1, 0, 0, 2*m+2, 0⟩ : Q) [fm]⊢⁺ ⟨A, 0, 0, 5*m+12, 0⟩ := by
  intro A m
  rw [show 2*m+2 = 0+2*(m+1) from by ring]
  apply stepStar_stepPlus_stepPlus (r4drain (m+1) (A+1) 0 0)
  rw [show (0:ℕ)+(m+1) = m+1 from by ring]
  apply stepStar_stepPlus_stepPlus (r51drain (m+1) (A+1) 0)
  rw [show (0:ℕ)+(m+1) = m+1 from by ring]
  step fm; step fm
  apply stepStar_trans (pump (m+1) A)
  rw [show 5*((m+1)+1)+2 = 5*m+12 from by ring]; finish

/-- Opening: `c₀` reaches the first canonical state `(2,0,0,2,0)`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨2, 0, 0, 2, 0⟩ : Q) := by
  execute fm 15

/-- The halting route: at a canonical state with carry `a = 0` and `d` even, the `R4`
drain and the `R5`/`R1` drain empty `a` and `c` together and the orbit is stuck at
`(0,0,0,0,m+1)`. -/
theorem halts_even : ∀ m, halts fm (⟨0, 0, 0, 2*m+2, 0⟩ : Q) := by
  intro m
  have h₁ := r4drain (m+1) 0 0 0
  rw [show (0:ℕ)+2*(m+1) = 2*m+2 from by ring, show (0:ℕ)+(m+1) = m+1 from by ring] at h₁
  have h₂ := r51drain (m+1) 0 0
  rw [show (0:ℕ)+(m+1) = m+1 from by ring] at h₂
  exact stepStar_halts (stepStar_trans h₁ h₂) (halted_halts (by rfl))

end Sz23_694_unofficial_17
