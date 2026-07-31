import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #76: [1/54, 4/15, 21/2, 11/3, 5/7, 2/11]

Vector representation:
```
-1 -3  0  0  0
 2 -1 -1  0  0
-1  1  0  1  0
 0 -1  0  0  1
 0  0  1 -1  0
 1  0  0  0 -1
```

This Fractran program may be a Cryptid. It is most likely NON-halting.

## Orbit structure

The orbit runs through the single canonical family `(0, 0, 0, d, e)` (registers
`4` and `5`). Register `d` is the exponentially growing counter and `e` is a
small, slowly growing "carry" counter. Starting from `c₀` the machine reaches
`(0,0,0,1,1)` (`bootstrap`) and thereafter every canonical state maps to the next
by a clean macro-step whose branch depends only on `d mod 4`. Writing `d = 4q+j`
and `e = E+1` (so `e ≥ 1`), the complete transition table is:

* `j = 0` : `(0,0,0,4q,   E+1) ⊢⁺ (0,0,0, 7q+1, E+1)`   (`macro0`)
* `j = 1` : `(0,0,0,4q+1, E+1) ⊢⁺ (0,0,0, 7q+3, E+2)`   (`macro1`)
* `j = 2` : `(0,0,0,4q+2, E+1) ⊢⁺ (0,0,0, 7q+5, E+3)`   (`macro2`)
* `j = 3` : `(0,0,0,4q+3, E+1) ⊢⁺ (0,0,0, 7q+6, E)`     (`macro3`)

Equivalently `d ↦ 2d+1-⌊(d+1)/4⌋` (so `d` grows by a factor `→ 7/4`) and
`e ↦ e-1+((d+1) mod 4)`. The machine HALTS iff it ever reaches a canonical state
with `e = 0`: then `R5` drains `d` into `c` giving `(0,0,d,0,0)`, from which no rule
fires. Every canonical state with `e ≥ 1` is covered by exactly one of the four
macros above (they select on `d mod 4` and hold for all `q` and all `e = E+1`), so
these rules simulate the actual reachable orbit canonical-to-canonical forever.

## Why it is a Cryptid

Only `macro3` (the case `d ≡ 3 (mod 4)`) decreases `e`, by one; the other three
branches keep `e` fixed or increase it (by `+1` or `+2`). Since `(d mod 4)`
equidistributes along the orbit, `e` has average drift `+1/2` per macro-step, so
`e → ∞` and the orbit almost certainly never halts. The only halting route is to
hit `e = 0` on a `d ≡ 3 (mod 4)` step. A maximal run of consecutive `e`-decreases
starting at `d+1 = 4^L·m` (with `4 ∤ m`) has length exactly `L = v₄(d+1)`, because
each such step sends `d+1 ↦ 7(d+1)/4`, peeling one factor of `4`; surviving it
requires `e > L`. Guaranteeing `e ≥ v₄(d+1)+1` forever ties `e` to the 4-adic
valuation of the `7/4`-Collatz orbit of `d`, a number-theoretically unpredictable
quantity with no elementary invariant. Empirically `e` never approaches `0`:
simulating `10⁵` macro-steps (during which `d` grows past `24000` digits) `e`
climbs steadily to about `5·10⁴`, dipping to its minimum `1` only at the very
first canonical states `(0,0,0,1,1)` and `(0,0,0,6,1)`, both of which are `d ≡ 1`
resp. `d ≡ 2 (mod 4)` steps (covered by `macro1` / `macro2`), never a `d ≡ 3` step.
The program therefore most likely does NOT halt, but a rigorous non-halting proof
would require controlling the 4-adic valuations of a `7/4`-Collatz orbit, which is
intractable, so it is treated as a Cryptid.

## What is proven (essentially complete high-level rules)

* `bootstrap` : `c₀ ⊢* (0,0,0,1,1)`, the first canonical state covered by the macros.
* `macro0`–`macro3` : the canonical → next-canonical macro-steps for every residue
  `d mod 4` and every `e ≥ 1` — the complete transition table.

The macros are assembled from the reusable phase lemmas `dToC` (the `R5` drain
moving `d` into `c`), `engine` (the `R3,R2` super-round moving `c` into `d` while
building the carry `a`), `drainQ` (the `R3,R3,R3,R1` block draining `a` four at a
time into `d`) and the tails `tail1`/`tail2`/`tail3` (the `R3`/`R4` finish that
empties the residual `a` into `e`). The only thing left unproven is that `e` stays
positive forever.

Author: Claude Opus 4.8
Tokens used: 108404
-/

namespace Sz23_694_unofficial_76

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+3, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d+1, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a+1, b, c, d, e⟩
  | _ => none

/-- `R5` drain: with `a = b = 0`, every unit of `d` is moved into `c`. -/
theorem dToC : ∀ d c e, (⟨0, 0, c, d, e⟩ : Q) [fm]⊢* ⟨0, 0, c+d, 0, e⟩ := by
  intro d; induction d with
  | zero => intro c e; simp only [Nat.add_zero]; finish
  | succ d ih =>
    intro c e
    step fm
    apply stepStar_trans (ih (c+1) e)
    rw [show (c+1)+d = c+(d+1) from by ring]; finish

/-- `R3,R2` super-round: with `b = 0` and `a ≥ 1`, every unit of `c` is moved into
`d`, while `a` grows by one per unit consumed. -/
theorem engine : ∀ C a d E, (⟨a+1, 0, C, d, E⟩ : Q) [fm]⊢* ⟨a+1+C, 0, 0, d+C, E⟩ := by
  intro C; induction C with
  | zero => intro a d E; simp only [Nat.add_zero]; finish
  | succ C ih =>
    intro a d E
    step fm; step fm
    apply stepStar_trans (ih (a+1) (d+1) E)
    rw [show (a+1)+1+C = a+1+(C+1) from by ring, show (d+1)+C = d+(C+1) from by ring]; finish

/-- `R3,R3,R3,R1` block: with `b = c = 0`, `a` is drained four units at a time,
each block moving three units into `d`. -/
theorem drainQ : ∀ n a D E, (⟨a + 4*n, 0, 0, D, E⟩ : Q) [fm]⊢* ⟨a, 0, 0, D + 3*n, E⟩ := by
  intro n; induction n with
  | zero => intro a D E; simp only [Nat.mul_zero, Nat.add_zero]; finish
  | succ n ih =>
    intro a D E
    rw [show a + 4*(n+1) = (a + 4*n) + 4 from by ring]
    step fm; step fm; step fm; step fm
    apply stepStar_trans (ih a (D+3) E)
    rw [show (D+3) + 3*n = D + 3*(n+1) from by ring]; finish

/-- Residual drain, `a = 1`: `(1,0,0,D,E) ⊢* (0,0,0,D+1,E+1)`. -/
theorem tail1 : ∀ D E, (⟨1, 0, 0, D, E⟩ : Q) [fm]⊢* ⟨0, 0, 0, D+1, E+1⟩ := by
  intro D E; step fm; step fm; finish

/-- Residual drain, `a = 2`: `(2,0,0,D,E) ⊢* (0,0,0,D+2,E+2)`. -/
theorem tail2 : ∀ D E, (⟨2, 0, 0, D, E⟩ : Q) [fm]⊢* ⟨0, 0, 0, D+2, E+2⟩ := by
  intro D E; step fm; step fm; step fm; step fm; finish

/-- Residual drain, `a = 3`: `(3,0,0,D,E) ⊢* (0,0,0,D+3,E+3)`. -/
theorem tail3 : ∀ D E, (⟨3, 0, 0, D, E⟩ : Q) [fm]⊢* ⟨0, 0, 0, D+3, E+3⟩ := by
  intro D E; step fm; step fm; step fm; step fm; step fm; step fm; finish

/-- Opening of a macro-step: drain `d` into `c` (`R5`), fire `R6` once, then run the
`R3,R2` engine to reach `(C+1, 0, 0, C, E)`. -/
theorem prep : ∀ C E, (⟨0, 0, 0, C, E+1⟩ : Q) [fm]⊢⁺ ⟨C+1, 0, 0, C, E⟩ := by
  intro C E
  apply stepStar_stepPlus_stepPlus (dToC C 0 (E+1))
  simp only [Nat.zero_add]
  step fm
  have h := engine C 0 0 E
  simp only [Nat.zero_add] at h
  rw [show C+1 = 1+C from Nat.add_comm C 1]
  exact h

/-- Macro-step for `d ≡ 0 (mod 4)`: `(0,0,0,4q,E+1) ⊢⁺ (0,0,0,7q+1,E+1)`. -/
theorem macro0 : ∀ q E, (⟨0, 0, 0, 4*q, E+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 7*q+1, E+1⟩ := by
  intro q E
  apply stepPlus_stepStar_stepPlus (prep (4*q) E)
  rw [show 4*q+1 = 1+4*q from by ring]
  apply stepStar_trans (drainQ q 1 (4*q) E)
  rw [show 4*q+3*q = 7*q from by ring]
  exact tail1 (7*q) E

/-- Macro-step for `d ≡ 1 (mod 4)`: `(0,0,0,4q+1,E+1) ⊢⁺ (0,0,0,7q+3,E+2)`. -/
theorem macro1 : ∀ q E, (⟨0, 0, 0, 4*q+1, E+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 7*q+3, E+2⟩ := by
  intro q E
  apply stepPlus_stepStar_stepPlus (prep (4*q+1) E)
  rw [show (4*q+1)+1 = 2+4*q from by ring]
  apply stepStar_trans (drainQ q 2 (4*q+1) E)
  rw [show (4*q+1)+3*q = 7*q+1 from by ring]
  exact tail2 (7*q+1) E

/-- Macro-step for `d ≡ 2 (mod 4)`: `(0,0,0,4q+2,E+1) ⊢⁺ (0,0,0,7q+5,E+3)`. -/
theorem macro2 : ∀ q E, (⟨0, 0, 0, 4*q+2, E+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 7*q+5, E+3⟩ := by
  intro q E
  apply stepPlus_stepStar_stepPlus (prep (4*q+2) E)
  rw [show (4*q+2)+1 = 3+4*q from by ring]
  apply stepStar_trans (drainQ q 3 (4*q+2) E)
  rw [show (4*q+2)+3*q = 7*q+2 from by ring]
  exact tail3 (7*q+2) E

/-- Macro-step for `d ≡ 3 (mod 4)`: `(0,0,0,4q+3,E+1) ⊢⁺ (0,0,0,7q+6,E)`.
This is the only branch that decreases `e`, hence the only way the machine can halt. -/
theorem macro3 : ∀ q E, (⟨0, 0, 0, 4*q+3, E+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 7*q+6, E⟩ := by
  intro q E
  apply stepPlus_stepStar_stepPlus (prep (4*q+3) E)
  rw [show (4*q+3)+1 = 0+4*(q+1) from by ring]
  apply stepStar_trans (drainQ (q+1) 0 (4*q+3) E)
  rw [show (4*q+3)+3*(q+1) = 7*q+6 from by ring]; finish

/-- Opening: `c₀` reaches the first canonical state `(0,0,0,1,1)` via `R3`, `R4`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 0, 1, 1⟩ : Q) := by
  execute fm 2

end Sz23_694_unofficial_76
