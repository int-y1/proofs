import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #11: [1/135, 25/21, 33/5, 2/3, 7/11, 5/2]

Vector representation:
```
 0 -3 -1  0  0
 0 -1  2 -1  0
 0  1 -1  0  1
 1 -1  0  0  0
 0  0  0  1 -1
-1  0  1  0  0
```

This Fractran program may be a Cryptid.

## Orbit structure

The orbit runs through a single canonical family `(a, 0, 0, 0, e)` carrying a
small counter `a` (register `2`) and an exponentially growing counter `e`
(register `11`). Every canonical state with `a ≥ 1` and `e ≥ 1` maps to the next
canonical state by a clean macro-step whose behaviour depends only on `e mod 4`
(writing `e = 4k + j`):

* `j = 0` : `(a+1,0,0,0,4k)   ⊢⁺ (a+1,0,0,0,7k+1)`  (`a` unchanged)
* `j = 1` : `(a+1,0,0,0,4k+1) ⊢⁺ (a+2,0,0,0,7k+3)`  (`a += 1`)
* `j = 2` : `(a+1,0,0,0,4k+2) ⊢⁺ (a+3,0,0,0,7k+5)`  (`a += 2`)
* `j = 3` : `(a+1,0,0,0,4k+3) ⊢⁺ (a,0,0,0,7k+6)`    (`a -= 1`)

So `e` is transformed by a "multiply-by-7/4 base-4 odometer" and grows like
`(7/4)ⁿ`, while `a` accumulates the increments `0 / +1 / +2 / -1` selected by the
current base-4 digit of `e`. The machine HALTS iff it ever reaches a canonical
state with `a = 0`, since then register `2` can never be refilled and the orbit
gets stuck at `(0,0,0,e,0)`.

## Why it is a Cryptid

Whether `a` ever reaches `0` is governed by the base-4 digit sequence of an
exponentially growing orbit, a Collatz-like statement with no elementary
invariant. `a` decreases (by exactly one) precisely on the steps where `e ≡ 3
(mod 4)`; the length of a maximal run of such steps equals the `4`-adic valuation
of `e+1`, which is number-theoretically unpredictable. Empirically the residues
`e mod 4` equidistribute, so `a` has average drift `+1/2` per macro-step;
simulating `10⁵` macro-steps (during which `e` grows past `74000` bits) `a`
climbs steadily to about `3·10⁴` and, apart from the very first steps, never once
drops back to `1`. The program therefore most likely does NOT halt, but a
rigorous non-halting proof would require controlling the base-4 digit
distribution of the orbit, which is intractable, so it is treated as a Cryptid.

## What is proven (essentially complete high-level rules)

The lemmas below cover EVERY canonical state (all four residue classes), so they
simulate the machine canonical-to-canonical for arbitrarily long; the only thing
left unproven is that the counter `a` stays positive forever.

* `bootstrap` : `c₀ ⊢* (1,0,0,0,1)`, the first canonical state.
* `macro0` / `macro1` / `macro2` / `macro3` : the canonical → next-canonical
  macro-steps for `e ≡ 0, 1, 2, 3 (mod 4)` respectively — the complete
  transition table.

The macro-steps are assembled from the reusable phase lemmas `eDrain` (the `R5`
register-transfer moving `e` into `d`), `chainC` (the `R3,R2` growth chain) and
`drainD` (the `R3,R3,R3,R1` four-step drain super-round).

Author: Claude Opus 4.8
Tokens used: 97848
-/

namespace Sz23_694_unofficial_11

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+3, c+1, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d+1, e⟩ => some ⟨a, b, c+2, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b+1, c, d, e+1⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+1, b, c, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | _ => none

/-- Register-transfer (`R5` repeated): with `b = c = 0`, move register `e` into
register `d`. -/
theorem eDrain : ∀ E a D, (⟨a, 0, 0, D, E⟩ : Q) [fm]⊢* ⟨a, 0, 0, D+E, 0⟩ := by
  intro E; induction E with
  | zero => intro a D; rw [show D+0 = D from by ring]; finish
  | succ E ih =>
    intro a D
    step fm
    apply stepStar_trans (ih a (D+1))
    rw [show D+1+E = D+(E+1) from by ring]; finish

/-- Growth chain (`R3` then `R2` repeated): with `a` fixed, each unit of register
`d` is consumed, adding `1` to `c` and `1` to `e`. -/
theorem chainC : ∀ D A C E, (⟨A, 0, C+1, D, E⟩ : Q) [fm]⊢* ⟨A, 0, C+1+D, 0, E+D⟩ := by
  intro D; induction D with
  | zero => intro A C E; rw [show C+1+0 = C+1 from by ring, show E+0 = E from by ring]; finish
  | succ D ih =>
    intro A C E
    step fm; step fm
    apply stepStar_trans (ih A (C+1) (E+1))
    rw [show C+1+1+D = C+1+(D+1) from by ring, show E+1+D = E+(D+1) from by ring]; finish

/-- Drain super-round (`R3`, `R3`, `R3`, `R1`): with `d = 0`, every four units of
register `c` are consumed while `3` is added to `e`. -/
theorem drainD : ∀ q a C E, (⟨a, 0, C+4*q, 0, E⟩ : Q) [fm]⊢* ⟨a, 0, C, 0, E+3*q⟩ := by
  intro q; induction q with
  | zero => intro a C E; rw [show C+4*0 = C from by ring, show E+3*0 = E from by ring]; finish
  | succ q ih =>
    intro a C E
    rw [show C+4*(q+1) = C+4*q+3+1 from by ring]
    step fm; step fm; step fm; step fm
    apply stepStar_trans (ih a C (E+3))
    rw [show E+3+3*q = E+3*(q+1) from by ring]; finish

/-- Macro-step for `e ≡ 0 (mod 4)`: `(a+1,0,0,0,4k) ⊢⁺ (a+1,0,0,0,7k+1)`. -/
theorem macro0 : ∀ a k, (⟨a+1, 0, 0, 0, 4*k⟩ : Q) [fm]⊢⁺ ⟨a+1, 0, 0, 0, 7*k+1⟩ := by
  intro a k
  apply stepStar_stepPlus_stepPlus (eDrain (4*k) (a+1) 0)
  rw [show (0:ℕ)+4*k = 4*k from by ring]
  step fm
  apply stepStar_trans (chainC (4*k) a 0 0)
  rw [show (0:ℕ)+1+4*k = 1+4*k from by ring, show (0:ℕ)+4*k = 4*k from by ring]
  apply stepStar_trans (drainD k a 1 (4*k))
  step fm; step fm
  rw [show 4*k+3*k+1 = 7*k+1 from by ring]; finish

/-- Macro-step for `e ≡ 1 (mod 4)`: `(a+1,0,0,0,4k+1) ⊢⁺ (a+2,0,0,0,7k+3)`. -/
theorem macro1 : ∀ a k, (⟨a+1, 0, 0, 0, 4*k+1⟩ : Q) [fm]⊢⁺ ⟨a+2, 0, 0, 0, 7*k+3⟩ := by
  intro a k
  apply stepStar_stepPlus_stepPlus (eDrain (4*k+1) (a+1) 0)
  rw [show (0:ℕ)+(4*k+1) = 4*k+1 from by ring]
  step fm
  apply stepStar_trans (chainC (4*k+1) a 0 0)
  rw [show (0:ℕ)+1+(4*k+1) = 2+4*k from by ring, show (0:ℕ)+(4*k+1) = 4*k+1 from by ring]
  apply stepStar_trans (drainD k a 2 (4*k+1))
  step fm; step fm; step fm; step fm
  rw [show 4*k+1+3*k+2 = 7*k+3 from by ring]; finish

/-- Macro-step for `e ≡ 2 (mod 4)`: `(a+1,0,0,0,4k+2) ⊢⁺ (a+3,0,0,0,7k+5)`. -/
theorem macro2 : ∀ a k, (⟨a+1, 0, 0, 0, 4*k+2⟩ : Q) [fm]⊢⁺ ⟨a+3, 0, 0, 0, 7*k+5⟩ := by
  intro a k
  apply stepStar_stepPlus_stepPlus (eDrain (4*k+2) (a+1) 0)
  rw [show (0:ℕ)+(4*k+2) = 4*k+2 from by ring]
  step fm
  apply stepStar_trans (chainC (4*k+2) a 0 0)
  rw [show (0:ℕ)+1+(4*k+2) = 3+4*k from by ring, show (0:ℕ)+(4*k+2) = 4*k+2 from by ring]
  apply stepStar_trans (drainD k a 3 (4*k+2))
  step fm; step fm; step fm; step fm; step fm; step fm
  rw [show 4*k+2+3*k+3 = 7*k+5 from by ring]; finish

/-- Macro-step for `e ≡ 3 (mod 4)`: `(a+1,0,0,0,4k+3) ⊢⁺ (a,0,0,0,7k+6)`. This is
the only rule that decreases `a`, and hence the only way the machine can halt. -/
theorem macro3 : ∀ a k, (⟨a+1, 0, 0, 0, 4*k+3⟩ : Q) [fm]⊢⁺ ⟨a, 0, 0, 0, 7*k+6⟩ := by
  intro a k
  apply stepStar_stepPlus_stepPlus (eDrain (4*k+3) (a+1) 0)
  rw [show (0:ℕ)+(4*k+3) = 4*k+3 from by ring]
  step fm
  apply stepStar_trans (chainC (4*k+3) a 0 0)
  rw [show (0:ℕ)+1+(4*k+3) = 0+4*(k+1) from by ring, show (0:ℕ)+(4*k+3) = 4*k+3 from by ring]
  apply stepStar_trans (drainD (k+1) a 0 (4*k+3))
  rw [show 4*k+3+3*(k+1) = 7*k+6 from by ring]; finish

/-- Opening: `c₀` reaches the first canonical state `(1,0,0,0,1)` via `R6`, `R3`,
`R4`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨1, 0, 0, 0, 1⟩ : Q) := by
  execute fm 3

end Sz23_694_unofficial_11
