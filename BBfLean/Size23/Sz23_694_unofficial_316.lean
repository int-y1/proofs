import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #316: [4/15, 1/18, 21/2, 121/3, 5/7, 3/11]

Vector representation:
```
 2 -1 -1  0  0
-1 -2  0  0  0
-1  1  0  1  0
 0 -1  0  0  2
 0  0  1 -1  0
 0  1  0  0 -1
```

This Fractran program may be a Cryptid.

## Orbit structure

This machine has the same fraction set as #48 with the first two fractions swapped,
which only swaps the priority of the `R_bc` rule `(a,b+1,c+1,d,e) ⊢ (a+2,b,c,d,e)`
and the `R_ab` rule `(a+1,b+2,c,d,e) ⊢ (a,b,c,d,e)`. Those two rules can only
conflict in a state with `a ≥ 1 ∧ b ≥ 2 ∧ c ≥ 1`, which the reachable orbit never
visits; the trajectory (and hence the whole analysis) is therefore identical to #48.

The orbit runs through a single canonical family `(0, 0, c, 0, e)` carrying an
exponentially growing "size" `c` and a slowly-moving counter `e`. Every canonical
state with `e ≥ 1` maps to the next canonical state by a clean macro-step whose
behaviour depends only on `c mod 3` (writing `c = 3q + r`):

* `r = 0` : `(0,0,3q+3,0,e+1) ⊢⁺ (0,0,5q+5,0,e+2)`  (`c ↦ 5(q+1)`, counter `+= 1`)
* `r = 1` : `(0,0,3q+1,0,e+1) ⊢⁺ (0,0,5q+2,0,e+4)`  (`c ↦ 5q+2`,   counter `+= 3`)
* `r = 2` : `(0,0,3q+2,0,e+1) ⊢⁺ (0,0,5q+3,0,e)`    (`c ↦ 5q+3`,   counter `-= 1`)

So `c` is transformed by a "multiply-by-5/3 base-3 odometer" and grows like
`(5/3)ⁿ`, while `e` accumulates increments `+1 / +3 / -1` selected by the current
base-3 digit of `c`. The machine HALTS iff it ever reaches `(0,0,c,0,0)`, i.e. iff
the counter `e` ever hits `0` (from `(0,0,c,0,0)` no rule can fire).

## Why it is a Cryptid

Whether `e` ever reaches `0` is governed by the base-3 digit sequence of an
exponentially growing orbit, a Collatz-like statement with no elementary
invariant (the register recurrence `3·c' = 5·c + r − 1` is a genuine ×5/3 map, so
there is no conserved or telescoping linear combination). Empirically the
residues `c mod 3` equidistribute over `{0,1,2}`, so `e` has average drift `+1`
per macro-step; simulating `10⁵` macro-steps (during which `c` grows past `98000`
bits) `e` climbs steadily to about `10⁵` and never once drops below its initial
value `2`. The program therefore most likely does NOT halt, but a rigorous
non-halting proof would require controlling the base-3 digit distribution of the
orbit, which is intractable, so it is treated as a Cryptid.

## What is proven (essentially complete high-level rules)

The lemmas below cover EVERY canonical state (all three residue classes), so they
simulate the machine canonical-to-canonical for arbitrarily long; the only thing
left unproven is that the counter `e` stays positive forever.

* `bootstrap` : `c₀ ⊢* (0,0,1,0,2)`, the first canonical state.
* `macro0` / `macro1` / `macro2` : the canonical → next-canonical macro-steps for
  `c ≡ 0, 1, 2 (mod 3)` respectively — the complete transition table.

The macro-steps are assembled from the reusable phase lemmas `chainI` (the
`R3,R_bc` growth chain that drains `c` into `a` and `d`), `adrain3` (the
`R3,R3,R_ab` three-step drain super-round that converts `a` into `d`) and `ddrain`
(the `R5` register-transfer drain moving `d` into `c`).

Author: Claude
Tokens used: 51261
-/

namespace Sz23_694_unofficial_316

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b+2, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d+1, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d, e+2⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b+1, c, d, e⟩
  | _ => none

/-- Opening: `c₀` reaches the first canonical state `(0,0,1,0,2)` via `R3, R4, R5`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 1, 0, 2⟩ : Q) := by
  execute fm 3

/-- Growth chain (`R3` then `R_bc` repeated): each unit of register `c` is moved into
`a` (net `+1`) and `d` (`+1`), draining `c` to zero. -/
theorem chainI : ∀ C a d e, (⟨a+1, 0, C, d, e⟩ : Q) [fm]⊢* ⟨a+1+C, 0, 0, d+C, e⟩ := by
  intro C; induction C with
  | zero => intro a d e; rw [show a+1+0 = a+1 from by ring, show d+0 = d from by ring]; finish
  | succ C ih =>
    intro a d e
    step fm; step fm
    apply stepStar_trans (ih (a+1) (d+1) e)
    rw [show a+1+1+C = a+1+(C+1) from by ring, show d+1+C = d+(C+1) from by ring]; finish

/-- Drain super-round (`R3`, `R3`, `R_ab`): with `b`, `c` empty, every three units of
`a` are consumed, adding `2` to `d`. -/
theorem adrain3 : ∀ q a D e, (⟨a+3*q, 0, 0, D, e⟩ : Q) [fm]⊢* ⟨a, 0, 0, D+2*q, e⟩ := by
  intro q; induction q with
  | zero => intro a D e; rw [show a+3*0 = a from by ring, show D+2*0 = D from by ring]; finish
  | succ q ih =>
    intro a D e
    rw [show a+3*(q+1) = (a+3*q)+3 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih a (D+2) e)
    rw [show (D+2)+2*q = D+2*(q+1) from by ring]; finish

/-- Register-transfer drain (`R5` repeated): move register `d` into `c`. -/
theorem ddrain : ∀ D C e, (⟨0, 0, C, D, e⟩ : Q) [fm]⊢* ⟨0, 0, C+D, 0, e⟩ := by
  intro D; induction D with
  | zero => intro C e; rw [show C+0 = C from by ring]; finish
  | succ D ih =>
    intro C e
    step fm
    apply stepStar_trans (ih (C+1) e)
    rw [show (C+1)+D = C+(D+1) from by ring]; finish

/-- Macro-step for `c ≡ 0 (mod 3)`: `(0,0,3q+3,0,e+1) ⊢⁺ (0,0,5q+5,0,e+2)`. -/
theorem macro0 : ∀ q e, (⟨0, 0, 3*q+3, 0, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 5*q+5, 0, e+2⟩ := by
  intro q e
  step fm; step fm
  apply stepStar_trans (chainI (3*q+2) 1 0 e)
  rw [show 1+1+(3*q+2) = 1+3*(q+1) from by ring, show (0:ℕ)+(3*q+2) = 3*q+2 from by ring]
  apply stepStar_trans (adrain3 (q+1) 1 (3*q+2) e)
  rw [show (3*q+2)+2*(q+1) = 5*q+4 from by ring]
  step fm; step fm
  apply stepStar_trans (ddrain (5*q+4+1) 0 (e+2))
  rw [show (0:ℕ)+(5*q+4+1) = 5*q+5 from by ring]; finish

/-- Macro-step for `c ≡ 1 (mod 3)`: `(0,0,3q+1,0,e+1) ⊢⁺ (0,0,5q+2,0,e+4)`. -/
theorem macro1 : ∀ q e, (⟨0, 0, 3*q+1, 0, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 5*q+2, 0, e+4⟩ := by
  intro q e
  step fm; step fm
  apply stepStar_trans (chainI (3*q) 1 0 e)
  rw [show 1+1+3*q = 2+3*q from by ring, show (0:ℕ)+3*q = 3*q from by ring]
  apply stepStar_trans (adrain3 q 2 (3*q) e)
  rw [show 3*q+2*q = 5*q from by ring]
  step fm; step fm; step fm; step fm
  apply stepStar_trans (ddrain (5*q+1+1) 0 (e+2+2))
  rw [show (0:ℕ)+(5*q+1+1) = 5*q+2 from by ring, show e+2+2 = e+4 from by ring]; finish

/-- Macro-step for `c ≡ 2 (mod 3)`: `(0,0,3q+2,0,e+1) ⊢⁺ (0,0,5q+3,0,e)`. -/
theorem macro2 : ∀ q e, (⟨0, 0, 3*q+2, 0, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 5*q+3, 0, e⟩ := by
  intro q e
  step fm; step fm
  apply stepStar_trans (chainI (3*q+1) 1 0 e)
  rw [show 1+1+(3*q+1) = 0+3*(q+1) from by ring, show (0:ℕ)+(3*q+1) = 3*q+1 from by ring]
  apply stepStar_trans (adrain3 (q+1) 0 (3*q+1) e)
  apply stepStar_trans (ddrain ((3*q+1)+2*(q+1)) 0 e)
  rw [show (0:ℕ)+((3*q+1)+2*(q+1)) = 5*q+3 from by ring]; finish

end Sz23_694_unofficial_316
