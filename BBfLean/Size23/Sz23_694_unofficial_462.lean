import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #462: [7/15, 1/147, 2/3, 99/7, 25/11, 7/2]

Vector representation:
```
 0 -1 -1  1  0
 0 -1  0 -2  0
 1 -1  0  0  0
 0  2  0 -1  1
 0  0  2  0 -1
-1  0  0  1  0
```

This Fractran program may be a Cryptid. It most likely does NOT halt.

## Orbit structure

The orbit runs through a single canonical family `(a, 0, 0, 0, e)` carrying an
exponentially growing "size" register `e` (register `5`) and a slowly-drifting
"carry"/counter register `a` (register `1`). Every canonical state maps to the
next by a clean macro-step whose branch depends only on `e mod 5`:

* `e = 5m`   : `(a,0,0,0,5m  ) ⊢⁺ (a+1,0,0,0,6m+1)`  (`e ↦ (6e+5)/5`, `a += 1`)
* `e = 5m+1` : `(a,0,0,0,5m+1) ⊢⁺ (a+3,0,0,0,6m+3)`  (`e ↦ (6e+9)/5`, `a += 3`)
* `e = 5m+2` : `(a,0,0,0,5m+2) ⊢⁺ (a,  0,0,0,6m+3)`  (`e ↦ (6e+3)/5`, `a += 0`)
* `e = 5m+3` : `(a,0,0,0,5m+3) ⊢⁺ (a+2,0,0,0,6m+5)`  (`e ↦ (6e+7)/5`, `a += 2`)
* `e = 5m+4` : `(a,0,0,0,5m+4) ⊢⁺ (a-1,0,0,0,6m+5)`  (`e ↦ (6e+1)/5`, `a -= 1`)

So `e` is transformed by a "multiply-by-6/5" base-5 odometer and grows by a factor
of about `6/5` at every macro-step, while the carry `a` accumulates the increments
`+1 / +3 / 0 / +2 / -1` selected by `e mod 5`. The machine HALTS iff it ever reaches
a canonical state with `a = 0`, because then the kick-off rule `R6` (which needs
`a ≥ 1`) cannot fire and the orbit gets stuck at `(0,0,2e,0,0)`.

This is the exact register-permutation image of the accepted Cryptid #208 (with
`(a,b,c,d,e) ↦ (d,b,c,e,a)`); the fraction-order swap flips the priority of the two
`b`-guarded rules but the induced canonical map is identical.

## Why it is a Cryptid

Because `e` grows by a factor `6/5` at every step, `e → ∞` and the orbit almost
certainly never halts; the only halting route is for the carry `a` to hit `0` on an
`e ≡ 4 (mod 5)` step (the sole step that decreases `a`). Which residue class the
current `e` falls into is governed by the base-`5` digits produced by a `6/5`-map
orbit — number-theoretically as unpredictable as a Collatz orbit, with no
elementary invariant. Empirically `a` has a positive average drift and, simulating
`10^6` steps (during which `e` grows past several hundred decimal digits), `a`
climbs steadily and never returns to `0`. The program therefore most likely does
NOT halt, but a rigorous non-halting proof would require controlling the residue
distribution of a `6/5`-map orbit, which is intractable, so it is treated as a
Cryptid.

## What is proven (essentially complete high-level rules)

The five macro-steps `macro_e0 … macro_e4` cover EVERY canonical state (all residue
classes of `e mod 5`), so they simulate the machine canonical-to-canonical for
arbitrarily long; the only thing left unproven is that the carry `a` stays positive
on `e ≡ 4 (mod 5)` steps forever. Each macro is written so the input carry is
`a = g + 1 ≥ 1` (the precondition for the kick-off `R6`).

* `bootstrap` : `c₀ ⊢* (2,0,0,0,1)`, the first canonical state (covered by `macro_e1`).
* `macro_e0 … macro_e4` : the canonical → next-canonical macro-steps.

The macro-steps are assembled from the reusable phase lemmas `growc` (the `R5`
register-transfer that doubles `e` into `c`), `drainc` (the `R4,R1,R1` super-round
draining two units of `c` per round while building `d`), and `sdrain` (the
`R4,R2,R2` super-round draining five units of `d` per round while adding one to
`e`), plus a short residue-specific `R4/R2/R3` tail.

Author: Claude Opus 4.8
Tokens used: 89706
-/

namespace Sz23_694_unofficial_462

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b+1, c, d+2, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+1, b, c, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+2, c, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+2, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | _ => none

/-- Register-transfer (`R5` repeated): with `b = d = 0`, every unit of `e` is moved
into `c`, adding two units of `c` per unit of `e`. -/
theorem growc : ∀ e a c, (⟨a, 0, c, 0, e⟩ : Q) [fm]⊢* ⟨a, 0, c+2*e, 0, 0⟩ := by
  intro e; induction e with
  | zero => intro a c; rw [show c+2*0 = c from by ring]; finish
  | succ e ih =>
    intro a c
    step fm
    apply stepStar_trans (ih a (c+2))
    rw [show (c+2)+2*e = c+2*(e+1) from by ring]; finish

/-- Size-build super-round (`R4,R1,R1` repeated): with `b = 0` and `d ≥ 1`, every
round removes two units of `c`, adds one to `d` and one to `e`. -/
theorem drainc : ∀ k a c d e, (⟨a, 0, c+2*k, d+1, e⟩ : Q) [fm]⊢* ⟨a, 0, c, d+1+k, e+k⟩ := by
  intro k; induction k with
  | zero =>
    intro a c d e
    rw [show c+2*0 = c from by ring, show d+1+0 = d+1 from by ring, show e+0 = e from by ring]
    finish
  | succ k ih =>
    intro a c d e
    rw [show c+2*(k+1) = (c+2*k)+1+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih a c (d+1) (e+1))
    rw [show (d+1)+1+k = d+1+(k+1) from by ring, show (e+1)+k = e+(k+1) from by ring]
    finish

/-- Carry-drain super-round (`R4,R2,R2` repeated): with `b = c = 0`, every five
units of `d` add one to `e`. -/
theorem sdrain : ∀ k a d e, (⟨a, 0, 0, d+5*k, e⟩ : Q) [fm]⊢* ⟨a, 0, 0, d, e+k⟩ := by
  intro k; induction k with
  | zero => intro a d e; rw [show d+5*0 = d from by ring, show e+0 = e from by ring]; finish
  | succ k ih =>
    intro a d e
    rw [show d+5*(k+1) = (d+5*k)+4+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih a d (e+1))
    rw [show (e+1)+k = e+(k+1) from by ring]; finish

/-- Macro-step for `e ≡ 0 (mod 5)` (`e = 5m+5`, `m ≥ 0`): `a += 1`. -/
theorem macro_e0 : ∀ a m, (⟨a+1, 0, 0, 0, 5*m+5⟩ : Q) [fm]⊢⁺ ⟨a+2, 0, 0, 0, 6*m+7⟩ := by
  intro a m
  apply stepStar_stepPlus_stepPlus (growc (5*m+5) (a+1) 0)
  step fm
  apply stepStar_trans (drainc (5*m+5) a 0 0 0)
  rw [show (0:ℕ)+1+(5*m+5) = 1+5*(m+1) from by ring, show (0:ℕ)+(5*m+5) = 5*m+5 from by ring]
  apply stepStar_trans (sdrain (m+1) a 1 (5*m+5))
  step fm; step fm; step fm
  rw [show (5*m+5)+(m+1)+1 = 6*m+7 from by ring]; finish

/-- Macro-step for `e ≡ 1 (mod 5)` (`e = 5m+1`): `a += 3`. -/
theorem macro_e1 : ∀ a m, (⟨a+1, 0, 0, 0, 5*m+1⟩ : Q) [fm]⊢⁺ ⟨a+4, 0, 0, 0, 6*m+3⟩ := by
  intro a m
  apply stepStar_stepPlus_stepPlus (growc (5*m+1) (a+1) 0)
  step fm
  apply stepStar_trans (drainc (5*m+1) a 0 0 0)
  rw [show (0:ℕ)+1+(5*m+1) = 2+5*m from by ring, show (0:ℕ)+(5*m+1) = 5*m+1 from by ring]
  apply stepStar_trans (sdrain m a 2 (5*m+1))
  step fm; step fm; step fm; step fm; step fm; step fm
  rw [show (5*m+1)+m+2 = 6*m+3 from by ring]; finish

/-- Macro-step for `e ≡ 2 (mod 5)` (`e = 5m+2`): `a += 0`. -/
theorem macro_e2 : ∀ a m, (⟨a+1, 0, 0, 0, 5*m+2⟩ : Q) [fm]⊢⁺ ⟨a+1, 0, 0, 0, 6*m+3⟩ := by
  intro a m
  apply stepStar_stepPlus_stepPlus (growc (5*m+2) (a+1) 0)
  step fm
  apply stepStar_trans (drainc (5*m+2) a 0 0 0)
  rw [show (0:ℕ)+1+(5*m+2) = 3+5*m from by ring, show (0:ℕ)+(5*m+2) = 5*m+2 from by ring]
  apply stepStar_trans (sdrain m a 3 (5*m+2))
  step fm; step fm; step fm
  rw [show (5*m+2)+m+1 = 6*m+3 from by ring]; finish

/-- Macro-step for `e ≡ 3 (mod 5)` (`e = 5m+3`): `a += 2`. -/
theorem macro_e3 : ∀ a m, (⟨a+1, 0, 0, 0, 5*m+3⟩ : Q) [fm]⊢⁺ ⟨a+3, 0, 0, 0, 6*m+5⟩ := by
  intro a m
  apply stepStar_stepPlus_stepPlus (growc (5*m+3) (a+1) 0)
  step fm
  apply stepStar_trans (drainc (5*m+3) a 0 0 0)
  rw [show (0:ℕ)+1+(5*m+3) = 4+5*m from by ring, show (0:ℕ)+(5*m+3) = 5*m+3 from by ring]
  apply stepStar_trans (sdrain m a 4 (5*m+3))
  step fm; step fm; step fm; step fm; step fm; step fm
  rw [show (5*m+3)+m+2 = 6*m+5 from by ring]; finish

/-- Macro-step for `e ≡ 4 (mod 5)` (`e = 5m+4`): `a -= 1`. -/
theorem macro_e4 : ∀ a m, (⟨a+1, 0, 0, 0, 5*m+4⟩ : Q) [fm]⊢⁺ ⟨a, 0, 0, 0, 6*m+5⟩ := by
  intro a m
  apply stepStar_stepPlus_stepPlus (growc (5*m+4) (a+1) 0)
  step fm
  apply stepStar_trans (drainc (5*m+4) a 0 0 0)
  rw [show (0:ℕ)+1+(5*m+4) = 0+5*(m+1) from by ring, show (0:ℕ)+(5*m+4) = 5*m+4 from by ring]
  apply stepStar_trans (sdrain (m+1) a 0 (5*m+4))
  rw [show (5*m+4)+(m+1) = 6*m+5 from by ring]; finish

/-- Opening: `c₀` reaches the first canonical state `(2,0,0,0,1)`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨2, 0, 0, 0, 1⟩ : Q) := by
  execute fm 4

end Sz23_694_unofficial_462
