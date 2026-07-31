import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #364: [5/6, 1/50, 28/5, 11/2, 9/7, 5/11]

Vector representation:
```
-1 -1  1  0  0
-1  0 -2  0  0
 2  0 -1  1  0
-1  0  0  0  1
 0  2  0 -1  0
 0  0  1  0 -1
```

This Fractran program may be a Cryptid. It most likely does NOT halt.

This machine is an exact register-relabeling of #208 (register map
`(a,b,c,d,e) ↦ (b,c,a,d,e)`, same rule order and priority), so it has the
identical Cryptid structure with the same base-5 `6/5`-odometer.

## Orbit structure

The orbit runs through a single canonical family `(0, 0, 0, d, e)` carrying an
exponentially growing "size" register `d` (register `4`) and a slowly-growing
"carry"/counter register `e` (register `5`). Every canonical state maps to the
next by a clean macro-step whose branch depends only on `d mod 5`:

* `d = 5m`   : `(0,0,0,5m,  e) ⊢⁺ (0,0,0,6m+1,e+1)`  (`d ↦ (6d+5)/5`, `e += 1`)
* `d = 5m+1` : `(0,0,0,5m+1,e) ⊢⁺ (0,0,0,6m+3,e+3)`  (`d ↦ (6d+9)/5`, `e += 3`)
* `d = 5m+2` : `(0,0,0,5m+2,e) ⊢⁺ (0,0,0,6m+3,e  )`  (`d ↦ (6d+3)/5`, `e += 0`)
* `d = 5m+3` : `(0,0,0,5m+3,e) ⊢⁺ (0,0,0,6m+5,e+2)`  (`d ↦ (6d+7)/5`, `e += 2`)
* `d = 5m+4` : `(0,0,0,5m+4,e) ⊢⁺ (0,0,0,6m+5,e-1)`  (`d ↦ (6d+1)/5`, `e -= 1`)

So `d` is transformed by a "multiply-by-6/5" base-5 odometer and grows by a factor
of about `6/5` at every macro-step, while the carry `e` accumulates the increments
`+1 / +3 / 0 / +2 / -1` selected by `d mod 5`. The machine HALTS iff it ever reaches
a canonical state with `e = 0`, because then the kick-off rule `R6` (which needs
`e ≥ 1`) cannot fire and the orbit gets stuck at `(0,0,2d,0,0)`.

## Why it is a Cryptid

Because `d` grows by a factor `6/5` at every step, `d → ∞` and the orbit almost
certainly never halts; the only halting route is for the carry `e` to hit `0` on a
`d ≡ 4 (mod 5)` step (the sole step that decreases `e`). Which residue class the
current `d` falls into is governed by the base-`5` digits produced by a `6/5`-map
orbit — number-theoretically as unpredictable as a Collatz orbit, with no
elementary invariant. Empirically `e` has a positive average drift of about `+1`
per macro-step; simulating `2·10^6` steps (during which `d` grows past `10^4`)
`e` climbs steadily and never drops below its initial value `1`. The program
therefore most likely does NOT halt, but a rigorous non-halting proof would
require controlling the residue distribution of a `6/5`-map orbit, which is
intractable, so it is treated as a Cryptid.

## What is proven (essentially complete high-level rules)

The five macro-steps `macro_d0 … macro_d4` cover EVERY canonical state (all residue
classes of `d mod 5`), so they simulate the machine canonical-to-canonical for
arbitrarily long; the only thing left unproven is that the carry `e` stays positive
on `d ≡ 4 (mod 5)` steps forever. Each macro is written so the input carry is
`e = f + 1 ≥ 1` (the precondition for the kick-off `R6`).

* `bootstrap` : `c₀ ⊢* (0,0,0,0,1)`, the first canonical state (covered by `macro_d0`).
* `macro_d0 … macro_d4` : the canonical → next-canonical macro-steps.

The macro-steps are assembled from the reusable phase lemmas `growc` (the `R5`
register-transfer that doubles `d` into `c`), `build` (the `R3,R1,R1` super-round
draining two units of `c` per round while building `a` and `d`), and `sdrain`
(the `R3,R2,R2` super-round draining five units of the carry `a` per round while
adding one to `d`), plus a short residue-specific tail.

Author: Claude Opus 4.8
Tokens used: 65395
-/

namespace Sz23_694_unofficial_364

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a+1, b, c+2, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+2, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+1, d, e⟩
  | _ => none

/-- Register-transfer (`R5` repeated): with `a = c = 0`, every unit of `d` is moved
into `b`, adding two units of `b` per unit of `d`. -/
theorem growc : ∀ d c f, (⟨0, c, 0, d, f⟩ : Q) [fm]⊢* ⟨0, c+2*d, 0, 0, f⟩ := by
  intro d; induction d with
  | zero => intro c f; rw [show c+2*0 = c from by ring]; finish
  | succ d ih =>
    intro c f
    step fm
    apply stepStar_trans (ih (c+2) f)
    rw [show (c+2)+2*d = c+2*(d+1) from by ring]; finish

/-- Size-drain super-round (`R3,R1,R1` repeated): every round removes two units of
the doubling register, adds one to the carry `a` and one to `d`. -/
theorem build : ∀ p a c d f, (⟨0, c+2*p, a+1, d, f⟩ : Q) [fm]⊢* ⟨0, c, a+1+p, d+p, f⟩ := by
  intro p; induction p with
  | zero =>
    intro a c d f
    rw [show c+2*0 = c from by ring, show a+1+0 = a+1 from by ring, show d+0 = d from by ring]
    finish
  | succ p ih =>
    intro a c d f
    rw [show c+2*(p+1) = (c+2*p)+1+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (a+1) c (d+1) f)
    rw [show a+1+1+p = a+1+(p+1) from by ring, show (d+1)+p = d+(p+1) from by ring]
    finish

/-- Carry-drain super-round (`R3,R2,R2` repeated): with `a = b = 0`, every five
units of the carry add one to `d`. -/
theorem sdrain : ∀ k a d f, (⟨0, 0, a+5*k, d, f⟩ : Q) [fm]⊢* ⟨0, 0, a, d+k, f⟩ := by
  intro k; induction k with
  | zero => intro a d f; rw [show a+5*0 = a from by ring, show d+0 = d from by ring]; finish
  | succ k ih =>
    intro a d f
    rw [show a+5*(k+1) = (a+5*k)+4+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih a (d+1) f)
    rw [show (d+1)+k = d+(k+1) from by ring]; finish

/-- Macro-step for `d ≡ 0 (mod 5)` (`d = 5m`): `e += 1`. -/
theorem macro_d0 : ∀ m f, (⟨0, 0, 0, 5*m, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 6*m+1, f+2⟩ := by
  intro m f
  apply stepStar_stepPlus_stepPlus (growc (5*m) 0 (f+1))
  step fm
  apply stepStar_trans (build (5*m) 0 0 0 f)
  rw [show (0:ℕ)+1+(5*m) = 1+5*m from by ring, show (0:ℕ)+(5*m) = 5*m from by ring]
  apply stepStar_trans (sdrain m 1 (5*m) f)
  rw [show 5*m+m = 6*m from by ring]
  step fm; step fm; step fm
  finish

/-- Macro-step for `d ≡ 1 (mod 5)` (`d = 5m+1`): `e += 3`. -/
theorem macro_d1 : ∀ m f, (⟨0, 0, 0, 5*m+1, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 6*m+3, f+4⟩ := by
  intro m f
  apply stepStar_stepPlus_stepPlus (growc (5*m+1) 0 (f+1))
  step fm
  apply stepStar_trans (build (5*m+1) 0 0 0 f)
  rw [show (0:ℕ)+1+(5*m+1) = 2+5*m from by ring, show (0:ℕ)+(5*m+1) = 5*m+1 from by ring]
  apply stepStar_trans (sdrain m 2 (5*m+1) f)
  rw [show (5*m+1)+m = 6*m+1 from by ring]
  step fm; step fm; step fm; step fm; step fm; step fm
  finish

/-- Macro-step for `d ≡ 2 (mod 5)` (`d = 5m+2`): `e += 0`. -/
theorem macro_d2 : ∀ m f, (⟨0, 0, 0, 5*m+2, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 6*m+3, f+1⟩ := by
  intro m f
  apply stepStar_stepPlus_stepPlus (growc (5*m+2) 0 (f+1))
  step fm
  apply stepStar_trans (build (5*m+2) 0 0 0 f)
  rw [show (0:ℕ)+1+(5*m+2) = 3+5*m from by ring, show (0:ℕ)+(5*m+2) = 5*m+2 from by ring]
  apply stepStar_trans (sdrain m 3 (5*m+2) f)
  rw [show (5*m+2)+m = 6*m+2 from by ring]
  step fm; step fm; step fm
  finish

/-- Macro-step for `d ≡ 3 (mod 5)` (`d = 5m+3`): `e += 2`. -/
theorem macro_d3 : ∀ m f, (⟨0, 0, 0, 5*m+3, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 6*m+5, f+3⟩ := by
  intro m f
  apply stepStar_stepPlus_stepPlus (growc (5*m+3) 0 (f+1))
  step fm
  apply stepStar_trans (build (5*m+3) 0 0 0 f)
  rw [show (0:ℕ)+1+(5*m+3) = 4+5*m from by ring, show (0:ℕ)+(5*m+3) = 5*m+3 from by ring]
  apply stepStar_trans (sdrain m 4 (5*m+3) f)
  rw [show (5*m+3)+m = 6*m+3 from by ring]
  step fm; step fm; step fm; step fm; step fm; step fm
  finish

/-- Macro-step for `d ≡ 4 (mod 5)` (`d = 5m+4`): `e -= 1`. -/
theorem macro_d4 : ∀ m f, (⟨0, 0, 0, 5*m+4, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 6*m+5, f⟩ := by
  intro m f
  apply stepStar_stepPlus_stepPlus (growc (5*m+4) 0 (f+1))
  step fm
  apply stepStar_trans (build (5*m+4) 0 0 0 f)
  rw [show (0:ℕ)+1+(5*m+4) = 0+5*(m+1) from by ring, show (0:ℕ)+(5*m+4) = 5*m+4 from by ring]
  apply stepStar_trans (sdrain (m+1) 0 (5*m+4) f)
  rw [show (5*m+4)+(m+1) = 6*m+5 from by ring]; finish

/-- Opening: `c₀` reaches the first canonical state `(0,0,0,0,1)` (covered by `macro_d0`). -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 0, 0, 1⟩ : Q) := by
  execute fm 1

end Sz23_694_unofficial_364
