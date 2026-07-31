import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #463: [7/15, 1/147, 99/7, 2/3, 25/11, 7/2]

Vector representation:
```
 0 -1 -1  1  0
 0 -1  0 -2  0
 0  2  0 -1  1
 1 -1  0  0  0
 0  0  2  0 -1
-1  0  0  1  0
```

This Fractran program may be a Cryptid. It most likely does NOT halt.

## Orbit structure

This machine is the register permutation `σ = (a e d)` of the accepted Cryptid #208
(its fractions `99/7` and `2/3` are swapped relative to #462/#208, which only flips
the priority of two rules); the induced canonical map is identical. The orbit runs
through a single canonical family `(a, 0, 0, 0, e)` carrying an exponentially growing
"size" register `e` (register `5`) and a slowly-growing "carry"/counter register `a`
(register `1`). Every canonical state maps to the next by a clean macro-step whose
branch depends only on `e mod 5`:

* `e = 5m`   : `(a,  0,0,0,5m)   ⊢⁺ (a+1,0,0,0,6m+1)`  (`e ↦ (6e+5)/5`, `a += 1`)
* `e = 5m+1` : `(a,  0,0,0,5m+1) ⊢⁺ (a+3,0,0,0,6m+3)`  (`e ↦ (6e+9)/5`, `a += 3`)
* `e = 5m+2` : `(a,  0,0,0,5m+2) ⊢⁺ (a,  0,0,0,6m+3)`  (`e ↦ (6e+3)/5`, `a += 0`)
* `e = 5m+3` : `(a,  0,0,0,5m+3) ⊢⁺ (a+2,0,0,0,6m+5)`  (`e ↦ (6e+7)/5`, `a += 2`)
* `e = 5m+4` : `(a,  0,0,0,5m+4) ⊢⁺ (a+1,0,0,0,6m+5)`  (`e ↦ (6e+1)/5`, `a -= 1`)

So `e` is transformed by a "multiply-by-6/5" base-5 odometer and grows by a factor of
about `6/5` at every macro-step, while the carry `a` accumulates the increments
`+1 / +3 / 0 / +2 / -1` selected by `e mod 5`. The machine HALTS iff it ever reaches a
canonical state with `a = 0`, because then the kick-off rule `R6` (which needs `a ≥ 1`)
cannot fire and the orbit gets stuck at `(0,0,2e,0,0)`.

## Why it is a Cryptid

Because `e` grows by a factor `6/5` at every step, `e → ∞` and the orbit almost
certainly never halts; the only halting route is for the carry `a` to hit `0` on an
`e ≡ 4 (mod 5)` step (the sole step that decreases `a`). Which residue class the current
`e` falls into is governed by the base-`5` digits produced by a `6/5`-map orbit —
number-theoretically as unpredictable as a Collatz orbit, with no elementary invariant.
Empirically `a` has a positive average drift of about `+1` per macro-step; simulating
`10^5` macro-steps (during which `e` grows past `7000` decimal digits) `a` never drops
below its initial value `2`. The program therefore most likely does NOT halt, but a
rigorous non-halting proof would require controlling the residue distribution of a
`6/5`-map orbit, which is intractable, so it is treated as a Cryptid.

## What is proven (essentially complete high-level rules)

The five macro-steps `macro_e0 … macro_e4` cover EVERY canonical state (all residue
classes of `e mod 5`), so they simulate the machine canonical-to-canonical for
arbitrarily long; the only thing left unproven is that the carry `a` stays positive on
`e ≡ 4 (mod 5)` steps forever. Each macro is written so the input carry is `a = f + 1 ≥ 1`
(the precondition for the kick-off `R6`).

* `bootstrap` : `c₀ ⊢* (2,0,0,0,1)`, the first canonical state (covered by `macro_e1`).
* `macro_e0 … macro_e4` : the canonical → next-canonical macro-steps.

The macro-steps are assembled from the reusable phase lemmas `growc` (the `R5`
register-transfer that doubles `e` into `c`), `build` (the `R3,R1,R1` super-round
draining two units of `c` per round while building the carry `d` and size `e`), and
`sdrain` (the `R3,R2,R2` super-round draining five units of `d` per round while adding
one to `e`), plus a short residue-specific `R6/R4` tail.

Author: Claude
Tokens used: 77977
-/

namespace Sz23_694_unofficial_463

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b+1, c, d+2, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+2, c, d, e+1⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+1, b, c, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+2, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | _ => none

/-- Register-transfer (`R5` repeated): with `b = d = 0`, every unit of `e` is moved
into `c`, adding two units of `c` per unit of `e`. -/
theorem growc : ∀ d c f, (⟨f, 0, c, 0, d⟩ : Q) [fm]⊢* ⟨f, 0, c+2*d, 0, 0⟩ := by
  intro d; induction d with
  | zero => intro c f; rw [show c+2*0 = c from by ring]; finish
  | succ d ih =>
    intro c f
    step fm
    apply stepStar_trans (ih (c+2) f)
    rw [show (c+2)+2*d = c+2*(d+1) from by ring]; finish

/-- Size-drain super-round (`R3,R1,R1` repeated): with `b = 0`, every round removes
two units of `c`, adds one to the carry `d` and one to the size `e`. -/
theorem build : ∀ p a c d f, (⟨f, 0, c+2*p, a+1, d⟩ : Q) [fm]⊢* ⟨f, 0, c, a+1+p, d+p⟩ := by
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

/-- Carry-drain super-round (`R3,R2,R2` repeated): with `b = c = 0`, every five units
of the carry `d` add one to the size `e`. -/
theorem sdrain : ∀ k a d f, (⟨f, 0, 0, a+5*k, d⟩ : Q) [fm]⊢* ⟨f, 0, 0, a, d+k⟩ := by
  intro k; induction k with
  | zero => intro a d f; rw [show a+5*0 = a from by ring, show d+0 = d from by ring]; finish
  | succ k ih =>
    intro a d f
    rw [show a+5*(k+1) = (a+5*k)+4+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih a (d+1) f)
    rw [show (d+1)+k = d+(k+1) from by ring]; finish

/-- Macro-step for `e ≡ 0 (mod 5)` (`e = 5m`): `a += 1`. -/
theorem macro_e0 : ∀ m f, (⟨f+1, 0, 0, 0, 5*m⟩ : Q) [fm]⊢⁺ ⟨f+2, 0, 0, 0, 6*m+1⟩ := by
  intro m f
  apply stepStar_stepPlus_stepPlus (growc (5*m) 0 (f+1))
  step fm
  apply stepStar_trans (build (5*m) 0 0 0 f)
  rw [show (0:ℕ)+1+(5*m) = 1+5*m from by ring, show (0:ℕ)+(5*m) = 5*m from by ring]
  apply stepStar_trans (sdrain m 1 (5*m) f)
  rw [show 5*m+m = 6*m from by ring]
  step fm; step fm; step fm
  finish

/-- Macro-step for `e ≡ 1 (mod 5)` (`e = 5m+1`): `a += 3`. -/
theorem macro_e1 : ∀ m f, (⟨f+1, 0, 0, 0, 5*m+1⟩ : Q) [fm]⊢⁺ ⟨f+4, 0, 0, 0, 6*m+3⟩ := by
  intro m f
  apply stepStar_stepPlus_stepPlus (growc (5*m+1) 0 (f+1))
  step fm
  apply stepStar_trans (build (5*m+1) 0 0 0 f)
  rw [show (0:ℕ)+1+(5*m+1) = 2+5*m from by ring, show (0:ℕ)+(5*m+1) = 5*m+1 from by ring]
  apply stepStar_trans (sdrain m 2 (5*m+1) f)
  rw [show (5*m+1)+m = 6*m+1 from by ring]
  step fm; step fm; step fm; step fm; step fm; step fm
  finish

/-- Macro-step for `e ≡ 2 (mod 5)` (`e = 5m+2`): `a += 0`. -/
theorem macro_e2 : ∀ m f, (⟨f+1, 0, 0, 0, 5*m+2⟩ : Q) [fm]⊢⁺ ⟨f+1, 0, 0, 0, 6*m+3⟩ := by
  intro m f
  apply stepStar_stepPlus_stepPlus (growc (5*m+2) 0 (f+1))
  step fm
  apply stepStar_trans (build (5*m+2) 0 0 0 f)
  rw [show (0:ℕ)+1+(5*m+2) = 3+5*m from by ring, show (0:ℕ)+(5*m+2) = 5*m+2 from by ring]
  apply stepStar_trans (sdrain m 3 (5*m+2) f)
  rw [show (5*m+2)+m = 6*m+2 from by ring]
  step fm; step fm; step fm
  finish

/-- Macro-step for `e ≡ 3 (mod 5)` (`e = 5m+3`): `a += 2`. -/
theorem macro_e3 : ∀ m f, (⟨f+1, 0, 0, 0, 5*m+3⟩ : Q) [fm]⊢⁺ ⟨f+3, 0, 0, 0, 6*m+5⟩ := by
  intro m f
  apply stepStar_stepPlus_stepPlus (growc (5*m+3) 0 (f+1))
  step fm
  apply stepStar_trans (build (5*m+3) 0 0 0 f)
  rw [show (0:ℕ)+1+(5*m+3) = 4+5*m from by ring, show (0:ℕ)+(5*m+3) = 5*m+3 from by ring]
  apply stepStar_trans (sdrain m 4 (5*m+3) f)
  rw [show (5*m+3)+m = 6*m+3 from by ring]
  step fm; step fm; step fm; step fm; step fm; step fm
  finish

/-- Macro-step for `e ≡ 4 (mod 5)` (`e = 5m+4`): `a -= 1`. -/
theorem macro_e4 : ∀ m f, (⟨f+1, 0, 0, 0, 5*m+4⟩ : Q) [fm]⊢⁺ ⟨f, 0, 0, 0, 6*m+5⟩ := by
  intro m f
  apply stepStar_stepPlus_stepPlus (growc (5*m+4) 0 (f+1))
  step fm
  apply stepStar_trans (build (5*m+4) 0 0 0 f)
  rw [show (0:ℕ)+1+(5*m+4) = 0+5*(m+1) from by ring, show (0:ℕ)+(5*m+4) = 5*m+4 from by ring]
  apply stepStar_trans (sdrain (m+1) 0 (5*m+4) f)
  rw [show (5*m+4)+(m+1) = 6*m+5 from by ring]; finish

/-- Opening: `c₀` reaches the first canonical state `(2,0,0,0,1)`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨2, 0, 0, 0, 1⟩ : Q) := by
  execute fm 4

end Sz23_694_unofficial_463
