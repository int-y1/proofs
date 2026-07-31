import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #210: [2/15, 1/12, 7/3, 99/2, 25/11, 2/7]

Vector representation:
```
 1 -1 -1  0  0
-2 -1  0  0  0
 0 -1  0  1  0
-1  2  0  0  1
 0  0  2  0 -1
 1  0  0 -1  0
```

This Fractran program may be a Cryptid. It most likely does NOT halt.

## Orbit structure

The orbit runs through a single canonical family `(0, 0, 0, d, e)` carrying an
exponentially growing "size" register `e` (register `5`) and a slowly-drifting
"carry"/counter register `d` (register `4`). Every canonical state maps to the
next by a clean macro-step whose branch depends only on `e mod 5`:

* `e = 5m`   : `(0,0,0,d,5m)   ⊢⁺ (0,0,0,d+1,6m+1)`  (`e ↦ (6e+5)/5`, `d += 1`)
* `e = 5m+1` : `(0,0,0,d,5m+1) ⊢⁺ (0,0,0,d+3,6m+3)`  (`e ↦ (6e+9)/5`, `d += 3`)
* `e = 5m+2` : `(0,0,0,d,5m+2) ⊢⁺ (0,0,0,d,  6m+3)`  (`e ↦ (6e+3)/5`, `d += 0`)
* `e = 5m+3` : `(0,0,0,d,5m+3) ⊢⁺ (0,0,0,d+2,6m+5)`  (`e ↦ (6e+7)/5`, `d += 2`)
* `e = 5m+4` : `(0,0,0,d,5m+4) ⊢⁺ (0,0,0,d-1,6m+5)`  (`e ↦ (6e+1)/5`, `d -= 1`)

So `e` is transformed by a "multiply-by-6/5" base-5 odometer and grows by a factor
of about `6/5` at every macro-step, while the carry `d` accumulates the increments
`+1 / +3 / 0 / +2 / -1` selected by `e mod 5`. The machine HALTS iff it ever reaches
a canonical state with `d = 0`, because then the kick-off rule `R6` (which needs
`d ≥ 1`) cannot fire and the orbit gets stuck at `(0,0,2e,0,0)`.

(This machine is matrix-similar to the accepted Cryptid #208: it is exactly #208
with registers `d` and `e` swapped, so the size register is `e` and the counter is
`d`, and the rule priority between the two "`b`-consuming"/"`a`-consuming" arms is
flipped, which only reshuffles the intermediate drain but leaves the canonical
table identical.)

## Why it is a Cryptid

Because `e` grows by a factor `6/5` at every step, `e → ∞` and the orbit almost
certainly never halts; the only halting route is for the carry `d` to hit `0` on an
`e ≡ 4 (mod 5)` step (the sole step that decreases `d`). Which residue class the
current `e` falls into is governed by the base-`5` digits produced by a `6/5`-map
orbit — number-theoretically as unpredictable as a Collatz orbit, with no
elementary invariant. Empirically `d` has a positive average drift of about `+1`
per macro-step; simulating `10^5` macro-steps (during which `e` grows past `7000`
decimal digits) `d` never drops below its initial value `2`. The program therefore
most likely does NOT halt, but a rigorous non-halting proof would require
controlling the residue distribution of a `6/5`-map orbit, which is intractable, so
it is treated as a Cryptid.

## What is proven (essentially complete high-level rules)

The five macro-steps `macro_e0 … macro_e4` cover EVERY canonical state (all residue
classes of `e mod 5`), so they simulate the machine canonical-to-canonical for
arbitrarily long; the only thing left unproven is that the carry `d` stays positive
on `e ≡ 4 (mod 5)` steps forever. Each macro is written so the input carry is
`d = f + 1 ≥ 1` (the precondition for the kick-off `R6`).

* `bootstrap` : `c₀ ⊢* (0,0,0,2,1)`, the first canonical state (covered by `macro_e1`).
* `macro_e0 … macro_e4` : the canonical → next-canonical macro-steps.

The macro-steps are assembled from the reusable phase lemmas `growc` (the `R5`
register-transfer that doubles `e` into `c`), `build` (the `R4,R1,R1` super-round
draining two units of `c` per round while building `a` and `e`), and `sdrain`
(the `R4,R2,R2` super-round draining five units of the carry `a` per round while
adding one to `e`), plus a short residue-specific `R4(/R2)/R3` tail.

Author: Claude Opus 4.8
Tokens used: 84195
-/

namespace Sz23_694_unofficial_210

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+1, b, c, d, e⟩
  | ⟨a+2, b+1, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+2, c, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+2, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a+1, b, c, d, e⟩
  | _ => none

/-- Register-transfer (`R5` repeated): with `a = b = 0`, every unit of `e` is moved
into `c`, adding two units of `c` per unit of `e`. -/
theorem growc : ∀ e c d, (⟨0, 0, c, d, e⟩ : Q) [fm]⊢* ⟨0, 0, c+2*e, d, 0⟩ := by
  intro e; induction e with
  | zero => intro c d; rw [show c+2*0 = c from by ring]; finish
  | succ e ih =>
    intro c d
    step fm
    apply stepStar_trans (ih (c+2) d)
    rw [show (c+2)+2*e = c+2*(e+1) from by ring]; finish

/-- Size-build super-round (`R4,R1,R1` repeated): with `b = 0`, every round removes
two units of `c`, adds one to `a` and one to `e`. -/
theorem build : ∀ p a c d E, (⟨a+1, 0, c+2*p, d, E⟩ : Q) [fm]⊢* ⟨a+1+p, 0, c, d, E+p⟩ := by
  intro p; induction p with
  | zero =>
    intro a c d E
    rw [show c+2*0 = c from by ring, show a+1+0 = a+1 from by ring, show E+0 = E from by ring]
    finish
  | succ p ih =>
    intro a c d E
    rw [show c+2*(p+1) = (c+2*p)+1+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (a+1) c d (E+1))
    rw [show a+1+1+p = a+1+(p+1) from by ring, show (E+1)+p = E+(p+1) from by ring]
    finish

/-- Carry-drain super-round (`R4,R2,R2` repeated): with `b = c = 0`, every five
units of `a` add one to `e`. -/
theorem sdrain : ∀ k a d E, (⟨a+5*k, 0, 0, d, E⟩ : Q) [fm]⊢* ⟨a, 0, 0, d, E+k⟩ := by
  intro k; induction k with
  | zero => intro a d E; rw [show a+5*0 = a from by ring, show E+0 = E from by ring]; finish
  | succ k ih =>
    intro a d E
    rw [show a+5*(k+1) = (a+5*k)+4+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih a d (E+1))
    rw [show (E+1)+k = E+(k+1) from by ring]; finish

/-- Macro-step for `e ≡ 0 (mod 5)` (`e = 5m`): `d += 1`. -/
theorem macro_e0 : ∀ m f, (⟨0, 0, 0, f+1, 5*m⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, f+2, 6*m+1⟩ := by
  intro m f
  apply stepStar_stepPlus_stepPlus (growc (5*m) 0 (f+1))
  step fm
  apply stepStar_trans (build (5*m) 0 0 f 0)
  rw [show (0:ℕ)+1+5*m = 1+5*m from by ring, show (0:ℕ)+5*m = 5*m from by ring]
  apply stepStar_trans (sdrain m 1 f (5*m))
  rw [show 5*m+m = 6*m from by ring]
  step fm; step fm; step fm
  finish

/-- Macro-step for `e ≡ 1 (mod 5)` (`e = 5m+1`): `d += 3`. -/
theorem macro_e1 : ∀ m f, (⟨0, 0, 0, f+1, 5*m+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, f+4, 6*m+3⟩ := by
  intro m f
  apply stepStar_stepPlus_stepPlus (growc (5*m+1) 0 (f+1))
  step fm
  apply stepStar_trans (build (5*m+1) 0 0 f 0)
  rw [show (0:ℕ)+1+(5*m+1) = 2+5*m from by ring, show (0:ℕ)+(5*m+1) = 5*m+1 from by ring]
  apply stepStar_trans (sdrain m 2 f (5*m+1))
  rw [show (5*m+1)+m = 6*m+1 from by ring]
  step fm; step fm; step fm; step fm; step fm; step fm
  finish

/-- Macro-step for `e ≡ 2 (mod 5)` (`e = 5m+2`): `d += 0`. -/
theorem macro_e2 : ∀ m f, (⟨0, 0, 0, f+1, 5*m+2⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, f+1, 6*m+3⟩ := by
  intro m f
  apply stepStar_stepPlus_stepPlus (growc (5*m+2) 0 (f+1))
  step fm
  apply stepStar_trans (build (5*m+2) 0 0 f 0)
  rw [show (0:ℕ)+1+(5*m+2) = 3+5*m from by ring, show (0:ℕ)+(5*m+2) = 5*m+2 from by ring]
  apply stepStar_trans (sdrain m 3 f (5*m+2))
  rw [show (5*m+2)+m = 6*m+2 from by ring]
  step fm; step fm; step fm
  finish

/-- Macro-step for `e ≡ 3 (mod 5)` (`e = 5m+3`): `d += 2`. -/
theorem macro_e3 : ∀ m f, (⟨0, 0, 0, f+1, 5*m+3⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, f+3, 6*m+5⟩ := by
  intro m f
  apply stepStar_stepPlus_stepPlus (growc (5*m+3) 0 (f+1))
  step fm
  apply stepStar_trans (build (5*m+3) 0 0 f 0)
  rw [show (0:ℕ)+1+(5*m+3) = 4+5*m from by ring, show (0:ℕ)+(5*m+3) = 5*m+3 from by ring]
  apply stepStar_trans (sdrain m 4 f (5*m+3))
  rw [show (5*m+3)+m = 6*m+3 from by ring]
  step fm; step fm; step fm; step fm; step fm; step fm
  finish

/-- Macro-step for `e ≡ 4 (mod 5)` (`e = 5m+4`): `d -= 1`. -/
theorem macro_e4 : ∀ m f, (⟨0, 0, 0, f+1, 5*m+4⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, f, 6*m+5⟩ := by
  intro m f
  apply stepStar_stepPlus_stepPlus (growc (5*m+4) 0 (f+1))
  step fm
  apply stepStar_trans (build (5*m+4) 0 0 f 0)
  rw [show (0:ℕ)+1+(5*m+4) = 0+5*(m+1) from by ring, show (0:ℕ)+(5*m+4) = 5*m+4 from by ring]
  apply stepStar_trans (sdrain (m+1) 0 f (5*m+4))
  rw [show (5*m+4)+(m+1) = 6*m+5 from by ring]; finish

/-- Opening: `c₀` reaches the first canonical state `(0,0,0,2,1)`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 0, 2, 1⟩ : Q) := by
  execute fm 3

end Sz23_694_unofficial_210
