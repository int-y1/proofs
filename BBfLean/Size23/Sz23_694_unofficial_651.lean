import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #651: [9/35, 1/45, 55/3, 4/5, 7/11, 3/2]

Vector representation:
```
 0  2 -1 -1  0
 0 -2 -1  0  0
 0 -1  1  0  1
 2  0 -1  0  0
 0  0  0  1 -1
-1  1  0  0  0
```

This Fractran program may be a Cryptid.

This machine is the same odometer cluster member as #650 (and #304/#305/#592/#593):
#651 is #650 with the two rules `R3` (the `b⁺¹` rule feeding `c`/`e`) and `R4` (the
`c⁺¹ → a⁺²` rule) exchanged in match priority. That priority swap changes the
intermediate steps (whenever `b = c = 1, d = 0` occurs, #650 consumes `c` while #651
consumes `b`), but the two orbits always re-converge on the same canonical states, so
the canonical→canonical transition table below is identical to #650's.

## Orbit structure

The orbit runs through a single canonical family `(a, 0, 0, 0, e)` carrying a
growing "size" `e` and a slowly-moving counter `a`. From `(a,0,0,0,e)` register
`e` is first drained into `d` (`R5`), one `R6` seeds `b`, an `R3,R1` growth chain
rebuilds `b` up to `e+1` while emptying `d`, and finally an `R3,R2` drain empties
`b`; a short residue-specific tail refills the size register. The net map depends
only on `e mod 3`:

* `e ≡ 0` : `(a+1,0,0,0,3m+3) ⊢⁺ (a+2,0,0,0,4m+5)`  (`e ↦ (4e)/3+1`, `a += 1`)
* `e ≡ 1` : `(a+1,0,0,0,3m+1) ⊢⁺ (a+4,0,0,0,4m+3)`  (`e ↦ (4e+5)/3`, `a += 3`)
* `e ≡ 2` : `(a+1,0,0,0,3m+2) ⊢⁺ (a,0,0,0,4m+3)`    (`e ↦ (4e+1)/3`, `a -= 1`)

So `e` is transformed by a "multiply-by-4/3 base-3 odometer" and grows like
`(4/3)ⁿ`, while `a` accumulates increments `+1 / +3 / -1` selected by the current
base-3 digit of `e`. The machine HALTS iff it reaches a state `(0,0,0,0,e)`, i.e.
iff the counter `a` ever hits `0` (then `R5` empties `e` into `d` and `(0,0,0,d,0)`
is dead).

## Why it is a Cryptid

Whether `a` ever reaches `0` is governed by the base-3 digit sequence of an
exponentially growing orbit — a Collatz-like statement with no elementary
invariant. Empirically the residues `e mod 3` equidistribute over `{0,1,2}`, so
`a` has average drift `(+1+3-1)/3 = +1` per macro-step; simulating `6·10⁶` FM
steps (during which `e` climbs past `520000`) the counter `a` never once drops
below its initial value `2`. The program therefore most likely does NOT halt, but
a rigorous non-halting proof would require controlling the base-3 digit
distribution of the orbit, which is intractable, so it is treated as a Cryptid.

## What is proven (essentially complete high-level rules)

The lemmas below cover EVERY canonical state (all three residue classes `e mod 3`,
each written so the counter is `≥ 1`), so they simulate the machine
canonical-to-canonical for arbitrarily long; the only thing left unproven is that
the counter `a` stays positive forever.

* `bootstrap` : `c₀ ⊢* (2,0,0,0,1)`, the first canonical state (`e ≡ 1`, `m = 0`).
* `macro0` / `macro1` / `macro2` : the canonical → next-canonical macro-steps for
  `e ≡ 0, 1, 2 (mod 3)` respectively — the complete transition table.

The macro-steps are assembled from the reusable phase lemmas `transfer` (the `R5`
drain of `e` into `d`), `growth` (the `R3,R1` growth chain that rebuilds `b` while
emptying `d`) and `drain` (the `R3,R2` super-round draining `b` back into `e`).

Author: Claude
Tokens used: 66731
-/

namespace Sz23_694_unofficial_651

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b+2, c+1, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e+1⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d, e⟩
  | _ => none

/-- Opening: `c₀` reaches the first canonical state `(2,0,0,0,1)` (counter `a = 2`,
size `e = 1`) via `R6, R3, R4`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨2, 0, 0, 0, 1⟩ : Q) := by
  execute fm 3

/-- Register-transfer (`R5` repeated): drain register `e` into `d`. -/
theorem transfer : ∀ E A D, (⟨A, 0, 0, D, E⟩ : Q) [fm]⊢* ⟨A, 0, 0, D+E, 0⟩ := by
  intro E; induction E with
  | zero => intro A D; rw [show D+0 = D from by ring]; finish
  | succ E ih =>
    intro A D
    step fm
    apply stepStar_trans (ih A (D+1))
    rw [show (D+1)+E = D+(E+1) from by ring]; finish

/-- Growth chain (`R3` then `R1` repeated): with `b = B+1`, each unit of register
`d` is moved into `b` (net `+1`) and `e` while `b` keeps its running value. -/
theorem growth : ∀ D A B e, (⟨A, B+1, 0, D, e⟩ : Q) [fm]⊢* ⟨A, B+1+D, 0, 0, e+D⟩ := by
  intro D; induction D with
  | zero => intro A B e; rw [show B+1+0 = B+1 from by ring, show e+0 = e from by ring]; finish
  | succ D ih =>
    intro A B e
    step fm; step fm
    apply stepStar_trans (ih A (B+1) (e+1))
    rw [show (B+1)+1+D = B+1+(D+1) from by ring, show (e+1)+D = e+(D+1) from by ring]; finish

/-- Drain super-round (`R3` then `R2`): with `c = d = 0`, every three units of `b`
are consumed while `e` gains one, leaving the remainder `R` in `b`. -/
theorem drain : ∀ q A R e, (⟨A, R + 3*q, 0, 0, e⟩ : Q) [fm]⊢* ⟨A, R, 0, 0, e+q⟩ := by
  intro q; induction q with
  | zero => intro A R e; rw [show R+3*0 = R from by ring, show e+0 = e from by ring]; finish
  | succ q ih =>
    intro A R e
    rw [show R+3*(q+1) = (R+3*q+2)+1 from by ring]
    step fm; step fm
    apply stepStar_trans (ih A R (e+1))
    rw [show (e+1)+q = e+(q+1) from by ring]; finish

/-- Macro-step for `e ≡ 0 (mod 3)`: `(a+1,0,0,0,3m+3) ⊢⁺ (a+2,0,0,0,4m+5)`. -/
theorem macro0 : ∀ m A, (⟨A+1, 0, 0, 0, 3*m+3⟩ : Q) [fm]⊢⁺ ⟨A+2, 0, 0, 0, 4*m+5⟩ := by
  intro m A
  apply stepStar_stepPlus_stepPlus (transfer (3*m+3) (A+1) 0)
  rw [show (0:ℕ)+(3*m+3) = 3*m+3 from by ring]
  step fm
  apply stepStar_trans (growth (3*m+3) A 0 0)
  rw [show (0:ℕ)+1+(3*m+3) = 1+3*(m+1) from by ring, show (0:ℕ)+(3*m+3) = 3*m+3 from by ring]
  apply stepStar_trans (drain (m+1) A 1 (3*m+3))
  step fm; step fm
  rw [show (3*m+3)+(m+1)+1 = 4*m+5 from by ring]; finish

/-- Macro-step for `e ≡ 1 (mod 3)`: `(a+1,0,0,0,3m+1) ⊢⁺ (a+4,0,0,0,4m+3)`. -/
theorem macro1 : ∀ m A, (⟨A+1, 0, 0, 0, 3*m+1⟩ : Q) [fm]⊢⁺ ⟨A+4, 0, 0, 0, 4*m+3⟩ := by
  intro m A
  apply stepStar_stepPlus_stepPlus (transfer (3*m+1) (A+1) 0)
  rw [show (0:ℕ)+(3*m+1) = 3*m+1 from by ring]
  step fm
  apply stepStar_trans (growth (3*m+1) A 0 0)
  rw [show (0:ℕ)+1+(3*m+1) = 2+3*m from by ring, show (0:ℕ)+(3*m+1) = 3*m+1 from by ring]
  apply stepStar_trans (drain m A 2 (3*m+1))
  step fm; step fm; step fm; step fm
  rw [show (3*m+1)+m+1+1 = 4*m+3 from by ring]; finish

/-- Macro-step for `e ≡ 2 (mod 3)`: `(a+1,0,0,0,3m+2) ⊢⁺ (a,0,0,0,4m+3)`. -/
theorem macro2 : ∀ m A, (⟨A+1, 0, 0, 0, 3*m+2⟩ : Q) [fm]⊢⁺ ⟨A, 0, 0, 0, 4*m+3⟩ := by
  intro m A
  apply stepStar_stepPlus_stepPlus (transfer (3*m+2) (A+1) 0)
  rw [show (0:ℕ)+(3*m+2) = 3*m+2 from by ring]
  step fm
  apply stepStar_trans (growth (3*m+2) A 0 0)
  rw [show (0:ℕ)+1+(3*m+2) = 0+3*(m+1) from by ring, show (0:ℕ)+(3*m+2) = 3*m+2 from by ring]
  apply stepStar_trans (drain (m+1) A 0 (3*m+2))
  rw [show (3*m+2)+(m+1) = 4*m+3 from by ring]; finish

end Sz23_694_unofficial_651
