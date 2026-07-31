import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #360: [5/6, 1/10, 28/5, 121/2, 9/7, 5/11]

Vector representation:
```
-1 -1  1  0  0
-1  0 -1  0  0
 2  0 -1  1  0
-1  0  0  0  2
 0  2  0 -1  0
 0  0  1  0 -1
```

This Fractran program may be a Cryptid.

## Orbit structure

The orbit runs through a single canonical family `(0, 0, 0, d, e)` carrying an
exponentially growing "size" `d` and a slowly-moving counter `e`. Every canonical
state with `d ≥ 1` and `e ≥ 1` maps to the next canonical state by a clean
macro-step whose behaviour depends only on `d mod 3` (writing `d = 3m + r`):

* `r = 0` : `(0,0,0,3m+3,e) ⊢⁺ (0,0,0,4m+5,e+3)`  (`d ↦ 4m+5`, `e += 3`)
* `r = 1` : `(0,0,0,3m+1,e) ⊢⁺ (0,0,0,4m+2,e+1)`  (`d ↦ 4m+2`, `e += 1`)
* `r = 2` : `(0,0,0,3m+2,e) ⊢⁺ (0,0,0,4m+3,e-1)`  (`d ↦ 4m+3`, `e -= 1`)

So `d` is transformed by a "multiply-by-4/3 base-3 odometer" (`d = 3m+r ↦ 4m+r+1`)
and grows like `(4/3)ⁿ`, while `e` accumulates increments `+3 / +1 / -1` selected by
the current base-3 digit of `d`. The machine HALTS iff it ever reaches
`(0,0,0,d,0)`, i.e. iff the counter `e` ever hits `0` (that state drains `d` into
`b` and dead-ends at `(0,0,0,2d,0)`).

This is the mirror image of #220: there `e` was the exponentially growing size and
`d` the counter; here the two roles are swapped (the machine's rules differ, so the
phase decomposition is derived afresh, but the high-level odometer is identical).

## Why it is a Cryptid

Whether `e` ever reaches `0` is governed by the base-3 digit sequence of an
exponentially growing orbit, a Collatz-like statement with no elementary
invariant. Empirically the residues `d mod 3` equidistribute over `{0,1,2}`, so
`e` has average drift `+1` per macro-step; simulating `10⁵` macro-steps (during
which `d` grows past `12000` digits) `e` climbs steadily and never once drops below
its initial value `5`. The program therefore most likely does NOT halt, but a
rigorous non-halting proof would require controlling the base-3 digit distribution
of the orbit, which is intractable, so it is treated as a Cryptid.

## What is proven (essentially complete high-level rules)

The lemmas below cover EVERY canonical state (all three residue classes), so they
simulate the machine canonical-to-canonical for arbitrarily long; the only thing
left unproven is that the counter `e` stays positive forever.

* `bootstrap` : `c₀ ⊢* (0,0,0,1,5)`, the first canonical state.
* `macro0` / `macro1` / `macro2` : the canonical → next-canonical macro-steps for
  `d ≡ 0, 1, 2 (mod 3)` respectively — the complete transition table. Each input
  is written with `e = E+1` so the counter is manifestly `≥ 1`.

The macro-steps are assembled from the reusable phase lemmas `phaseA` (the `R5`
register-transfer drain of `d` into `b`), `phaseC` (the `R1,R1,R3` growth chain
that pumps `b` into `c` while `d` climbs) and `phaseD` (the `R2,R2,R3` three-step
drain of `c`).

Author: Claude
Tokens used: 76949
-/

namespace Sz23_694_unofficial_360

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a+1, b, c+1, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+2, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d, e+2⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+1, d, e⟩
  | _ => none

/-- Opening: `c₀` reaches the first canonical state `(0,0,0,1,5)`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 0, 1, 5⟩ : Q) := by
  execute fm 5

/-- Register-transfer drain (`R5` repeated): with `a = c = 0`, move register `d`
into `b` two units at a time. -/
theorem phaseA : ∀ D B E, (⟨0, B, 0, D, E⟩ : Q) [fm]⊢* ⟨0, B+2*D, 0, 0, E⟩ := by
  intro D
  induction D with
  | zero => intro B E; rw [show B+2*0 = B from by ring]; finish
  | succ D ih =>
    intro B E
    step fm
    apply stepStar_trans (ih (B+2) E)
    rw [show (B+2)+2*D = B+2*(D+1) from by ring]; finish

/-- Growth chain (`R1,R1,R3` repeated): each two units of `b` are pumped into `c`
while `d` climbs by one, keeping `a = 2`. -/
theorem phaseC : ∀ K C D E, (⟨2, 2*K, C, D, E⟩ : Q) [fm]⊢* ⟨2, 0, C+K, D+K, E⟩ := by
  intro K
  induction K with
  | zero => intro C D E; rw [show 2*0 = 0 from by ring, show C+0 = C from by ring,
      show D+0 = D from by ring]; finish
  | succ K ih =>
    intro C D E
    rw [show 2*(K+1) = 2*K+1+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (C+1) (D+1) E)
    rw [show (C+1)+K = C+(K+1) from by ring, show (D+1)+K = D+(K+1) from by ring]; finish

/-- Three-step drain (`R2,R2,R3` repeated): with `a = 2` and `b = 0`, every three
units of `c` are consumed while `d` climbs by one. -/
theorem phaseD : ∀ K C D E, (⟨2, 0, C+3*K, D, E⟩ : Q) [fm]⊢* ⟨2, 0, C, D+K, E⟩ := by
  intro K
  induction K with
  | zero => intro C D E; rw [show C+3*0 = C from by ring, show D+0 = D from by ring]; finish
  | succ K ih =>
    intro C D E
    rw [show C+3*(K+1) = C+3*K+2+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih C (D+1) E)
    rw [show (D+1)+K = D+(K+1) from by ring]; finish

/-- Macro-step for `d ≡ 0 (mod 3)`: `(0,0,0,3m+3,E+1) ⊢⁺ (0,0,0,4m+5,E+4)`. -/
theorem macro0 : ∀ m E, (⟨0, 0, 0, 3*m+3, E+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 4*m+5, E+4⟩ := by
  intro m E
  apply stepStar_stepPlus_stepPlus (phaseA (3*m+3) 0 (E+1))
  rw [show (0:ℕ)+2*(3*m+3) = 2*(3*m+3) from by ring]
  step fm; step fm
  apply stepStar_trans (phaseC (3*m+3) 0 1 E)
  rw [show 0+(3*m+3) = 0+3*(m+1) from by ring, show 1+(3*m+3) = 3*m+4 from by ring]
  apply stepStar_trans (phaseD (m+1) 0 (3*m+4) E)
  rw [show (3*m+4)+(m+1) = 4*m+5 from by ring]
  step fm; step fm
  finish

/-- Macro-step for `d ≡ 1 (mod 3)`: `(0,0,0,3m+1,E+1) ⊢⁺ (0,0,0,4m+2,E+2)`. -/
theorem macro1 : ∀ m E, (⟨0, 0, 0, 3*m+1, E+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 4*m+2, E+2⟩ := by
  intro m E
  apply stepStar_stepPlus_stepPlus (phaseA (3*m+1) 0 (E+1))
  rw [show (0:ℕ)+2*(3*m+1) = 2*(3*m+1) from by ring]
  step fm; step fm
  apply stepStar_trans (phaseC (3*m+1) 0 1 E)
  rw [show 0+(3*m+1) = 1+3*m from by ring, show 1+(3*m+1) = 3*m+2 from by ring]
  apply stepStar_trans (phaseD m 1 (3*m+2) E)
  rw [show (3*m+2)+m = 4*m+2 from by ring]
  step fm; step fm
  finish

/-- Macro-step for `d ≡ 2 (mod 3)`: `(0,0,0,3m+2,E+1) ⊢⁺ (0,0,0,4m+3,E)`. -/
theorem macro2 : ∀ m E, (⟨0, 0, 0, 3*m+2, E+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 4*m+3, E⟩ := by
  intro m E
  apply stepStar_stepPlus_stepPlus (phaseA (3*m+2) 0 (E+1))
  rw [show (0:ℕ)+2*(3*m+2) = 2*(3*m+2) from by ring]
  step fm; step fm
  apply stepStar_trans (phaseC (3*m+2) 0 1 E)
  rw [show 0+(3*m+2) = 2+3*m from by ring, show 1+(3*m+2) = 3*m+3 from by ring]
  apply stepStar_trans (phaseD m 2 (3*m+3) E)
  rw [show (3*m+3)+m = 4*m+3 from by ring]
  step fm; step fm
  finish

end Sz23_694_unofficial_360
