import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #315: [4/15, 1/18, 21/2, 121/3, 5/7, 2/11]

Vector representation:
```
 2 -1 -1  0  0
-1 -2  0  0  0
-1  1  0  1  0
 0 -1  0  0  2
 0  0  1 -1  0
 1  0  0  0 -1
```

This Fractran program may be a Cryptid.

## Orbit structure

The orbit runs through a single canonical family `(0, 0, c, 0, e)` carrying an
exponentially growing "size" `c` and a slowly-moving counter `e`. Every canonical
state with `e ≥ 1` maps to the next canonical state by a clean macro-step whose
behaviour depends only on `c mod 3` (writing `c = 3q + r`):

* `r = 0` : `(0,0,3q,0,e+1)   ⊢⁺ (0,0,5q+1,0,e+2)`  (`c ↦ 5q+1`, `e += 1`)
* `r = 1` : `(0,0,3q+1,0,e+1) ⊢⁺ (0,0,5q+3,0,e+4)`  (`c ↦ 5q+3`, `e += 3`)
* `r = 2` : `(0,0,3q+2,0,e+1) ⊢⁺ (0,0,5q+4,0,e)`    (`c ↦ 5q+4`, `e -= 1`)

So `c` is transformed by a "multiply-by-5/3 base-3 odometer" and grows like
`(5/3)ⁿ`, while `e` accumulates increments `+1 / +3 / -1` selected by the current
base-3 digit of `c`. The machine HALTS iff it ever reaches `(0,0,c,0,0)`, i.e. iff
the counter `e` ever hits `0`.

## Why it is a Cryptid

Whether `e` ever reaches `0` is governed by the base-3 digit sequence of an
exponentially growing orbit, a Collatz-like statement with no elementary
invariant. Empirically the residues `c mod 3` equidistribute over `{0,1,2}`, so
`e` has average drift `+1` per macro-step; simulating `10⁵` macro-steps (during
which `c` grows past `73000` bits) `e` climbs steadily to about `10⁵` and never
once drops below its initial value `2`. The program therefore most likely does
NOT halt, but a rigorous non-halting proof would require controlling the base-3
digit distribution of the orbit, which is intractable, so it is treated as a
Cryptid.

## What is proven (essentially complete high-level rules)

The lemmas below cover EVERY canonical state (all three residue classes), so they
simulate the machine canonical-to-canonical for arbitrarily long; the only thing
left unproven is that the counter `e` stays positive forever.

* `bootstrap` : `c₀ ⊢* (0,0,1,0,2)`, the first canonical state.
* `macro0` / `macro1` / `macro2` : the canonical → next-canonical macro-steps for
  `c ≡ 0, 1, 2 (mod 3)` respectively — the complete transition table.

The macro-steps are assembled from the reusable phase lemmas `chainG` (the
`R3,R1` growth chain moving `c` into `d` while inflating `a`), `adrain` (the
`R3,R3,R2` three-step super-round that drains `a` back to its residue) and
`ddrain` (the `R5` register-transfer drain moving `d` into `c`).

Author: Claude Opus 4.8
Tokens used: 72500
-/

namespace Sz23_694_unofficial_315

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b+2, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d+1, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d, e+2⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a+1, b, c, d, e⟩
  | _ => none

/-- Opening: `c₀` reaches the first canonical state `(0,0,1,0,2)` (index `c = 1`,
counter `e = 2`) via `R3`, `R4`, `R5`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 1, 0, 2⟩ : Q) := by
  execute fm 3

/-- Growth chain (`R3` then `R1` repeated): with `a ≥ 1` and the `c` register
nonempty, every unit of `c` is moved into `d` while `a` is inflated by one. -/
theorem chainG : ∀ N a D e, (⟨a+1, 0, N, D, e⟩ : Q) [fm]⊢* ⟨a+1+N, 0, 0, D+N, e⟩ := by
  intro N; induction N with
  | zero => intro a D e; rw [show a+1+0 = a+1 from by ring, show D+0 = D from by ring]; finish
  | succ N ih =>
    intro a D e
    step fm; step fm
    apply stepStar_trans (ih (a+1) (D+1) e)
    rw [show a+1+1+N = a+1+(N+1) from by ring, show D+1+N = D+(N+1) from by ring]; finish

/-- Drain super-round (`R3`, `R3`, `R2`): with `c` and `d`-growth done, every three
units of `a` are consumed, adding `2` to `d`, while `b` returns to `0`. -/
theorem adrain : ∀ q a D e, (⟨a+3*q, 0, 0, D, e⟩ : Q) [fm]⊢* ⟨a, 0, 0, D+2*q, e⟩ := by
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

/-- Macro-step for `c ≡ 0 (mod 3)`: `(0,0,3q,0,e+1) ⊢⁺ (0,0,5q+1,0,e+2)`. -/
theorem macro0 : ∀ q e, (⟨0, 0, 3*q, 0, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 5*q+1, 0, e+2⟩ := by
  intro q e
  step fm
  apply stepStar_trans (chainG (3*q) 0 0 e)
  rw [show (0:ℕ)+1+3*q = 1+3*q from by ring, show (0:ℕ)+3*q = 3*q from by ring]
  apply stepStar_trans (adrain q 1 (3*q) e)
  step fm; step fm
  rw [show 3*q+2*q+1 = 5*q+1 from by ring]
  apply stepStar_trans (ddrain (5*q+1) 0 (e+2))
  rw [show (0:ℕ)+(5*q+1) = 5*q+1 from by ring]; finish

/-- Macro-step for `c ≡ 1 (mod 3)`: `(0,0,3q+1,0,e+1) ⊢⁺ (0,0,5q+3,0,e+4)`. -/
theorem macro1 : ∀ q e, (⟨0, 0, 3*q+1, 0, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 5*q+3, 0, e+4⟩ := by
  intro q e
  step fm
  apply stepStar_trans (chainG (3*q+1) 0 0 e)
  rw [show (0:ℕ)+1+(3*q+1) = 2+3*q from by ring, show (0:ℕ)+(3*q+1) = 3*q+1 from by ring]
  apply stepStar_trans (adrain q 2 (3*q+1) e)
  step fm; step fm; step fm; step fm
  rw [show 3*q+1+2*q+1+1 = 5*q+3 from by ring]
  apply stepStar_trans (ddrain (5*q+3) 0 (e+4))
  rw [show (0:ℕ)+(5*q+3) = 5*q+3 from by ring]; finish

/-- Macro-step for `c ≡ 2 (mod 3)`: `(0,0,3q+2,0,e+1) ⊢⁺ (0,0,5q+4,0,e)`. -/
theorem macro2 : ∀ q e, (⟨0, 0, 3*q+2, 0, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 5*q+4, 0, e⟩ := by
  intro q e
  step fm
  apply stepStar_trans (chainG (3*q+2) 0 0 e)
  rw [show (0:ℕ)+1+(3*q+2) = 0+3*(q+1) from by ring, show (0:ℕ)+(3*q+2) = 3*q+2 from by ring]
  apply stepStar_trans (adrain (q+1) 0 (3*q+2) e)
  rw [show (3*q+2)+2*(q+1) = 5*q+4 from by ring]
  apply stepStar_trans (ddrain (5*q+4) 0 e)
  rw [show (0:ℕ)+(5*q+4) = 5*q+4 from by ring]; finish

end Sz23_694_unofficial_315
