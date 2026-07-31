import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #221: [2/15, 1/6, 63/2, 121/3, 25/7, 2/11]

Vector representation:
```
 1 -1 -1  0  0
-1 -1  0  0  0
-1  2  0  1  0
 0 -1  0  0  2
 0  0  2 -1  0
 1  0  0  0 -1
```

This Fractran program may be a Cryptid.

## Orbit structure

The orbit runs through a single canonical family `(0, 0, 0, d, e)` carrying an
exponentially growing "size" register `d` and a slowly-moving counter `e`. Every
canonical state with `d ≥ 1` and `e ≥ 1` maps to the next canonical state by a
clean macro-step whose behaviour depends only on `d mod 3` (writing `d = 3m + r`):

* `r = 0` : `(0,0,0,3m+3,e) ⊢⁺ (0,0,0,4m+5,e+3)`  (`d ↦ 4m+5`, `e += 3`)
* `r = 1` : `(0,0,0,3m+1,e) ⊢⁺ (0,0,0,4m+2,e+1)`  (`d ↦ 4m+2`, `e += 1`)
* `r = 2` : `(0,0,0,3m+2,e) ⊢⁺ (0,0,0,4m+3,e-1)`  (`d ↦ 4m+3`, `e -= 1`)

So `d` is transformed by a "multiply-by-4/3 base-3 odometer" (`d = 3m+r ↦ 4m+r+1`)
and grows like `(4/3)ⁿ`, while the counter `e` accumulates increments `+3 / +1 / -1`
selected by the current base-3 digit of `d`. The machine HALTS iff it ever reaches
`(0,0,0,d,0)`, i.e. iff the counter `e` ever hits `0` (that state drains `d` into
`c` and dead-ends at `(0,0,2d,0,0)`).

This machine is exactly the matrix-similar sibling of #220 with the roles of the
counter and size registers (`d` and `e`) exchanged.

## Why it is a Cryptid

Whether `e` ever reaches `0` is governed by the base-3 digit sequence of an
exponentially growing orbit, a Collatz-like statement with no elementary
invariant. Empirically the residues `d mod 3` equidistribute over `{0,1,2}`, so
`e` has average drift `+1` per macro-step; simulating `2·10⁵` macro-steps (during
which `d` grows past `80000` bits) `e` climbs steadily and never once drops below
its initial value `4`. The program therefore most likely does NOT halt, but a
rigorous non-halting proof would require controlling the base-3 digit distribution
of the orbit, which is intractable, so it is treated as a Cryptid.

## What is proven (essentially complete high-level rules)

The lemmas below cover EVERY canonical state (all three residue classes), so they
simulate the machine canonical-to-canonical for arbitrarily long; the only thing
left unproven is that the counter `e` stays positive forever.

* `bootstrap` : `c₀ ⊢* (0,0,0,1,4)`, the first canonical state.
* `macro0` / `macro1` / `macro2` : the canonical → next-canonical macro-steps for
  `d ≡ 0, 1, 2 (mod 3)` respectively — the complete transition table. Each input
  is written with `e = f+1` so the counter is manifestly `≥ 1`.

The macro-steps are assembled from the reusable phase lemmas `phaseA` (the `R5`
register-transfer drain of `d` into `c`), `phaseC` (the `R3,R1,R1` growth chain
that pumps `c` into `a`) and `phaseD` (the `R3,R2,R2` three-step drain of `a`).

Author: Claude Opus 4.8
Tokens used: 81060
-/

namespace Sz23_694_unofficial_221

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+1, b, c, d, e⟩
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+2, c, d+1, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d, e+2⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+2, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a+1, b, c, d, e⟩
  | _ => none

/-- Opening: `c₀` reaches the first canonical state `(0,0,0,1,4)`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 0, 1, 4⟩ : Q) := by
  execute fm 3

/-- Register-transfer drain (`R5` repeated): with `a = b = 0`, move register `d`
into `c` two units at a time. -/
theorem phaseA : ∀ d c e, (⟨0, 0, c, d, e⟩ : Q) [fm]⊢* ⟨0, 0, c+2*d, 0, e⟩ := by
  intro d
  induction d with
  | zero => intro c e; rw [show c+2*0 = c from by ring]; finish
  | succ d ih =>
    intro c e
    step fm
    apply stepStar_trans (ih (c+2) e)
    rw [show (c+2)+2*d = c+2*(d+1) from by ring]; finish

/-- Growth chain (`R3,R1,R1` repeated): each two units of `c` are pumped into `a`
while `d` grows by one, keeping `b = 0`. -/
theorem phaseC : ∀ K a d e, (⟨a+1, 0, 2*K, d, e⟩ : Q) [fm]⊢* ⟨a+1+K, 0, 0, d+K, e⟩ := by
  intro K
  induction K with
  | zero => intro a d e; rw [show 2*0 = 0 from by ring, show a+1+0 = a+1 from by ring,
      show d+0 = d from by ring]; finish
  | succ K ih =>
    intro a d e
    rw [show 2*(K+1) = 2*K+1+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (a+1) (d+1) e)
    rw [show a+1+1+K = a+1+(K+1) from by ring, show d+1+K = d+(K+1) from by ring]; finish

/-- Three-step drain (`R3,R2,R2` repeated): with `b = c = 0`, every three units of
`a` are consumed while `d` grows by one. -/
theorem phaseD : ∀ K a d e, (⟨a+3*K, 0, 0, d, e⟩ : Q) [fm]⊢* ⟨a, 0, 0, d+K, e⟩ := by
  intro K
  induction K with
  | zero => intro a d e; rw [show a+3*0 = a from by ring, show d+0 = d from by ring]; finish
  | succ K ih =>
    intro a d e
    rw [show a+3*(K+1) = a+3*K+2+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih a (d+1) e)
    rw [show d+1+K = d+(K+1) from by ring]; finish

/-- Macro-step for `d ≡ 0 (mod 3)`: `(0,0,0,3m+3,e+1) ⊢⁺ (0,0,0,4m+5,e+4)`. -/
theorem macro0 : ∀ m e, (⟨0, 0, 0, 3*m+3, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 4*m+5, e+4⟩ := by
  intro m e
  apply stepStar_stepPlus_stepPlus (phaseA (3*m+3) 0 (e+1))
  rw [show (0:ℕ)+2*(3*m+3) = 2*(3*m+3) from by ring]
  step fm
  apply stepStar_trans (phaseC (3*m+3) 0 0 e)
  rw [show 0+1+(3*m+3) = 1+3*(m+1) from by ring, show (0:ℕ)+(3*m+3) = 3*m+3 from by ring]
  apply stepStar_trans (phaseD (m+1) 1 (3*m+3) e)
  rw [show (3*m+3)+(m+1) = 4*m+4 from by ring]
  step fm; step fm; step fm
  finish

/-- Macro-step for `d ≡ 1 (mod 3)`: `(0,0,0,3m+1,e+1) ⊢⁺ (0,0,0,4m+2,e+2)`. -/
theorem macro1 : ∀ m e, (⟨0, 0, 0, 3*m+1, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 4*m+2, e+2⟩ := by
  intro m e
  apply stepStar_stepPlus_stepPlus (phaseA (3*m+1) 0 (e+1))
  rw [show (0:ℕ)+2*(3*m+1) = 2*(3*m+1) from by ring]
  step fm
  apply stepStar_trans (phaseC (3*m+1) 0 0 e)
  rw [show 0+1+(3*m+1) = 2+3*m from by ring, show (0:ℕ)+(3*m+1) = 3*m+1 from by ring]
  apply stepStar_trans (phaseD m 2 (3*m+1) e)
  rw [show (3*m+1)+m = 4*m+1 from by ring]
  step fm; step fm; step fm
  finish

/-- Macro-step for `d ≡ 2 (mod 3)`: `(0,0,0,3m+2,e+1) ⊢⁺ (0,0,0,4m+3,e)`. -/
theorem macro2 : ∀ m e, (⟨0, 0, 0, 3*m+2, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 4*m+3, e⟩ := by
  intro m e
  apply stepStar_stepPlus_stepPlus (phaseA (3*m+2) 0 (e+1))
  rw [show (0:ℕ)+2*(3*m+2) = 2*(3*m+2) from by ring]
  step fm
  apply stepStar_trans (phaseC (3*m+2) 0 0 e)
  rw [show 0+1+(3*m+2) = 0+3*(m+1) from by ring, show (0:ℕ)+(3*m+2) = 3*m+2 from by ring]
  apply stepStar_trans (phaseD (m+1) 0 (3*m+2) e)
  rw [show (3*m+2)+(m+1) = 4*m+3 from by ring]
  finish

end Sz23_694_unofficial_221
