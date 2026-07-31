import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #469: [7/15, 1/21, 99/7, 4/3, 25/11, 7/2]

Vector representation:
```
 0 -1 -1  1  0
 0 -1  0 -1  0
 0  2  0 -1  1
 2 -1  0  0  0
 0  0  2  0 -1
-1  0  0  1  0
```

This Fractran program may be a Cryptid.

## Orbit structure

This machine differs from #467 only by swapping the order of two `fm` match arms
(`99/7` before `4/3`), but the two are behaviorally identical: whenever both `b ≥ 1`
and `d ≥ 1` the higher-priority `R2` rule fires, so the swapped arms are never in
competition. The orbit therefore has exactly the same shape as #467.

The orbit runs through a single canonical family `(a, 0, 0, 0, e)` carrying a
slowly-moving counter `a` and an exponentially growing "size" `e`. Every canonical
state with `a ≥ 1` and `e ≥ 1` maps to the next canonical state by a clean
macro-step whose behaviour depends only on `e mod 3` (writing `e = 3m + r`):

* `r = 0` : `(a,0,0,0,3m+3) ⊢⁺ (a+3,0,0,0,4m+5)`  (`e ↦ 4m+5`, `a += 3`)
* `r = 1` : `(a,0,0,0,3m+1) ⊢⁺ (a+1,0,0,0,4m+2)`  (`e ↦ 4m+2`, `a += 1`)
* `r = 2` : `(a,0,0,0,3m+2) ⊢⁺ (a-1,0,0,0,4m+3)`  (`e ↦ 4m+3`, `a -= 1`)

So `e` is transformed by a "multiply-by-4/3 base-3 odometer" (`e = 3m+r ↦ 4m+r+1`)
and grows like `(4/3)ⁿ`, while `a` accumulates increments `+3 / +1 / -1` selected by
the current base-3 digit of `e`. The machine HALTS iff it ever reaches
`(0,0,0,0,e)`, i.e. iff the counter `a` ever hits `0` (that state drains `e` into
`c` and dead-ends at `(0,0,2e,0,0)`). This is the same orbit shape as machine #220
and #467 with the counter and size registers permuted.

## Why it is a Cryptid

Whether `a` ever reaches `0` is governed by the base-3 digit sequence of an
exponentially growing orbit, a Collatz-like statement with no elementary
invariant. Empirically the residues `e mod 3` equidistribute over `{0,1,2}`, so
`a` has average drift `+1` per macro-step; simulating `10^5` macro-steps (during
which `e` grows past `40000` bits) `a` climbs steadily and never once drops below
its initial value `4`. The program therefore most likely does NOT halt, but a
rigorous non-halting proof would require controlling the base-3 digit distribution
of the orbit, which is intractable, so it is treated as a Cryptid.

## What is proven (essentially complete high-level rules)

The lemmas below cover EVERY canonical state (all three residue classes), so they
simulate the machine canonical-to-canonical for arbitrarily long; the only thing
left unproven is that the counter `a` stays positive forever.

* `bootstrap` : `c₀ ⊢* (4,0,0,0,1)`, the first canonical state.
* `macro0` / `macro1` / `macro2` : the canonical → next-canonical macro-steps for
  `e ≡ 0, 1, 2 (mod 3)` respectively — the complete transition table. Each input
  is written with `a = a+1` so the counter is manifestly `≥ 1`.

The macro-steps are assembled from the reusable phase lemmas `phaseA` (the `R5`
register-transfer drain of `e` into `c`), `phaseB` (the growth chain that pumps `c`
into `d` while regrowing `e`) and `phaseC` (the three-step drain of `d`), finished
by a short `mod 3` odometer tail.

Author: Claude
Tokens used: 45970
-/

namespace Sz23_694_unofficial_469

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b+1, c, d+1, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+2, c, d, e+1⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+2, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | _ => none

/-- Opening: `c₀` reaches the first canonical state `(4,0,0,0,1)`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨4, 0, 0, 0, 1⟩ : Q) := by
  execute fm 4

/-- Register-transfer drain (`R5` repeated): with `b = d = 0`, move register `e`
into `c` two units at a time. -/
theorem phaseA : ∀ E a C, (⟨a, 0, C, 0, E⟩ : Q) [fm]⊢* ⟨a, 0, C+2*E, 0, 0⟩ := by
  intro E
  induction E with
  | zero => intro a C; rw [show C+2*0 = C from by ring]; finish
  | succ E ih =>
    intro a C
    step fm
    apply stepStar_trans (ih a (C+2))
    rw [show (C+2)+2*E = C+2*(E+1) from by ring]; finish

/-- Growth chain (repeated): with `b = 0` and `d ≥ 1`, each two units of
`c` are pumped into `d` while `e` grows by one. -/
theorem phaseB : ∀ K a d e, (⟨a, 0, 2*K, d+1, e⟩ : Q) [fm]⊢* ⟨a, 0, 0, d+1+K, e+K⟩ := by
  intro K
  induction K with
  | zero =>
    intro a d e
    rw [show 2*0 = 0 from by ring, show d+1+0 = d+1 from by ring, show e+0 = e from by ring]
    finish
  | succ K ih =>
    intro a d e
    rw [show 2*(K+1) = 2*K+1+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih a (d+1) (e+1))
    rw [show d+1+1+K = d+1+(K+1) from by ring, show e+1+K = e+(K+1) from by ring]; finish

/-- Three-step drain (repeated): with `b = c = 0`, every three units of
`d` are consumed while `e` grows by one. -/
theorem phaseC : ∀ K a d e, (⟨a, 0, 0, d+3*K, e⟩ : Q) [fm]⊢* ⟨a, 0, 0, d, e+K⟩ := by
  intro K
  induction K with
  | zero => intro a d e; rw [show d+3*0 = d from by ring, show e+0 = e from by ring]; finish
  | succ K ih =>
    intro a d e
    rw [show d+3*(K+1) = d+3*K+1+1+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih a d (e+1))
    rw [show e+1+K = e+(K+1) from by ring]; finish

/-- Macro-step for `e ≡ 0 (mod 3)`: `(a+1,0,0,0,3m+3) ⊢⁺ (a+4,0,0,0,4m+5)`. -/
theorem macro0 : ∀ a m, (⟨a+1, 0, 0, 0, 3*m+3⟩ : Q) [fm]⊢⁺ ⟨a+4, 0, 0, 0, 4*m+5⟩ := by
  intro a m
  apply stepStar_stepPlus_stepPlus (phaseA (3*m+3) (a+1) 0)
  rw [show (0:ℕ)+2*(3*m+3) = 2*(3*m+3) from by ring]
  step fm
  apply stepStar_trans (phaseB (3*m+3) a 0 0)
  rw [show (0:ℕ)+1+(3*m+3) = 1+3*(m+1) from by ring, show (0:ℕ)+(3*m+3) = 3*m+3 from by ring]
  apply stepStar_trans (phaseC (m+1) a 1 (3*m+3))
  rw [show (3*m+3)+(m+1) = 4*m+4 from by ring]
  step fm; step fm; step fm
  finish

/-- Macro-step for `e ≡ 1 (mod 3)`: `(a+1,0,0,0,3m+1) ⊢⁺ (a+2,0,0,0,4m+2)`. -/
theorem macro1 : ∀ a m, (⟨a+1, 0, 0, 0, 3*m+1⟩ : Q) [fm]⊢⁺ ⟨a+2, 0, 0, 0, 4*m+2⟩ := by
  intro a m
  apply stepStar_stepPlus_stepPlus (phaseA (3*m+1) (a+1) 0)
  rw [show (0:ℕ)+2*(3*m+1) = 2*(3*m+1) from by ring]
  step fm
  apply stepStar_trans (phaseB (3*m+1) a 0 0)
  rw [show (0:ℕ)+1+(3*m+1) = 2+3*m from by ring, show (0:ℕ)+(3*m+1) = 3*m+1 from by ring]
  apply stepStar_trans (phaseC m a 2 (3*m+1))
  rw [show (3*m+1)+m = 4*m+1 from by ring]
  step fm; step fm; step fm
  finish

/-- Macro-step for `e ≡ 2 (mod 3)`: `(a+1,0,0,0,3m+2) ⊢⁺ (a,0,0,0,4m+3)`. -/
theorem macro2 : ∀ a m, (⟨a+1, 0, 0, 0, 3*m+2⟩ : Q) [fm]⊢⁺ ⟨a, 0, 0, 0, 4*m+3⟩ := by
  intro a m
  apply stepStar_stepPlus_stepPlus (phaseA (3*m+2) (a+1) 0)
  rw [show (0:ℕ)+2*(3*m+2) = 2*(3*m+2) from by ring]
  step fm
  apply stepStar_trans (phaseB (3*m+2) a 0 0)
  rw [show (0:ℕ)+1+(3*m+2) = 0+3*(m+1) from by ring, show (0:ℕ)+(3*m+2) = 3*m+2 from by ring]
  apply stepStar_trans (phaseC (m+1) a 0 (3*m+2))
  rw [show (3*m+2)+(m+1) = 4*m+3 from by ring]
  finish

end Sz23_694_unofficial_469
