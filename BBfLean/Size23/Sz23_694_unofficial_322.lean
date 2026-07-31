import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #322: [4/15, 1/54, 21/2, 11/3, 5/7, 3/11]

Vector representation:
```
 2 -1 -1  0  0
-1 -3  0  0  0
-1  1  0  1  0
 0 -1  0  0  1
 0  0  1 -1  0
 0  1  0  0 -1
```

This Fractran program may be a Cryptid. It is overwhelmingly likely NOT to halt.

## Orbit structure

This machine is the fraction-order swap of #77 (the first two fractions are
exchanged, i.e. the register-transfer rule `b+1,c+1 ⊢ a+2` is given priority over
the drain rule `a+1,b+3 ⊢ ·`). The swapped priority never actually manifests in the
reachable orbit — the two rules only conflict when `a,b,c` are simultaneously
positive, which never happens along the orbit — so the induced canonical dynamics
are identical to #77.

The orbit runs through a single canonical family `(0, 0, c, 0, e)` carrying an
exponentially growing "size" `c` and a slowly-moving counter `e`. Every canonical
state with `e ≥ 1` maps to the next canonical state by a clean macro-step whose
behaviour depends only on `c mod 4` (writing `c = 4q + r`):

* `r = 1` : `(0,0,4q+1,0,e+1) ⊢⁺ (0,0,7q+2,0,e+2)`  (`c ↦ 7q+2`, `e += 1`)
* `r = 2` : `(0,0,4q+2,0,e+1) ⊢⁺ (0,0,7q+4,0,e+3)`  (`c ↦ 7q+4`, `e += 2`)
* `r = 3` : `(0,0,4q+3,0,e+1) ⊢⁺ (0,0,7q+5,0,e)`    (`c ↦ 7q+5`, `e -= 1`)
* `r = 0` : `(0,0,4q+4,0,e+1) ⊢⁺ (0,0,7q+7,0,e+1)`  (`c ↦ 7q+7`, `e += 0`)

So `c` is transformed by a "multiply-by-7/4 base-4 odometer" and grows like
`(7/4)ⁿ`, while `e` accumulates increments `+1 / +2 / -1 / 0` selected by the
current base-4 digit of `c`. The machine HALTS iff it ever reaches `(0,0,c,0,0)`,
i.e. iff the counter `e` ever hits `0` (in which case no rule can fire).

## Why it is a Cryptid

Whether `e` ever reaches `0` is governed by the base-4 digit sequence of an
exponentially growing orbit, a Collatz-like statement with no elementary
invariant. Only the digits `c ≡ 3 (mod 4)` decrease the counter (by `1`), while the
other three residues keep it flat or grow it; controlling how often those dips
occur is exactly the Collatz-hard part. Empirically the residues `c mod 4`
equidistribute, so `e` has average drift `+0.5` per macro-step; simulating `10⁵`
macro-steps (during which `c` grows past `24000` digits) `e` climbs steadily to
about `5·10⁴` and NEVER once drops below its initial value `1`. The program
therefore most likely does NOT halt, but a rigorous non-halting proof would require
controlling the base-4 digit distribution of the orbit, which is intractable, so it
is treated as a Cryptid.

## What is proven (essentially complete high-level rules)

The lemmas below cover EVERY reachable canonical state (all four residue classes
`c mod 4`, all with `c ≥ 1`), so they simulate the machine canonical-to-canonical
for arbitrarily long; the only thing left unproven is that the counter `e` stays
positive forever.

* `bootstrap` : `c₀ ⊢* (0,0,1,0,1)`, the first canonical state.
* `macro1` / `macro2` / `macro3` / `macro0` : the canonical → next-canonical
  macro-steps for `c ≡ 1, 2, 3, 0 (mod 4)` respectively — the complete table.

The macro-steps are assembled from the reusable phase lemmas `openChain` (the
`R3,Move` growth chain that drains `c` into `a`/`d`), `acycle` (the `R3,R3,R3,Bdrain`
four-step super-round that drains `a` by `4` while adding `3` to `d`) and
`ddrain` (the `R5` register-transfer drain of `d` into `c`).

Author: Claude
Tokens used: 47555
-/

namespace Sz23_694_unofficial_322

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b+3, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d+1, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b+1, c, d, e⟩
  | _ => none

/-- Opening: `c₀` reaches the first canonical state `(0,0,1,0,1)` (index `c = 1`,
counter `e = 1`) via `R3`, `R4`, `R5`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 1, 0, 1⟩ : Q) := by
  execute fm 3

/-- Growth chain (`R3` then `Move` repeated): with `a ≥ 1`, each unit of register
`c` is moved into `d` while `a` grows by `1` and `b` returns to `0`. -/
theorem openChain : ∀ N a d e, (⟨a+1, 0, N, d, e⟩ : Q) [fm]⊢* ⟨a+1+N, 0, 0, d+N, e⟩ := by
  intro N; induction N with
  | zero =>
    intro a d e
    rw [show a+1+0 = a+1 from by ring, show d+0 = d from by ring]; finish
  | succ N ih =>
    intro a d e
    step fm; step fm
    apply stepStar_trans (ih (a+1) (d+1) e)
    rw [show a+1+1+N = a+1+(N+1) from by ring, show d+1+N = d+(N+1) from by ring]; finish

/-- Drain super-round (`R3`, `R3`, `R3`, `Bdrain`): with `c` and `b` empty, every four
units of `a` are consumed, adding `3` to `d`. -/
theorem acycle : ∀ q a d e, (⟨4*q+a, 0, 0, d, e⟩ : Q) [fm]⊢* ⟨a, 0, 0, d+3*q, e⟩ := by
  intro q; induction q with
  | zero =>
    intro a d e
    rw [show 4*0+a = a from by ring, show d+3*0 = d from by ring]; finish
  | succ q ih =>
    intro a d e
    rw [show 4*(q+1)+a = 4*q+a+4 from by ring]
    step fm; step fm; step fm; step fm
    apply stepStar_trans (ih a (d+3) e)
    rw [show d+3+3*q = d+3*(q+1) from by ring]; finish

/-- Register-transfer drain (`R5` repeated): move register `d` into `c`. -/
theorem ddrain : ∀ D C e, (⟨0, 0, C, D, e⟩ : Q) [fm]⊢* ⟨0, 0, C+D, 0, e⟩ := by
  intro D; induction D with
  | zero => intro C e; rw [show C+0 = C from by ring]; finish
  | succ D ih =>
    intro C e
    step fm
    apply stepStar_trans (ih (C+1) e)
    rw [show C+1+D = C+(D+1) from by ring]; finish

/-- Macro-step for `c ≡ 1 (mod 4)`: `(0,0,4q+1,0,e+1) ⊢⁺ (0,0,7q+2,0,e+2)`. -/
theorem macro1 : ∀ q e, (⟨0, 0, 4*q+1, 0, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 7*q+2, 0, e+2⟩ := by
  intro q e
  step fm; step fm
  apply stepStar_trans (openChain (4*q) 1 0 e)
  rw [show 1+1+4*q = 4*q+2 from by ring, show 0+4*q = 4*q from by ring]
  apply stepStar_trans (acycle q 2 (4*q) e)
  rw [show 4*q+3*q = 7*q from by ring]
  step fm; step fm; step fm; step fm
  apply stepStar_trans (ddrain (7*q+2) 0 (e+2))
  rw [show 0+(7*q+2) = 7*q+2 from by ring]; finish

/-- Macro-step for `c ≡ 2 (mod 4)`: `(0,0,4q+2,0,e+1) ⊢⁺ (0,0,7q+4,0,e+3)`. -/
theorem macro2 : ∀ q e, (⟨0, 0, 4*q+2, 0, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 7*q+4, 0, e+3⟩ := by
  intro q e
  step fm; step fm
  apply stepStar_trans (openChain (4*q+1) 1 0 e)
  rw [show 1+1+(4*q+1) = 4*q+3 from by ring, show 0+(4*q+1) = 4*q+1 from by ring]
  apply stepStar_trans (acycle q 3 (4*q+1) e)
  rw [show 4*q+1+3*q = 7*q+1 from by ring]
  step fm; step fm; step fm; step fm; step fm; step fm
  apply stepStar_trans (ddrain (7*q+4) 0 (e+3))
  rw [show 0+(7*q+4) = 7*q+4 from by ring]; finish

/-- Macro-step for `c ≡ 3 (mod 4)`: `(0,0,4q+3,0,e+1) ⊢⁺ (0,0,7q+5,0,e)`. -/
theorem macro3 : ∀ q e, (⟨0, 0, 4*q+3, 0, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 7*q+5, 0, e⟩ := by
  intro q e
  step fm; step fm
  apply stepStar_trans (openChain (4*q+2) 1 0 e)
  rw [show 1+1+(4*q+2) = 4*(q+1)+0 from by ring, show 0+(4*q+2) = 4*q+2 from by ring]
  apply stepStar_trans (acycle (q+1) 0 (4*q+2) e)
  rw [show 4*q+2+3*(q+1) = 7*q+5 from by ring]
  apply stepStar_trans (ddrain (7*q+5) 0 e)
  rw [show 0+(7*q+5) = 7*q+5 from by ring]; finish

/-- Macro-step for `c ≡ 0 (mod 4)` (with `c ≥ 4`): `(0,0,4q+4,0,e+1) ⊢⁺
(0,0,7q+7,0,e+1)`. -/
theorem macro0 : ∀ q e, (⟨0, 0, 4*q+4, 0, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 7*q+7, 0, e+1⟩ := by
  intro q e
  step fm; step fm
  apply stepStar_trans (openChain (4*q+3) 1 0 e)
  rw [show 1+1+(4*q+3) = 4*(q+1)+1 from by ring, show 0+(4*q+3) = 4*q+3 from by ring]
  apply stepStar_trans (acycle (q+1) 1 (4*q+3) e)
  rw [show 4*q+3+3*(q+1) = 7*q+6 from by ring]
  step fm; step fm
  apply stepStar_trans (ddrain (7*q+7) 0 (e+1))
  rw [show 0+(7*q+7) = 7*q+7 from by ring]; finish

end Sz23_694_unofficial_322
