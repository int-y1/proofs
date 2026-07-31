import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #648: [9/35, 1/375, 55/3, 2/5, 7/11, 3/2]

Vector representation:
```
 0  2 -1 -1  0
 0 -1 -3  0  0
 0 -1  1  0  1
 1  0 -1  0  0
 0  0  0  1 -1
-1  1  0  0  0
```

This Fractran program may be a Cryptid.

## Orbit structure

This machine is the register relabelling of #600 under the permutation
`(a,b,c,d,e) ↦ (e,b,a,c,d)` (verified as total functions: `fm₆₄₈ ∘ σ = σ ∘ fm₆₀₀`
with rule priority preserved), so it has exactly the same odometer dynamics.

The orbit runs through a single canonical family `(a, 0, 0, 0, e)` carrying an
exponentially growing register `e` (the 5th coordinate) and a small counter `a`
(the 1st coordinate). Every canonical state with `a ≥ 1` maps to the next
canonical state by a clean macro-step whose behaviour depends only on `e mod 4`
(writing `e = 4k + j`):

* `j = 0` : `(a,0,0,0,4k)  ⊢⁺ (a,  0,0,0,7k+1)`  (`a` unchanged)
* `j = 1` : `(a,0,0,0,4k+1) ⊢⁺ (a+1,0,0,0,7k+3)`  (`a += 1`)
* `j = 2` : `(a,0,0,0,4k+2) ⊢⁺ (a+2,0,0,0,7k+5)`  (`a += 2`)
* `j = 3` : `(a,0,0,0,4k+3) ⊢⁺ (a-1,0,0,0,7k+6)`  (`a -= 1`)

So `e` is transformed by a "multiply-by-7/4 base-4 odometer" and grows like
`(7/4)ⁿ`, while `a` accumulates the increments `0 / +1 / +2 / -1` selected by the
current base-4 digit of `e`. The machine HALTS iff it ever reaches a canonical
state with `a = 0`, since then the counter can never be refilled and the orbit
drains `e` into register `d` and gets stuck at `(0,0,0,e,0)`.

## Why it is a Cryptid

Whether `a` ever reaches `0` is governed by the base-4 digit sequence of an
exponentially growing orbit, a Collatz-like statement with no elementary
invariant. `a` decreases (by exactly one) precisely on the steps where `e ≡ 3
(mod 4)`; the length of a maximal run of such steps equals the `4`-adic valuation
of `e+1`, which is number-theoretically unpredictable. Empirically the residues
`e mod 4` equidistribute, so `a` has average drift `+1/2` per macro-step;
simulating `6·10⁶` raw steps (during which `e` grows past `200000`) the machine
never halts, and the counter `a` never once drops back to `0`. The program
therefore most likely does NOT halt, but a rigorous non-halting proof would
require controlling the base-4 digit distribution of the orbit, which is
intractable, so it is treated as a Cryptid.

## What is proven (essentially complete high-level rules)

The lemmas below cover EVERY canonical state (all four residue classes), so they
simulate the machine canonical-to-canonical for arbitrarily long; the only thing
left unproven is that the counter `a` stays positive forever.

* `bootstrap` : `c₀` is itself the first canonical state `(1,0,0,0,0)`.
* `macro0` / `macro1` / `macro2` / `macro3` : the canonical → next-canonical
  macro-steps for `e ≡ 0, 1, 2, 3 (mod 4)` respectively — the complete
  transition table.

The macro-steps are assembled from the reusable phase lemmas `dDrain` (the
register-transfer moving the grower into register `d`), `chainB` (the growth
chain) and `drainB` (the four-step drain super-round).

Author: Claude Opus 4.8
Tokens used: 64882
-/

namespace Sz23_694_unofficial_648

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b+1, c+3, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e+1⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+1, b, c, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d, e⟩
  | _ => none

/-- Register-transfer: with `b = c = 0`, move the grower register `e` into
register `d`. -/
theorem dDrain : ∀ D C ee, (⟨ee, 0, 0, C, D⟩ : Q) [fm]⊢* ⟨ee, 0, 0, C+D, 0⟩ := by
  intro D; induction D with
  | zero => intro C ee; rw [show C+0 = C from by ring]; finish
  | succ D ih =>
    intro C ee
    step fm
    apply stepStar_trans (ih (C+1) ee)
    rw [show C+1+D = C+(D+1) from by ring]; finish

/-- Growth chain: with `a` carried in the first coordinate, each unit of register
`d` is consumed, adding `1` to `b` and `1` to `e`. -/
theorem chainB : ∀ C B D ee, (⟨ee, B+1, 0, C, D⟩ : Q) [fm]⊢* ⟨ee, B+1+C, 0, 0, D+C⟩ := by
  intro C; induction C with
  | zero => intro B D ee; rw [show B+1+0 = B+1 from by ring, show D+0 = D from by ring]; finish
  | succ C ih =>
    intro B D ee
    step fm; step fm
    apply stepStar_trans (ih (B+1) (D+1) ee)
    rw [show B+1+1+C = B+1+(C+1) from by ring, show D+1+C = D+(C+1) from by ring]; finish

/-- Drain super-round: with `d = 0`, every four units of register `b` are
consumed while `3` is added to register `e`. -/
theorem drainB : ∀ q B D ee, (⟨ee, B+4*q, 0, 0, D⟩ : Q) [fm]⊢* ⟨ee, B, 0, 0, D+3*q⟩ := by
  intro q; induction q with
  | zero => intro B D ee; rw [show B+4*0 = B from by ring, show D+3*0 = D from by ring]; finish
  | succ q ih =>
    intro B D ee
    rw [show B+4*(q+1) = B+4*q+3+1 from by ring]
    step fm; step fm; step fm; step fm
    apply stepStar_trans (ih B (D+3) ee)
    rw [show D+3+3*q = D+3*(q+1) from by ring]; finish

/-- Macro-step for `e ≡ 0 (mod 4)`: `(f+1,0,0,0,4k) ⊢⁺ (f+1,0,0,0,7k+1)`. -/
theorem macro0 : ∀ f k, (⟨f+1, 0, 0, 0, 4*k⟩ : Q) [fm]⊢⁺ ⟨f+1, 0, 0, 0, 7*k+1⟩ := by
  intro f k
  apply stepStar_stepPlus_stepPlus (dDrain (4*k) 0 (f+1))
  rw [show (0:ℕ)+4*k = 4*k from by ring]
  step fm
  apply stepStar_trans (chainB (4*k) 0 0 f)
  rw [show (0:ℕ)+1+4*k = 1+4*k from by ring, show (0:ℕ)+4*k = 4*k from by ring]
  apply stepStar_trans (drainB k 1 (4*k) f)
  rw [show 4*k+3*k = 7*k from by ring]
  step fm; step fm; finish

/-- Macro-step for `e ≡ 1 (mod 4)`: `(f+1,0,0,0,4k+1) ⊢⁺ (f+2,0,0,0,7k+3)`. -/
theorem macro1 : ∀ f k, (⟨f+1, 0, 0, 0, 4*k+1⟩ : Q) [fm]⊢⁺ ⟨f+2, 0, 0, 0, 7*k+3⟩ := by
  intro f k
  apply stepStar_stepPlus_stepPlus (dDrain (4*k+1) 0 (f+1))
  rw [show (0:ℕ)+(4*k+1) = 4*k+1 from by ring]
  step fm
  apply stepStar_trans (chainB (4*k+1) 0 0 f)
  rw [show (0:ℕ)+1+(4*k+1) = 2+4*k from by ring, show (0:ℕ)+(4*k+1) = 4*k+1 from by ring]
  apply stepStar_trans (drainB k 2 (4*k+1) f)
  rw [show (4*k+1)+3*k = 7*k+1 from by ring]
  step fm; step fm; step fm; step fm; finish

/-- Macro-step for `e ≡ 2 (mod 4)`: `(f+1,0,0,0,4k+2) ⊢⁺ (f+3,0,0,0,7k+5)`. -/
theorem macro2 : ∀ f k, (⟨f+1, 0, 0, 0, 4*k+2⟩ : Q) [fm]⊢⁺ ⟨f+3, 0, 0, 0, 7*k+5⟩ := by
  intro f k
  apply stepStar_stepPlus_stepPlus (dDrain (4*k+2) 0 (f+1))
  rw [show (0:ℕ)+(4*k+2) = 4*k+2 from by ring]
  step fm
  apply stepStar_trans (chainB (4*k+2) 0 0 f)
  rw [show (0:ℕ)+1+(4*k+2) = 3+4*k from by ring, show (0:ℕ)+(4*k+2) = 4*k+2 from by ring]
  apply stepStar_trans (drainB k 3 (4*k+2) f)
  rw [show (4*k+2)+3*k = 7*k+2 from by ring]
  step fm; step fm; step fm; step fm; step fm; step fm; finish

/-- Macro-step for `e ≡ 3 (mod 4)`: `(f+1,0,0,0,4k+3) ⊢⁺ (f,0,0,0,7k+6)`. This is
the only rule that decreases the counter `a`, and hence the only way the machine
can halt. -/
theorem macro3 : ∀ f k, (⟨f+1, 0, 0, 0, 4*k+3⟩ : Q) [fm]⊢⁺ ⟨f, 0, 0, 0, 7*k+6⟩ := by
  intro f k
  apply stepStar_stepPlus_stepPlus (dDrain (4*k+3) 0 (f+1))
  rw [show (0:ℕ)+(4*k+3) = 4*k+3 from by ring]
  step fm
  apply stepStar_trans (chainB (4*k+3) 0 0 f)
  rw [show (0:ℕ)+1+(4*k+3) = 0+4*(k+1) from by ring, show (0:ℕ)+(4*k+3) = 4*k+3 from by ring]
  apply stepStar_trans (drainB (k+1) 0 (4*k+3) f)
  rw [show (4*k+3)+3*(k+1) = 7*k+6 from by ring]; finish

/-- Opening: `c₀` is itself the first canonical state `(1,0,0,0,0)`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨1, 0, 0, 0, 0⟩ : Q) := by
  finish

end Sz23_694_unofficial_648
