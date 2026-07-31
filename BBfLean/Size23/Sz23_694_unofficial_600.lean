import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #600: [9/10, 1/24, 14/3, 11/2, 5/7, 3/11]

Vector representation:
```
-1  2 -1  0  0
-3 -1  0  0  0
 1 -1  0  1  0
-1  0  0  0  1
 0  0  1 -1  0
 0  1  0  0 -1
```

This Fractran program may be a Cryptid.

## Orbit structure

The orbit runs through a single canonical family `(0, 0, 0, d, e)` carrying an
exponentially growing register `d` (register `2`) and a small counter `e`
(register `7`). Every canonical state with `e ≥ 1` maps to the next canonical
state by a clean macro-step whose behaviour depends only on `d mod 4` (writing
`d = 4k + j`):

* `j = 0` : `(0,0,0,4k,  e+1) ⊢⁺ (0,0,0,7k+1, e+1)`  (`e` unchanged)
* `j = 1` : `(0,0,0,4k+1,e+1) ⊢⁺ (0,0,0,7k+3, e+2)`  (`e += 1`)
* `j = 2` : `(0,0,0,4k+2,e+1) ⊢⁺ (0,0,0,7k+5, e+3)`  (`e += 2`)
* `j = 3` : `(0,0,0,4k+3,e+1) ⊢⁺ (0,0,0,7k+6, e)`    (`e -= 1`)

So `d` is transformed by a "multiply-by-7/4 base-4 odometer" and grows like
`(7/4)ⁿ`, while `e` accumulates the increments `0 / +1 / +2 / -1` selected by the
current base-4 digit of `d`. The machine HALTS iff it ever reaches a canonical
state with `e = 0`, since then register `7` can never be refilled and the orbit
drains `d` into register `3` and gets stuck at `(0,0,d,0,0)`.

## Why it is a Cryptid

Whether `e` ever reaches `0` is governed by the base-4 digit sequence of an
exponentially growing orbit, a Collatz-like statement with no elementary
invariant. `e` decreases (by exactly one) precisely on the steps where `d ≡ 3
(mod 4)`; the length of a maximal run of such steps equals the `4`-adic valuation
of `d+1`, which is number-theoretically unpredictable. Empirically the residues
`d mod 4` equidistribute, so `e` has average drift `+1/2` per macro-step;
simulating `6·10⁶` raw steps (during which `d` grows past `200000`) the machine
never halts, and after the very first steps `e` climbs steadily to about `22` and
never once drops back to `0`. The program therefore most likely does NOT halt,
but a rigorous non-halting proof would require controlling the base-4 digit
distribution of the orbit, which is intractable, so it is treated as a Cryptid.

## What is proven (essentially complete high-level rules)

The lemmas below cover EVERY canonical state (all four residue classes), so they
simulate the machine canonical-to-canonical for arbitrarily long; the only thing
left unproven is that the counter `e` stays positive forever.

* `bootstrap` : `c₀ ⊢* (0,0,0,0,1)`, the first canonical state.
* `macro0` / `macro1` / `macro2` / `macro3` : the canonical → next-canonical
  macro-steps for `d ≡ 0, 1, 2, 3 (mod 4)` respectively — the complete
  transition table.

The macro-steps are assembled from the reusable phase lemmas `dDrain` (the `R5`
register-transfer moving `d` into `c`), `chainB` (the `R3,R1` growth chain) and
`drainB` (the `R3,R3,R3,R2` four-step drain super-round).

Author: Claude Opus 4.8
Tokens used: 82167
-/

namespace Sz23_694_unofficial_600

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b, c+1, d, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a+3, b+1, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+1, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b+1, c, d, e⟩
  | _ => none

/-- Register-transfer (`R5` repeated): with `a = b = 0`, move register `d` into
register `c`. -/
theorem dDrain : ∀ D C ee, (⟨0, 0, C, D, ee⟩ : Q) [fm]⊢* ⟨0, 0, C+D, 0, ee⟩ := by
  intro D; induction D with
  | zero => intro C ee; rw [show C+0 = C from by ring]; finish
  | succ D ih =>
    intro C ee
    step fm
    apply stepStar_trans (ih (C+1) ee)
    rw [show C+1+D = C+(D+1) from by ring]; finish

/-- Growth chain (`R3` then `R1` repeated): with `a = 0`, each unit of register
`c` is consumed, adding `1` to `b` and `1` to `d`. -/
theorem chainB : ∀ C B D ee, (⟨0, B+1, C, D, ee⟩ : Q) [fm]⊢* ⟨0, B+1+C, 0, D+C, ee⟩ := by
  intro C; induction C with
  | zero => intro B D ee; rw [show B+1+0 = B+1 from by ring, show D+0 = D from by ring]; finish
  | succ C ih =>
    intro B D ee
    step fm; step fm
    apply stepStar_trans (ih (B+1) (D+1) ee)
    rw [show B+1+1+C = B+1+(C+1) from by ring, show D+1+C = D+(C+1) from by ring]; finish

/-- Drain super-round (`R3`, `R3`, `R3`, `R2`): with `c = 0`, every four units of
register `b` are consumed while `3` is added to `d`. -/
theorem drainB : ∀ q B D ee, (⟨0, B+4*q, 0, D, ee⟩ : Q) [fm]⊢* ⟨0, B, 0, D+3*q, ee⟩ := by
  intro q; induction q with
  | zero => intro B D ee; rw [show B+4*0 = B from by ring, show D+3*0 = D from by ring]; finish
  | succ q ih =>
    intro B D ee
    rw [show B+4*(q+1) = B+4*q+3+1 from by ring]
    step fm; step fm; step fm; step fm
    apply stepStar_trans (ih B (D+3) ee)
    rw [show D+3+3*q = D+3*(q+1) from by ring]; finish

/-- Macro-step for `d ≡ 0 (mod 4)`: `(0,0,0,4k,e+1) ⊢⁺ (0,0,0,7k+1,e+1)`. -/
theorem macro0 : ∀ f k, (⟨0, 0, 0, 4*k, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 7*k+1, f+1⟩ := by
  intro f k
  apply stepStar_stepPlus_stepPlus (dDrain (4*k) 0 (f+1))
  rw [show (0:ℕ)+4*k = 4*k from by ring]
  step fm
  apply stepStar_trans (chainB (4*k) 0 0 f)
  rw [show (0:ℕ)+1+4*k = 1+4*k from by ring, show (0:ℕ)+4*k = 4*k from by ring]
  apply stepStar_trans (drainB k 1 (4*k) f)
  rw [show 4*k+3*k = 7*k from by ring]
  step fm; step fm; finish

/-- Macro-step for `d ≡ 1 (mod 4)`: `(0,0,0,4k+1,e+1) ⊢⁺ (0,0,0,7k+3,e+2)`. -/
theorem macro1 : ∀ f k, (⟨0, 0, 0, 4*k+1, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 7*k+3, f+2⟩ := by
  intro f k
  apply stepStar_stepPlus_stepPlus (dDrain (4*k+1) 0 (f+1))
  rw [show (0:ℕ)+(4*k+1) = 4*k+1 from by ring]
  step fm
  apply stepStar_trans (chainB (4*k+1) 0 0 f)
  rw [show (0:ℕ)+1+(4*k+1) = 2+4*k from by ring, show (0:ℕ)+(4*k+1) = 4*k+1 from by ring]
  apply stepStar_trans (drainB k 2 (4*k+1) f)
  rw [show (4*k+1)+3*k = 7*k+1 from by ring]
  step fm; step fm; step fm; step fm; finish

/-- Macro-step for `d ≡ 2 (mod 4)`: `(0,0,0,4k+2,e+1) ⊢⁺ (0,0,0,7k+5,e+3)`. -/
theorem macro2 : ∀ f k, (⟨0, 0, 0, 4*k+2, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 7*k+5, f+3⟩ := by
  intro f k
  apply stepStar_stepPlus_stepPlus (dDrain (4*k+2) 0 (f+1))
  rw [show (0:ℕ)+(4*k+2) = 4*k+2 from by ring]
  step fm
  apply stepStar_trans (chainB (4*k+2) 0 0 f)
  rw [show (0:ℕ)+1+(4*k+2) = 3+4*k from by ring, show (0:ℕ)+(4*k+2) = 4*k+2 from by ring]
  apply stepStar_trans (drainB k 3 (4*k+2) f)
  rw [show (4*k+2)+3*k = 7*k+2 from by ring]
  step fm; step fm; step fm; step fm; step fm; step fm; finish

/-- Macro-step for `d ≡ 3 (mod 4)`: `(0,0,0,4k+3,e+1) ⊢⁺ (0,0,0,7k+6,e)`. This is
the only rule that decreases `e`, and hence the only way the machine can halt. -/
theorem macro3 : ∀ f k, (⟨0, 0, 0, 4*k+3, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 7*k+6, f⟩ := by
  intro f k
  apply stepStar_stepPlus_stepPlus (dDrain (4*k+3) 0 (f+1))
  rw [show (0:ℕ)+(4*k+3) = 4*k+3 from by ring]
  step fm
  apply stepStar_trans (chainB (4*k+3) 0 0 f)
  rw [show (0:ℕ)+1+(4*k+3) = 0+4*(k+1) from by ring, show (0:ℕ)+(4*k+3) = 4*k+3 from by ring]
  apply stepStar_trans (drainB (k+1) 0 (4*k+3) f)
  rw [show (4*k+3)+3*(k+1) = 7*k+6 from by ring]; finish

/-- Opening: `c₀` reaches the first canonical state `(0,0,0,0,1)` via `R4`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 0, 0, 1⟩ : Q) := by
  execute fm 1

end Sz23_694_unofficial_600
