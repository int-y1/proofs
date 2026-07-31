import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #603: [9/10, 1/6, 343/2, 22/3, 5/11, 3/7]

Vector representation:
```
-1  2 -1  0  0
-1 -1  0  0  0
-1  0  0  3  0
 1 -1  0  0  1
 0  0  1  0 -1
 0  1  0 -1  0
```

This Fractran program may be a Cryptid.

## Orbit structure

The orbit runs through a single canonical family `(0, 0, 0, e, D)` carrying an
exponentially growing "size" register `D` (register `e`, position 5) and a slowly
moving counter (register `d`, position 4). Every canonical state with a positive
counter maps to the next canonical state by a clean macro-step whose behaviour
depends only on `D mod 2`:

* `D = 2m`   : `(0,0,0,e+1,2m)   ⊢⁺ (0,0,0,e+3,3m+1)`  (`D ↦ 3m+1`, counter `+= 2`)
* `D = 2m+1` : `(0,0,0,e+1,2m+1) ⊢⁺ (0,0,0,e,3m+2)`    (`D ↦ 3m+2`, counter `-= 1`)

So `D` is transformed by `D ↦ ⌊3D/2⌋ + 1`, a "multiply-by-3/2 base-2 odometer"
growing like `(3/2)ⁿ`, while the counter accumulates increments `+2 / -1` selected
by the current low bit of `D`. Each macro fires `R5` (transfer `D` into `c`), one
`R6` (spending one unit of the counter into `b`), an `R1,R3`-type ascending chain
and an `R2`-draining chain, the even branch finishing with one extra `R3` that
returns `+3` to the counter. The machine HALTS iff it ever reaches
`(0,0,0,0,D)`, i.e. iff the counter ever hits `0`.

This machine is the register-relabel of the accepted Cryptid #602 obtained by
swapping the last two registers `d ↔ e` (`fm₆₀₃ = σ ∘ fm₆₀₂ ∘ σ`, verified as
total functions; the two rules whose order differs never both apply, so priority
is unchanged), so its orbit is governed by the identical `D`/counter recurrence.

## Why it is a Cryptid

Whether the counter ever reaches `0` is governed by the parity sequence of the
exponentially growing `⌊3D/2⌋+1` orbit, a Collatz-like statement with no
elementary invariant (the counter's net change is `+2` per even `D` and `-1` per
odd `D`, so positivity needs the even residues to keep density above `1/3`).
Empirically the low bit of `D` equidistributes, so the counter has average drift
`+1/2` per macro-step; simulating the orbit for `6·10⁶` raw steps (during which
`D` grows past `299091`) the counter never drops below `3`. The program
therefore most likely does NOT halt, but a rigorous non-halting proof would
require controlling the parity distribution of the orbit, which is intractable,
so it is treated as a Cryptid.

## What is proven (essentially complete high-level rules)

The lemmas below cover EVERY canonical state (both parities of `D`), so they
simulate the machine canonical-to-canonical for arbitrarily long; the only thing
left unproven is that the counter stays positive forever.

* `bootstrap` : `c₀ ⊢* (0,0,0,5,1)`, the first canonical state.
* `macro_even` / `macro_odd` : the canonical → next-canonical macro-steps for
  `D` even / odd — the complete transition table.

The macro-steps are assembled from the reusable phase lemmas `ddrain` (the `R5`
register-transfer), `ascend` (the growth chain) and `drainE` / `drainO`
(the drain super-rounds, odd length closing with an extra rule).

Author: Claude
Tokens used: 54452
-/

namespace Sz23_694_unofficial_603

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b, c+1, d, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+3, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+1, b, c, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+1, c, d, e⟩
  | _ => none

/-- Opening: `c₀` reaches the first canonical state `(0,0,0,5,1)` (counter `= 5`,
index `D = 1`). -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 0, 5, 1⟩ : Q) := by
  execute fm 4

/-- Register-transfer (`R5` repeated): move register `e` into `c`. -/
theorem ddrain : ∀ D C e, (⟨0, 0, C, e, D⟩ : Q) [fm]⊢* ⟨0, 0, C+D, e, 0⟩ := by
  intro D; induction D with
  | zero => intro C e; rw [show C+0 = C from by ring]; finish
  | succ D ih =>
    intro C e
    step fm
    apply stepStar_trans (ih (C+1) e)
    rw [show (C+1)+D = C+(D+1) from by ring]; finish

/-- Ascending chain (`R3` then `R1` repeated): with the counter idle, every unit
of register `c` is pumped into `b` and the counter register, doubling into `b`. -/
theorem ascend : ∀ N A d f, (⟨0, A+1, N, f, d⟩ : Q) [fm]⊢* ⟨0, A+1+N, 0, f, d+N⟩ := by
  intro N; induction N with
  | zero => intro A d f; rw [show A+1+0 = A+1 from by ring, show d+0 = d from by ring]; finish
  | succ N ih =>
    intro A d f
    step fm; step fm
    apply stepStar_trans (ih (A+1) (d+1) f)
    rw [show (A+1)+1+N = A+1+(N+1) from by ring, show (d+1)+N = d+(N+1) from by ring]; finish

/-- Draining super-round, even length (`R3`, `R2` repeated): with `c` empty, every
two units of `b` are consumed, adding `1` to the size register. -/
theorem drainE : ∀ q d f, (⟨0, 2*q, 0, f, d⟩ : Q) [fm]⊢* ⟨0, 0, 0, f, d+q⟩ := by
  intro q; induction q with
  | zero => intro d f; rw [show d+0 = d from by ring]; finish
  | succ q ih =>
    intro d f
    rw [show 2*(q+1) = (2*q+1)+1 from by ring]
    step fm; step fm
    apply stepStar_trans (ih (d+1) f)
    rw [show (d+1)+q = d+(q+1) from by ring]; finish

/-- Draining super-round, odd length: the `R3,R2` chain plus a closing `R3,R4`
that returns `+3` to the counter register. -/
theorem drainO : ∀ q d f, (⟨0, 2*q+1, 0, f, d⟩ : Q) [fm]⊢* ⟨0, 0, 0, f+3, d+q+1⟩ := by
  intro q; induction q with
  | zero =>
    intro d f
    rw [show 2*0+1 = 0+1 from by ring]
    step fm; step fm
    rw [show d+1 = d+0+1 from by ring]; finish
  | succ q ih =>
    intro d f
    rw [show 2*(q+1)+1 = (2*q+1)+1+1 from by ring]
    step fm; step fm
    apply stepStar_trans (ih (d+1) f)
    rw [show (d+1)+q+1 = d+(q+1)+1 from by ring]; finish

/-- Macro-step for `D` even: `(0,0,0,e+1,2m) ⊢⁺ (0,0,0,e+3,3m+1)`. -/
theorem macro_even : ∀ m e, (⟨0, 0, 0, e+1, 2*m⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, e+3, 3*m+1⟩ := by
  intro m e
  apply stepStar_stepPlus_stepPlus (ddrain (2*m) 0 (e+1))
  rw [show (0:ℕ)+2*m = 2*m from by ring]
  step fm
  apply stepStar_trans (ascend (2*m) 0 0 e)
  rw [show (0:ℕ)+1+2*m = 2*m+1 from by ring, show (0:ℕ)+2*m = 2*m from by ring]
  apply stepStar_trans (drainO m (2*m) e)
  rw [show 2*m+m+1 = 3*m+1 from by ring]; finish

/-- Macro-step for `D` odd: `(0,0,0,e+1,2m+1) ⊢⁺ (0,0,0,e,3m+2)`. -/
theorem macro_odd : ∀ m e, (⟨0, 0, 0, e+1, 2*m+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, e, 3*m+2⟩ := by
  intro m e
  apply stepStar_stepPlus_stepPlus (ddrain (2*m+1) 0 (e+1))
  rw [show (0:ℕ)+(2*m+1) = 2*m+1 from by ring]
  step fm
  apply stepStar_trans (ascend (2*m+1) 0 0 e)
  rw [show (0:ℕ)+1+(2*m+1) = 2*(m+1) from by ring, show (0:ℕ)+(2*m+1) = 2*m+1 from by ring]
  apply stepStar_trans (drainE (m+1) (2*m+1) e)
  rw [show (2*m+1)+(m+1) = 3*m+2 from by ring]; finish

end Sz23_694_unofficial_603
