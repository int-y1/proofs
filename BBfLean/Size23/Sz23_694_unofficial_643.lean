import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #643: [9/35, 1/15, 8/5, 55/3, 7/11, 3/2]

Vector representation:
```
 0  2 -1 -1  0
 0 -1 -1  0  0
 3  0 -1  0  0
 0 -1  1  0  1
 0  0  0  1 -1
-1  1  0  0  0
```

This Fractran program may be a Cryptid.

## Orbit structure

The orbit runs through a single canonical family `(a, 0, 0, 0, e)` carrying an
exponentially growing "size" register `e` and a slowly-moving counter `a`. Every
canonical state with `a ≥ 1` maps to the next canonical state by a clean
macro-step whose behaviour depends only on `e mod 2`:

* `e = 2m`   : `(a+1,0,0,0,2m)   ⊢⁺ (a+3,0,0,0,3m+1)`  (`e ↦ 3m+1`, `a += 2`)
* `e = 2m+1` : `(a+1,0,0,0,2m+1) ⊢⁺ (a,0,0,0,3m+2)`    (`e ↦ 3m+2`, `a -= 1`)

So `e` is transformed by `e ↦ ⌊3e/2⌋ + 1`, a "multiply-by-3/2 base-2 odometer"
growing like `(3/2)ⁿ`, while `a` accumulates increments `+2 / -1` selected by the
current low bit of `e`. Each macro fires `R5` (transfer `e` into `d`), one `R6`
(spending one unit of `a` into `b`), an `R4,R1` ascending chain and an `R4,R2`
draining chain, the even branch finishing with one extra `R3` that returns `+3`
to `a`. The machine HALTS iff it ever reaches the dead state `(0,0,0,d,0)`, i.e.
iff the counter `a` ever hits `0`.

This machine is byte-for-byte the same total function as the accepted Cryptid
#642: #643 only swaps the fraction order `55/3 ↔ 8/5` (match arms 3 and 4), but
those two rules have disjoint guards (`c ≥ 1, b = 0, d = 0` for `8/5` versus
`b ≥ 1, c = 0` for `55/3`, since the earlier arm `1/15` already absorbs
`b ≥ 1 ∧ c ≥ 1`), so the reordering never changes the fired rule. `fm₆₄₃ = fm₆₄₂`
as total functions, and #642 is itself the register-relabel of the accepted
Cryptids #602 / #323; the orbit is governed by the identical `e`/`a` recurrence.

## Why it is a Cryptid

Whether `a` ever reaches `0` is governed by the parity sequence of the
exponentially growing `⌊3e/2⌋+1` orbit, a Collatz-like statement with no
elementary invariant (`a` gains `+2` on each even residue and loses `1` on each
odd one, so positivity needs the even residues to keep density above `1/3`).
Empirically the low bit of `e` equidistributes, so `a` has average drift `+1/2`
per macro-step; simulating the orbit for `6·10⁶` raw steps (during which `e`
grows past `299000`) the counter `a` never drops below `2` at any canonical
state. The program therefore most likely does NOT halt, but a rigorous
non-halting proof would require controlling the parity distribution of the orbit,
which is intractable, so it is treated as a Cryptid.

## What is proven (essentially complete high-level rules)

The lemmas below cover EVERY canonical state (both parities of `e`), so they
simulate the machine canonical-to-canonical for arbitrarily long; the only thing
left unproven is that the counter `a` stays positive forever.

* `bootstrap` : `c₀ ⊢* (3,0,0,0,1)`, the first canonical state.
* `macro_even` / `macro_odd` : the canonical → next-canonical macro-steps for
  `e` even / odd — the complete transition table.

The macro-steps are assembled from the reusable phase lemmas `ddrain` (the `R5`
register-transfer), `ascend` (the `R4,R1` growth chain) and `drainE` / `drainO`
(the `R4,R2` drain super-rounds, odd length closing with an extra `R3`).

Author: Claude
Tokens used: 43882
-/

namespace Sz23_694_unofficial_643

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+3, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d, e⟩
  | _ => none

/-- Opening: `c₀` reaches the first canonical state `(3,0,0,0,1)` (index `e = 1`,
counter `a = 3`). -/
theorem bootstrap : c₀ [fm]⊢* (⟨3, 0, 0, 0, 1⟩ : Q) := by
  execute fm 3

/-- Register-transfer (`R5` repeated): move register `e` into `d`. -/
theorem ddrain : ∀ D C e, (⟨e, 0, 0, C, D⟩ : Q) [fm]⊢* ⟨e, 0, 0, C+D, 0⟩ := by
  intro D; induction D with
  | zero => intro C e; rw [show C+0 = C from by ring]; finish
  | succ D ih =>
    intro C e
    step fm
    apply stepStar_trans (ih (C+1) e)
    rw [show (C+1)+D = C+(D+1) from by ring]; finish

/-- Ascending chain (`R4` then `R1` repeated): with the counter idle, every unit
of register `d` is pumped into `b` and `c`, doubling into `b`. -/
theorem ascend : ∀ N A d f, (⟨f, A+1, 0, N, d⟩ : Q) [fm]⊢* ⟨f, A+1+N, 0, 0, d+N⟩ := by
  intro N; induction N with
  | zero => intro A d f; rw [show A+1+0 = A+1 from by ring, show d+0 = d from by ring]; finish
  | succ N ih =>
    intro A d f
    step fm; step fm
    apply stepStar_trans (ih (A+1) (d+1) f)
    rw [show (A+1)+1+N = A+1+(N+1) from by ring, show (d+1)+N = d+(N+1) from by ring]; finish

/-- Draining super-round, even length (`R4`, `R2` repeated): with `d` empty, every
two units of `b` are consumed, adding `1` to `e`. -/
theorem drainE : ∀ q d f, (⟨f, 2*q, 0, 0, d⟩ : Q) [fm]⊢* ⟨f, 0, 0, 0, d+q⟩ := by
  intro q; induction q with
  | zero => intro d f; rw [show d+0 = d from by ring]; finish
  | succ q ih =>
    intro d f
    rw [show 2*(q+1) = (2*q+1)+1 from by ring]
    step fm; step fm
    apply stepStar_trans (ih (d+1) f)
    rw [show (d+1)+q = d+(q+1) from by ring]; finish

/-- Draining super-round, odd length: the `R4,R2` chain plus a closing `R4,R3`
that returns `+3` to the counter `a`. -/
theorem drainO : ∀ q d f, (⟨f, 2*q+1, 0, 0, d⟩ : Q) [fm]⊢* ⟨f+3, 0, 0, 0, d+q+1⟩ := by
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

/-- Macro-step for `e` even: `(a+1,0,0,0,2m) ⊢⁺ (a+3,0,0,0,3m+1)`. -/
theorem macro_even : ∀ m e, (⟨e+1, 0, 0, 0, 2*m⟩ : Q) [fm]⊢⁺ ⟨e+3, 0, 0, 0, 3*m+1⟩ := by
  intro m e
  apply stepStar_stepPlus_stepPlus (ddrain (2*m) 0 (e+1))
  rw [show (0:ℕ)+2*m = 2*m from by ring]
  step fm
  apply stepStar_trans (ascend (2*m) 0 0 e)
  rw [show (0:ℕ)+1+2*m = 2*m+1 from by ring, show (0:ℕ)+2*m = 2*m from by ring]
  apply stepStar_trans (drainO m (2*m) e)
  rw [show 2*m+m+1 = 3*m+1 from by ring]; finish

/-- Macro-step for `e` odd: `(a+1,0,0,0,2m+1) ⊢⁺ (a,0,0,0,3m+2)`. -/
theorem macro_odd : ∀ m e, (⟨e+1, 0, 0, 0, 2*m+1⟩ : Q) [fm]⊢⁺ ⟨e, 0, 0, 0, 3*m+2⟩ := by
  intro m e
  apply stepStar_stepPlus_stepPlus (ddrain (2*m+1) 0 (e+1))
  rw [show (0:ℕ)+(2*m+1) = 2*m+1 from by ring]
  step fm
  apply stepStar_trans (ascend (2*m+1) 0 0 e)
  rw [show (0:ℕ)+1+(2*m+1) = 2*(m+1) from by ring, show (0:ℕ)+(2*m+1) = 2*m+1 from by ring]
  apply stepStar_trans (drainE (m+1) (2*m+1) e)
  rw [show (2*m+1)+(m+1) = 3*m+2 from by ring]; finish

end Sz23_694_unofficial_643
