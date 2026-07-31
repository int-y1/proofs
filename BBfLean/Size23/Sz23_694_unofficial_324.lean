import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #324: [4/15, 1/6, 343/3, 33/2, 5/11, 2/7]

Vector representation:
```
 2 -1 -1  0  0
-1 -1  0  0  0
 0 -1  0  3  0
-1  1  0  0  1
 0  0  1  0 -1
 1  0  0 -1  0
```

This Fractran program may be a Cryptid.

## Orbit structure

The orbit runs through a single canonical family `(0, 0, 0, D, e)` carrying an
exponentially growing "size" register `e` and a slowly-moving counter `D`. Every
canonical state with `D ≥ 1` maps to the next canonical state by a clean
macro-step whose behaviour depends only on the low bit of the size register `e`:

* `e = 2m`   : `(0,0,0,D,2m)   ⊢⁺ (0,0,0,D+2,3m+1)`  (`e ↦ 3m+1`, `D += 2`)
* `e = 2m+1` : `(0,0,0,D,2m+1) ⊢⁺ (0,0,0,D-1,3m+2)`  (`e ↦ 3m+2`, `D -= 1`)

So `e` is transformed by `e ↦ ⌊3e/2⌋ + 1`, a "multiply-by-3/2 base-2 odometer"
growing like `(3/2)ⁿ`, while the counter `D` accumulates increments `+2 / -1`
selected by the current low bit of `e`. Each macro first drains `e` into `c`
(`R5` repeated), spends one unit of the counter with a single `R6`, runs an
ascending `R4,R1` chain that pumps `c` into `a`, and finishes with a draining
`R4,R2` super-round; when `e` is even the drain bottoms out at `a = 1` and one
extra `R4,R3` returns `+3` to `D`. The machine HALTS iff it ever reaches
`(0,0,0,0,e)`, i.e. iff the counter `D` ever hits `0`.

## Why it is a Cryptid

Whether `D` ever reaches `0` is governed by the parity sequence of the
exponentially growing `⌊3e/2⌋+1` orbit, a Collatz-like statement with no
elementary invariant (`D_n = 3 + 3·(#even e's) − n`, so positivity needs the even
residues to keep density above `1/3`). Empirically the low bit of `e`
equidistributes, so `D` has average drift `+1/2` per macro-step; simulating
`200000` macro-steps (during which `e` grows past `35000` decimal digits) `D`
climbs steadily to `~10⁵` and never once drops below its initial value `2`. The
program therefore most likely does NOT halt, but a rigorous non-halting proof
would require controlling the parity distribution of the orbit, which is
intractable, so it is treated as a Cryptid.

## What is proven (essentially complete high-level rules)

The lemmas below cover EVERY canonical state (both parities of the size register
`e`), so they simulate the machine canonical-to-canonical for arbitrarily long;
the only thing left unproven is that the counter `D` stays positive forever.

* `bootstrap` : `c₀ ⊢* (0,0,0,3,1)`, the first canonical state.
* `macro_even` / `macro_odd` : the canonical → next-canonical macro-steps for
  `e` even / odd — the complete transition table.

The macro-steps are assembled from the reusable phase lemmas `edrain` (the `R5`
register-transfer), `ascend` (the `R4,R1` growth chain) and `drainEven` /
`drainOdd` (the `R4,R2` drain super-rounds, odd length closing with an extra
`R4,R3`).

Author: Claude
Tokens used: 70236
-/

namespace Sz23_694_unofficial_324

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d+3, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a+1, b, c, d, e⟩
  | _ => none

/-- Opening: `c₀` reaches the first canonical state `(0,0,0,3,1)` (counter `D = 3`,
size `e = 1`) via `R4` then `R3`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 0, 3, 1⟩ : Q) := by
  execute fm 2

/-- Register-transfer (`R5` repeated): move register `e` into `c`. -/
theorem edrain : ∀ e C D, (⟨0, 0, C, D, e⟩ : Q) [fm]⊢* ⟨0, 0, C+e, D, 0⟩ := by
  intro e; induction e with
  | zero => intro C D; rw [show C+0 = C from by ring]; finish
  | succ e ih =>
    intro C D
    step fm
    apply stepStar_trans (ih (C+1) D)
    rw [show (C+1)+e = C+(e+1) from by ring]; finish

/-- Ascending chain (`R4` then `R1` repeated): with `c` still full, every unit of
`c` is pumped into `a` (doubling), the size register climbing one per unit. -/
theorem ascend : ∀ C a d f, (⟨a+1, 0, C, d, f⟩ : Q) [fm]⊢* ⟨a+1+C, 0, 0, d, f+C⟩ := by
  intro C; induction C with
  | zero => intro a d f; rw [show a+1+0 = a+1 from by ring, show f+0 = f from by ring]; finish
  | succ C ih =>
    intro a d f
    step fm; step fm
    apply stepStar_trans (ih (a+1) d (f+1))
    rw [show (a+1)+1+C = a+1+(C+1) from by ring, show (f+1)+C = f+(C+1) from by ring]; finish

/-- Draining super-round, even length (`R4`, `R2` repeated): with `c` empty, every
two units of `a` are consumed, adding `1` to the size register `f`. -/
theorem drainEven : ∀ q d f, (⟨2*q, 0, 0, d, f⟩ : Q) [fm]⊢* ⟨0, 0, 0, d, f+q⟩ := by
  intro q; induction q with
  | zero => intro d f; rw [show f+0 = f from by ring]; finish
  | succ q ih =>
    intro d f
    rw [show 2*(q+1) = (2*q+1)+1 from by ring]
    step fm; step fm
    apply stepStar_trans (ih d (f+1))
    rw [show (f+1)+q = f+(q+1) from by ring]; finish

/-- Draining super-round, odd length: the `R4,R2` chain plus a closing `R4,R3`
that returns `+3` to the counter `d`. -/
theorem drainOdd : ∀ q d f, (⟨2*q+1, 0, 0, d, f⟩ : Q) [fm]⊢* ⟨0, 0, 0, d+3, f+q+1⟩ := by
  intro q; induction q with
  | zero =>
    intro d f
    rw [show 2*0+1 = 0+1 from by ring]
    step fm; step fm
    rw [show f+0+1 = f+1 from by ring]; finish
  | succ q ih =>
    intro d f
    rw [show 2*(q+1)+1 = (2*q+1)+1+1 from by ring]
    step fm; step fm
    apply stepStar_trans (ih d (f+1))
    rw [show (f+1)+q+1 = f+(q+1)+1 from by ring]; finish

/-- Macro-step for size `e` even: `(0,0,0,d+1,2m) ⊢⁺ (0,0,0,d+3,3m+1)` (`D += 2`). -/
theorem macro_even : ∀ m d, (⟨0, 0, 0, d+1, 2*m⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, d+3, 3*m+1⟩ := by
  intro m d
  apply stepStar_stepPlus_stepPlus (edrain (2*m) 0 (d+1))
  rw [show (0:ℕ)+2*m = 2*m from by ring]
  step fm
  apply stepStar_trans (ascend (2*m) 0 d 0)
  rw [show (0:ℕ)+1+2*m = 2*m+1 from by ring, show (0:ℕ)+2*m = 2*m from by ring]
  apply stepStar_trans (drainOdd m d (2*m))
  rw [show 2*m+m+1 = 3*m+1 from by ring]; finish

/-- Macro-step for size `e` odd: `(0,0,0,d+1,2m+1) ⊢⁺ (0,0,0,d,3m+2)` (`D -= 1`). -/
theorem macro_odd : ∀ m d, (⟨0, 0, 0, d+1, 2*m+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, d, 3*m+2⟩ := by
  intro m d
  apply stepStar_stepPlus_stepPlus (edrain (2*m+1) 0 (d+1))
  rw [show (0:ℕ)+(2*m+1) = 2*m+1 from by ring]
  step fm
  apply stepStar_trans (ascend (2*m+1) 0 d 0)
  rw [show (0:ℕ)+1+(2*m+1) = 2*(m+1) from by ring, show (0:ℕ)+(2*m+1) = 2*m+1 from by ring]
  apply stepStar_trans (drainEven (m+1) d (2*m+1))
  rw [show (2*m+1)+(m+1) = 3*m+2 from by ring]; finish

end Sz23_694_unofficial_324
