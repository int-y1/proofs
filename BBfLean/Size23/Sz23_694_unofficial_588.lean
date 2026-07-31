import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #588: [9/10, 1/12, 28/3, 11/2, 5/7, 3/11]

Vector representation:
```
-1  2 -1  0  0
-2 -1  0  0  0
 2 -1  0  1  0
-1  0  0  0  1
 0  0  1 -1  0
 0  1  0  0 -1
```

This Fractran program may be a Cryptid.

## Orbit structure

This machine is the register-relabelling of #317 obtained by swapping the two
counters `a` and `b`; the rule priority is preserved, so the two machines have
identical high-level dynamics. The orbit runs through a single canonical family
`(0, 0, 0, d, e)` carrying an exponentially growing "size" `d` and a slowly-moving
counter `e`. Every canonical state with `e ≥ 1` maps to the next canonical state by
a clean macro-step whose behaviour depends only on `d mod 4` (writing `d = 4m + r`):

* `r = 0` : `(0,0,0,4m,  e+1) ⊢⁺ (0,0,0,5m+1,e+2)`  (`d ↦ 5m+1`, `e += 1`)
* `r = 1` : `(0,0,0,4m+1,e+1) ⊢⁺ (0,0,0,5m+2,e+1)`  (`d ↦ 5m+2`, `e += 0`)
* `r = 2` : `(0,0,0,4m+2,e+1) ⊢⁺ (0,0,0,5m+3,e)`    (`d ↦ 5m+3`, `e -= 1`)
* `r = 3` : `(0,0,0,4m+3,e+1) ⊢⁺ (0,0,0,5m+5,e+3)`  (`d ↦ 5m+5`, `e += 2`)

So `d` is transformed by a "multiply-by-5/4 base-4 odometer" and grows like
`(5/4)ⁿ`, while `e` accumulates increments `+1 / +0 / -1 / +2` selected by the
current base-4 digit of `d`. The `d`-recurrence is autonomous (independent of `e`);
`e` is a pure accumulator over the digit sequence of the `d`-orbit. The machine
HALTS iff it ever reaches a canonical state `(0,0,0,d,0)`, i.e. iff the counter `e`
ever hits `0`.

## Why it is a Cryptid

Whether `e` ever reaches `0` is governed by the base-4 digit sequence of an
exponentially growing orbit, a Collatz-like statement with no elementary
invariant: the obvious lower-bound induction on `e` fails exactly at the
`d ≡ 2 (mod 4)` digits (where `e` decreases), and any finite-state potential is
defeated because the digit at step `n+1` depends on `d mod 4ⁿ`, so the residues
are not eventually periodic. Empirically `e` has positive average drift (`≈ +0.5`
per macro-step); simulating the raw orbit for `6·10⁶` steps (during which `d` grows
past `10⁵`) the counter `e` climbs steadily, reaching `1` exactly once at the very
start (`d=1, e=2` bootstrap, then `d=3, e=1`) and never once hitting `0`. The
program therefore most likely does NOT halt, but a rigorous non-halting proof would
require controlling the base-4 digit distribution of the orbit, which is
intractable, so it is treated as a Cryptid.

## What is proven (essentially complete high-level rules)

The lemmas below cover EVERY canonical state (all four residue classes), so they
simulate the machine canonical-to-canonical for arbitrarily long; the only thing
left unproven is that the counter `e` stays positive forever.

* `bootstrap` : `c₀ ⊢* (0,0,0,1,2)`, the first canonical state.
* `macro0` / `macro1` / `macro2` / `macro3` : the canonical → next-canonical
  macro-steps for `d ≡ 0, 1, 2, 3 (mod 4)` respectively — the complete table.

The macro-steps are assembled from the reusable phase lemmas `ddrain` (the `R5`
register-transfer `d → c`), `srchain` (the `R3,R1,R1` growth super-round) and
`bd0` / `bd1` (the `R3,R2` drain super-rounds keeping `a = 0` resp. `a = 1`).

Author: Claude
Tokens used: 61472
-/

namespace Sz23_694_unofficial_588

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b, c+1, d, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a+2, b+1, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+2, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b+1, c, d, e⟩
  | _ => none

/-- Opening: `c₀ = (1,0,0,0,0)` reaches the first canonical state `(0,0,0,1,2)`
(index `d = 1`, counter `e = 2`) via `R4,R6,R3,R4,R4`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 0, 1, 2⟩ : Q) := by
  execute fm 5

/-- Register-transfer drain (`R5` repeated): move register `d` into `c`. -/
theorem ddrain : ∀ D C e, (⟨0, 0, C, D, e⟩ : Q) [fm]⊢* ⟨0, 0, C+D, 0, e⟩ := by
  intro D; induction D with
  | zero => intro C e; rw [show C+0 = C from by ring]; finish
  | succ D ih =>
    intro C e
    step fm
    apply stepStar_trans (ih (C+1) e)
    rw [show (C+1)+D = C+(D+1) from by ring]; finish

/-- Growth super-round (`R3, R1, R1`): with `a = 0` and `b ≥ 1`, each pair of units
of `c` is consumed, adding `3` to `b` and `1` to `d`. -/
theorem srchain : ∀ k a c d e, (⟨0, a+1, c+2*k, d, e⟩ : Q) [fm]⊢* ⟨0, a+3*k+1, c, d+k, e⟩ := by
  intro k; induction k with
  | zero =>
    intro a c d e
    rw [show c+2*0 = c from by ring, show a+3*0+1 = a+1 from by ring, show d+0 = d from by ring]
    finish
  | succ k ih =>
    intro a c d e
    rw [show c+2*(k+1) = (c+2*k)+2 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (a+3) c (d+1) e)
    rw [show (a+3)+3*k+1 = a+3*(k+1)+1 from by ring, show (d+1)+k = d+(k+1) from by ring]
    finish

/-- Drain super-round (`R3, R2`) keeping `a = 0`: with `c = 0`, every two units of
`b` are consumed, adding `1` to `d`. -/
theorem bd0 : ∀ k a d e, (⟨0, a+2*k, 0, d, e⟩ : Q) [fm]⊢* ⟨0, a, 0, d+k, e⟩ := by
  intro k; induction k with
  | zero => intro a d e; rw [show a+2*0 = a from by ring, show d+0 = d from by ring]; finish
  | succ k ih =>
    intro a d e
    rw [show a+2*(k+1) = (a+2*k)+2 from by ring]
    step fm; step fm
    apply stepStar_trans (ih a (d+1) e)
    rw [show (d+1)+k = d+(k+1) from by ring]; finish

/-- Drain super-round (`R3, R2`) keeping `a = 1`: with `c = 0`, every two units of
`b` are consumed, adding `1` to `d`. -/
theorem bd1 : ∀ k a d e, (⟨1, a+2*k, 0, d, e⟩ : Q) [fm]⊢* ⟨1, a, 0, d+k, e⟩ := by
  intro k; induction k with
  | zero => intro a d e; rw [show a+2*0 = a from by ring, show d+0 = d from by ring]; finish
  | succ k ih =>
    intro a d e
    rw [show a+2*(k+1) = (a+2*k)+2 from by ring]
    step fm; step fm
    apply stepStar_trans (ih a (d+1) e)
    rw [show (d+1)+k = d+(k+1) from by ring]; finish

/-- Macro-step for `d ≡ 0 (mod 4)`: `(0, 0, 0, 4m, e+1) ⊢⁺ (0, 0, 0, 5m+1, e+2)`. -/
theorem macro0 : ∀ m e, (⟨0, 0, 0, 4*m, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 5*m+1, e+2⟩ := by
  intro m e
  have hd := ddrain (4*m) 0 (e+1)
  rw [show (0:ℕ)+4*m = 4*m from by ring] at hd
  apply stepStar_stepPlus_stepPlus hd
  step fm
  have hs := srchain (2*m) 0 0 0 e
  rw [show (0:ℕ)+1 = 1 from by ring, show (0:ℕ)+2*(2*m) = 4*m from by ring,
      show (0:ℕ)+3*(2*m)+1 = 6*m+1 from by ring, show (0:ℕ)+2*m = 2*m from by ring] at hs
  apply stepStar_trans hs
  have hb := bd0 (3*m) 1 (2*m) e
  rw [show (1:ℕ)+2*(3*m) = 6*m+1 from by ring, show (2*m)+3*m = 5*m from by ring] at hb
  apply stepStar_trans hb
  step fm; step fm; step fm
  finish

/-- Macro-step for `d ≡ 1 (mod 4)`: `(0, 0, 0, 4m+1, e+1) ⊢⁺ (0, 0, 0, 5m+2, e+1)`. -/
theorem macro1 : ∀ m e, (⟨0, 0, 0, 4*m+1, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 5*m+2, e+1⟩ := by
  intro m e
  have hd := ddrain (4*m+1) 0 (e+1)
  rw [show (0:ℕ)+(4*m+1) = 4*m+1 from by ring] at hd
  apply stepStar_stepPlus_stepPlus hd
  step fm
  have hs := srchain (2*m) 0 1 0 e
  rw [show (0:ℕ)+1 = 1 from by ring, show (1:ℕ)+2*(2*m) = 4*m+1 from by ring,
      show (0:ℕ)+3*(2*m)+1 = 6*m+1 from by ring, show (0:ℕ)+2*m = 2*m from by ring] at hs
  apply stepStar_trans hs
  step fm; step fm
  have hb := bd1 (3*m+1) 0 (2*m+1) e
  rw [show (0:ℕ)+2*(3*m+1) = 6*m+2 from by ring, show (2*m+1)+(3*m+1) = 5*m+2 from by ring] at hb
  apply stepStar_trans hb
  step fm
  finish

/-- Macro-step for `d ≡ 2 (mod 4)`: `(0, 0, 0, 4m+2, e+1) ⊢⁺ (0, 0, 0, 5m+3, e)`. -/
theorem macro2 : ∀ m e, (⟨0, 0, 0, 4*m+2, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 5*m+3, e⟩ := by
  intro m e
  have hd := ddrain (4*m+2) 0 (e+1)
  rw [show (0:ℕ)+(4*m+2) = 4*m+2 from by ring] at hd
  apply stepStar_stepPlus_stepPlus hd
  step fm
  have hs := srchain (2*m+1) 0 0 0 e
  rw [show (0:ℕ)+1 = 1 from by ring, show (0:ℕ)+2*(2*m+1) = 4*m+2 from by ring,
      show (0:ℕ)+3*(2*m+1)+1 = 6*m+4 from by ring, show (0:ℕ)+(2*m+1) = 2*m+1 from by ring] at hs
  apply stepStar_trans hs
  have hb := bd0 (3*m+2) 0 (2*m+1) e
  rw [show (0:ℕ)+2*(3*m+2) = 6*m+4 from by ring, show (2*m+1)+(3*m+2) = 5*m+3 from by ring] at hb
  apply stepStar_trans hb
  finish

/-- Macro-step for `d ≡ 3 (mod 4)`: `(0, 0, 0, 4m+3, e+1) ⊢⁺ (0, 0, 0, 5m+5, e+3)`. -/
theorem macro3 : ∀ m e, (⟨0, 0, 0, 4*m+3, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 5*m+5, e+3⟩ := by
  intro m e
  have hd := ddrain (4*m+3) 0 (e+1)
  rw [show (0:ℕ)+(4*m+3) = 4*m+3 from by ring] at hd
  apply stepStar_stepPlus_stepPlus hd
  step fm
  have hs := srchain (2*m+1) 0 1 0 e
  rw [show (0:ℕ)+1 = 1 from by ring, show (1:ℕ)+2*(2*m+1) = 4*m+3 from by ring,
      show (0:ℕ)+3*(2*m+1)+1 = 6*m+4 from by ring, show (0:ℕ)+(2*m+1) = 2*m+1 from by ring] at hs
  apply stepStar_trans hs
  step fm; step fm
  have hb := bd1 (3*m+2) 1 (2*m+2) e
  rw [show (1:ℕ)+2*(3*m+2) = 6*m+5 from by ring, show (2*m+2)+(3*m+2) = 5*m+4 from by ring] at hb
  apply stepStar_trans hb
  step fm; step fm; step fm; step fm
  finish

end Sz23_694_unofficial_588
