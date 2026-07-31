import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #363: [5/6, 1/50, 196/5, 11/2, 3/7, 5/11]

Vector representation:
```
-1 -1  1  0  0
-1  0 -2  0  0
 2  0 -1  2  0
-1  0  0  0  1
 0  1  0 -1  0
 0  0  1  0 -1
```

This Fractran program may be a Cryptid. It most likely does NOT halt.

## Orbit structure

The orbit runs through a single canonical family `(0, 0, 0, D, e)` carrying an
exponentially growing "size" register `D` (register `4`) and a slowly-growing
"carry"/counter register `e` (register `5`). Every reachable canonical state has
`D ≡ 2 (mod 4)` with `D ≥ 2`, and maps to the next canonical state by a clean
macro-step whose branch depends only on `D mod 20`. Writing `D = 20j+s`, the
reachable residues are exactly `s ∈ {2,6,10,14,18}`:

* `D = 20j+2`  : `(0,0,0,20j+2, e) ⊢⁺ (0,0,0,24j+6, e+3)`   (`e += 3`)
* `D = 20j+6`  : `(0,0,0,20j+6, e) ⊢⁺ (0,0,0,24j+10,e+2)`   (`e += 2`)
* `D = 20j+10` : `(0,0,0,20j+10,e) ⊢⁺ (0,0,0,24j+14,e+1)`   (`e += 1`)
* `D = 20j+14` : `(0,0,0,20j+14,e) ⊢⁺ (0,0,0,24j+18,e+0)`   (`e += 0`)
* `D = 20j+18` : `(0,0,0,20j+18,e) ⊢⁺ (0,0,0,24j+22,e-1)`   (`e -= 1`)

So `D` is transformed by a "multiply-by-6/5" odometer and grows by a factor of
about `6/5` at every macro-step (`D = 20j+s ↦ 24j+s+4`), while the carry `e`
accumulates the increments `+3 / +2 / +1 / 0 / -1` selected by `D mod 20`.

## Why it is a Cryptid

The machine has no nontrivial linear invariant, so a pure-invariant argument is
impossible. Because `D` grows by a factor `6/5` at every step, `D → ∞` and the
orbit almost certainly never halts; the only halting route is for the carry `e`
to hit `0` on a `D ≡ 18 (mod 20)` step (the sole step that decreases `e`, after
which the kick-off rule `R6` can no longer fire). Which residue class the current
`D` falls into is governed by the base-`20` digits produced by a `6/5`-map orbit —
number-theoretically as unpredictable as a Collatz orbit, with no elementary
invariant. Empirically the increments give `e` a strong positive average drift;
simulating `2·10^5` macro-steps (during which `D` grows past `10^4000`) the carry
`e` climbs steadily from `2` to about `2·10^5` and never returns to `0`. The
program therefore most likely does NOT halt, but a rigorous non-halting proof
would require controlling the residue distribution of a `6/5`-map orbit, which is
intractable, so it is treated as a Cryptid.

## What is proven (essentially complete high-level rules)

The macro-steps below are dispatched by `D mod 20` (the reachable `D` are always
`≡ 2 (mod 4)`, so these five residues cover EVERY reachable canonical state).
Together they simulate the machine canonical-to-canonical for arbitrarily long;
the only thing left unproven is that the carry `e` stays positive on
`D ≡ 18 (mod 20)` steps forever.

* `bootstrap` : `c₀ ⊢* (0,0,0,2,2)`, the first canonical state (covered by `macro_s2`).
* `macro_s2 … macro_s18` : the canonical → next-canonical macro-steps for
  `D ≡ 2,6,10,14,18 (mod 20)` respectively — the complete transition table, each
  written so the input carry is `e = f + 1 ≥ 1`.

The macro-steps are assembled from the reusable phase lemmas `phaseA` (the `R5`
register-transfer draining `D` into `b`), `phaseC` (the `R3,R1,R1` super-round
draining `b` two units at a time while building `c` and `d`), `phaseD_super` (the
`R3,R2,R2` super-round draining five units of `c` per round into `d`), and
`phaseE` (the `R4` drain moving `a` into the carry `e`).

Author: Claude
Tokens used: 112354
-/

namespace Sz23_694_unofficial_363

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a+1, b, c+2, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+2, b, c, d+2, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+1, d, e⟩
  | _ => none

/-- Register-transfer drain (`R5` repeated): with `a = c = 0`, every unit of `d`
is moved into `b`. -/
theorem phaseA : ∀ D b e, (⟨0, b, 0, D, e⟩ : Q) [fm]⊢* ⟨0, b+D, 0, 0, e⟩ := by
  intro D; induction D with
  | zero => intro b e; rw [show b+0 = b from by ring]; finish
  | succ D ih =>
    intro b e
    step fm
    apply stepStar_trans (ih (b+1) e)
    rw [show (b+1)+D = b+(D+1) from by ring]; finish

/-- `b`-drain super-round (`R3,R1,R1` repeated): with `a = 0`, every round removes
two units of `b`, adds one to `c` and two to `d`. -/
theorem phaseC : ∀ k C d e, (⟨0, 2*k, C+1, d, e⟩ : Q) [fm]⊢* ⟨0, 0, C+1+k, d+2*k, e⟩ := by
  intro k; induction k with
  | zero =>
    intro C d e
    rw [show (2*0:ℕ) = 0 from by ring, show C+1+0 = C+1 from by ring, show d+0 = d from by ring]
    finish
  | succ k ih =>
    intro C d e
    rw [show 2*(k+1) = 2*k+1+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (C+1) (d+2) e)
    rw [show (C+1)+1+k = C+1+(k+1) from by ring, show (d+2)+2*k = d+2*(k+1) from by ring]
    finish

/-- `c`-drain super-round (`R3,R2,R2` repeated): with `a = b = 0`, every round
removes five units of `c` and adds two to `d`. -/
theorem phaseD_super : ∀ k c d e, (⟨0, 0, c+5*k, d, e⟩ : Q) [fm]⊢* ⟨0, 0, c, d+2*k, e⟩ := by
  intro k; induction k with
  | zero => intro c d e; rw [show c+5*0 = c from by ring, show d+2*0 = d from by ring]; finish
  | succ k ih =>
    intro c d e
    rw [show c+5*(k+1) = c+5*k+2+2+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih c (d+2) e)
    rw [show (d+2)+2*k = d+2*(k+1) from by ring]; finish

/-- Carry drain (`R4` repeated): with `b = c = 0`, every unit of `a` is moved into
the carry `e`. -/
theorem phaseE : ∀ n d e, (⟨n, 0, 0, d, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, d, e+n⟩ := by
  intro n; induction n with
  | zero => intro d e; rw [show e+0 = e from by ring]; finish
  | succ n ih =>
    intro d e
    step fm
    apply stepStar_trans (ih d (e+1))
    rw [show (e+1)+n = e+(n+1) from by ring]; finish

/-- Macro-step for `D ≡ 2 (mod 20)` (`D = 20j+2`): `e += 3`. -/
theorem macro_s2 : ∀ j f, (⟨0, 0, 0, 20*j+2, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 24*j+6, f+4⟩ := by
  intro j f
  apply stepStar_stepPlus_stepPlus (phaseA (20*j+2) 0 (f+1))
  rw [show (0:ℕ)+(20*j+2) = 2*(10*j+1) from by ring]
  step fm
  apply stepStar_trans (phaseC (10*j+1) 0 0 f)
  rw [show (0+1+(10*j+1):ℕ) = 2+5*(2*j) from by ring, show (0+2*(10*j+1):ℕ) = 20*j+2 from by ring]
  apply stepStar_trans (phaseD_super (2*j) 2 (20*j+2) f)
  rw [show ((20*j+2)+2*(2*j):ℕ) = 24*j+2 from by ring]
  step fm; step fm
  apply stepStar_trans (phaseE 4 (24*j+6) f)
  finish

/-- Macro-step for `D ≡ 6 (mod 20)` (`D = 20j+6`): `e += 2`. -/
theorem macro_s6 : ∀ j f, (⟨0, 0, 0, 20*j+6, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 24*j+10, f+3⟩ := by
  intro j f
  apply stepStar_stepPlus_stepPlus (phaseA (20*j+6) 0 (f+1))
  rw [show (0:ℕ)+(20*j+6) = 2*(10*j+3) from by ring]
  step fm
  apply stepStar_trans (phaseC (10*j+3) 0 0 f)
  rw [show (0+1+(10*j+3):ℕ) = 4+5*(2*j) from by ring, show (0+2*(10*j+3):ℕ) = 20*j+6 from by ring]
  apply stepStar_trans (phaseD_super (2*j) 4 (20*j+6) f)
  rw [show ((20*j+6)+2*(2*j):ℕ) = 24*j+6 from by ring]
  step fm; step fm; step fm
  apply stepStar_trans (phaseE 3 (24*j+10) f)
  finish

/-- Macro-step for `D ≡ 10 (mod 20)` (`D = 20j+10`): `e += 1`. -/
theorem macro_s10 : ∀ j f, (⟨0, 0, 0, 20*j+10, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 24*j+14, f+2⟩ := by
  intro j f
  apply stepStar_stepPlus_stepPlus (phaseA (20*j+10) 0 (f+1))
  rw [show (0:ℕ)+(20*j+10) = 2*(10*j+5) from by ring]
  step fm
  apply stepStar_trans (phaseC (10*j+5) 0 0 f)
  rw [show (0+1+(10*j+5):ℕ) = 1+5*(2*j+1) from by ring, show (0+2*(10*j+5):ℕ) = 20*j+10 from by ring]
  apply stepStar_trans (phaseD_super (2*j+1) 1 (20*j+10) f)
  rw [show ((20*j+10)+2*(2*j+1):ℕ) = 24*j+12 from by ring]
  step fm
  apply stepStar_trans (phaseE 2 (24*j+14) f)
  finish

/-- Macro-step for `D ≡ 14 (mod 20)` (`D = 20j+14`): `e += 0`. -/
theorem macro_s14 : ∀ j f, (⟨0, 0, 0, 20*j+14, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 24*j+18, f+1⟩ := by
  intro j f
  apply stepStar_stepPlus_stepPlus (phaseA (20*j+14) 0 (f+1))
  rw [show (0:ℕ)+(20*j+14) = 2*(10*j+7) from by ring]
  step fm
  apply stepStar_trans (phaseC (10*j+7) 0 0 f)
  rw [show (0+1+(10*j+7):ℕ) = 3+5*(2*j+1) from by ring, show (0+2*(10*j+7):ℕ) = 20*j+14 from by ring]
  apply stepStar_trans (phaseD_super (2*j+1) 3 (20*j+14) f)
  rw [show ((20*j+14)+2*(2*j+1):ℕ) = 24*j+16 from by ring]
  step fm; step fm
  apply stepStar_trans (phaseE 1 (24*j+18) f)
  finish

/-- Macro-step for `D ≡ 18 (mod 20)` (`D = 20j+18`): `e -= 1` (the sole decreasing
branch — the only route to halting). -/
theorem macro_s18 : ∀ j f, (⟨0, 0, 0, 20*j+18, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 24*j+22, f⟩ := by
  intro j f
  apply stepStar_stepPlus_stepPlus (phaseA (20*j+18) 0 (f+1))
  rw [show (0:ℕ)+(20*j+18) = 2*(10*j+9) from by ring]
  step fm
  apply stepStar_trans (phaseC (10*j+9) 0 0 f)
  rw [show (0+1+(10*j+9):ℕ) = 0+5*(2*j+2) from by ring, show (0+2*(10*j+9):ℕ) = 20*j+18 from by ring]
  apply stepStar_trans (phaseD_super (2*j+2) 0 (20*j+18) f)
  rw [show ((20*j+18)+2*(2*j+2):ℕ) = 24*j+22 from by ring]
  finish

/-- Opening: `c₀` reaches the first canonical state `(0,0,0,2,2)`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 0, 2, 2⟩ : Q) := by
  execute fm 5

end Sz23_694_unofficial_363
