import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #209: [2/15, 1/12, 7/3, 1089/2, 5/11, 2/7]

Vector representation:
```
 1 -1 -1  0  0
-2 -1  0  0  0
 0 -1  0  1  0
-1  2  0  0  2
 0  0  1  0 -1
 1  0  0 -1  0
```

This Fractran program may be a Cryptid. It most likely does NOT halt.

This machine is the register-relabelled twin of the already-proven Cryptid #207
(registers `d` and `e` swapped, with the corresponding fraction reorder). All of
its high-level behaviour matches #207.

## Orbit structure

The orbit runs through a single canonical family `(0, 0, c, D, 0)` carrying an
exponentially growing "size" register `c` (register `3`) and a slowly-growing
"counter" register `D` (register `4`). Every reachable canonical state has `c`
even and `c ≥ 2`, and maps to the next canonical state by a clean macro-step whose
branch depends only on `c mod 10`. Writing `c = 10j+s`:

* `c = 10j+2`  : `(0,0,10j+2, D,0) ⊢⁺ (0,0,12j+6, D+3,0)`  (`D += 3`)
* `c = 10j+4`  : `(0,0,10j+4, D,0) ⊢⁺ (0,0,12j+6, D+0,0)`  (`D += 0`)
* `c = 10j+6`  : `(0,0,10j+6, D,0) ⊢⁺ (0,0,12j+10,D+2,0)`  (`D += 2`)
* `c = 10j+8`  : `(0,0,10j+8, D,0) ⊢⁺ (0,0,12j+10,D-1,0)`  (`D -= 1`)
* `c = 10j+10` : `(0,0,10j+10,D,0) ⊢⁺ (0,0,12j+14,D+1,0)`  (`D += 1`)

So `c` is transformed by a "multiply-by-6/5" odometer and grows by a factor of
about `6/5` at every macro-step, while the counter `D` accumulates the increments
`+3 / 0 / +2 / -1 / +1` selected by `c mod 10`. The machine HALTS iff it ever
reaches a canonical state with `D = 0`, because then the kick-off rule `R6` (which
needs `D ≥ 1`) cannot fire and the orbit gets stuck at `(0,0,c,0,0)`.

## Why it is a Cryptid

The machine has NO nontrivial linear invariant (the only vector orthogonal to all
six step-vectors is zero), so a pure-invariant argument is impossible. Because `c`
grows by a factor `6/5` at every step, `c → ∞` and the orbit almost certainly never
halts; the only halting route is for the counter `D` to hit `0` on a `c ≡ 8 (mod 10)`
step (the sole step that decreases `D`). Which residue class the current `c` falls
into is governed by the base-`10` digits produced by a `6/5`-map orbit —
number-theoretically as unpredictable as a Collatz orbit, with no elementary
invariant. Empirically the increments (`+3, 0, +2, -1, +1`) give `D` a positive
average drift; simulating `10^5` high-level macro-steps (during which `c` grows past
`10^7900`) the counter `D` climbs steadily from `2` to about `10^5` and never returns
to `0` (its minimum stays at the initial `2`). The program therefore most likely
does NOT halt, but a rigorous non-halting proof would require controlling the
residue distribution of a `6/5`-map orbit, which is intractable, so it is treated as
a Cryptid.

## What is proven (essentially complete high-level rules)

The macro-steps below are dispatched by `c mod 10` (the reachable `c` are always
even, so these five even residues cover EVERY reachable canonical state). Together
they simulate the machine canonical-to-canonical for arbitrarily long; the only
thing left unproven is that the counter `D` stays positive on `c ≡ 8 (mod 10)` steps
forever.

* `bootstrap` : `c₀ ⊢* (0,0,2,2,0)`, the first canonical state (covered by `macro_s2`).
* `macro_s2 … macro_s0` : the canonical → next-canonical macro-steps for
  `c ≡ 2,4,6,8,0 (mod 10)` respectively — the complete transition table, each
  written so the input counter is `D = f + 1 ≥ 1`.

The macro-steps are assembled from the reusable phase lemmas `grind` (the `R4,R1,R1`
super-round removing two units of `c` per round while building the carry `a` and the
scratch register `e`), `bdrain` (the `R4,R2,R2` super-round draining five units of
the carry `a` per round), and `drain5` (the `R5` register-transfer draining `e` back
into `c`), plus a short residue-specific tail that fires the counter-incrementing
rule `R3`.

Author: Claude Opus 4.8
Tokens used: 89228
-/

namespace Sz23_694_unofficial_209

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+1, b, c, d, e⟩
  | ⟨a+2, b+1, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+2, c, d, e+2⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a+1, b, c, d, e⟩
  | _ => none

/-- Register-transfer drain (`R5` repeated): with `a = b = 0`, every unit of `e` is
moved into `c`. -/
theorem drain5 : ∀ e c D, (⟨0, 0, c, D, e⟩ : Q) [fm]⊢* ⟨0, 0, c+e, D, 0⟩ := by
  intro e; induction e with
  | zero => intro c D; rw [show c+0 = c from by ring]; finish
  | succ e ih =>
    intro c D
    step fm
    apply stepStar_trans (ih (c+1) D)
    rw [show (c+1)+e = c+(e+1) from by ring]; finish

/-- Size-grind super-round (`R4,R1,R1` repeated): with `b = 0`, every round removes
two units of `c`, adds one to `a` and two to `e`. -/
theorem grind : ∀ p a c D e, (⟨a+1, 0, c+2*p, D, e⟩ : Q) [fm]⊢* ⟨a+1+p, 0, c, D, e+2*p⟩ := by
  intro p; induction p with
  | zero =>
    intro a c D e
    rw [show c+2*0 = c from by ring, show a+1+0 = a+1 from by ring, show e+2*0 = e from by ring]
    finish
  | succ p ih =>
    intro a c D e
    rw [show c+2*(p+1) = (c+2*p)+1+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (a+1) c D (e+2))
    rw [show a+1+1+p = a+1+(p+1) from by ring, show (e+2)+2*p = e+2*(p+1) from by ring]
    finish

/-- Carry-drain super-round (`R4,R2,R2` repeated): with `b = c = 0`, every five
units of `a` add two to `e`. -/
theorem bdrain : ∀ k A D e, (⟨A+5*k, 0, 0, D, e⟩ : Q) [fm]⊢* ⟨A, 0, 0, D, e+2*k⟩ := by
  intro k; induction k with
  | zero => intro A D e; rw [show A+5*0 = A from by ring, show e+2*0 = e from by ring]; finish
  | succ k ih =>
    intro A D e
    rw [show A+5*(k+1) = (A+5*k)+2+2+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih A D (e+2))
    rw [show (e+2)+2*k = e+2*(k+1) from by ring]; finish

/-- Macro-step for `c ≡ 2 (mod 10)` (`c = 10j+2`): `D += 3`. -/
theorem macro_s2 : ∀ j f, (⟨0, 0, 10*j+2, f+1, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 12*j+6, f+4, 0⟩ := by
  intro j f
  step fm
  rw [show (10*j+2:ℕ) = 0+2*(5*j+1) from by ring]
  apply stepStar_trans (grind (5*j+1) 0 0 f 0)
  rw [show 0+1+(5*j+1) = 2+5*j from by ring, show 0+2*(5*j+1) = 10*j+2 from by ring]
  apply stepStar_trans (bdrain j 2 f (10*j+2))
  rw [show (10*j+2)+2*j = 12*j+2 from by ring]
  step fm; step fm; step fm; step fm; step fm; step fm
  apply stepStar_trans (drain5 (12*j+6) 0 (f+4))
  rw [show 0+(12*j+6) = 12*j+6 from by ring]; finish

/-- Macro-step for `c ≡ 4 (mod 10)` (`c = 10j+4`): `D += 0`. -/
theorem macro_s4 : ∀ j f, (⟨0, 0, 10*j+4, f+1, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 12*j+6, f+1, 0⟩ := by
  intro j f
  step fm
  rw [show (10*j+4:ℕ) = 0+2*(5*j+2) from by ring]
  apply stepStar_trans (grind (5*j+2) 0 0 f 0)
  rw [show 0+1+(5*j+2) = 3+5*j from by ring, show 0+2*(5*j+2) = 10*j+4 from by ring]
  apply stepStar_trans (bdrain j 3 f (10*j+4))
  rw [show (10*j+4)+2*j = 12*j+4 from by ring]
  step fm; step fm; step fm
  apply stepStar_trans (drain5 (12*j+6) 0 (f+1))
  rw [show 0+(12*j+6) = 12*j+6 from by ring]; finish

/-- Macro-step for `c ≡ 6 (mod 10)` (`c = 10j+6`): `D += 2`. -/
theorem macro_s6 : ∀ j f, (⟨0, 0, 10*j+6, f+1, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 12*j+10, f+3, 0⟩ := by
  intro j f
  step fm
  rw [show (10*j+6:ℕ) = 0+2*(5*j+3) from by ring]
  apply stepStar_trans (grind (5*j+3) 0 0 f 0)
  rw [show 0+1+(5*j+3) = 4+5*j from by ring, show 0+2*(5*j+3) = 10*j+6 from by ring]
  apply stepStar_trans (bdrain j 4 f (10*j+6))
  rw [show (10*j+6)+2*j = 12*j+6 from by ring]
  step fm; step fm; step fm; step fm; step fm; step fm
  apply stepStar_trans (drain5 (12*j+10) 0 (f+3))
  rw [show 0+(12*j+10) = 12*j+10 from by ring]; finish

/-- Macro-step for `c ≡ 8 (mod 10)` (`c = 10j+8`): `D -= 1` (the sole decreasing
branch — the only route to halting). -/
theorem macro_s8 : ∀ j f, (⟨0, 0, 10*j+8, f+1, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 12*j+10, f, 0⟩ := by
  intro j f
  step fm
  rw [show (10*j+8:ℕ) = 0+2*(5*j+4) from by ring]
  apply stepStar_trans (grind (5*j+4) 0 0 f 0)
  rw [show 0+1+(5*j+4) = 0+5*(j+1) from by ring, show 0+2*(5*j+4) = 10*j+8 from by ring]
  apply stepStar_trans (bdrain (j+1) 0 f (10*j+8))
  rw [show (10*j+8)+2*(j+1) = 12*j+10 from by ring]
  apply stepStar_trans (drain5 (12*j+10) 0 f)
  rw [show 0+(12*j+10) = 12*j+10 from by ring]; finish

/-- Macro-step for `c ≡ 0 (mod 10)` (`c = 10j+10`): `D += 1`. -/
theorem macro_s0 : ∀ j f, (⟨0, 0, 10*j+10, f+1, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 12*j+14, f+2, 0⟩ := by
  intro j f
  step fm
  rw [show (10*j+10:ℕ) = 0+2*(5*j+5) from by ring]
  apply stepStar_trans (grind (5*j+5) 0 0 f 0)
  rw [show 0+1+(5*j+5) = 1+5*(j+1) from by ring, show 0+2*(5*j+5) = 10*j+10 from by ring]
  apply stepStar_trans (bdrain (j+1) 1 f (10*j+10))
  rw [show (10*j+10)+2*(j+1) = 12*j+12 from by ring]
  step fm; step fm; step fm
  apply stepStar_trans (drain5 (12*j+14) 0 (f+2))
  rw [show 0+(12*j+14) = 12*j+14 from by ring]; finish

/-- Opening: `c₀` reaches the first canonical state `(0,0,2,2,0)`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 2, 2, 0⟩ : Q) := by
  execute fm 5

end Sz23_694_unofficial_209
