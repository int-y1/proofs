import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #207: [2/15, 1/12, 441/2, 11/3, 5/7, 2/11]

Vector representation:
```
 1 -1 -1  0  0
-2 -1  0  0  0
-1  2  0  2  0
 0 -1  0  0  1
 0  0  1 -1  0
 1  0  0  0 -1
```

This Fractran program may be a Cryptid. It most likely does NOT halt.

## Orbit structure

The orbit runs through a single canonical family `(0, 0, c, 0, e)` carrying an
exponentially growing "size" register `c` (register `3`) and a slowly-growing
"carry"/counter register `e` (register `5`). Every reachable canonical state has
`c` even and `c ≥ 2`, and maps to the next canonical state by a clean macro-step
whose branch depends only on `c mod 10` (equivalently on `(c/2+1) mod 5`). Writing
`c = 10j+s`:

* `c = 10j+2`  : `(0,0,10j+2, 0,e) ⊢⁺ (0,0,12j+6, 0,e+3)`  (`e += 3`)
* `c = 10j+4`  : `(0,0,10j+4, 0,e) ⊢⁺ (0,0,12j+6, 0,e+0)`  (`e += 0`)
* `c = 10j+6`  : `(0,0,10j+6, 0,e) ⊢⁺ (0,0,12j+10,0,e+2)`  (`e += 2`)
* `c = 10j+8`  : `(0,0,10j+8, 0,e) ⊢⁺ (0,0,12j+10,0,e-1)`  (`e -= 1`)
* `c = 10j+10` : `(0,0,10j+10,0,e) ⊢⁺ (0,0,12j+14,0,e+1)`  (`e += 1`)

So `c` is transformed by a "multiply-by-6/5" odometer and grows by a factor of
about `6/5` at every macro-step, while the carry `e` accumulates the increments
`+3 / 0 / +2 / -1 / +1` selected by `c mod 10`. The machine HALTS iff it ever
reaches a canonical state with `e = 0`, because then the kick-off rule `R6` (which
needs `e ≥ 1`) cannot fire and the orbit gets stuck at `(0,0,c,0,0)`.

## Why it is a Cryptid

The machine has NO nontrivial linear invariant (the only vector orthogonal to all
six step-vectors is zero), so a pure-invariant argument is impossible. Because `c`
grows by a factor `6/5` at every step, `c → ∞` and the orbit almost certainly never
halts; the only halting route is for the carry `e` to hit `0` on a `c ≡ 8 (mod 10)`
step (the sole step that decreases `e`). Which residue class the current `c` falls
into is governed by the base-`10` digits produced by a `6/5`-map orbit —
number-theoretically as unpredictable as a Collatz orbit, with no elementary
invariant. Empirically the increments (`+3, 0, +2, -1, +1`) give `e` a positive average
drift; simulating `2·10^7` steps (during which `c` grows past `1.2·10^6`) the carry
`e` climbs steadily from `2` to about `58` and never returns to `0`. The program
therefore most likely does NOT halt, but a rigorous non-halting proof would require
controlling the residue distribution of a `6/5`-map orbit, which is intractable, so
it is treated as a Cryptid.

## What is proven (essentially complete high-level rules)

The macro-steps below are dispatched by `c mod 10` (the reachable `c` are always
even, so these five even residues cover EVERY reachable canonical state). Together
they simulate the machine canonical-to-canonical for arbitrarily long; the only
thing left unproven is that the carry `e` stays positive on `c ≡ 8 (mod 10)` steps
forever.

* `bootstrap` : `c₀ ⊢* (0,0,2,0,2)`, the first canonical state (covered by `macro_s2`).
* `macro_s2 … macro_s0` : the canonical → next-canonical macro-steps for
  `c ≡ 2,4,6,8,0 (mod 10)` respectively — the complete transition table, each
  written so the input carry is `e = f + 1 ≥ 1`.

The macro-steps are assembled from the reusable phase lemmas `grind` (the `R3,R1,R1`
super-round removing two units of `c` per round while building `a` and `d`),
`bdrain` (the `R3,R2,R2` super-round draining five units of the carry `a` per round),
and `drain5` (the `R5` register-transfer draining `d` back into `c`).

Author: Claude Opus 4.8
Tokens used: 119308
-/

namespace Sz23_694_unofficial_207

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+1, b, c, d, e⟩
  | ⟨a+2, b+1, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+2, c, d+2, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a+1, b, c, d, e⟩
  | _ => none

/-- Register-transfer drain (`R5` repeated): with `a = b = 0`, every unit of `d` is
moved into `c`. -/
theorem drain5 : ∀ d c f, (⟨0, 0, c, d, f⟩ : Q) [fm]⊢* ⟨0, 0, c+d, 0, f⟩ := by
  intro d; induction d with
  | zero => intro c f; rw [show c+0 = c from by ring]; finish
  | succ d ih =>
    intro c f
    step fm
    apply stepStar_trans (ih (c+1) f)
    rw [show (c+1)+d = c+(d+1) from by ring]; finish

/-- Size-drain super-round (`R3,R1,R1` repeated): with `b = 0`, every round removes
two units of `c`, adds one to `a` and two to `d`. -/
theorem grind : ∀ p a c d f, (⟨a+1, 0, c+2*p, d, f⟩ : Q) [fm]⊢* ⟨a+1+p, 0, c, d+2*p, f⟩ := by
  intro p; induction p with
  | zero =>
    intro a c d f
    rw [show c+2*0 = c from by ring, show a+1+0 = a+1 from by ring, show d+2*0 = d from by ring]
    finish
  | succ p ih =>
    intro a c d f
    rw [show c+2*(p+1) = (c+2*p)+1+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (a+1) c (d+2) f)
    rw [show a+1+1+p = a+1+(p+1) from by ring, show (d+2)+2*p = d+2*(p+1) from by ring]
    finish

/-- Carry-drain super-round (`R3,R2,R2` repeated): with `b = c = 0`, every five
units of `a` add two to `d`. -/
theorem bdrain : ∀ k a d f, (⟨a+5*k, 0, 0, d, f⟩ : Q) [fm]⊢* ⟨a, 0, 0, d+2*k, f⟩ := by
  intro k; induction k with
  | zero => intro a d f; rw [show a+5*0 = a from by ring, show d+2*0 = d from by ring]; finish
  | succ k ih =>
    intro a d f
    rw [show a+5*(k+1) = (a+5*k)+2+2+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih a (d+2) f)
    rw [show (d+2)+2*k = d+2*(k+1) from by ring]; finish

/-- Macro-step for `c ≡ 2 (mod 10)` (`c = 10j+2`): `e += 3`. -/
theorem macro_s2 : ∀ j f, (⟨0, 0, 10*j+2, 0, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 12*j+6, 0, f+4⟩ := by
  intro j f
  step fm; step fm; step fm; step fm
  rw [show (10*j:ℕ) = 0+2*(5*j) from by ring]
  apply stepStar_trans (grind (5*j) 1 0 2 f)
  rw [show 1+1+5*j = 2+5*j from by ring, show 2+2*(5*j) = 10*j+2 from by ring]
  apply stepStar_trans (bdrain j 2 (10*j+2) f)
  rw [show (10*j+2)+2*j = 12*j+2 from by ring]
  step fm; step fm; step fm; step fm; step fm; step fm
  apply stepStar_trans (drain5 (12*j+6) 0 (f+4))
  rw [show 0+(12*j+6) = 12*j+6 from by ring]; finish

/-- Macro-step for `c ≡ 4 (mod 10)` (`c = 10j+4`): `e += 0`. -/
theorem macro_s4 : ∀ j f, (⟨0, 0, 10*j+4, 0, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 12*j+6, 0, f+1⟩ := by
  intro j f
  step fm; step fm; step fm; step fm
  rw [show (10*j+2:ℕ) = 0+2*(5*j+1) from by ring]
  apply stepStar_trans (grind (5*j+1) 1 0 2 f)
  rw [show 1+1+(5*j+1) = 3+5*j from by ring, show 2+2*(5*j+1) = 10*j+4 from by ring]
  apply stepStar_trans (bdrain j 3 (10*j+4) f)
  rw [show (10*j+4)+2*j = 12*j+4 from by ring]
  step fm; step fm; step fm
  apply stepStar_trans (drain5 (12*j+6) 0 (f+1))
  rw [show 0+(12*j+6) = 12*j+6 from by ring]; finish

/-- Macro-step for `c ≡ 6 (mod 10)` (`c = 10j+6`): `e += 2`. -/
theorem macro_s6 : ∀ j f, (⟨0, 0, 10*j+6, 0, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 12*j+10, 0, f+3⟩ := by
  intro j f
  step fm; step fm; step fm; step fm
  rw [show (10*j+4:ℕ) = 0+2*(5*j+2) from by ring]
  apply stepStar_trans (grind (5*j+2) 1 0 2 f)
  rw [show 1+1+(5*j+2) = 4+5*j from by ring, show 2+2*(5*j+2) = 10*j+6 from by ring]
  apply stepStar_trans (bdrain j 4 (10*j+6) f)
  rw [show (10*j+6)+2*j = 12*j+6 from by ring]
  step fm; step fm; step fm; step fm; step fm; step fm
  apply stepStar_trans (drain5 (12*j+10) 0 (f+3))
  rw [show 0+(12*j+10) = 12*j+10 from by ring]; finish

/-- Macro-step for `c ≡ 8 (mod 10)` (`c = 10j+8`): `e -= 1` (the sole decreasing
branch — the only route to halting). -/
theorem macro_s8 : ∀ j f, (⟨0, 0, 10*j+8, 0, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 12*j+10, 0, f⟩ := by
  intro j f
  step fm; step fm; step fm; step fm
  rw [show (10*j+6:ℕ) = 0+2*(5*j+3) from by ring]
  apply stepStar_trans (grind (5*j+3) 1 0 2 f)
  rw [show 1+1+(5*j+3) = 0+5*(j+1) from by ring, show 2+2*(5*j+3) = 10*j+8 from by ring]
  apply stepStar_trans (bdrain (j+1) 0 (10*j+8) f)
  rw [show (10*j+8)+2*(j+1) = 12*j+10 from by ring]
  apply stepStar_trans (drain5 (12*j+10) 0 f)
  rw [show 0+(12*j+10) = 12*j+10 from by ring]; finish

/-- Macro-step for `c ≡ 0 (mod 10)` (`c = 10j+10`): `e += 1`. -/
theorem macro_s0 : ∀ j f, (⟨0, 0, 10*j+10, 0, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 12*j+14, 0, f+2⟩ := by
  intro j f
  step fm; step fm; step fm; step fm
  rw [show (10*j+8:ℕ) = 0+2*(5*j+4) from by ring]
  apply stepStar_trans (grind (5*j+4) 1 0 2 f)
  rw [show 1+1+(5*j+4) = 1+5*(j+1) from by ring, show 2+2*(5*j+4) = 10*j+10 from by ring]
  apply stepStar_trans (bdrain (j+1) 1 (10*j+10) f)
  rw [show (10*j+10)+2*(j+1) = 12*j+12 from by ring]
  step fm; step fm; step fm
  apply stepStar_trans (drain5 (12*j+14) 0 (f+2))
  rw [show 0+(12*j+14) = 12*j+14 from by ring]; finish

/-- Opening: `c₀` reaches the first canonical state `(0,0,2,0,2)`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 2, 0, 2⟩ : Q) := by
  execute fm 5

end Sz23_694_unofficial_207
