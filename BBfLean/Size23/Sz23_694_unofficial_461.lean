import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #461: [7/15, 1/147, 2/3, 1089/7, 5/11, 7/2]

Vector representation:
```
 0 -1 -1  1  0
 0 -1  0 -2  0
 1 -1  0  0  0
 0  2  0 -1  2
 0  0  1  0 -1
-1  0  0  1  0
```

This Fractran program may be a Cryptid. It most likely does NOT halt.

## Orbit structure

The orbit runs through a single canonical family `(a, 0, c, 0, 0)` carrying an
exponentially growing "size" register `c` (register `3`) and a slowly-growing
"carry"/counter register `a` (register `1`). Every reachable canonical state has
`c` even and `c ≥ 2`, and maps to the next canonical state by a clean macro-step
whose branch depends only on `c mod 10`. Writing `c = 10j+s`:

* `c = 10j+2`  : `(a,0,10j+2, 0,0) ⊢⁺ (a+3,0,12j+6, 0,0)`  (`a += 3`)
* `c = 10j+4`  : `(a,0,10j+4, 0,0) ⊢⁺ (a+0,0,12j+6, 0,0)`  (`a += 0`)
* `c = 10j+6`  : `(a,0,10j+6, 0,0) ⊢⁺ (a+2,0,12j+10,0,0)`  (`a += 2`)
* `c = 10j+8`  : `(a,0,10j+8, 0,0) ⊢⁺ (a-1,0,12j+10,0,0)`  (`a -= 1`)
* `c = 10j+10` : `(a,0,10j+10,0,0) ⊢⁺ (a+1,0,12j+14,0,0)`  (`a += 1`)

So `c` is transformed by a "multiply-by-6/5" odometer and grows by a factor of
about `6/5` at every macro-step, while the carry `a` accumulates the increments
`+3 / 0 / +2 / -1 / +1` selected by `c mod 10`. The machine HALTS iff it ever
reaches a canonical state with `a = 0`, because then the kick-off rule `R6` (which
needs `a ≥ 1`) cannot fire and the orbit gets stuck at `(0,0,c,0,0)`.

This machine differs from #460 only by a fraction-order swap (`2/3` and `1089/7`
are exchanged), which flips the priority of the `a`-increment rule (`R3`) over the
grower rule (`R4`). The low-level step sequences therefore differ, but the
canonical→canonical macro map is *identical* to #460 (same `6/5` odometer, same
`c mod 10` increment table), so the phase lemmas are re-derived here for #461's own
step order.

## Why it is a Cryptid

The machine has NO nontrivial linear invariant (the only vector orthogonal to all
six step-vectors is zero), so a pure-invariant argument is impossible. Because `c`
grows by a factor `6/5` at every step, `c → ∞` and the orbit almost certainly never
halts; the only halting route is for the carry `a` to hit `0` on a `c ≡ 8 (mod 10)`
step (the sole step that decreases `a`). Which residue class the current `c` falls
into is governed by the base-`10` digits produced by a `6/5`-map orbit —
number-theoretically as unpredictable as a Collatz orbit, with no elementary
invariant. Empirically the increments (`+3, 0, +2, -1, +1`) give `a` a positive
average drift; simulating `2·10^5` macro-steps (during which `c` grows past
`10^15000`) the carry `a` never drops below `2` and never returns to `0`. The
program therefore most likely does NOT halt, but a rigorous non-halting proof would
require controlling the residue distribution of a `6/5`-map orbit, which is
intractable, so it is treated as a Cryptid.

## What is proven (essentially complete high-level rules)

The macro-steps below are dispatched by `c mod 10` (the reachable `c` are always
even, so these five even residues cover EVERY reachable canonical state). Together
they simulate the machine canonical-to-canonical for arbitrarily long; the only
thing left unproven is that the carry `a` stays positive on `c ≡ 8 (mod 10)` steps
forever.

* `bootstrap` : `c₀ ⊢* (2,0,2,0,0)`, the first canonical state (covered by `macro_s2`).
* `macro_s2 … macro_s0` : the canonical → next-canonical macro-steps for
  `c ≡ 2,4,6,8,0 (mod 10)` respectively — the complete transition table, each
  written so the input carry is `a = f + 1 ≥ 1`.

The macro-steps are assembled from the reusable phase lemmas `grind` (the `R1,R1,R4`
super-round removing two units of `c` per round while building registers `4` and `5`),
`bdrain` (the `R2,R2,R4` super-round draining five units of register `4` per round),
and `drain5` (the `R5` register-transfer draining register `5` back into `c`).

Author: Claude
Tokens used: 99809
-/

namespace Sz23_694_unofficial_461

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b+1, c, d+2, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+1, b, c, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+2, c, d, e+2⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | _ => none

/-- Register-transfer drain (`R5` repeated): with `b = d = 0`, every unit of
register `5` is moved into `c`. -/
theorem drain5 : ∀ e c a, (⟨ a, 0, c,0, e⟩ : Q) [fm]⊢* ⟨ a, 0, c+e,0, 0⟩ := by
  intro e; induction e with
  | zero => intro c a; rw [show c+0 = c from by ring]; finish
  | succ e ih =>
    intro c a
    step fm
    apply stepStar_trans (ih (c+1) a)
    rw [show (c+1)+e = c+(e+1) from by ring]; finish

/-- Size-drain super-round (`R1,R1,R4` repeated): with `b = 2`, every round removes
two units of `c`, adds one to register `4` and two to register `5`. -/
theorem grind : ∀ p a c d e, (⟨ a, 2, c+2*p,d, e⟩ : Q) [fm]⊢* ⟨ a, 2, c,d+p, e+2*p⟩ := by
  intro p; induction p with
  | zero =>
    intro a c d e
    rw [show c+2*0 = c from by ring, show d+0 = d from by ring, show e+2*0 = e from by ring]
    finish
  | succ p ih =>
    intro a c d e
    rw [show c+2*(p+1) = (c+2*p)+1+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih a c (d+1) (e+2))
    rw [show (d+1)+p = d+(p+1) from by ring, show (e+2)+2*p = e+2*(p+1) from by ring]
    finish

/-- Carry-drain super-round (`R2,R2,R4` repeated): with `b = 2` and `c = 0`, every
five units of register `4` add two to register `5`. -/
theorem bdrain : ∀ k a d e, (⟨ a, 2, 0,d+5*k, e⟩ : Q) [fm]⊢* ⟨ a, 2, 0,d, e+2*k⟩ := by
  intro k; induction k with
  | zero => intro a d e; rw [show d+5*0 = d from by ring, show e+2*0 = e from by ring]; finish
  | succ k ih =>
    intro a d e
    rw [show d+5*(k+1) = (d+5*k)+2+2+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih a d (e+2))
    rw [show (e+2)+2*k = e+2*(k+1) from by ring]; finish

/-- Macro-step for `c ≡ 2 (mod 10)` (`c = 10j+2`): carry `a += 3`. -/
theorem macro_s2 : ∀ j f, (⟨ f+1, 0, 10*j+2,0, 0⟩ : Q) [fm]⊢⁺ ⟨ f+4, 0, 12*j+6,0, 0⟩ := by
  intro j f
  step fm; step fm
  rw [show (10*j+2:ℕ) = 0+2*(5*j+1) from by ring]
  apply stepStar_trans (grind (5*j+1) f 0 0 2)
  rw [show (0+(5*j+1):ℕ) = 1+5*j from by ring, show 2+2*(5*j+1) = 10*j+4 from by ring]
  apply stepStar_trans (bdrain j f 1 (10*j+4))
  rw [show (10*j+4)+2*j = 12*j+4 from by ring]
  step fm; step fm; step fm; step fm; step fm
  apply stepStar_trans (drain5 (12*j+6) 0 (f+4))
  rw [show 0+(12*j+6) = 12*j+6 from by ring]; finish

/-- Macro-step for `c ≡ 4 (mod 10)` (`c = 10j+4`): carry `a += 0`. -/
theorem macro_s4 : ∀ j f, (⟨ f+1, 0, 10*j+4,0, 0⟩ : Q) [fm]⊢⁺ ⟨ f+1, 0, 12*j+6,0, 0⟩ := by
  intro j f
  step fm; step fm
  rw [show (10*j+4:ℕ) = 0+2*(5*j+2) from by ring]
  apply stepStar_trans (grind (5*j+2) f 0 0 2)
  rw [show (0+(5*j+2):ℕ) = 2+5*j from by ring, show 2+2*(5*j+2) = 10*j+6 from by ring]
  apply stepStar_trans (bdrain j f 2 (10*j+6))
  rw [show (10*j+6)+2*j = 12*j+6 from by ring]
  step fm; step fm
  apply stepStar_trans (drain5 (12*j+6) 0 (f+1))
  rw [show 0+(12*j+6) = 12*j+6 from by ring]; finish

/-- Macro-step for `c ≡ 6 (mod 10)` (`c = 10j+6`): carry `a += 2`. -/
theorem macro_s6 : ∀ j f, (⟨ f+1, 0, 10*j+6,0, 0⟩ : Q) [fm]⊢⁺ ⟨ f+3, 0, 12*j+10,0, 0⟩ := by
  intro j f
  step fm; step fm
  rw [show (10*j+6:ℕ) = 0+2*(5*j+3) from by ring]
  apply stepStar_trans (grind (5*j+3) f 0 0 2)
  rw [show (0+(5*j+3):ℕ) = 3+5*j from by ring, show 2+2*(5*j+3) = 10*j+8 from by ring]
  apply stepStar_trans (bdrain j f 3 (10*j+8))
  rw [show (10*j+8)+2*j = 12*j+8 from by ring]
  step fm; step fm; step fm; step fm; step fm
  apply stepStar_trans (drain5 (12*j+10) 0 (f+3))
  rw [show 0+(12*j+10) = 12*j+10 from by ring]; finish

/-- Macro-step for `c ≡ 8 (mod 10)` (`c = 10j+8`): carry `a -= 1` (the sole
decreasing branch — the only route to halting). -/
theorem macro_s8 : ∀ j f, (⟨ f+1, 0, 10*j+8,0, 0⟩ : Q) [fm]⊢⁺ ⟨ f, 0, 12*j+10,0, 0⟩ := by
  intro j f
  step fm; step fm
  rw [show (10*j+8:ℕ) = 0+2*(5*j+4) from by ring]
  apply stepStar_trans (grind (5*j+4) f 0 0 2)
  rw [show (0+(5*j+4):ℕ) = 4+5*j from by ring, show 2+2*(5*j+4) = 10*j+10 from by ring]
  apply stepStar_trans (bdrain j f 4 (10*j+10))
  rw [show (10*j+10)+2*j = 12*j+10 from by ring]
  step fm; step fm
  apply stepStar_trans (drain5 (12*j+10) 0 f)
  rw [show 0+(12*j+10) = 12*j+10 from by ring]; finish

/-- Macro-step for `c ≡ 0 (mod 10)` (`c = 10j+10`): carry `a += 1`. -/
theorem macro_s0 : ∀ j f, (⟨ f+1, 0, 10*j+10,0, 0⟩ : Q) [fm]⊢⁺ ⟨ f+2, 0, 12*j+14,0, 0⟩ := by
  intro j f
  step fm; step fm
  rw [show (10*j+10:ℕ) = 0+2*(5*j+5) from by ring]
  apply stepStar_trans (grind (5*j+5) f 0 0 2)
  rw [show (0+(5*j+5):ℕ) = 0+5*(j+1) from by ring, show 2+2*(5*j+5) = 10*j+12 from by ring]
  apply stepStar_trans (bdrain (j+1) f 0 (10*j+12))
  rw [show (10*j+12)+2*(j+1) = 12*j+14 from by ring]
  step fm; step fm
  apply stepStar_trans (drain5 (12*j+14) 0 (f+2))
  rw [show 0+(12*j+14) = 12*j+14 from by ring]; finish

/-- Opening: `c₀` reaches the first canonical state `(2,0,2,0,0)`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨ 2, 0, 2,0, 0⟩ : Q) := by
  execute fm 6

end Sz23_694_unofficial_461
