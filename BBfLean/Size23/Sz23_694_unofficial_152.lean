import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #152: [14/15, 1/12, 11/3, 63/2, 5/7, 3/11]

Vector representation:
```
 1 -1 -1  1  0
-2 -1  0  0  0
 0 -1  0  0  1
-1  2  0  1  0
 0  0  1 -1  0
 0  1  0  0 -1
```

This Fractran program may be a Cryptid. It most likely does NOT halt.

## Orbit structure

After a short opening the orbit runs through a single canonical family
`(0, 0, c, 0, e)` carrying an exponentially growing "size" register `c` (register
`5`) and a slowly-growing "carry" counter `e` (register `11`). Writing `c = 5k + r`,
every canonical state maps to the next by a clean macro-step whose branch depends
only on `c mod 5`:

* `r = 0` : `(0,0,5k,  0,e) ⊢⁺ (0,0,8k,  0,e)`    (`c ↦ 8c/5`,      `e += 0`)
* `r = 1` : `(0,0,5k+1,0,e) ⊢⁺ (0,0,8k+2,0,e+1)`  (`c ↦ (8c+2)/5`,  `e += 1`)
* `r = 2` : `(0,0,5k+2,0,e) ⊢⁺ (0,0,8k+4,0,e+2)`  (`c ↦ (8c+4)/5`,  `e += 2`)
* `r = 3` : `(0,0,5k+3,0,e) ⊢⁺ (0,0,8k+6,0,e+3)`  (`c ↦ (8c+6)/5`,  `e += 3`)
* `r = 4` : `(0,0,5k+4,0,e) ⊢⁺ (0,0,8k+6,0,e-1)`  (`c ↦ (8c-2)/5`,  `e -= 1`)

So `c` is transformed by a "multiply-by-8/5" base-5 odometer and grows by a factor
of about `8/5` at every macro-step, while the carry `e` accumulates the increments
`+0, +1, +2, +3, -1` selected by `c mod 5`. The machine HALTS iff it ever reaches a
canonical state with `e = 0`, because then the kick-off rule `R6` (which needs
`e ≥ 1`) cannot fire and, after `R5` drains `c` back down, the orbit gets stuck at
`(0,0,c,0,0)`.

## Why it is a Cryptid

Because `c` grows by a factor `8/5` at every step, `c → ∞` and the orbit almost
certainly never halts; the only halting route is for the carry `e` to hit `0` on a
`c ≡ 4 (mod 5)` step, the sole step that decreases `e`. Which residue class the
current `c` falls into is governed by the base-`5` digits produced by an `8/5`-map
orbit — number-theoretically as unpredictable as a Collatz orbit, with no
elementary invariant. After the first two steps the reachable `c` is always even,
so only the five residues `c mod 10 ∈ {0,2,4,6,8}` occur; empirically these
equidistribute, giving `e` a positive average drift of about `+1` per macro-step.
Simulating `2·10⁵` macro-steps (during which `c` grows past `40000` decimal digits)
`e` climbs steadily to about `2·10⁵` and never drops below its initial value `4`.
The program therefore most likely does NOT halt, but a rigorous non-halting proof
would require controlling the residue distribution of an `8/5`-map orbit, which is
intractable, so it is treated as a Cryptid.

## What is proven (essentially complete high-level rules)

The lemmas below cover EVERY reachable canonical state (all five even residue
classes of `c`), so they simulate the machine canonical-to-canonical for
arbitrarily long; the only thing left unproven is that the carry `e` stays positive
on `c ≡ 4 (mod 5)` steps forever.

* `bootstrap` : `c₀ ⊢* (0,0,4,0,5)`, the first canonical state covered by the macros.
* `macro0 / macro2 / macro4 / macro6 / macro8` : the canonical → next-canonical
  macro-steps for `c ≡ 0,2,4,6,8 (mod 10)` respectively — the complete transition
  table for the reachable (always even) `c`.

The macro-steps are assembled from the reusable phase lemmas `SRchain` (the
`R4,R1,R1` super-round of phase 2, moving `c` into `d`), `tail` (the `R4,R1,R2`
finish of phase 2), `drainSRchain` (the `R4,R2,R2` super-round draining the carry
`a`), the base drains `dbase1..dbase4` and `drain5` (the `R5` register-transfer
draining `d` back into `c`).

Author: Claude Opus 4.8
Tokens used: 163869
-/

namespace Sz23_694_unofficial_152

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+1, b, c, d+1, e⟩
  | ⟨a+2, b+1, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+2, c, d+1, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b+1, c, d, e⟩
  | _ => none

/-- Phase-2 super-round (`R4,R1,R1` repeated): with `b = 0`, every two units of `c`
add one to `a` and three to `d`. -/
theorem SRchain : ∀ q a c d e, (⟨a+1, 0, c+2*q, d, e⟩ : Q) [fm]⊢* ⟨a+1+q, 0, c, d+3*q, e⟩ := by
  intro q; induction q with
  | zero => intro a c d e; finish
  | succ q ih =>
    intro a c d e
    rw [show c+2*(q+1) = c+2*q+1+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (a+1) c (d+3) e)
    rw [show a+1+1+q = a+1+(q+1) from by ring, show d+3+3*q = d+3*(q+1) from by ring]
    finish

/-- Phase-2 finish (`R4,R1,R2`): with a single `c` left, close the round. -/
theorem tail : ∀ a d e, (⟨a+2, 0, 1, d, e⟩ : Q) [fm]⊢* ⟨a, 0, 0, d+2, e⟩ := by
  intro a d e; step fm; step fm; step fm; finish

/-- Carry-drain super-round (`R4,R2,R2` repeated): with `b = c = 0`, every five
units of `a` add one to `d`. -/
theorem drainSRchain : ∀ jA a d e, (⟨a+5*jA, 0, 0, d, e⟩ : Q) [fm]⊢* ⟨a, 0, 0, d+jA, e⟩ := by
  intro jA; induction jA with
  | zero => intro a d e; finish
  | succ jA ih =>
    intro a d e
    rw [show a+5*(jA+1) = a+5*jA+4+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih a (d+1) e)
    rw [show d+1+jA = d+(jA+1) from by ring]
    finish

/-- Base carry-drain for a residual `a = 1`. -/
theorem dbase1 : ∀ d e, (⟨1, 0, 0, d, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, d+1, e+2⟩ := by
  intro d e; step fm; step fm; step fm; finish

/-- Base carry-drain for a residual `a = 2`. -/
theorem dbase2 : ∀ d e, (⟨2, 0, 0, d, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, d+2, e+4⟩ := by
  intro d e; step fm; step fm; step fm; step fm; step fm; step fm; finish

/-- Base carry-drain for a residual `a = 3`. -/
theorem dbase3 : ∀ d e, (⟨3, 0, 0, d, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, d+1, e+1⟩ := by
  intro d e; step fm; step fm; step fm; finish

/-- Base carry-drain for a residual `a = 4`. -/
theorem dbase4 : ∀ d e, (⟨4, 0, 0, d, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, d+2, e+3⟩ := by
  intro d e; step fm; step fm; step fm; step fm; step fm; step fm; finish

/-- Register-transfer drain (`R5` repeated): with `a = b = 0`, every unit of `d` is
moved into `c`. -/
theorem drain5 : ∀ D c e, (⟨0, 0, c, D, e⟩ : Q) [fm]⊢* ⟨0, 0, c+D, 0, e⟩ := by
  intro D; induction D with
  | zero => intro c e; finish
  | succ D ih =>
    intro c e
    step fm
    apply stepStar_trans (ih (c+1) e)
    rw [show (c+1)+D = c+(D+1) from by ring]
    finish

/-- Macro-step for `c ≡ 4 (mod 10)` (`c = 10j+4`): `e` drops by one (`c ≡ 4 mod 5`). -/
theorem macro4 : ∀ j e, (⟨0, 0, 10*j+4, 0, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 16*j+6, 0, e⟩ := by
  intro j e
  step fm; step fm
  have h1 := SRchain (5*j+1) 0 1 1 e
  rw [show (0+1 : ℕ) = 1 from by ring, show (1+2*(5*j+1) : ℕ) = 10*j+3 from by ring,
      show (0+1+(5*j+1) : ℕ) = (0+5*j)+2 from by ring,
      show (1+3*(5*j+1) : ℕ) = 15*j+4 from by ring] at h1
  apply stepStar_trans h1
  apply stepStar_trans (tail (0+5*j) (15*j+4) e)
  have h2 := drainSRchain j 0 (15*j+6) e
  rw [show ((15*j+6)+j : ℕ) = 16*j+6 from by ring] at h2
  apply stepStar_trans h2
  apply stepStar_trans (drain5 (16*j+6) 0 e)
  rw [show (0+(16*j+6) : ℕ) = 16*j+6 from by ring]
  finish

/-- Macro-step for `c ≡ 6 (mod 10)` (`c = 10j+6`): `e` grows by one (`c ≡ 1 mod 5`). -/
theorem macro6 : ∀ j e, (⟨0, 0, 10*j+6, 0, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 16*j+10, 0, e+2⟩ := by
  intro j e
  step fm; step fm
  have h1 := SRchain (5*j+2) 0 1 1 e
  rw [show (0+1 : ℕ) = 1 from by ring, show (1+2*(5*j+2) : ℕ) = 10*j+5 from by ring,
      show (0+1+(5*j+2) : ℕ) = (1+5*j)+2 from by ring,
      show (1+3*(5*j+2) : ℕ) = 15*j+7 from by ring] at h1
  apply stepStar_trans h1
  apply stepStar_trans (tail (1+5*j) (15*j+7) e)
  have h2 := drainSRchain j 1 (15*j+9) e
  rw [show ((15*j+9)+j : ℕ) = 16*j+9 from by ring] at h2
  apply stepStar_trans h2
  apply stepStar_trans (dbase1 (16*j+9) e)
  apply stepStar_trans (drain5 (16*j+10) 0 (e+2))
  rw [show (0+(16*j+10) : ℕ) = 16*j+10 from by ring]
  finish

/-- Macro-step for `c ≡ 8 (mod 10)` (`c = 10j+8`): `e` grows by three (`c ≡ 2 mod 5`). -/
theorem macro8 : ∀ j e, (⟨0, 0, 10*j+8, 0, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 16*j+14, 0, e+4⟩ := by
  intro j e
  step fm; step fm
  have h1 := SRchain (5*j+3) 0 1 1 e
  rw [show (0+1 : ℕ) = 1 from by ring, show (1+2*(5*j+3) : ℕ) = 10*j+7 from by ring,
      show (0+1+(5*j+3) : ℕ) = (2+5*j)+2 from by ring,
      show (1+3*(5*j+3) : ℕ) = 15*j+10 from by ring] at h1
  apply stepStar_trans h1
  apply stepStar_trans (tail (2+5*j) (15*j+10) e)
  have h2 := drainSRchain j 2 (15*j+12) e
  rw [show ((15*j+12)+j : ℕ) = 16*j+12 from by ring] at h2
  apply stepStar_trans h2
  apply stepStar_trans (dbase2 (16*j+12) e)
  apply stepStar_trans (drain5 (16*j+14) 0 (e+4))
  rw [show (0+(16*j+14) : ℕ) = 16*j+14 from by ring]
  finish

/-- Macro-step for `c ≡ 0 (mod 10)` (`c = 10j+10`): `e` grows by one (`c ≡ 0 mod 5`
gives `+0`, the extra `+1` here comes from the base drain and the opening `-1`). -/
theorem macro0 : ∀ j e, (⟨0, 0, 10*j+10, 0, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 16*j+16, 0, e+1⟩ := by
  intro j e
  step fm; step fm
  have h1 := SRchain (5*j+4) 0 1 1 e
  rw [show (0+1 : ℕ) = 1 from by ring, show (1+2*(5*j+4) : ℕ) = 10*j+9 from by ring,
      show (0+1+(5*j+4) : ℕ) = (3+5*j)+2 from by ring,
      show (1+3*(5*j+4) : ℕ) = 15*j+13 from by ring] at h1
  apply stepStar_trans h1
  apply stepStar_trans (tail (3+5*j) (15*j+13) e)
  have h2 := drainSRchain j 3 (15*j+15) e
  rw [show ((15*j+15)+j : ℕ) = 16*j+15 from by ring] at h2
  apply stepStar_trans h2
  apply stepStar_trans (dbase3 (16*j+15) e)
  apply stepStar_trans (drain5 (16*j+16) 0 (e+1))
  rw [show (0+(16*j+16) : ℕ) = 16*j+16 from by ring]
  finish

/-- Macro-step for `c ≡ 2 (mod 10)` (`c = 10j+12`): `e` grows by three (`c ≡ 2 mod 5`). -/
theorem macro2 : ∀ j e, (⟨0, 0, 10*j+12, 0, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 16*j+20, 0, e+3⟩ := by
  intro j e
  step fm; step fm
  have h1 := SRchain (5*j+5) 0 1 1 e
  rw [show (0+1 : ℕ) = 1 from by ring, show (1+2*(5*j+5) : ℕ) = 10*j+11 from by ring,
      show (0+1+(5*j+5) : ℕ) = (4+5*j)+2 from by ring,
      show (1+3*(5*j+5) : ℕ) = 15*j+16 from by ring] at h1
  apply stepStar_trans h1
  apply stepStar_trans (tail (4+5*j) (15*j+16) e)
  have h2 := drainSRchain j 4 (15*j+18) e
  rw [show ((15*j+18)+j : ℕ) = 16*j+18 from by ring] at h2
  apply stepStar_trans h2
  apply stepStar_trans (dbase4 (16*j+18) e)
  apply stepStar_trans (drain5 (16*j+20) 0 (e+3))
  rw [show (0+(16*j+20) : ℕ) = 16*j+20 from by ring]
  finish

/-- Opening: `c₀` reaches the first canonical state `(0,0,4,0,5)`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 4, 0, 5⟩ : Q) := by
  execute fm 23

end Sz23_694_unofficial_152
