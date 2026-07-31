import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #277: [35/6, 1/20, 28/5, 11/2, 3/7, 5/11]

Vector representation:
```
-1 -1  1  1  0
-2  0 -1  0  0
 2  0 -1  1  0
-1  0  0  0  1
 0  1  0 -1  0
 0  0  1  0 -1
```

This Fractran program may be a Cryptid. It most likely does NOT halt.

This machine is `#276` with fractions `3` and `4` swapped, which only changes the
match *priority* of the `c`-rule (`R3`) versus the `e`-incrementer (`R4`): here the
`c`-rule outranks the `e`-incrementer. The reachable canonical orbit is therefore
governed by the *same* high-level macro table as `#276`, but the low-level routing on
the odd-`b` tail differs (`a` bounces `1 → 3 → 1` through the `c`-rule instead of
draining straight back to `0`).

## Orbit structure

The orbit runs through a single canonical family `(0, b, 0, 0, e)` carrying an
exponentially growing "size" register `b` (register `2`, prime `3`) and a
slowly-moving "carry" counter `e` (register `5`, prime `11`). Every canonical
state maps to the next by a clean macro-step: it is a **base-4 odometer** that
multiplies `b` by about `7/4`, with the branch selected only by `b mod 4`.
Writing `b = 4m + r`:

* `b = 4m`   : `(0,4m,  0,0,e) ⊢⁺ (0,7m+1,0,0,e+1)`  (`b ↦ (7b  )/4 + 1`, `e += 1`)
* `b = 4m+1` : `(0,4m+1,0,0,e) ⊢⁺ (0,7m+3,0,0,e+2)`  (`b ↦ (7b+5)/4`,     `e += 2`)
* `b = 4m+2` : `(0,4m+2,0,0,e) ⊢⁺ (0,7m+4,0,0,e-1)`  (`b ↦ (7b+2)/4`,     `e -= 1`)
* `b = 4m+3` : `(0,4m+3,0,0,e) ⊢⁺ (0,7m+6,0,0,e  )`  (`b ↦ (7b+3)/4`,     `e += 0`)

So `b` is transformed by a "multiply-by-7/4" map and grows by a factor of about
`7/4` at every macro-step, while the carry `e` accumulates the increments
`+1 / +2 / -1 / 0` selected by `b mod 4`. The machine HALTS iff it ever reaches a
canonical state with `e = 0`: then the kick-off rule `R6` (which needs `e ≥ 1`)
cannot fire and the orbit is stuck at `(0,b,0,0,0)`, which no rule can leave.

## Why it is a Cryptid

Because `b` grows by a factor `7/4` at every step, `b → ∞` and the orbit almost
certainly never halts; the only halting route is for the carry `e` to hit `0` on a
`b ≡ 2 (mod 4)` step, the sole step that decreases `e`. Which residue class the
current `b` falls into is governed by the base-`4` digits produced by a `7/4`-map
orbit — number-theoretically as unpredictable as a Collatz orbit, with no
elementary invariant. Empirically the increments average about `+0.5` per
macro-step, so `e` has a positive average drift; simulating `10^5` macro-steps
(during which `b` grows past `24000` decimal digits) `e` climbs steadily to about
`5·10^4` and never once drops below its initial value `2`. The program therefore
most likely does NOT halt, but a rigorous non-halting proof would require
controlling the residue distribution of a `7/4`-map orbit, which is intractable,
so it is treated as a Cryptid.

## What is proven (essentially complete high-level rules)

The lemmas below cover EVERY canonical state (all four residue classes of `b`), so
they simulate the machine canonical-to-canonical for arbitrarily long; the only
thing left unproven is that the carry `e` stays positive on `b ≡ 2` steps forever.

* `bootstrap` : `c₀ ⊢* (0,1,0,0,2)`, the first canonical state covered by the macros.
* `macro0` / `macro1` / `macro2` / `macro3` : the canonical → next-canonical
  macro-steps for `b ≡ 0, 1, 2, 3 (mod 4)` respectively — the complete transition
  table, each written with the carry as `f+1` so that `e ≥ 1`.

The macro-steps are assembled from the reusable phase lemmas `openR6` (the `R6`
kick-off), `walkS` (the `R3,R1,R1` super-round that consumes `b` two at a time
while building `c` and `d`), `drainA` (the `R3,R2` interleave draining the carry
`c` into `d` with `a = 0`), `aodd` (the `R3,R4,R4` finish for an odd `c` leftover
with `a = 0`), plus — for the odd-`b` residues where `a` cannot return to `0`
directly — `oddtail277` (the `R3,R1` finish consuming the last `b` and parking
`a = 1`), `drainB277` (the `R3,R2` interleave draining `c` into `d` while `a = 1`),
`aodd1_277` (the `R3,R4,R4,R4` finish for an odd `c` leftover with `a = 1`) and
`azero_277` (the `R4` finish for an even `c` leftover with `a = 1`); the final
`drainD` (the `R5` register-transfer) moves `d` back into `b`.

Author: Claude Opus 4.8
Tokens used: 77388
-/

namespace Sz23_694_unofficial_277

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c+1, d+1, e⟩
  | ⟨a+2, b, c+1, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+2, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+1, d, e⟩
  | _ => none

/-- Kick-off (`R6`): with `a = c = d = 0` and `e = f+1`, one step produces `c = 1`
and drops the carry to `f`. -/
theorem openR6 : ∀ c f, (⟨0, c, 0, 0, f+1⟩ : Q) [fm]⊢ ⟨0, c, 1, 0, f⟩ := by
  intro c f; rfl

/-- Growth super-round (`R3,R1,R1` repeated): from `c = 1, a = 0`, every two units
of `b` add one to `c` and three to `d`, leaving the remainder `r` of `b` behind. -/
theorem walkS : ∀ k A r D f,
    (⟨0, 2*k+r, A+1, D, f⟩ : Q) [fm]⊢* ⟨0, r, A+1+k, D+3*k, f⟩ := by
  intro k; induction k with
  | zero =>
    intro A r D f
    rw [show 2*0+r = r from by ring, show A+1+0 = A+1 from by ring,
      show D+3*0 = D from by ring]; finish
  | succ k ih =>
    intro A r D f
    rw [show 2*(k+1)+r = (2*k+r)+1+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (A+1) r (D+3) f)
    rw [show (A+1)+1+k = A+1+(k+1) from by ring,
      show (D+3)+3*k = D+3*(k+1) from by ring]; finish

/-- Carry drain with `a = 0` (`R3,R2` repeated): with `a = b = 0`, every two units of
`c` add one to `d`. -/
theorem drainA : ∀ m A D g,
    (⟨0, 0, A+2*m, D, g⟩ : Q) [fm]⊢* ⟨0, 0, A, D+m, g⟩ := by
  intro m; induction m with
  | zero =>
    intro A D g
    rw [show A+2*0 = A from by ring, show D+0 = D from by ring]; finish
  | succ m ih =>
    intro A D g
    rw [show A+2*(m+1) = (A+2*m+1)+1 from by ring]
    step fm; step fm
    apply stepStar_trans (ih A (D+1) g)
    rw [show (D+1)+m = D+(m+1) from by ring]; finish

/-- Odd-leftover carry finish with `a = 0` (`R3,R4,R4`): consumes the last unit of `c`,
adding one to `d` and two to the carry `e`. -/
theorem aodd : ∀ D g, (⟨0, 0, 1, D, g⟩ : Q) [fm]⊢* ⟨0, 0, 0, D+1, g+2⟩ := by
  intro D g
  step fm; step fm; step fm; finish

/-- Odd-leftover `b` finish (`R3,R1`): consumes the last unit of `b`, adding two to `d`
and parking `a = 1` (the `c`-rule then outranks the `e`-incrementer). -/
theorem oddtail277 : ∀ C D f,
    (⟨0, 1, C+1, D, f⟩ : Q) [fm]⊢* ⟨1, 0, C+1, D+2, f⟩ := by
  intro C D f
  step fm; step fm; finish

/-- Carry drain with `a = 1` (`R3,R2` repeated): with `a = 1, b = 0`, every two units
of `c` add one to `d` while `a` bounces `1 → 3 → 1`. -/
theorem drainB277 : ∀ m A D f,
    (⟨1, 0, A+2*m, D, f⟩ : Q) [fm]⊢* ⟨1, 0, A, D+m, f⟩ := by
  intro m; induction m with
  | zero =>
    intro A D f
    rw [show A+2*0 = A from by ring, show D+0 = D from by ring]; finish
  | succ m ih =>
    intro A D f
    rw [show A+2*(m+1) = (A+2*m+1)+1 from by ring]
    step fm; step fm
    apply stepStar_trans (ih A (D+1) f)
    rw [show (D+1)+m = D+(m+1) from by ring]; finish

/-- Odd-leftover carry finish with `a = 1` (`R3,R4,R4,R4`): consumes the last unit of
`c`, adding one to `d` and three to the carry `e` as `a` drains `3 → 0`. -/
theorem aodd1_277 : ∀ D f,
    (⟨1, 0, 1, D, f⟩ : Q) [fm]⊢* ⟨0, 0, 0, D+1, f+3⟩ := by
  intro D f
  step fm; step fm; step fm; step fm; finish

/-- Even-leftover finish with `a = 1` (`R4`): with `c = 0`, drain the parked `a = 1`
into a single carry increment. -/
theorem azero_277 : ∀ D f,
    (⟨1, 0, 0, D, f⟩ : Q) [fm]⊢* ⟨0, 0, 0, D, f+1⟩ := by
  intro D f
  step fm; finish

/-- Register-transfer drain (`R5` repeated): with `a = c = 0`, every unit of `d` is
moved into `b`. -/
theorem drainD : ∀ d c e, (⟨0, c, 0, d, e⟩ : Q) [fm]⊢* ⟨0, c+d, 0, 0, e⟩ := by
  intro d; induction d with
  | zero => intro c e; rw [show c+0 = c from by ring]; finish
  | succ d ih =>
    intro c e
    step fm
    apply stepStar_trans (ih (c+1) e)
    rw [show (c+1)+d = c+(d+1) from by ring]; finish

/-- Macro-step for `b ≡ 0 (mod 4)` (`b = 4m`): `(0,4m,0,0,f+1) ⊢⁺ (0,7m+1,0,0,f+2)`. -/
theorem macro0 : ∀ m f, (⟨0, 4*m, 0, 0, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 7*m+1, 0, 0, f+2⟩ := by
  intro m f
  apply step_stepStar_stepPlus (openR6 (4*m) f)
  rw [show 4*m = 2*(2*m)+0 from by ring]
  apply stepStar_trans (walkS (2*m) 0 0 0 f)
  rw [show 0+1+2*m = 1+2*m from by ring, show (0:ℕ)+3*(2*m) = 6*m from by ring]
  apply stepStar_trans (drainA m 1 (6*m) f)
  rw [show 6*m+m = 7*m from by ring]
  apply stepStar_trans (aodd (7*m) f)
  apply stepStar_trans (drainD (7*m+1) 0 (f+2))
  rw [show 0+(7*m+1) = 7*m+1 from by ring]; finish

/-- Macro-step for `b ≡ 1 (mod 4)` (`b = 4m+1`): `(0,4m+1,0,0,f+1) ⊢⁺ (0,7m+3,0,0,f+3)`. -/
theorem macro1 : ∀ m f, (⟨0, 4*m+1, 0, 0, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 7*m+3, 0, 0, f+3⟩ := by
  intro m f
  apply step_stepStar_stepPlus (openR6 (4*m+1) f)
  rw [show 4*m+1 = 2*(2*m)+1 from by ring]
  apply stepStar_trans (walkS (2*m) 0 1 0 f)
  rw [show 0+1+2*m = 2*m+1 from by ring, show (0:ℕ)+3*(2*m) = 6*m from by ring]
  apply stepStar_trans (oddtail277 (2*m) (6*m) f)
  rw [show 2*m+1 = 1+2*m from by ring]
  apply stepStar_trans (drainB277 m 1 (6*m+2) f)
  rw [show 6*m+2+m = 7*m+2 from by ring]
  apply stepStar_trans (aodd1_277 (7*m+2) f)
  apply stepStar_trans (drainD (7*m+3) 0 (f+3))
  rw [show 0+(7*m+3) = 7*m+3 from by ring]; finish

/-- Macro-step for `b ≡ 2 (mod 4)` (`b = 4m+2`): `(0,4m+2,0,0,f+1) ⊢⁺ (0,7m+4,0,0,f)`. -/
theorem macro2 : ∀ m f, (⟨0, 4*m+2, 0, 0, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 7*m+4, 0, 0, f⟩ := by
  intro m f
  apply step_stepStar_stepPlus (openR6 (4*m+2) f)
  rw [show 4*m+2 = 2*(2*m+1)+0 from by ring]
  apply stepStar_trans (walkS (2*m+1) 0 0 0 f)
  rw [show 0+1+(2*m+1) = 0+2*(m+1) from by ring,
    show (0:ℕ)+3*(2*m+1) = 6*m+3 from by ring]
  apply stepStar_trans (drainA (m+1) 0 (6*m+3) f)
  rw [show (6*m+3)+(m+1) = 7*m+4 from by ring]
  apply stepStar_trans (drainD (7*m+4) 0 f)
  rw [show 0+(7*m+4) = 7*m+4 from by ring]; finish

/-- Macro-step for `b ≡ 3 (mod 4)` (`b = 4m+3`): `(0,4m+3,0,0,f+1) ⊢⁺ (0,7m+6,0,0,f+1)`. -/
theorem macro3 : ∀ m f, (⟨0, 4*m+3, 0, 0, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 7*m+6, 0, 0, f+1⟩ := by
  intro m f
  apply step_stepStar_stepPlus (openR6 (4*m+3) f)
  rw [show 4*m+3 = 2*(2*m+1)+1 from by ring]
  apply stepStar_trans (walkS (2*m+1) 0 1 0 f)
  rw [show 0+1+(2*m+1) = (2*m+1)+1 from by ring,
    show (0:ℕ)+3*(2*m+1) = 6*m+3 from by ring]
  apply stepStar_trans (oddtail277 (2*m+1) (6*m+3) f)
  rw [show (2*m+1)+1 = 0+2*(m+1) from by ring, show (6*m+3)+2 = 6*m+5 from by ring]
  apply stepStar_trans (drainB277 (m+1) 0 (6*m+5) f)
  rw [show 6*m+5+(m+1) = 7*m+6 from by ring]
  apply stepStar_trans (azero_277 (7*m+6) f)
  apply stepStar_trans (drainD (7*m+6) 0 (f+1))
  rw [show 0+(7*m+6) = 7*m+6 from by ring]; finish

/-- Opening: `c₀` reaches the first canonical state `(0,1,0,0,2)`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 1, 0, 0, 2⟩ : Q) := by
  execute fm 6

end Sz23_694_unofficial_277
