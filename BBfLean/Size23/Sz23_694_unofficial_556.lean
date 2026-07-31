import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #556: [77/15, 1/63, 2/3, 99/7, 5/11, 7/2]

Vector representation:
```
 0 -1 -1  1  1
 0 -2  0 -1  0
 1 -1  0  0  0
 0  2  0 -1  1
 0  0  1  0 -1
-1  0  0  1  0
```

This Fractran program may be a Cryptid. It most likely does NOT halt.

## Orbit structure

The orbit runs through a single canonical family `(a, 0, c, 0, 0)` carrying an
exponentially growing "size" register `c` (register `3`) and a slowly-growing
"carry" counter `a` (register `1`). Every canonical state maps to the next by a
clean macro-step: it is a **base-4 odometer** that multiplies `c` by about `7/4`,
with the branch selected only by `c mod 4`. Writing `c = 4m + r`:

* `c = 4m`   : `(f+1,0,4m,  0,0) ⊢⁺ (f+2,0,7m+1,0,0)`  (`c ↦ (7c  )/4 + 1`, `a += 1`)
* `c = 4m+1` : `(f+1,0,4m+1,0,0) ⊢⁺ (f+3,0,7m+3,0,0)`  (`c ↦ (7c+5)/4`,     `a += 2`)
* `c = 4m+2` : `(f+1,0,4m+2,0,0) ⊢⁺ (f,  0,7m+4,0,0)`  (`c ↦ (7c+2)/4`,     `a -= 1`)
* `c = 4m+3` : `(f+1,0,4m+3,0,0) ⊢⁺ (f+1,0,7m+6,0,0)`  (`c ↦ (7c+3)/4`,     `a += 0`)

So `c` is transformed by a "multiply-by-7/4" map and grows by a factor of about
`7/4` at every macro-step, while the carry `a` accumulates the increments
`+1 / +2 / -1 / 0` selected by `c mod 4`. The machine HALTS iff it ever reaches a
canonical state with `a = 0`: then the kick-off rule `R6` (which needs `a ≥ 1`)
cannot fire and the orbit is stuck at `(0,0,c,0,0)`, which no rule can leave.

This machine is the register-relabeling of #155 (permutation `a↦e, d↦a, e↦d`
of registers, with rule priority preserved), so its orbit is isomorphic.

## Why it is a Cryptid

Because `c` grows by a factor `7/4` at every step, `c → ∞` and the orbit almost
certainly never halts; the only halting route is for the carry `a` to hit `0` on a
`c ≡ 2 (mod 4)` step, the sole step that decreases `a`. Which residue class the
current `c` falls into is governed by the base-`4` digits produced by a `7/4`-map
orbit — number-theoretically as unpredictable as a Collatz orbit, with no
elementary invariant. Empirically the increments average about `+0.5` per
macro-step, so `a` has a positive average drift; simulating `200000` macro-steps
(during which `c` grows past `160000` binary digits) `a` climbs steadily to about
`10^5` and never drops below its initial value `2`. The program therefore most
likely does NOT halt, but a rigorous non-halting proof would require controlling
the residue distribution of a `7/4`-map orbit, which is intractable, so it is
treated as a Cryptid.

## What is proven (essentially complete high-level rules)

The lemmas below cover EVERY canonical state (all four residue classes of `c`), so
they simulate the machine canonical-to-canonical for arbitrarily long; the only
thing left unproven is that the carry `a` stays positive on `c ≡ 2` steps forever.

* `bootstrap` : `c₀ ⊢* (2,0,1,0,0)`, the first canonical state covered by the macros.
* `macro0` / `macro1` / `macro2` / `macro3` : the canonical → next-canonical
  macro-steps for `c ≡ 0, 1, 2, 3 (mod 4)` respectively — the complete transition
  table, each written with the carry as `f+1` so that `a ≥ 1`.

The macro-steps are assembled from the reusable phase lemmas `openR6` (the `R6`
kick-off), `walkS` (the `R4,R1,R1` super-round that consumes `c` two at a time
while building `d` and `e`), `oddtail` (the `R4,R1,R3` finish for an odd leftover
of `c`), `drainA` (the `R4,R2` interleave draining the carry `d` into `e`), `aodd`
(the `R4,R3,R3` finish for an odd leftover of `d`) and `drainD` (the `R5`
register-transfer moving `e` back into `c`).

Author: Claude Opus 4.8
Tokens used: 64105
-/

namespace Sz23_694_unofficial_556

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a, b, c, d+1, e+1⟩
  | ⟨a, b+2, c, d+1, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+1, b, c, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+2, c, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | _ => none

/-- Kick-off (`R6`): with `b = d = e = 0` and `a = f+1`, one step consumes the carry
`a` and produces `d = 1`. -/
theorem openR6 : ∀ c f, (⟨f+1, 0, c, 0, 0⟩ : Q) [fm]⊢ ⟨f, 0, c, 1, 0⟩ := by
  intro c f; rfl

/-- Growth super-round (`R4,R1,R1` repeated): from `d = A+1`, every two units of `c`
add one to `d` and three to `e`, leaving the remainder `r` of `c` behind. -/
theorem walkS : ∀ k A r D f,
    (⟨f, 0, 2*k+r, A+1, D⟩ : Q) [fm]⊢* ⟨f, 0, r, A+1+k, D+3*k⟩ := by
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

/-- Odd-leftover finish (`R4,R1,R3`): consumes the last unit of `c`, adding two to
`e` and one to the carry `a`. -/
theorem oddtail : ∀ k D f,
    (⟨f, 0, 1, k+1, D⟩ : Q) [fm]⊢* ⟨f+1, 0, 0, k+1, D+2⟩ := by
  intro k D f
  step fm; step fm; step fm; finish

/-- Carry drain (`R4,R2` repeated): with `b = c = 0`, every two units of `d` add one
to `e`. -/
theorem drainA : ∀ m A D g,
    (⟨g, 0, 0, A+2*m, D⟩ : Q) [fm]⊢* ⟨g, 0, 0, A, D+m⟩ := by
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

/-- Odd-leftover carry finish (`R4,R3,R3`): consumes the last unit of `d`, adding one
to `e` and two to the carry `a`. -/
theorem aodd : ∀ D g, (⟨g, 0, 0, 1, D⟩ : Q) [fm]⊢* ⟨g+2, 0, 0, 0, D+1⟩ := by
  intro D g
  step fm; step fm; step fm; finish

/-- Register-transfer drain (`R5` repeated): with `a` (bound to `e`) and `b = d = 0`,
every unit of register `e` (bound to `d`) is moved into `c`. -/
theorem drainD : ∀ d c e, (⟨e, 0, c, 0, d⟩ : Q) [fm]⊢* ⟨e, 0, c+d, 0, 0⟩ := by
  intro d; induction d with
  | zero => intro c e; rw [show c+0 = c from by ring]; finish
  | succ d ih =>
    intro c e
    step fm
    apply stepStar_trans (ih (c+1) e)
    rw [show (c+1)+d = c+(d+1) from by ring]; finish

/-- Macro-step for `c ≡ 0 (mod 4)` (`c = 4m`): `(f+1,0,4m,0,0) ⊢⁺ (f+2,0,7m+1,0,0)`. -/
theorem macro0 : ∀ m f, (⟨f+1, 0, 4*m, 0, 0⟩ : Q) [fm]⊢⁺ ⟨f+2, 0, 7*m+1, 0, 0⟩ := by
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

/-- Macro-step for `c ≡ 1 (mod 4)` (`c = 4m+1`): `(f+1,0,4m+1,0,0) ⊢⁺ (f+3,0,7m+3,0,0)`. -/
theorem macro1 : ∀ m f, (⟨f+1, 0, 4*m+1, 0, 0⟩ : Q) [fm]⊢⁺ ⟨f+3, 0, 7*m+3, 0, 0⟩ := by
  intro m f
  apply step_stepStar_stepPlus (openR6 (4*m+1) f)
  rw [show 4*m+1 = 2*(2*m)+1 from by ring]
  apply stepStar_trans (walkS (2*m) 0 1 0 f)
  rw [show 0+1+2*m = 2*m+1 from by ring, show (0:ℕ)+3*(2*m) = 6*m from by ring]
  apply stepStar_trans (oddtail (2*m) (6*m) f)
  rw [show 2*m+1 = 1+2*m from by ring]
  apply stepStar_trans (drainA m 1 (6*m+2) (f+1))
  rw [show (6*m+2)+m = 7*m+2 from by ring]
  apply stepStar_trans (aodd (7*m+2) (f+1))
  apply stepStar_trans (drainD (7*m+3) 0 (f+3))
  rw [show 0+(7*m+3) = 7*m+3 from by ring]; finish

/-- Macro-step for `c ≡ 2 (mod 4)` (`c = 4m+2`): `(f+1,0,4m+2,0,0) ⊢⁺ (f,0,7m+4,0,0)`. -/
theorem macro2 : ∀ m f, (⟨f+1, 0, 4*m+2, 0, 0⟩ : Q) [fm]⊢⁺ ⟨f, 0, 7*m+4, 0, 0⟩ := by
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

/-- Macro-step for `c ≡ 3 (mod 4)` (`c = 4m+3`): `(f+1,0,4m+3,0,0) ⊢⁺ (f+1,0,7m+6,0,0)`. -/
theorem macro3 : ∀ m f, (⟨f+1, 0, 4*m+3, 0, 0⟩ : Q) [fm]⊢⁺ ⟨f+1, 0, 7*m+6, 0, 0⟩ := by
  intro m f
  apply step_stepStar_stepPlus (openR6 (4*m+3) f)
  rw [show 4*m+3 = 2*(2*m+1)+1 from by ring]
  apply stepStar_trans (walkS (2*m+1) 0 1 0 f)
  rw [show 0+1+(2*m+1) = (2*m+1)+1 from by ring,
    show (0:ℕ)+3*(2*m+1) = 6*m+3 from by ring]
  apply stepStar_trans (oddtail (2*m+1) (6*m+3) f)
  rw [show (2*m+1)+1 = 0+2*(m+1) from by ring, show (6*m+3)+2 = 6*m+5 from by ring]
  apply stepStar_trans (drainA (m+1) 0 (6*m+5) (f+1))
  rw [show (6*m+5)+(m+1) = 7*m+6 from by ring]
  apply stepStar_trans (drainD (7*m+6) 0 (f+1))
  rw [show 0+(7*m+6) = 7*m+6 from by ring]; finish

/-- Opening: `c₀` reaches the first canonical state `(2,0,1,0,0)`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨2, 0, 1, 0, 0⟩ : Q) := by
  execute fm 5

end Sz23_694_unofficial_556
