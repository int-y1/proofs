import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #160: [14/15, 1/6, 121/3, 63/2, 5/7, 3/11]

Vector representation:
```
 1 -1 -1  1  0
-1 -1  0  0  0
 0 -1  0  0  2
-1  2  0  1  0
 0  0  1 -1  0
 0  1  0  0 -1
```

This Fractran program may be a Cryptid. It most likely does NOT halt.

## Orbit structure

The orbit runs through a single canonical family `(0, 0, 0, d, e)` carrying an
exponentially growing counter `d` (register `4`) and a slowly-growing "carry"
counter `e` (register `5`). Every canonical state maps to the next by a clean
macro-step whose net effect depends only on `d mod 3`:

* `d ≡ 0 (mod 3)` : `d ↦ 5d/3`,     `e += 1`
* `d ≡ 1 (mod 3)` : `d ↦ (5d+1)/3`, `e += 3`
* `d ≡ 2 (mod 3)` : `d ↦ (5d-1)/3`, `e -= 1`

So `d` is transformed by a "multiply-by-5/3" map and grows by a factor of about
`5/3` at every macro-step, while the carry `e` accumulates the increments
`+1 / +3 / -1` selected by `d mod 3`. The machine HALTS iff it ever reaches a
canonical state with `e = 0`, because then, after `R5` drains `d` into `c`, the
kick-off rule `R6` (which needs `e ≥ 1`) cannot fire and the orbit gets stuck at
`(0,0,d,0,0)`.

## Why it is a Cryptid

Because `d` grows by a factor `5/3` at every step, `d → ∞` and the orbit almost
certainly never halts; the only halting route is for the carry `e` to hit `0` on a
`d ≡ 2 (mod 3)` step, the sole step that decreases `e`. Which residue class the
current `d` falls into is governed by the base-`3` digits produced by a `5/3`-map
orbit — number-theoretically as unpredictable as a Collatz orbit, with no
elementary invariant. Empirically the residues `d mod 3` equidistribute
(`≈ 6692 / 6645 / 6663` over `20000` macro-steps), so `e` has a positive average
drift of about `+1` per macro-step; simulating `20000` macro-steps (during which
`d` grows past `4400` decimal digits) `e` climbs steadily to about `20000` and
never once drops below its initial value `4`. The program therefore most likely
does NOT halt, but a rigorous non-halting proof would require controlling the
residue distribution of a `5/3`-map orbit, which is intractable, so it is treated
as a Cryptid.

## What is proven (essentially complete high-level rules)

The macro lemmas below cover EVERY canonical state (dispatched on `d mod 6`, i.e.
all three residue classes of `d` for both parities), so they simulate the machine
canonical-to-canonical for arbitrarily long; the only thing left unproven is that
the carry `e` stays positive on `d ≡ 2 (mod 3)` steps forever.

* `bootstrap` : `c₀ ⊢* (0,0,0,1,4)`, the first canonical state covered by the macros.
* `macro0` .. `macro5` : the canonical → next-canonical macro-steps for
  `d ≡ 0..5 (mod 6)` — the complete transition table (each stated with `e = f+1`
  so the required `e ≥ 1` precondition holds).

The macro-steps are assembled from the reusable phase lemmas `drain5` (the `R5`
register-transfer draining `d` into `c`), `growSR` (the `R1,R4,R1` super-round that
rebuilds `a` and `d` while draining `c` by two), `drainDB` (the `R4,R2,R2` super-round
draining the carry `a` by three, adding one to `d`) and `drainR3` (the `R3` drain
moving the residual `b` into `e`, adding two per unit).

Author: Claude Opus 4.8
Tokens used: 107308
-/

namespace Sz23_694_unofficial_160

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+1, b, c, d+1, e⟩
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d, e+2⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+2, c, d+1, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b+1, c, d, e⟩
  | _ => none

/-- Register-transfer drain (`R5` repeated): with `a = b = 0`, every unit of `d`
is moved into `c`. -/
theorem drain5 : ∀ d c e, (⟨0, 0, c, d, e⟩ : Q) [fm]⊢* ⟨0, 0, c+d, 0, e⟩ := by
  intro d; induction d with
  | zero => intro c e; rw [show c+0 = c from by ring]; finish
  | succ d ih =>
    intro c e
    step fm
    apply stepStar_trans (ih (c+1) e)
    rw [show (c+1)+d = c+(d+1) from by ring]; finish

/-- Growth super-round (`R1,R4,R1` repeated): with `b = 1`, every two units of `c`
add one to `a` and three to `d`. -/
theorem growSR : ∀ g a c d e, (⟨a, 1, c+2*g, d, e⟩ : Q) [fm]⊢* ⟨a+g, 1, c, d+3*g, e⟩ := by
  intro g; induction g with
  | zero =>
    intro a c d e
    rw [show c+2*0 = c from by ring, show a+0 = a from by ring, show d+3*0 = d from by ring]
    finish
  | succ g ih =>
    intro a c d e
    rw [show c+2*(g+1) = (c+2*g)+2 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (a+1) c (d+3) e)
    rw [show a+1+g = a+(g+1) from by ring, show (d+3)+3*g = d+3*(g+1) from by ring]
    finish

/-- Carry drain super-round (`R4,R2,R2` repeated): with `b = c = 0`, every three
units of `a` add one to `d`. -/
theorem drainDB : ∀ g a d e, (⟨a+3*g, 0, 0, d, e⟩ : Q) [fm]⊢* ⟨a, 0, 0, d+g, e⟩ := by
  intro g; induction g with
  | zero => intro a d e; rw [show a+3*0 = a from by ring, show d+0 = d from by ring]; finish
  | succ g ih =>
    intro a d e
    rw [show a+3*(g+1) = (a+3*g)+3 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih a (d+1) e)
    rw [show (d+1)+g = d+(g+1) from by ring]; finish

/-- Register-transfer drain (`R3` repeated): with `a = c = 0`, every unit of `b`
is moved into `e`, adding two. -/
theorem drainR3 : ∀ b d e, (⟨0, b, 0, d, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, d, e+2*b⟩ := by
  intro b; induction b with
  | zero => intro d e; rw [show e+2*0 = e from by ring]; finish
  | succ b ih =>
    intro d e
    step fm
    apply stepStar_trans (ih d (e+2))
    rw [show (e+2)+2*b = e+2*(b+1) from by ring]; finish

/-- Macro-step for `d ≡ 1 (mod 6)` (`d = 6k+1`): `(0,0,0,6k+1,f+1) ⊢⁺ (0,0,0,10k+2,f+4)`. -/
theorem macro1 : ∀ k f, (⟨0, 0, 0, 6*k+1, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 10*k+2, f+4⟩ := by
  intro k f
  apply stepStar_stepPlus_stepPlus (drain5 (6*k+1) 0 (f+1))
  simp only [Nat.zero_add]
  step fm
  rw [show 6*k+1 = 1+2*(3*k) from by ring]
  apply stepStar_trans (growSR (3*k) 0 1 0 f)
  rw [show 0+3*k = 3*k from by ring, show 0+3*(3*k) = 9*k from by ring]
  step fm
  rw [show 3*k+1 = 1+3*k from by ring]
  apply stepStar_trans (drainDB k 1 (9*k+1) f)
  step fm
  apply stepStar_trans (drainR3 2 (9*k+1+k+1) f)
  rw [show 9*k+1+k+1 = 10*k+2 from by ring, show f+2*2 = f+4 from by ring]
  finish

/-- Macro-step for `d ≡ 2 (mod 6)` (`d = 6k+2`): `(0,0,0,6k+2,f+1) ⊢⁺ (0,0,0,10k+3,f)`. -/
theorem macro2 : ∀ k f, (⟨0, 0, 0, 6*k+2, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 10*k+3, f⟩ := by
  intro k f
  apply stepStar_stepPlus_stepPlus (drain5 (6*k+2) 0 (f+1))
  simp only [Nat.zero_add]
  step fm
  rw [show 6*k+2 = 0+2*(3*k+1) from by ring]
  apply stepStar_trans (growSR (3*k+1) 0 0 0 f)
  rw [show 0+(3*k+1) = 3*k+1 from by ring, show 0+3*(3*k+1) = 9*k+3 from by ring]
  step fm
  rw [show 3*k = 0+3*k from by ring]
  apply stepStar_trans (drainDB k 0 (9*k+3) f)
  rw [show 9*k+3+k = 10*k+3 from by ring]
  finish

/-- Macro-step for `d ≡ 3 (mod 6)` (`d = 6k+3`): `(0,0,0,6k+3,f+1) ⊢⁺ (0,0,0,10k+5,f+2)`. -/
theorem macro3 : ∀ k f, (⟨0, 0, 0, 6*k+3, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 10*k+5, f+2⟩ := by
  intro k f
  apply stepStar_stepPlus_stepPlus (drain5 (6*k+3) 0 (f+1))
  simp only [Nat.zero_add]
  step fm
  rw [show 6*k+3 = 1+2*(3*k+1) from by ring]
  apply stepStar_trans (growSR (3*k+1) 0 1 0 f)
  rw [show 0+(3*k+1) = 3*k+1 from by ring, show 0+3*(3*k+1) = 9*k+3 from by ring]
  step fm
  rw [show 3*k+2 = 2+3*k from by ring]
  apply stepStar_trans (drainDB k 2 (9*k+4) f)
  step fm; step fm
  apply stepStar_trans (drainR3 1 (9*k+4+k+1) f)
  rw [show 9*k+4+k+1 = 10*k+5 from by ring, show f+2*1 = f+2 from by ring]
  finish

/-- Macro-step for `d ≡ 4 (mod 6)` (`d = 6k+4`): `(0,0,0,6k+4,f+1) ⊢⁺ (0,0,0,10k+7,f+4)`. -/
theorem macro4 : ∀ k f, (⟨0, 0, 0, 6*k+4, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 10*k+7, f+4⟩ := by
  intro k f
  apply stepStar_stepPlus_stepPlus (drain5 (6*k+4) 0 (f+1))
  simp only [Nat.zero_add]
  step fm
  rw [show 6*k+4 = 0+2*(3*k+2) from by ring]
  apply stepStar_trans (growSR (3*k+2) 0 0 0 f)
  rw [show 0+(3*k+2) = 3*k+2 from by ring, show 0+3*(3*k+2) = 9*k+6 from by ring]
  step fm
  rw [show 3*k+1 = 1+3*k from by ring]
  apply stepStar_trans (drainDB k 1 (9*k+6) f)
  step fm
  apply stepStar_trans (drainR3 2 (9*k+6+k+1) f)
  rw [show 9*k+6+k+1 = 10*k+7 from by ring, show f+2*2 = f+4 from by ring]
  finish

/-- Macro-step for `d ≡ 5 (mod 6)` (`d = 6k+5`): `(0,0,0,6k+5,f+1) ⊢⁺ (0,0,0,10k+8,f)`. -/
theorem macro5 : ∀ k f, (⟨0, 0, 0, 6*k+5, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 10*k+8, f⟩ := by
  intro k f
  apply stepStar_stepPlus_stepPlus (drain5 (6*k+5) 0 (f+1))
  simp only [Nat.zero_add]
  step fm
  rw [show 6*k+5 = 1+2*(3*k+2) from by ring]
  apply stepStar_trans (growSR (3*k+2) 0 1 0 f)
  rw [show 0+(3*k+2) = 3*k+2 from by ring, show 0+3*(3*k+2) = 9*k+6 from by ring]
  step fm
  rw [show 3*k+3 = 0+3*(k+1) from by ring]
  apply stepStar_trans (drainDB (k+1) 0 (9*k+7) f)
  rw [show 9*k+7+(k+1) = 10*k+8 from by ring]
  finish

/-- Macro-step for `d ≡ 0 (mod 6)` (`d = 6k+6`): `(0,0,0,6k+6,f+1) ⊢⁺ (0,0,0,10k+10,f+2)`. -/
theorem macro0 : ∀ k f, (⟨0, 0, 0, 6*k+6, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 10*k+10, f+2⟩ := by
  intro k f
  apply stepStar_stepPlus_stepPlus (drain5 (6*k+6) 0 (f+1))
  simp only [Nat.zero_add]
  step fm
  rw [show 6*k+6 = 0+2*(3*k+3) from by ring]
  apply stepStar_trans (growSR (3*k+3) 0 0 0 f)
  rw [show 0+(3*k+3) = 3*k+3 from by ring, show 0+3*(3*k+3) = 9*k+9 from by ring]
  step fm
  rw [show 3*k+2 = 2+3*k from by ring]
  apply stepStar_trans (drainDB k 2 (9*k+9) f)
  step fm; step fm
  apply stepStar_trans (drainR3 1 (9*k+9+k+1) f)
  rw [show 9*k+9+k+1 = 10*k+10 from by ring, show f+2*1 = f+2 from by ring]
  finish

/-- Opening: `c₀` reaches the first canonical state `(0,0,0,1,4)`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 0, 1, 4⟩ : Q) := by
  execute fm 3

end Sz23_694_unofficial_160
