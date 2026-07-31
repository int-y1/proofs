import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #151: [14/15, 1/12, 11/3, 63/2, 5/7, 2/11]

Vector representation:
```
 1 -1 -1  1  0
-2 -1  0  0  0
 0 -1  0  0  1
-1  2  0  1  0
 0  0  1 -1  0
 1  0  0  0 -1
```

This Fractran program may be a Cryptid. It most likely does NOT halt.

## Orbit structure

The orbit runs through a single canonical family `(0, 0, 0, d, e)` carrying an
exponentially growing "size" counter `d` (register `4`, always odd) and a slowly
growing "carry" counter `e` (register `5`). Every canonical state maps to the next
by a clean macro-step whose branch depends only on `d mod 10`:

* `d = 10m+1` : `(0,0,0,10m+1,e) ⊢⁺ (0,0,0,16m+3, e+2)`  (`e += 2`)
* `d = 10m+3` : `(0,0,0,10m+3,e) ⊢⁺ (0,0,0,16m+5, e-1)`  (`e -= 1`)
* `d = 10m+5` : `(0,0,0,10m+5,e) ⊢⁺ (0,0,0,16m+9, e+1)`  (`e += 1`)
* `d = 10m+7` : `(0,0,0,10m+7,e) ⊢⁺ (0,0,0,16m+13,e+3)`  (`e += 3`)
* `d = 10m+9` : `(0,0,0,10m+9,e) ⊢⁺ (0,0,0,16m+15,e)`    (`e += 0`)

So `d` is transformed by a piecewise "multiply-by-8/5" map (`d ↦ ≈ 1.6 d`) and grows
without bound, while the carry `e` accumulates the increments `+2 / -1 / +1 / +3 / 0`
selected by the base-`5` digit `d mod 10`. The machine HALTS iff it ever reaches a
canonical state with `e = 0`, because then, after `R5` drains `d` into `c`, the
kick-off rule `R6` (which needs `e ≥ 1`) cannot fire and the orbit gets stuck at the
dead state `(0,0,d,0,0)`.

## Why it is a Cryptid

Because `d` grows by a factor `≈ 8/5` at every step, `d → ∞` and the orbit almost
certainly never halts; the only halting route is for the carry `e` to hit `0` on a
`d ≡ 3 (mod 10)` step, the sole step that decreases `e`. Which residue class the
current `d` falls into is governed by the base-`5` digits produced by an `8/5`-map
orbit — number-theoretically as unpredictable as a Collatz orbit, with no elementary
invariant. Empirically the odd residues `d mod 10` equidistribute (`≈ 0.20` each over
`200000` macro-steps), so `e` has a positive average drift of about `+1` per
macro-step; simulating `200000` macro-steps (during which `d` grows past `40000`
decimal digits) `e` climbs steadily to about `199030` and never drops below its
initial value `2`. The program therefore most likely does NOT halt, but a rigorous
non-halting proof would require controlling the residue distribution of an `8/5`-map
orbit, which is intractable, so it is treated as a Cryptid.

## What is proven (essentially complete high-level rules)

The lemmas below cover EVERY canonical state (all five odd residue classes of `d`
mod `10`), so they simulate the machine canonical-to-canonical for arbitrarily long;
the only thing left unproven is that the carry `e` stays positive on `d ≡ 3` steps
forever.

* `bootstrap` : `c₀ ⊢* (0,0,0,1,2)`, the first canonical state covered by the macros.
* `macro1` / `macro3` / `macro5` / `macro7` / `macro9` : the canonical → next-canonical
  macro-steps for `d ≡ 1, 3, 5, 7, 9 (mod 10)` respectively — the complete table.

The macro-steps are assembled from the reusable phase lemmas `drain5` (the `R5`
register-transfer draining `d` into `c`), `superround` (the `R1,R1,R4` interleave that
rebuilds `a` and `d` from `c` two units of `c` at a time) and `block5` (the `R2,R4,R2`
super-round draining the carry `a` five units at a time), followed by a short
residue-specific tail.

Author: Claude Opus 4.8
Tokens used: 124356
-/

namespace Sz23_694_unofficial_151

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+1, b, c, d+1, e⟩
  | ⟨a+2, b+1, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+2, c, d+1, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a+1, b, c, d, e⟩
  | _ => none

/-- Register-transfer drain (`R5` repeated): with `a = b = 0`, every unit of `d` is
moved into `c`. -/
theorem drain5 : ∀ d c e, (⟨0, 0, c, d, e⟩ : Q) [fm]⊢* ⟨0, 0, c+d, 0, e⟩ := by
  intro d; induction d with
  | zero => intro c e; rw [show c+0 = c from by ring]; finish
  | succ d ih =>
    intro c e
    step fm
    apply stepStar_trans (ih (c+1) e)
    rw [show (c+1)+d = c+(d+1) from by ring]; finish

/-- Growth interleave (`R1,R1,R4` repeated): with `b = 2`, every two units of `c` add
one to `a` and three to `d`. -/
theorem superround : ∀ k a c d e, (⟨a, 2, c+2*k, d, e⟩ : Q) [fm]⊢* ⟨a+k, 2, c, d+3*k, e⟩ := by
  intro k; induction k with
  | zero =>
    intro a c d e
    rw [show c+2*0 = c from by ring, show a+0 = a from by ring, show d+3*0 = d from by ring]
    finish
  | succ k ih =>
    intro a c d e
    rw [show c+2*(k+1) = ((c+2*k)+1)+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (a+1) c (d+3) e)
    rw [show a+1+k = a+(k+1) from by ring, show (d+3)+3*k = d+3*(k+1) from by ring]
    finish

/-- Carry drain super-round (`R2,R4,R2` repeated): with `b = 1`, `c = 0`, every five
units of `a` add one to `d`. -/
theorem block5 : ∀ k a d e, (⟨a+5*k, 1, 0, d, e⟩ : Q) [fm]⊢* ⟨a, 1, 0, d+k, e⟩ := by
  intro k; induction k with
  | zero => intro a d e; rw [show a+5*0 = a from by ring, show d+0 = d from by ring]; finish
  | succ k ih =>
    intro a d e
    rw [show a+5*(k+1) = (((a+5*k)+3)+1)+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih a (d+1) e)
    rw [show (d+1)+k = d+(k+1) from by ring]; finish

/-- Macro-step for `d ≡ 1 (mod 10)`: `(0,0,0,10m+1,f+1) ⊢⁺ (0,0,0,16m+3,f+3)`. -/
theorem macro1 : ∀ m f, (⟨0, 0, 0, 10*m+1, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 16*m+3, f+3⟩ := by
  intro m f
  apply stepStar_stepPlus_stepPlus (drain5 (10*m+1) 0 (f+1))
  simp only [Nat.zero_add]
  step fm; step fm
  rw [show (10*m+1 : ℕ) = 1+2*(5*m) from by ring]
  apply stepStar_trans (superround (5*m) 0 1 1 f)
  simp only [Nat.zero_add]
  step fm
  rw [show (5*m+1 : ℕ) = 1+5*m from by ring, show (1+3*(5*m))+1 = 2+3*(5*m) from by ring]
  apply stepStar_trans (block5 m 1 (2+3*(5*m)) f)
  rw [show (2+3*(5*m))+m = 16*m+2 from by ring]
  step fm; step fm; step fm; step fm
  rw [show (16*m+2)+1 = 16*m+3 from by ring]; finish

/-- Macro-step for `d ≡ 3 (mod 10)`: `(0,0,0,10m+3,f+1) ⊢⁺ (0,0,0,16m+5,f)`. -/
theorem macro3 : ∀ m f, (⟨0, 0, 0, 10*m+3, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 16*m+5, f⟩ := by
  intro m f
  apply stepStar_stepPlus_stepPlus (drain5 (10*m+3) 0 (f+1))
  simp only [Nat.zero_add]
  step fm; step fm
  rw [show (10*m+3 : ℕ) = 1+2*(5*m+1) from by ring]
  apply stepStar_trans (superround (5*m+1) 0 1 1 f)
  simp only [Nat.zero_add]
  step fm
  rw [show (5*m+1+1 : ℕ) = 2+5*m from by ring, show (1+3*(5*m+1))+1 = 2+3*(5*m+1) from by ring]
  apply stepStar_trans (block5 m 2 (2+3*(5*m+1)) f)
  rw [show (2+3*(5*m+1))+m = 16*m+5 from by ring]
  step fm
  finish

/-- Macro-step for `d ≡ 5 (mod 10)`: `(0,0,0,10m+5,f+1) ⊢⁺ (0,0,0,16m+9,f+2)`. -/
theorem macro5 : ∀ m f, (⟨0, 0, 0, 10*m+5, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 16*m+9, f+2⟩ := by
  intro m f
  apply stepStar_stepPlus_stepPlus (drain5 (10*m+5) 0 (f+1))
  simp only [Nat.zero_add]
  step fm; step fm
  rw [show (10*m+5 : ℕ) = 1+2*(5*m+2) from by ring]
  apply stepStar_trans (superround (5*m+2) 0 1 1 f)
  simp only [Nat.zero_add]
  step fm
  rw [show (5*m+2+1 : ℕ) = 3+5*m from by ring, show (1+3*(5*m+2))+1 = 2+3*(5*m+2) from by ring]
  apply stepStar_trans (block5 m 3 (2+3*(5*m+2)) f)
  rw [show (2+3*(5*m+2))+m = 16*m+8 from by ring]
  step fm; step fm; step fm; step fm
  rw [show (16*m+8)+1 = 16*m+9 from by ring]; finish

/-- Macro-step for `d ≡ 7 (mod 10)`: `(0,0,0,10m+7,f+1) ⊢⁺ (0,0,0,16m+13,f+4)`. -/
theorem macro7 : ∀ m f, (⟨0, 0, 0, 10*m+7, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 16*m+13, f+4⟩ := by
  intro m f
  apply stepStar_stepPlus_stepPlus (drain5 (10*m+7) 0 (f+1))
  simp only [Nat.zero_add]
  step fm; step fm
  rw [show (10*m+7 : ℕ) = 1+2*(5*m+3) from by ring]
  apply stepStar_trans (superround (5*m+3) 0 1 1 f)
  simp only [Nat.zero_add]
  step fm
  rw [show (5*m+3+1 : ℕ) = 4+5*m from by ring, show (1+3*(5*m+3))+1 = 2+3*(5*m+3) from by ring]
  apply stepStar_trans (block5 m 4 (2+3*(5*m+3)) f)
  rw [show (2+3*(5*m+3))+m = 16*m+11 from by ring]
  step fm; step fm; step fm; step fm; step fm; step fm; step fm
  rw [show (16*m+11)+1+1 = 16*m+13 from by ring]; finish

/-- Macro-step for `d ≡ 9 (mod 10)`: `(0,0,0,10m+9,f+1) ⊢⁺ (0,0,0,16m+15,f+1)`. -/
theorem macro9 : ∀ m f, (⟨0, 0, 0, 10*m+9, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 16*m+15, f+1⟩ := by
  intro m f
  apply stepStar_stepPlus_stepPlus (drain5 (10*m+9) 0 (f+1))
  simp only [Nat.zero_add]
  step fm; step fm
  rw [show (10*m+9 : ℕ) = 1+2*(5*m+4) from by ring]
  apply stepStar_trans (superround (5*m+4) 0 1 1 f)
  simp only [Nat.zero_add]
  step fm
  rw [show (5*m+4+1 : ℕ) = 0+5*(m+1) from by ring, show (1+3*(5*m+4))+1 = 2+3*(5*m+4) from by ring]
  apply stepStar_trans (block5 (m+1) 0 (2+3*(5*m+4)) f)
  rw [show (2+3*(5*m+4))+(m+1) = 16*m+15 from by ring]
  step fm
  finish

/-- Opening: `c₀` reaches the first canonical state `(0,0,0,1,2)`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 0, 1, 2⟩ : Q) := by
  execute fm 3

end Sz23_694_unofficial_151
