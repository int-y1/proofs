import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #279: [35/6, 1/50, 28/5, 11/2, 3/7, 5/11]

Vector representation:
```
-1 -1  1  1  0
-1  0 -2  0  0
 2  0 -1  1  0
-1  0  0  0  1
 0  1  0 -1  0
 0  0  1  0 -1
```

This Fractran program may be a Cryptid. It most likely does NOT halt.

This machine is `#278` with the two rules `⟨a,b,c+1,d,e⟩⇒⟨a+2,b,c,d+1,e⟩` (multiply)
and `⟨a+1,b,c,d,e⟩⇒⟨a,b,c,d,e+1⟩` (kick) exchanged in priority. The reordering only
affects the interior of each macro-step (states where both `a ≥ 1` and `c ≥ 1`), and
the two orders always reconverge: the reachable canonical family and its
canonical→canonical transition table are identical to `#278`.

## Orbit structure

The orbit runs through a single canonical family `(0, 0, 0, D, E)` carrying an
exponentially growing "size" counter `D` (register `4`, always odd) and a slowly
growing "carry" counter `E` (register `5`). Every canonical state maps to the next
by a clean macro-step whose branch depends only on `D mod 10`:

* `D = 10m+1` : `(0,0,0,10m+1,E) ⊢⁺ (0,0,0,16m+3, E+2)`  (`E += 2`)
* `D = 10m+3` : `(0,0,0,10m+3,E) ⊢⁺ (0,0,0,16m+5, E-1)`  (`E -= 1`)
* `D = 10m+5` : `(0,0,0,10m+5,E) ⊢⁺ (0,0,0,16m+9, E+1)`  (`E += 1`)
* `D = 10m+7` : `(0,0,0,10m+7,E) ⊢⁺ (0,0,0,16m+13,E+3)`  (`E += 3`)
* `D = 10m+9` : `(0,0,0,10m+9,E) ⊢⁺ (0,0,0,16m+15,E)`    (`E += 0`)

So `D` is transformed by a piecewise "multiply-by-8/5" map (`D ↦ ≈ 1.6 D`) and grows
without bound, while the carry `E` accumulates the increments `+2 / -1 / +1 / +3 / 0`
selected by the base-`5` digit `D mod 10`. The machine HALTS iff it ever reaches a
canonical state with `E = 0`, because then, after `R5` drains `D` into `b`, the
kick-off rule `R6` (which needs `e ≥ 1`) cannot fire and the orbit gets stuck at the
dead state `(0,0,D,0,0)`.

## Why it is a Cryptid

Because `D` grows by a factor `≈ 8/5` at every step, `D → ∞` and the orbit almost
certainly never halts; the only halting route is for the carry `E` to hit `0` on a
`D ≡ 3 (mod 10)` step, the sole step that decreases `E`. Which residue class the
current `D` falls into is governed by the base-`5` digits produced by an `8/5`-map
orbit — number-theoretically as unpredictable as a Collatz orbit, with no elementary
invariant. Empirically the odd residues `D mod 10` equidistribute (`≈ 0.20` each over
`200000` macro-steps), so `E` has a positive average drift of about `+1` per
macro-step; simulating `200000` macro-steps (during which `D` grows past `40000`
decimal digits) `E` climbs steadily to about `199030` and never drops below its
initial value `2`. The program therefore most likely does NOT halt, but a rigorous
non-halting proof would require controlling the residue distribution of an `8/5`-map
orbit, which is intractable, so it is treated as a Cryptid.

## What is proven (essentially complete high-level rules)

The lemmas below cover EVERY canonical state (all five odd residue classes of `D`
mod `10`), so they simulate the machine canonical-to-canonical for arbitrarily long;
the only thing left unproven is that the carry `E` stays positive on `D ≡ 3` steps
forever.

* `bootstrap` : `c₀ ⊢* (0,0,0,1,2)`, the first canonical state covered by the macros.
* `macro1` / `macro3` / `macro5` / `macro7` / `macro9` : the canonical → next-canonical
  macro-steps for `D ≡ 1, 3, 5, 7, 9 (mod 10)` respectively — the complete table.

The macro-steps are assembled from the reusable phase lemmas `drainB` (the `R5`
register-transfer draining `D` into `b`), `growth` (the multiply/`R1,R1` super-round
that consumes `b` two units at a time, rebuilding `c` and `d`) and `block5` (the
`R2,mult,R2` super-round draining the working carry `c` five units at a time),
followed by a short residue-specific tail.

Author: Claude Opus 4.8
Tokens used: 67858
-/

namespace Sz23_694_unofficial_279

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c+1, d+1, e⟩
  | ⟨a+1, b, c+2, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+2, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+1, d, e⟩
  | _ => none

/-- Register-transfer drain (`R5` repeated): with `a = c = 0`, every unit of `d` is
moved into `b`. -/
theorem drainB : ∀ d b e, (⟨0, b, 0, d, e⟩ : Q) [fm]⊢* ⟨0, b+d, 0, 0, e⟩ := by
  intro d; induction d with
  | zero => intro b e; rw [show b+0 = b from by ring]; finish
  | succ d ih =>
    intro b e
    step fm
    apply stepStar_trans (ih (b+1) e)
    rw [show (b+1)+d = b+(d+1) from by ring]; finish

/-- Growth super-round (`mult,R1,R1` repeated): with `a = 0`, every two units of `b`
add one to `c` and three to `d`. -/
theorem growth : ∀ k b c d e, (⟨0, b+2*k, c+1, d, e⟩ : Q) [fm]⊢* ⟨0, b, c+1+k, d+3*k, e⟩ := by
  intro k; induction k with
  | zero =>
    intro b c d e
    rw [show b+2*0 = b from by ring, show c+1+0 = c+1 from by ring, show d+3*0 = d from by ring]
    finish
  | succ k ih =>
    intro b c d e
    rw [show b+2*(k+1) = (b+2*k)+1+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih b (c+1) (d+3) e)
    rw [show c+1+1+k = c+1+(k+1) from by ring, show (d+3)+3*k = d+3*(k+1) from by ring]; finish

/-- Carry-drain super-round (`R2,mult,R2` repeated): with `a = 1`, `b = 0`, every five
units of `c` add one to `d`, preserving the single unit of `a`. -/
theorem block5 : ∀ k c d e, (⟨1, 0, c+5*k, d, e⟩ : Q) [fm]⊢* ⟨1, 0, c, d+k, e⟩ := by
  intro k; induction k with
  | zero => intro c d e; rw [show c+5*0 = c from by ring, show d+0 = d from by ring]; finish
  | succ k ih =>
    intro c d e
    rw [show c+5*(k+1) = (((c+5*k)+2)+1)+2 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih c (d+1) e)
    rw [show (d+1)+k = d+(k+1) from by ring]; finish

/-- Macro-step for `D ≡ 1 (mod 10)`: `(0,0,0,10m+1,f+1) ⊢⁺ (0,0,0,16m+3,f+3)`. -/
theorem macro1 : ∀ m f, (⟨0, 0, 0, 10*m+1, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 16*m+3, f+3⟩ := by
  intro m f
  apply stepStar_stepPlus_stepPlus (drainB (10*m+1) 0 (f+1))
  simp only [Nat.zero_add]
  step fm
  rw [show (10*m+1 : ℕ) = 1+2*(5*m) from by ring]
  apply stepStar_trans (growth (5*m) 1 0 0 f)
  rw [show (0:ℕ)+1+5*m = 5*m+1 from by ring, show (0:ℕ)+3*(5*m) = 15*m from by ring]
  step fm; step fm
  rw [show (5*m+1 : ℕ) = 1+5*m from by ring, show (15*m+1)+1 = 15*m+2 from by ring]
  apply stepStar_trans (block5 m 1 (15*m+2) f)
  rw [show (15*m+2)+m = 16*m+2 from by ring]
  step fm; step fm
  rw [show (16*m+2)+1 = 16*m+3 from by ring]
  step fm; step fm; finish

/-- Macro-step for `D ≡ 3 (mod 10)`: `(0,0,0,10m+3,f+1) ⊢⁺ (0,0,0,16m+5,f)`. -/
theorem macro3 : ∀ m f, (⟨0, 0, 0, 10*m+3, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 16*m+5, f⟩ := by
  intro m f
  apply stepStar_stepPlus_stepPlus (drainB (10*m+3) 0 (f+1))
  simp only [Nat.zero_add]
  step fm
  rw [show (10*m+3 : ℕ) = 1+2*(5*m+1) from by ring]
  apply stepStar_trans (growth (5*m+1) 1 0 0 f)
  rw [show (0:ℕ)+1+(5*m+1) = 5*m+2 from by ring, show (0:ℕ)+3*(5*m+1) = 15*m+3 from by ring]
  step fm; step fm
  rw [show (5*m+1)+1 = 2+5*m from by ring, show (15*m+4)+1 = 15*m+5 from by ring]
  apply stepStar_trans (block5 m 2 (15*m+5) f)
  rw [show (15*m+5)+m = 16*m+5 from by ring]
  step fm; finish

/-- Macro-step for `D ≡ 5 (mod 10)`: `(0,0,0,10m+5,f+1) ⊢⁺ (0,0,0,16m+9,f+2)`. -/
theorem macro5 : ∀ m f, (⟨0, 0, 0, 10*m+5, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 16*m+9, f+2⟩ := by
  intro m f
  apply stepStar_stepPlus_stepPlus (drainB (10*m+5) 0 (f+1))
  simp only [Nat.zero_add]
  step fm
  rw [show (10*m+5 : ℕ) = 1+2*(5*m+2) from by ring]
  apply stepStar_trans (growth (5*m+2) 1 0 0 f)
  rw [show (0:ℕ)+1+(5*m+2) = 5*m+3 from by ring, show (0:ℕ)+3*(5*m+2) = 15*m+6 from by ring]
  step fm; step fm
  rw [show (5*m+2)+1 = 3+5*m from by ring, show (15*m+7)+1 = 15*m+8 from by ring]
  apply stepStar_trans (block5 m 3 (15*m+8) f)
  rw [show (15*m+8)+m = 16*m+8 from by ring]
  step fm; step fm
  rw [show (16*m+8)+1 = 16*m+9 from by ring]
  step fm; step fm; finish

/-- Macro-step for `D ≡ 7 (mod 10)`: `(0,0,0,10m+7,f+1) ⊢⁺ (0,0,0,16m+13,f+4)`. -/
theorem macro7 : ∀ m f, (⟨0, 0, 0, 10*m+7, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 16*m+13, f+4⟩ := by
  intro m f
  apply stepStar_stepPlus_stepPlus (drainB (10*m+7) 0 (f+1))
  simp only [Nat.zero_add]
  step fm
  rw [show (10*m+7 : ℕ) = 1+2*(5*m+3) from by ring]
  apply stepStar_trans (growth (5*m+3) 1 0 0 f)
  rw [show (0:ℕ)+1+(5*m+3) = 5*m+4 from by ring, show (0:ℕ)+3*(5*m+3) = 15*m+9 from by ring]
  step fm; step fm
  rw [show (5*m+3)+1 = 4+5*m from by ring, show (15*m+10)+1 = 15*m+11 from by ring]
  apply stepStar_trans (block5 m 4 (15*m+11) f)
  rw [show (15*m+11)+m = 16*m+11 from by ring]
  step fm; step fm; step fm; step fm; step fm; step fm; step fm
  rw [show 16*m+11+1+1 = 16*m+13 from by ring]; finish

/-- Macro-step for `D ≡ 9 (mod 10)`: `(0,0,0,10m+9,f+1) ⊢⁺ (0,0,0,16m+15,f+1)`. -/
theorem macro9 : ∀ m f, (⟨0, 0, 0, 10*m+9, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 16*m+15, f+1⟩ := by
  intro m f
  apply stepStar_stepPlus_stepPlus (drainB (10*m+9) 0 (f+1))
  simp only [Nat.zero_add]
  step fm
  rw [show (10*m+9 : ℕ) = 1+2*(5*m+4) from by ring]
  apply stepStar_trans (growth (5*m+4) 1 0 0 f)
  rw [show (0:ℕ)+1+(5*m+4) = 5*m+5 from by ring, show (0:ℕ)+3*(5*m+4) = 15*m+12 from by ring]
  step fm; step fm
  rw [show (5*m+4)+1 = 0+5*(m+1) from by ring, show (15*m+13)+1 = 15*m+14 from by ring]
  apply stepStar_trans (block5 (m+1) 0 (15*m+14) f)
  rw [show (15*m+14)+(m+1) = 16*m+15 from by ring]
  step fm; finish

/-- Opening: `c₀` reaches the first canonical state `(0,0,0,1,2)`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 0, 1, 2⟩ : Q) := by
  execute fm 5

end Sz23_694_unofficial_279
