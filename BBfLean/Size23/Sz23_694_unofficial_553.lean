import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #553: [77/15, 1/147, 99/7, 2/3, 5/11, 7/2]

Vector representation:
```
 0 -1 -1  1  1
 0 -1  0 -2  0
 0  2  0 -1  1
 1 -1  0  0  0
 0  0  1  0 -1
-1  0  0  1  0
```

This Fractran program may be a Cryptid. It most likely does NOT halt.

## Orbit structure

The orbit runs through a single canonical family `(a, 0, 0, 0, e)` carrying an
exponentially growing "size" counter `e` (register `5`, always odd) and a slowly
growing "carry" counter `a` (register `1`). Every canonical state maps to the next
by a clean macro-step whose branch depends only on `e mod 10`:

* `e = 10m+1` : `(a,0,0,0,10m+1) ⊢⁺ (a+2,0,0,0,16m+3)`  (`a += 2`)
* `e = 10m+3` : `(a,0,0,0,10m+3) ⊢⁺ (a-1,0,0,0,16m+5)`  (`a -= 1`)
* `e = 10m+5` : `(a,0,0,0,10m+5) ⊢⁺ (a+1,0,0,0,16m+9)`  (`a += 1`)
* `e = 10m+7` : `(a,0,0,0,10m+7) ⊢⁺ (a+3,0,0,0,16m+13)` (`a += 3`)
* `e = 10m+9` : `(a,0,0,0,10m+9) ⊢⁺ (a,0,0,0,16m+15)`   (`a += 0`)

So `e` is transformed by a piecewise "multiply-by-8/5" map (`e ↦ ≈ 1.6 e`) and grows
without bound, while the carry `a` accumulates the increments `+2 / -1 / +1 / +3 / 0`
selected by the base-`5` digit `e mod 10`. The machine HALTS iff it ever reaches a
canonical state with `a = 0`, because then, after `R5` drains `e` into `c`, the
kick-off rule `R6` (which needs `a ≥ 1`) cannot fire and the orbit gets stuck at the
dead state `(0,0,e,0,0)`.

This machine is the fraction-order variant of #552 (the rules `99/7` and `2/3` are
swapped in priority). The swap changes only the order of two independent operations
inside each macro (`99/7` before `2/3` when register `4 = 1`, register `3 = 0`), so the
two orbits reconverge immediately and induce the SAME canonical-to-canonical map;
the internal phase lemmas below, however, are genuinely different from #552's.

## Why it is a Cryptid

Because `e` grows by a factor `≈ 8/5` at every step, `e → ∞` and the orbit almost
certainly never halts; the only halting route is for the carry `a` to hit `0` on an
`e ≡ 3 (mod 10)` step, the sole step that decreases `a`. Which residue class the
current `e` falls into is governed by the base-`5` digits produced by an `8/5`-map
orbit — number-theoretically as unpredictable as a Collatz orbit, with no elementary
invariant. Empirically the odd residues `e mod 10` equidistribute, so `a` has a
positive average drift; a raw simulation of `6·10⁶` steps does not halt (register `e`
grows into the hundreds of thousands and the carry `a` at canonical states stays in
`[2, 21]`, never returning to `0`). The program therefore most likely does NOT halt, but a
rigorous non-halting proof would require controlling the residue distribution of an
`8/5`-map orbit, which is intractable, so it is treated as a Cryptid.

## What is proven (essentially complete high-level rules)

The lemmas below cover EVERY canonical state (all five odd residue classes of `e`
mod `10`), so they simulate the machine canonical-to-canonical for arbitrarily long;
the only thing left unproven is that the carry `a` stays positive on `e ≡ 3` steps
forever.

* `bootstrap` : `c₀ ⊢* (2,0,0,0,1)`, the first canonical state covered by the macros.
* `macro1` / `macro3` / `macro5` / `macro7` / `macro9` : the canonical → next-canonical
  macro-steps for `e ≡ 1, 3, 5, 7, 9 (mod 10)` respectively — the complete table.

The macro-steps are assembled from the reusable phase lemmas `drain5` (the `R5`
register-transfer draining `e` into `c`), `superround3` (the `R3,R1,R1` interleave that
rebuilds register `4` from `c` two units at a time) and `blockD1` (the `R2,R3,R2`
super-round draining register `4` five units at a time while holding `b = 1`),
followed by a short residue-specific tail.

Author: Claude Opus 4.8
Tokens used: 120553
-/

namespace Sz23_694_unofficial_553

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a, b, c, d+1, e+1⟩
  | ⟨a, b+1, c, d+2, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+2, c, d, e+1⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+1, b, c, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | _ => none

/-- Register-transfer drain (`R5` repeated): with `b = d = 0`, every unit of register
`5` is moved into register `3`. -/
theorem drain5 : ∀ d c e, (⟨e, 0, c, 0, d⟩ : Q) [fm]⊢* ⟨e, 0, c+d, 0, 0⟩ := by
  intro d; induction d with
  | zero => intro c e; rw [show c+0 = c from by ring]; finish
  | succ d ih =>
    intro c e
    step fm
    apply stepStar_trans (ih (c+1) e)
    rw [show (c+1)+d = c+(d+1) from by ring]; finish

/-- Growth interleave (`R3,R1,R1` repeated): with `b = 0` and register `4 ≥ 1`, every
two units of register `3` add one to register `4` and three to register `5`. -/
theorem superround3 : ∀ k A c d e, (⟨A, 0, c+2*k, d+1, e⟩ : Q) [fm]⊢* ⟨A, 0, c, d+1+k, e+3*k⟩ := by
  intro k; induction k with
  | zero =>
    intro A c d e
    rw [show c+2*0 = c from by ring, show d+1+0 = d+1 from by ring, show e+3*0 = e from by ring]
    finish
  | succ k ih =>
    intro A c d e
    rw [show c+2*(k+1) = ((c+2*k)+1)+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih A c (d+1) (e+3))
    rw [show (d+1)+1+k = d+1+(k+1) from by ring, show (e+3)+3*k = e+3*(k+1) from by ring]
    finish

/-- Carry drain super-round (`R2,R3,R2` repeated): with `b = 1` and register `3 = 0`,
every five units of register `4` add one to register `5`, holding `b = 1`. -/
theorem blockD1 : ∀ q f d E, (⟨f, 1, 0, 5*q+d, E⟩ : Q) [fm]⊢* ⟨f, 1, 0, d, E+q⟩ := by
  intro q; induction q with
  | zero => intro f d E; rw [show 5*0+d = d from by ring, show E+0 = E from by ring]; finish
  | succ q ih =>
    intro f d E
    rw [show 5*(q+1)+d = ((((5*q+d)+1)+1)+1)+1+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih f d (E+1))
    rw [show (E+1)+q = E+(q+1) from by ring]; finish

/-- Macro-step for `e ≡ 1 (mod 10)`: `(f+1,0,0,0,10m+1) ⊢⁺ (f+3,0,0,0,16m+3)`. -/
theorem macro1 : ∀ m f, (⟨f+1, 0, 0, 0, 10*m+1⟩ : Q) [fm]⊢⁺ ⟨f+3, 0, 0, 0, 16*m+3⟩ := by
  intro m f
  apply stepStar_stepPlus_stepPlus (drain5 (10*m+1) 0 (f+1))
  simp only [Nat.zero_add]
  step fm
  rw [show (10*m+1:ℕ) = 1+2*(5*m) from by ring]
  apply stepStar_trans (superround3 (5*m) f 1 0 0)
  rw [show (0+1+5*m:ℕ) = 5*m+1 from by ring, show (0+3*(5*m):ℕ) = 15*m from by ring]
  step fm; step fm
  rw [show (15*m+1+1:ℕ) = 15*m+2 from by ring]
  apply stepStar_trans (blockD1 m f 1 (15*m+2))
  rw [show (15*m+2)+m = 16*m+2 from by ring]
  step fm; step fm; step fm; step fm
  finish

/-- Macro-step for `e ≡ 3 (mod 10)`: `(f+1,0,0,0,10m+3) ⊢⁺ (f,0,0,0,16m+5)`. -/
theorem macro3 : ∀ m f, (⟨f+1, 0, 0, 0, 10*m+3⟩ : Q) [fm]⊢⁺ ⟨f, 0, 0, 0, 16*m+5⟩ := by
  intro m f
  apply stepStar_stepPlus_stepPlus (drain5 (10*m+3) 0 (f+1))
  simp only [Nat.zero_add]
  step fm
  rw [show (10*m+3:ℕ) = 1+2*(5*m+1) from by ring]
  apply stepStar_trans (superround3 (5*m+1) f 1 0 0)
  rw [show (0+1+(5*m+1):ℕ) = 5*m+2 from by ring, show (0+3*(5*m+1):ℕ) = 15*m+3 from by ring]
  step fm; step fm
  rw [show (15*m+3+1+1:ℕ) = 15*m+5 from by ring, show (5*m+1+1:ℕ) = 5*m+2 from by ring]
  apply stepStar_trans (blockD1 m f 2 (15*m+5))
  rw [show (15*m+5)+m = 16*m+5 from by ring]
  step fm
  finish

/-- Macro-step for `e ≡ 5 (mod 10)`: `(f+1,0,0,0,10m+5) ⊢⁺ (f+2,0,0,0,16m+9)`. -/
theorem macro5 : ∀ m f, (⟨f+1, 0, 0, 0, 10*m+5⟩ : Q) [fm]⊢⁺ ⟨f+2, 0, 0, 0, 16*m+9⟩ := by
  intro m f
  apply stepStar_stepPlus_stepPlus (drain5 (10*m+5) 0 (f+1))
  simp only [Nat.zero_add]
  step fm
  rw [show (10*m+5:ℕ) = 1+2*(5*m+2) from by ring]
  apply stepStar_trans (superround3 (5*m+2) f 1 0 0)
  rw [show (0+1+(5*m+2):ℕ) = 5*m+3 from by ring, show (0+3*(5*m+2):ℕ) = 15*m+6 from by ring]
  step fm; step fm
  rw [show (15*m+6+1+1:ℕ) = 15*m+8 from by ring, show (5*m+2+1:ℕ) = 5*m+3 from by ring]
  apply stepStar_trans (blockD1 m f 3 (15*m+8))
  rw [show (15*m+8)+m = 16*m+8 from by ring]
  step fm; step fm; step fm; step fm
  finish

/-- Macro-step for `e ≡ 7 (mod 10)`: `(f+1,0,0,0,10m+7) ⊢⁺ (f+4,0,0,0,16m+13)`. -/
theorem macro7 : ∀ m f, (⟨f+1, 0, 0, 0, 10*m+7⟩ : Q) [fm]⊢⁺ ⟨f+4, 0, 0, 0, 16*m+13⟩ := by
  intro m f
  apply stepStar_stepPlus_stepPlus (drain5 (10*m+7) 0 (f+1))
  simp only [Nat.zero_add]
  step fm
  rw [show (10*m+7:ℕ) = 1+2*(5*m+3) from by ring]
  apply stepStar_trans (superround3 (5*m+3) f 1 0 0)
  rw [show (0+1+(5*m+3):ℕ) = 5*m+4 from by ring, show (0+3*(5*m+3):ℕ) = 15*m+9 from by ring]
  step fm; step fm
  rw [show (15*m+9+1+1:ℕ) = 15*m+11 from by ring, show (5*m+3+1:ℕ) = 5*m+4 from by ring]
  apply stepStar_trans (blockD1 m f 4 (15*m+11))
  rw [show (15*m+11)+m = 16*m+11 from by ring]
  step fm; step fm; step fm; step fm; step fm; step fm; step fm
  finish

/-- Macro-step for `e ≡ 9 (mod 10)`: `(f+1,0,0,0,10m+9) ⊢⁺ (f+1,0,0,0,16m+15)`. -/
theorem macro9 : ∀ m f, (⟨f+1, 0, 0, 0, 10*m+9⟩ : Q) [fm]⊢⁺ ⟨f+1, 0, 0, 0, 16*m+15⟩ := by
  intro m f
  apply stepStar_stepPlus_stepPlus (drain5 (10*m+9) 0 (f+1))
  simp only [Nat.zero_add]
  step fm
  rw [show (10*m+9:ℕ) = 1+2*(5*m+4) from by ring]
  apply stepStar_trans (superround3 (5*m+4) f 1 0 0)
  rw [show (0+1+(5*m+4):ℕ) = 5*m+5 from by ring, show (0+3*(5*m+4):ℕ) = 15*m+12 from by ring]
  step fm; step fm
  rw [show (15*m+12+1+1:ℕ) = 15*m+14 from by ring, show (5*m+4+1:ℕ) = 5*(m+1)+0 from by ring]
  apply stepStar_trans (blockD1 (m+1) f 0 (15*m+14))
  rw [show (15*m+14)+(m+1) = 16*m+15 from by ring]
  step fm
  finish

/-- Opening: `c₀` reaches the first canonical state `(2,0,0,0,1)`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨2, 0, 0, 0, 1⟩ : Q) := by
  execute fm 4

end Sz23_694_unofficial_553
