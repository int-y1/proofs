import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #156: [14/15, 1/18, 11/3, 63/2, 5/7, 3/11]

Vector representation:
```
 1 -1 -1  1  0
-1 -2  0  0  0
 0 -1  0  0  1
-1  2  0  1  0
 0  0  1 -1  0
 0  1  0  0 -1
```

This Fractran program may be a Cryptid. It most likely does NOT halt.

## Orbit structure

The orbit runs through a single canonical family `(0, 0, 0, D, e)` carrying an
exponentially growing "size" register `D` (register `4`) and a slowly-growing
"carry" counter `e` (register `5`). Every canonical state maps to the next by a
clean macro-step whose branch depends only on `D mod 4` — a base-`4` *odometer*
that multiplies `D` by `7/4` (rounding half up):

* `D = 4j+1` : `(0,0,0,4j+1,e) ⊢⁺ (0,0,0,7j+2, e+1)`  (`D ↦ (7D+1)/4`, `e += 1`)
* `D = 4j+2` : `(0,0,0,4j+2,e) ⊢⁺ (0,0,0,7j+4, e+2)`  (`D ↦ (7D+2)/4`, `e += 2`)
* `D = 4j+3` : `(0,0,0,4j+3,e) ⊢⁺ (0,0,0,7j+5, e-1)`  (`D ↦ (7D-1)/4`, `e -= 1`)
* `D = 4j+4` : `(0,0,0,4j+4,e) ⊢⁺ (0,0,0,7j+7, e  )`  (`D ↦ 7D/4`,     `e += 0`)

So `D` grows by a factor of about `7/4` at every macro-step, while the carry `e`
accumulates the increments `+1 / +2 / -1 / 0` selected by `D mod 4`. The machine
HALTS iff it ever reaches a canonical state with `e = 0`, because then, after `R5`
drains `D` into `c`, the kick-off rule `R6` (which needs `e ≥ 1`) cannot fire and
the orbit gets stuck at `(0, 0, D, 0, 0)`.

## Why it is a Cryptid

Because `D` grows by a factor `7/4` every step, `D → ∞` and the orbit almost
certainly never halts; the only halting route is for the carry `e` to hit `0` on a
`D ≡ 3 (mod 4)` step, the sole step that decreases `e`. Which residue class the
current `D` falls into is governed by the base-`4` digits produced by a `7/4`-map
orbit — number-theoretically as unpredictable as a Collatz orbit, with no
elementary (linear) invariant (one checks directly that the only functional linear
combination of the five registers preserved by all six rules is the zero one).
Empirically the residues `D mod 4` equidistribute (`≈ 0.248 / 0.251 / 0.252 /
0.248` over `6000` macro-steps), so `e` has a positive average drift of about
`+0.5` per macro-step; simulating `6000` macro-steps (during which `D` grows past
`1450` decimal digits) `e` climbs steadily to about `3000`, the longest run of
consecutive `D ≡ 3` steps is `5`, and `e` never drops below its initial value `2`.
The program therefore most likely does NOT halt, but a rigorous non-halting proof
would require controlling the residue distribution of a `7/4`-map orbit, which is
intractable, so it is treated as a Cryptid.

## What is proven (essentially complete high-level rules)

The lemmas below cover EVERY canonical state (all four residue classes of `D`), so
they simulate the machine canonical-to-canonical for arbitrarily long; the only
thing left unproven is that the carry `e` stays positive on `D ≡ 3` steps forever.

* `bootstrap` : `c₀ ⊢* (0,0,0,1,2)`, the first canonical state covered by the macros.
* `macro1` / `macro2` / `macro3` / `macro0` : the canonical → next-canonical
  macro-steps for `D ≡ 1, 2, 3, 0 (mod 4)` respectively — the complete transition
  table. Each is stated with the counter `≥ 1` (parameter `f+1`).

The macro-steps are assembled from the reusable phase lemmas `drain5` (the `R5`
register-transfer draining `D` into `c`), `phaseA` (the `R4,R1,R1` super-round that
consumes two units of `c`, adding one to `a` and three to `d`) and `phaseB` (the
`R4,R2` super-round that drains the carry `a` two units at a time, adding one to
`d`), plus short residue-specific `R4,R1,R3` / `R4,R3,R3` tails.

Author: Claude Opus 4.8
Tokens used: 122983
-/

namespace Sz23_694_unofficial_156

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+1, b, c, d+1, e⟩
  | ⟨a+1, b+2, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+2, c, d+1, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b+1, c, d, e⟩
  | _ => none

/-- Register-transfer drain (`R5` repeated): with `a = b = 0`, every unit of `d` is
moved into `c`. -/
theorem drain5 : ∀ D c e, (⟨0, 0, c, D, e⟩ : Q) [fm]⊢* ⟨0, 0, c+D, 0, e⟩ := by
  intro D; induction D with
  | zero => intro c e; rw [show c+0 = c from by ring]; finish
  | succ D ih =>
    intro c e
    step fm
    apply stepStar_trans (ih (c+1) e)
    rw [show (c+1)+D = c+(D+1) from by ring]; finish

/-- Growth super-round (`R4,R1,R1` repeated): with `b = 0` and `a ≥ 1`, every two
units of `c` add one to `a` and three to `d`. -/
theorem phaseA : ∀ k c a d e, (⟨a+1, 0, c+2*k, d, e⟩ : Q) [fm]⊢* ⟨a+1+k, 0, c, d+3*k, e⟩ := by
  intro k; induction k with
  | zero => intro c a d e; simp only [Nat.mul_zero, Nat.add_zero]; finish
  | succ k ih =>
    intro c a d e
    rw [show c+2*(k+1) = (c+2*k)+1+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih c (a+1) (d+3) e)
    rw [show a+1+1+k = a+1+(k+1) from by ring, show d+3+3*k = d+3*(k+1) from by ring]
    finish

/-- Carry drain super-round (`R4,R2` repeated): with `b = c = 0`, every two units of
`a` add one to `d`. -/
theorem phaseB : ∀ k A d e, (⟨A+2*k, 0, 0, d, e⟩ : Q) [fm]⊢* ⟨A, 0, 0, d+k, e⟩ := by
  intro k; induction k with
  | zero => intro A d e; simp only [Nat.mul_zero, Nat.add_zero]; finish
  | succ k ih =>
    intro A d e
    rw [show A+2*(k+1) = (A+2*k)+1+1 from by ring]
    step fm; step fm
    apply stepStar_trans (ih A (d+1) e)
    rw [show (d+1)+k = d+(k+1) from by ring]; finish

/-- Macro-step for `D ≡ 1 (mod 4)` (`D = 4j+1`): `(0,0,0,4j+1,f+1) ⊢⁺ (0,0,0,7j+2,f+2)`. -/
theorem macro1 : ∀ j f, (⟨0, 0, 0, 4*j+1, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 7*j+2, f+2⟩ := by
  intro j f
  apply stepStar_stepPlus_stepPlus (drain5 (4*j+1) 0 (f+1))
  simp only [Nat.zero_add]
  step fm; step fm
  rw [show (4*j:ℕ) = 0+2*(2*j) from by ring]
  apply stepStar_trans (phaseA (2*j) 0 0 1 f)
  simp only [Nat.zero_add]
  apply stepStar_trans (phaseB j 1 (1+3*(2*j)) f)
  step fm; step fm; step fm
  rw [show (1+3*(2*j))+j+1 = 7*j+2 from by ring]; finish

/-- Macro-step for `D ≡ 2 (mod 4)` (`D = 4j+2`): `(0,0,0,4j+2,f+1) ⊢⁺ (0,0,0,7j+4,f+3)`. -/
theorem macro2 : ∀ j f, (⟨0, 0, 0, 4*j+2, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 7*j+4, f+3⟩ := by
  intro j f
  apply stepStar_stepPlus_stepPlus (drain5 (4*j+2) 0 (f+1))
  simp only [Nat.zero_add]
  step fm; step fm
  rw [show (4*j+1:ℕ) = 1+2*(2*j) from by ring]
  apply stepStar_trans (phaseA (2*j) 1 0 1 f)
  rw [show (0+1+2*j:ℕ) = 2*j+1 from by ring]
  step fm; step fm; step fm
  rw [show (2*j+1:ℕ) = 1+2*j from by ring]
  apply stepStar_trans (phaseB j 1 ((1+3*(2*j))+2) (f+1))
  step fm; step fm; step fm
  rw [show ((1+3*(2*j))+2)+j+1 = 7*j+4 from by ring]; finish

/-- Macro-step for `D ≡ 3 (mod 4)` (`D = 4j+3`): `(0,0,0,4j+3,f+1) ⊢⁺ (0,0,0,7j+5,f)`. -/
theorem macro3 : ∀ j f, (⟨0, 0, 0, 4*j+3, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 7*j+5, f⟩ := by
  intro j f
  apply stepStar_stepPlus_stepPlus (drain5 (4*j+3) 0 (f+1))
  simp only [Nat.zero_add]
  step fm; step fm
  rw [show (4*j+2:ℕ) = 0+2*(2*j+1) from by ring]
  apply stepStar_trans (phaseA (2*j+1) 0 0 1 f)
  rw [show (0+1+(2*j+1):ℕ) = 0+2*(j+1) from by ring]
  apply stepStar_trans (phaseB (j+1) 0 (1+3*(2*j+1)) f)
  rw [show (1+3*(2*j+1))+(j+1) = 7*j+5 from by ring]; finish

/-- Macro-step for `D ≡ 0 (mod 4)` (`D = 4j+4`): `(0,0,0,4j+4,f+1) ⊢⁺ (0,0,0,7j+7,f+1)`. -/
theorem macro0 : ∀ j f, (⟨0, 0, 0, 4*j+4, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 7*j+7, f+1⟩ := by
  intro j f
  apply stepStar_stepPlus_stepPlus (drain5 (4*j+4) 0 (f+1))
  simp only [Nat.zero_add]
  step fm; step fm
  rw [show (4*j+3:ℕ) = 1+2*(2*j+1) from by ring]
  apply stepStar_trans (phaseA (2*j+1) 1 0 1 f)
  rw [show (0+1+(2*j+1):ℕ) = 2*j+2 from by ring]
  step fm; step fm; step fm
  rw [show (2*j+2:ℕ) = 0+2*(j+1) from by ring]
  apply stepStar_trans (phaseB (j+1) 0 ((1+3*(2*j+1))+2) (f+1))
  rw [show ((1+3*(2*j+1))+2)+(j+1) = 7*j+7 from by ring]; finish

/-- Opening: `c₀` reaches the first canonical state `(0,0,0,1,2)`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 0, 1, 2⟩ : Q) := by
  execute fm 3

end Sz23_694_unofficial_156
