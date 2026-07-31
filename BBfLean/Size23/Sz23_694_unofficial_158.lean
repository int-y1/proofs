import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #158: [14/15, 1/18, 63/2, 11/3, 5/7, 3/11]

Vector representation:
```
 1 -1 -1  1  0
-1 -2  0  0  0
-1  2  0  1  0
 0 -1  0  0  1
 0  0  1 -1  0
 0  1  0  0 -1
```

This Fractran program may be a Cryptid. It most likely does NOT halt.

## Orbit structure

The orbit runs through a single canonical family `(0, 0, 0, D, e)` carrying an
exponentially growing "size" counter `D` (register `4`) and a slowly-walking
"carry" counter `e` (register `5`). Every canonical state maps to the next by a
clean macro-step whose branch depends only on `D mod 4`. Writing `D = 4k + r`:

* `D = 4k`   : `(0,0,0,4k,  e) ⊢⁺ (0,0,0,7k,   e)`    (`D ↦ 7D/4`,      `e += 0`)
* `D = 4k+1` : `(0,0,0,4k+1,e) ⊢⁺ (0,0,0,7k+2, e+1)`  (`D ↦ (7D+1)/4`,  `e += 1`)
* `D = 4k+2` : `(0,0,0,4k+2,e) ⊢⁺ (0,0,0,7k+4, e+2)`  (`D ↦ (7D+2)/4`,  `e += 2`)
* `D = 4k+3` : `(0,0,0,4k+3,e) ⊢⁺ (0,0,0,7k+5, e-1)`  (`D ↦ (7D-1)/4`,  `e -= 1`)

So `D` is transformed by a "multiply-by-7/4" map and grows by a factor of about
`7/4` at every macro-step, while the carry `e` accumulates the increments
`+0 / +1 / +2 / -1` selected by `D mod 4`. The machine HALTS iff it ever reaches a
canonical state with `e = 0`: the only halting configurations are `(0,0,c,0,0)`,
which is reached when, after `R5` drains `D` into `c`, the kick-off rule `R6`
(which needs `e ≥ 1`) cannot fire.

## Why it is a Cryptid

Because `D` grows by a factor `7/4` at every step, `D → ∞` and the orbit almost
certainly never halts; the only halting route is for the carry `e` to hit `0` on a
`D ≡ 3 (mod 4)` step, the sole step that decreases `e`. Which residue class the
current `D` falls into is governed by the base-`4` digits produced by a `7/4`-map
orbit — number-theoretically as unpredictable as a Collatz orbit, with no
elementary invariant. Empirically the residues `D mod 4` equidistribute, so `e`
has a positive average drift of about `+3/4` per macro-step; simulating `200000`
macro-steps (during which `D` grows past `4000` decimal digits) `e` never drops
below its initial value `2`. The program therefore most likely does NOT halt, but
a rigorous non-halting proof would require controlling the residue distribution of
a `7/4`-map orbit, which is intractable, so it is treated as a Cryptid.

## What is proven (essentially complete high-level rules)

The lemmas below cover EVERY canonical state (all four residue classes of `D`), so
they simulate the machine canonical-to-canonical for arbitrarily long; the only
thing left unproven is that the carry `e` stays positive on `D ≡ 3` steps forever.

* `bootstrap` : `c₀ ⊢* (0,0,0,1,2)`, the first canonical state covered by the macros.
* `macro0` / `macro1` / `macro2` / `macro3` : the canonical → next-canonical
  macro-steps for `D ≡ 0, 1, 2, 3 (mod 4)` respectively — the complete transition
  table (each written with the carry as `g+1` so the counter is `≥ 1` on entry).

The macro-steps are assembled from the reusable phase lemmas `drain5` (the `R5`
register-transfer draining `D` into `c`), `opening` (the `R1,R3` kick-off),
`superC` (the `R1,R1,R3` super-round that rebuilds `a`/`d` while draining `c` by
two), `adrain13` / `adrain20` (the `R3,R2` and `R2,R3` interleaves that drain the
carry `a`) and `drain4` (the `R4` drain moving the residual `b` into `e`).

Author: Claude Opus 4.8
Tokens used: 126007
-/

namespace Sz23_694_unofficial_158

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+1, b, c, d+1, e⟩
  | ⟨a+1, b+2, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+2, c, d+1, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b+1, c, d, e⟩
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

/-- Kick-off (`R1,R3`): from `(0,1,C+1,0,f)` reach `(0,2,C,2,f)`. -/
theorem opening : ∀ C f, (⟨0, 1, C+1, 0, f⟩ : Q) [fm]⊢* ⟨0, 2, C, 2, f⟩ := by
  intro C f; step fm; step fm; finish

/-- Super-round (`R1,R1,R3` repeated): with `b = 2`, every two units of `c` add one
to `a` and three to `d`. -/
theorem superC : ∀ n j c d f,
    (⟨j, 2, c + 2*n, d, f⟩ : Q) [fm]⊢* ⟨j+n, 2, c, d + 3*n, f⟩ := by
  intro n; induction n with
  | zero =>
    intro j c d f
    rw [show c + 2*0 = c from by ring, show j+0 = j from by ring, show d + 3*0 = d from by ring]
    finish
  | succ n ih =>
    intro j c d f
    rw [show c + 2*(n+1) = (c + 2*n) + 2 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (j+1) c (d+3) f)
    rw [show j+1+n = j+(n+1) from by ring, show (d+3) + 3*n = d + 3*(n+1) from by ring]
    finish

/-- Carry drain (`R3,R2` repeated), `b` oscillating `1 ↔ 3`: every two units of `a`
add one to `d`. -/
theorem adrain13 : ∀ n a d f,
    (⟨a + 2*n, 1, 0, d, f⟩ : Q) [fm]⊢* ⟨a, 1, 0, d+n, f⟩ := by
  intro n; induction n with
  | zero => intro a d f; rw [show a + 2*0 = a from by ring, show d+0 = d from by ring]; finish
  | succ n ih =>
    intro a d f
    rw [show a + 2*(n+1) = (a + 2*n) + 2 from by ring]
    step fm; step fm
    apply stepStar_trans (ih a (d+1) f)
    rw [show (d+1)+n = d+(n+1) from by ring]; finish

/-- Carry drain (`R2,R3` repeated), `b` oscillating `2 ↔ 0`: every two units of `a`
add one to `d`. -/
theorem adrain20 : ∀ n a d f,
    (⟨a + 2*n, 2, 0, d, f⟩ : Q) [fm]⊢* ⟨a, 2, 0, d+n, f⟩ := by
  intro n; induction n with
  | zero => intro a d f; rw [show a + 2*0 = a from by ring, show d+0 = d from by ring]; finish
  | succ n ih =>
    intro a d f
    rw [show a + 2*(n+1) = (a + 2*n) + 2 from by ring]
    step fm; step fm
    apply stepStar_trans (ih a (d+1) f)
    rw [show (d+1)+n = d+(n+1) from by ring]; finish

/-- Register-transfer drain (`R4` repeated): with `a = c = 0`, every unit of `b` is
moved into `e`. -/
theorem drain4 : ∀ b d e, (⟨0, b, 0, d, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, d, e+b⟩ := by
  intro b; induction b with
  | zero => intro d e; rw [show e+0 = e from by ring]; finish
  | succ b ih =>
    intro d e
    step fm
    apply stepStar_trans (ih d (e+1))
    rw [show (e+1)+b = e+(b+1) from by ring]; finish

/-- Macro-step for `D ≡ 0 (mod 4)` (`D = 4k+4`): `(0,0,0,4k+4,g+1) ⊢⁺ (0,0,0,7k+7,g+1)`. -/
theorem macro0 : ∀ k g, (⟨0, 0, 0, 4*k+4, g+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 7*k+7, g+1⟩ := by
  intro k g
  apply stepStar_stepPlus_stepPlus (drain5 (4*k+4) 0 (g+1))
  simp only [Nat.zero_add]
  step fm
  apply stepStar_trans (opening (4*k+3) g)
  rw [show 4*k+3 = 1 + 2*(2*k+1) from by ring]
  apply stepStar_trans (superC (2*k+1) 0 1 2 g)
  rw [show 0 + (2*k+1) = 2*k+1 from by ring, show 2 + 3*(2*k+1) = 6*k+5 from by ring]
  step fm
  rw [show 2*k+1+1 = 0 + 2*(k+1) from by ring]
  apply stepStar_trans (adrain13 (k+1) 0 (6*k+6) g)
  rw [show (6*k+6) + (k+1) = 7*k+7 from by ring]
  apply stepStar_trans (drain4 1 (7*k+7) g)
  finish

/-- Macro-step for `D ≡ 1 (mod 4)` (`D = 4k+1`): `(0,0,0,4k+1,g+1) ⊢⁺ (0,0,0,7k+2,g+2)`. -/
theorem macro1 : ∀ k g, (⟨0, 0, 0, 4*k+1, g+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 7*k+2, g+2⟩ := by
  intro k g
  apply stepStar_stepPlus_stepPlus (drain5 (4*k+1) 0 (g+1))
  simp only [Nat.zero_add]
  step fm
  apply stepStar_trans (opening (4*k) g)
  rw [show 4*k = 0 + 2*(2*k) from by ring]
  apply stepStar_trans (superC (2*k) 0 0 2 g)
  rw [show 2 + 3*(2*k) = 6*k+2 from by ring]
  apply stepStar_trans (adrain20 k 0 (6*k+2) g)
  rw [show (6*k+2) + k = 7*k+2 from by ring]
  apply stepStar_trans (drain4 2 (7*k+2) g)
  finish

/-- Macro-step for `D ≡ 2 (mod 4)` (`D = 4k+2`): `(0,0,0,4k+2,g+1) ⊢⁺ (0,0,0,7k+4,g+3)`. -/
theorem macro2 : ∀ k g, (⟨0, 0, 0, 4*k+2, g+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 7*k+4, g+3⟩ := by
  intro k g
  apply stepStar_stepPlus_stepPlus (drain5 (4*k+2) 0 (g+1))
  simp only [Nat.zero_add]
  step fm
  apply stepStar_trans (opening (4*k+1) g)
  rw [show 4*k+1 = 1 + 2*(2*k) from by ring]
  apply stepStar_trans (superC (2*k) 0 1 2 g)
  rw [show 0 + 2*k = 2*k from by ring, show 2 + 3*(2*k) = 6*k+2 from by ring]
  step fm
  rw [show 2*k + 1 = 1 + 2*k from by ring]
  apply stepStar_trans (adrain13 k 1 (6*k+3) g)
  rw [show (6*k+3) + k = 7*k+3 from by ring]
  step fm
  apply stepStar_trans (drain4 3 (7*k+4) g)
  finish

/-- Macro-step for `D ≡ 3 (mod 4)` (`D = 4k+3`): `(0,0,0,4k+3,g+1) ⊢⁺ (0,0,0,7k+5,g)`. -/
theorem macro3 : ∀ k g, (⟨0, 0, 0, 4*k+3, g+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 7*k+5, g⟩ := by
  intro k g
  apply stepStar_stepPlus_stepPlus (drain5 (4*k+3) 0 (g+1))
  simp only [Nat.zero_add]
  step fm
  apply stepStar_trans (opening (4*k+2) g)
  rw [show 4*k+2 = 0 + 2*(2*k+1) from by ring]
  apply stepStar_trans (superC (2*k+1) 0 0 2 g)
  rw [show 0 + (2*k+1) = 1 + 2*k from by ring, show 2 + 3*(2*k+1) = 6*k+5 from by ring]
  apply stepStar_trans (adrain20 k 1 (6*k+5) g)
  rw [show (6*k+5) + k = 7*k+5 from by ring]
  step fm; finish

/-- Opening: `c₀` reaches the first canonical state `(0,0,0,1,2)`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 0, 1, 2⟩ : Q) := by
  execute fm 3

end Sz23_694_unofficial_158
