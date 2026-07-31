import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #161: [14/15, 1/6, 63/2, 121/3, 5/7, 2/11]

Vector representation:
```
 1 -1 -1  1  0
-1 -1  0  0  0
-1  2  0  1  0
 0 -1  0  0  2
 0  0  1 -1  0
 1  0  0  0 -1
```

This Fractran program may be a Cryptid. It most likely does NOT halt.

This machine is the same function as #159 (`Sz23_694_unofficial_159`): its `fm`
differs from #159's only in the order of the two middle match arms (the `a`-rule
`⟨a+1, b, c, d, e⟩` and the `b`-rule `⟨a, b+1, c, d, e⟩`), and those two arms fire
on mutually-exclusive states (the `a`-rule is only reachable with `b = 0`, the
`b`-rule only with `a = 0`), so the two definitions are extensionally equal. The
orbit, canonical family, and macro table are therefore identical to #159.

## Orbit structure

The orbit runs through a single canonical family `(0, 0, c, 0, e)` carrying an
exponentially growing "size" register `c` (register `3`) and a slowly-growing
"carry"/counter register `e` (register `5`). Every canonical state maps to the
next by a clean macro-step whose branch depends only on `c mod 3`:

* `c = 3m`   : `(0,0,3m,  0,e) ⊢⁺ (0,0,5m+1,0,e+3)`  (`c ↦ (5c+3)/3`, `e += 3`)
* `c = 3m+1` : `(0,0,3m+1,0,e) ⊢⁺ (0,0,5m+2,0,e-1)`  (`c ↦ (5c+1)/3`, `e -= 1`)
* `c = 3m+2` : `(0,0,3m+2,0,e) ⊢⁺ (0,0,5m+4,0,e+1)`  (`c ↦ (5c+2)/3`, `e += 1`)

So `c` is transformed by a "multiply-by-5/3" odometer and grows by a factor of
about `5/3` at every macro-step, while the carry `e` accumulates the increments
`+3 / -1 / +1` selected by `c mod 3`. The machine HALTS iff it ever reaches a
canonical state with `e = 0`, because then the kick-off rule `R6` (which needs
`e ≥ 1`) cannot fire and the orbit gets stuck at `(0,0,c,0,0)`.

## Why it is a Cryptid

Because `c` grows by a factor `5/3` at every step, `c → ∞` and the orbit almost
certainly never halts; the only halting route is for the carry `e` to hit `0` on a
`c ≡ 1 (mod 3)` step (the sole step that decreases `e`). Which residue class the
current `c` falls into is governed by the base-`3` digits produced by a `5/3`-map
orbit — number-theoretically as unpredictable as a Collatz orbit, with no
elementary invariant. Empirically the residues `c mod 3` equidistribute, so `e`
has a positive average drift of about `+1` per macro-step; simulating far (during
which `c` grows exponentially) `e` climbs steadily and never drops below its
initial minimum `2`. The program therefore most likely does NOT halt, but a
rigorous non-halting proof would require controlling the residue distribution of a
`5/3`-map orbit, which is intractable, so it is treated as a Cryptid.

## What is proven (essentially complete high-level rules)

The macro-steps below are stated by `c mod 6` (a refinement of the `c mod 3` table
above, needed because the internal draining phase splits on the parity of `c`).
Together they cover EVERY canonical state (all residue classes of `c`), so they
simulate the machine canonical-to-canonical for arbitrarily long; the only thing
left unproven is that the carry `e` stays positive on `c ≡ 1 (mod 3)` steps forever.

* `bootstrap` : `c₀ ⊢* (0,0,1,0,4)`, the first canonical state (covered by `macro_c1`).
* `macro_c0 … macro_c5` : the canonical → next-canonical macro-steps for
  `c ≡ 0,1,2,3,4,5 (mod 6)` respectively — the complete transition table, each
  written so the carry is `e = f + 1 ≥ 1`.

The macro-steps are assembled from the reusable phase lemmas `grind` (the `R4,R1,R1`
super-round draining two units of `c` per round while building `a` and `d`),
`oddtail` (the `R4,R1,R2` finish that consumes the last unit of `c` when `c` is
odd), `bdrain` (the `R4,R2,R2` super-round draining three units of the carry `a`),
and `drain5` (the `R5` register-transfer draining `d` back into `c`).

Author: Claude Opus 4.8
Tokens used: 45918
-/

namespace Sz23_694_unofficial_161

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+1, b, c, d+1, e⟩
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+2, c, d+1, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d, e+2⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a+1, b, c, d, e⟩
  | _ => none

/-- Register-transfer drain (`R5` repeated): with `a = b = 0`, every unit of `d` is
moved into `c`. -/
theorem drain5 : ∀ d c f, (⟨0, 0, c, d, f⟩ : Q) [fm]⊢* ⟨0, 0, c+d, 0, f⟩ := by
  intro d; induction d with
  | zero => intro c f; rw [show c+0 = c from by ring]; finish
  | succ d ih =>
    intro c f
    step fm
    apply stepStar_trans (ih (c+1) f)
    rw [show (c+1)+d = c+(d+1) from by ring]; finish

/-- Size-drain super-round (`R4,R1,R1` repeated): with `b = 0`, every round removes
two units of `c`, adds one to `a` and three to `d`. -/
theorem grind : ∀ p a c d f, (⟨a+1, 0, c+2*p, d, f⟩ : Q) [fm]⊢* ⟨a+1+p, 0, c, d+3*p, f⟩ := by
  intro p; induction p with
  | zero =>
    intro a c d f
    rw [show c+2*0 = c from by ring, show a+1+0 = a+1 from by ring, show d+3*0 = d from by ring]
    finish
  | succ p ih =>
    intro a c d f
    rw [show c+2*(p+1) = (c+2*p)+1+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (a+1) c (d+3) f)
    rw [show a+1+1+p = a+1+(p+1) from by ring, show (d+3)+3*p = d+3*(p+1) from by ring]
    finish

/-- Odd-`c` finish (`R4,R1,R2`): consume the final unit of `c`, moving it to `d`. -/
theorem oddtail : ∀ a d f, (⟨a+1, 0, 1, d, f⟩ : Q) [fm]⊢* ⟨a, 0, 0, d+2, f⟩ := by
  intro a d f
  step fm; step fm; step fm; finish

/-- Carry-drain super-round (`R4,R2,R2` repeated): with `b = c = 0`, every three
units of `a` add one to `d`. -/
theorem bdrain : ∀ k a d f, (⟨a+3*k, 0, 0, d, f⟩ : Q) [fm]⊢* ⟨a, 0, 0, d+k, f⟩ := by
  intro k; induction k with
  | zero => intro a d f; rw [show a+3*0 = a from by ring, show d+0 = d from by ring]; finish
  | succ k ih =>
    intro a d f
    rw [show a+3*(k+1) = (a+3*k)+2+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih a (d+1) f)
    rw [show (d+1)+k = d+(k+1) from by ring]; finish

/-- Macro-step for `c ≡ 0 (mod 6)` (`c = 6j+6`): `e += 3`. -/
theorem macro_c0 : ∀ j f, (⟨0, 0, 6*j+6, 0, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 10*j+11, 0, f+4⟩ := by
  intro j f
  step fm
  rw [show 6*j+6 = 0+2*(3*j+3) from by ring]
  apply stepStar_trans (grind (3*j+3) 0 0 0 f)
  rw [show 0+1+(3*j+3) = 1+3*(j+1) from by ring, show 0+3*(3*j+3) = 9*j+9 from by ring]
  apply stepStar_trans (bdrain (j+1) 1 (9*j+9) f)
  step fm; step fm; step fm
  apply stepStar_trans (drain5 ((9*j+9)+(j+1)+1) 0 (f+4))
  rw [show 0+((9*j+9)+(j+1)+1) = 10*j+11 from by ring]; finish

/-- Macro-step for `c ≡ 1 (mod 6)` (`c = 6j+1`): `e -= 1`. -/
theorem macro_c1 : ∀ j f, (⟨0, 0, 6*j+1, 0, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 10*j+2, 0, f⟩ := by
  intro j f
  step fm
  rw [show 6*j+1 = 1+2*(3*j) from by ring]
  apply stepStar_trans (grind (3*j) 0 1 0 f)
  rw [show 0+1+3*j = 3*j+1 from by ring, show 0+3*(3*j) = 9*j from by ring]
  apply stepStar_trans (oddtail (3*j) (9*j) f)
  rw [show (3*j:ℕ) = 0+3*j from by ring]
  apply stepStar_trans (bdrain j 0 ((9*j)+2) f)
  apply stepStar_trans (drain5 ((9*j+2)+j) 0 f)
  rw [show 0+((9*j+2)+j) = 10*j+2 from by ring]; finish

/-- Macro-step for `c ≡ 2 (mod 6)` (`c = 6j+2`): `e += 1`. -/
theorem macro_c2 : ∀ j f, (⟨0, 0, 6*j+2, 0, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 10*j+4, 0, f+2⟩ := by
  intro j f
  step fm
  rw [show 6*j+2 = 0+2*(3*j+1) from by ring]
  apply stepStar_trans (grind (3*j+1) 0 0 0 f)
  rw [show 0+1+(3*j+1) = 2+3*j from by ring, show 0+3*(3*j+1) = 9*j+3 from by ring]
  apply stepStar_trans (bdrain j 2 (9*j+3) f)
  step fm; step fm; step fm
  apply stepStar_trans (drain5 ((9*j+3)+j+1) 0 (f+2))
  rw [show 0+((9*j+3)+j+1) = 10*j+4 from by ring]; finish

/-- Macro-step for `c ≡ 3 (mod 6)` (`c = 6j+3`): `e += 3`. -/
theorem macro_c3 : ∀ j f, (⟨0, 0, 6*j+3, 0, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 10*j+6, 0, f+4⟩ := by
  intro j f
  step fm
  rw [show 6*j+3 = 1+2*(3*j+1) from by ring]
  apply stepStar_trans (grind (3*j+1) 0 1 0 f)
  rw [show 0+1+(3*j+1) = (3*j+1)+1 from by ring, show 0+3*(3*j+1) = 9*j+3 from by ring]
  apply stepStar_trans (oddtail (3*j+1) (9*j+3) f)
  rw [show 3*j+1 = 1+3*j from by ring, show (9*j+3)+2 = 9*j+5 from by ring]
  apply stepStar_trans (bdrain j 1 (9*j+5) f)
  step fm; step fm; step fm
  apply stepStar_trans (drain5 ((9*j+5)+j+1) 0 (f+4))
  rw [show 0+((9*j+5)+j+1) = 10*j+6 from by ring]; finish

/-- Macro-step for `c ≡ 4 (mod 6)` (`c = 6j+4`): `e -= 1`. -/
theorem macro_c4 : ∀ j f, (⟨0, 0, 6*j+4, 0, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 10*j+7, 0, f⟩ := by
  intro j f
  step fm
  rw [show 6*j+4 = 0+2*(3*j+2) from by ring]
  apply stepStar_trans (grind (3*j+2) 0 0 0 f)
  rw [show 0+1+(3*j+2) = 0+3*(j+1) from by ring, show 0+3*(3*j+2) = 9*j+6 from by ring]
  apply stepStar_trans (bdrain (j+1) 0 (9*j+6) f)
  apply stepStar_trans (drain5 ((9*j+6)+(j+1)) 0 f)
  rw [show 0+((9*j+6)+(j+1)) = 10*j+7 from by ring]; finish

/-- Macro-step for `c ≡ 5 (mod 6)` (`c = 6j+5`): `e += 1`. -/
theorem macro_c5 : ∀ j f, (⟨0, 0, 6*j+5, 0, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 10*j+9, 0, f+2⟩ := by
  intro j f
  step fm
  rw [show 6*j+5 = 1+2*(3*j+2) from by ring]
  apply stepStar_trans (grind (3*j+2) 0 1 0 f)
  rw [show 0+1+(3*j+2) = (3*j+2)+1 from by ring, show 0+3*(3*j+2) = 9*j+6 from by ring]
  apply stepStar_trans (oddtail (3*j+2) (9*j+6) f)
  rw [show 3*j+2 = 2+3*j from by ring, show (9*j+6)+2 = 9*j+8 from by ring]
  apply stepStar_trans (bdrain j 2 (9*j+8) f)
  step fm; step fm; step fm
  apply stepStar_trans (drain5 ((9*j+8)+j+1) 0 (f+2))
  rw [show 0+((9*j+8)+j+1) = 10*j+9 from by ring]; finish

/-- Opening: `c₀` reaches the first canonical state `(0,0,1,0,4)`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 1, 0, 4⟩ : Q) := by
  execute fm 4

end Sz23_694_unofficial_161
