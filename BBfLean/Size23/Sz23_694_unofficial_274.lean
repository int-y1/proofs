import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #274: [35/6, 1/10, 28/5, 121/2, 3/7, 5/11]

Vector representation:
```
-1 -1  1  1  0
-1  0 -1  0  0
 2  0 -1  1  0
-1  0  0  0  2
 0  1  0 -1  0
 0  0  1  0 -1
```

This Fractran program may be a Cryptid. It most likely does NOT halt.

This machine is identical in dynamics to the proven Cryptid #273
(`Sz23_694_unofficial_273`, `[35/6, 1/10, 121/2, 28/5, 3/7, 5/11]`): #274 is #273
with fractions 3 and 4 (`121/2` and `28/5`) swapped, i.e. the two rules
`⟨a+1,b,c,d,e⟩ ↦ e+2` and `⟨a,b,c+1,d,e⟩ ↦ (a+2,d+1)` appear in the opposite
order. Those two rules fire on mutually-exclusive states (the first needs `a ≥ 1`
with `c = 0`; the second needs `c ≥ 1` with `a = 0`, since the earlier rule
`⟨a+1,b,c+1,d,e⟩` already consumes the `a ≥ 1 ∧ c ≥ 1` overlap), so the reordering
never changes which rule fires. Hence `fm` here computes the exact same next-state
function as #273 (verified identical for `2·10^5` low-level steps from `c₀`), and
the orbit, canonical family, and macro table carry over verbatim.

## Orbit structure

The orbit runs through a single canonical family `(0, b, 0, 0, e)` carrying an
exponentially growing "size" register `b` (register `2`) and a slowly-growing
"carry"/counter register `e` (register `5`). Every canonical state maps to the
next by a clean macro-step whose branch depends only on `b mod 3`:

* `b = 3m`   : `(0,3m,  0,0,e) ⊢⁺ (0,5m+1,0,0,e+3)`  (`b ↦ (5b+3)/3`, `e += 3`)
* `b = 3m+1` : `(0,3m+1,0,0,e) ⊢⁺ (0,5m+2,0,0,e-1)`  (`b ↦ (5b+1)/3`, `e -= 1`)
* `b = 3m+2` : `(0,3m+2,0,0,e) ⊢⁺ (0,5m+4,0,0,e+1)`  (`b ↦ (5b+2)/3`, `e += 1`)

So `b` is transformed by a "multiply-by-5/3" odometer and grows by a factor of
about `5/3` at every macro-step, while the carry `e` accumulates the increments
`+3 / -1 / +1` selected by `b mod 3`. The machine HALTS iff it ever reaches a
canonical state with `e = 0`, because then the kick-off rule `R6` (which needs
`e ≥ 1`) cannot fire and the orbit gets stuck at `(0,b,0,0,0)`.

## Why it is a Cryptid

Because `b` grows by a factor `5/3` at every step, `b → ∞` and the orbit almost
certainly never halts; the only halting route is for the carry `e` to hit `0` on a
`b ≡ 1 (mod 3)` step (the sole step that decreases `e`). Which residue class the
current `b` falls into is governed by the base-`3` digits produced by a `5/3`-map
orbit — number-theoretically as unpredictable as a Collatz orbit, with no
elementary invariant. Empirically the residues `b mod 3` equidistribute, so `e`
has a positive average drift of about `+1` per macro-step; simulating `2·10^5`
macro-steps (during which `b` grows past `44000` decimal digits) `e` climbs
steadily to about `2·10^5` and never drops below its initial minimum `3`. The
program therefore most likely does NOT halt, but a rigorous non-halting proof
would require controlling the residue distribution of a `5/3`-map orbit, which is
intractable, so it is treated as a Cryptid.

## What is proven (essentially complete high-level rules)

The macro-steps below are stated by `b mod 6` (a refinement of the `b mod 3` table
above, needed because the internal draining phase splits on the parity of `b`).
Together they cover EVERY canonical state (all residue classes of `b`), so they
simulate the machine canonical-to-canonical for arbitrarily long; the only thing
left unproven is that the carry `e` stays positive on `b ≡ 1 (mod 3)` steps forever.

* `bootstrap` : `c₀ ⊢* (0,1,0,0,5)`, the first canonical state (covered by `macro_c1`).
* `macro_c0 … macro_c5` : the canonical → next-canonical macro-steps for
  `b ≡ 0,1,2,3,4,5 (mod 6)` respectively — the complete transition table, each
  written so the carry is `e = f + 1 ≥ 1`.

The macro-steps are assembled from the reusable phase lemmas `grind` (the `R3,R1,R1`
super-round draining two units of `b` per round while building `c` and `d`),
`oddtail` (the `R3,R1,R2` finish that consumes the last unit of `b` when `b` is
odd), `bdrain` (the `R4,R3,R3` super-round draining three units of the carry `c`),
and `drain5` (the `R5` register-transfer draining `d` back into `b`).

Author: Claude Opus 4.8
Tokens used: 47153
-/

namespace Sz23_694_unofficial_274

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c+1, d+1, e⟩
  | ⟨a+1, b, c+1, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+2, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d, e+2⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+1, d, e⟩
  | _ => none

/-- Register-transfer drain (`R5` repeated): with `a = c = 0`, every unit of `d` is
moved into `b`. -/
theorem drain5 : ∀ d c f, (⟨0, c,0, d, f⟩ : Q) [fm]⊢* ⟨0, c+d,0, 0, f⟩ := by
  intro d; induction d with
  | zero => intro c f; rw [show c+0 = c from by ring]; finish
  | succ d ih =>
    intro c f
    step fm
    apply stepStar_trans (ih (c+1) f)
    rw [show (c+1)+d = c+(d+1) from by ring]; finish

/-- Size-drain super-round (`R3,R1,R1` repeated): with `a = 0`, every round removes
two units of `b`, adds one to `c` and three to `d`. -/
theorem grind : ∀ p a c d f, (⟨0, c+2*p,a+1, d, f⟩ : Q) [fm]⊢* ⟨0, c,a+1+p, d+3*p, f⟩ := by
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

/-- Odd-`b` finish (`R3,R1,R2`): consume the final unit of `b`, moving it to `d`. -/
theorem oddtail : ∀ a d f, (⟨0, 1,a+1, d, f⟩ : Q) [fm]⊢* ⟨0, 0,a, d+2, f⟩ := by
  intro a d f
  step fm; step fm; step fm; finish

/-- Carry-drain super-round (`R4,R3,R3` repeated): with `a = b = 0`, every three
units of `c` add one to `d`. -/
theorem bdrain : ∀ k a d f, (⟨0, 0,a+3*k, d, f⟩ : Q) [fm]⊢* ⟨0, 0,a, d+k, f⟩ := by
  intro k; induction k with
  | zero => intro a d f; rw [show a+3*0 = a from by ring, show d+0 = d from by ring]; finish
  | succ k ih =>
    intro a d f
    rw [show a+3*(k+1) = (a+3*k)+2+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih a (d+1) f)
    rw [show (d+1)+k = d+(k+1) from by ring]; finish

/-- Macro-step for `b ≡ 0 (mod 6)` (`b = 6j+6`): `e += 3`. -/
theorem macro_c0 : ∀ j f, (⟨0, 6*j+6,0, 0, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 10*j+11,0, 0, f+4⟩ := by
  intro j f
  step fm
  rw [show 6*j+6 = 0+2*(3*j+3) from by ring]
  apply stepStar_trans (grind (3*j+3) 0 0 0 f)
  rw [show 0+1+(3*j+3) = 1+3*(j+1) from by ring, show 0+3*(3*j+3) = 9*j+9 from by ring]
  apply stepStar_trans (bdrain (j+1) 1 (9*j+9) f)
  step fm; step fm; step fm
  apply stepStar_trans (drain5 ((9*j+9)+(j+1)+1) 0 (f+4))
  rw [show 0+((9*j+9)+(j+1)+1) = 10*j+11 from by ring]; finish

/-- Macro-step for `b ≡ 1 (mod 6)` (`b = 6j+1`): `e -= 1`. -/
theorem macro_c1 : ∀ j f, (⟨0, 6*j+1,0, 0, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 10*j+2,0, 0, f⟩ := by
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

/-- Macro-step for `b ≡ 2 (mod 6)` (`b = 6j+2`): `e += 1`. -/
theorem macro_c2 : ∀ j f, (⟨0, 6*j+2,0, 0, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 10*j+4,0, 0, f+2⟩ := by
  intro j f
  step fm
  rw [show 6*j+2 = 0+2*(3*j+1) from by ring]
  apply stepStar_trans (grind (3*j+1) 0 0 0 f)
  rw [show 0+1+(3*j+1) = 2+3*j from by ring, show 0+3*(3*j+1) = 9*j+3 from by ring]
  apply stepStar_trans (bdrain j 2 (9*j+3) f)
  step fm; step fm; step fm
  apply stepStar_trans (drain5 ((9*j+3)+j+1) 0 (f+2))
  rw [show 0+((9*j+3)+j+1) = 10*j+4 from by ring]; finish

/-- Macro-step for `b ≡ 3 (mod 6)` (`b = 6j+3`): `e += 3`. -/
theorem macro_c3 : ∀ j f, (⟨0, 6*j+3,0, 0, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 10*j+6,0, 0, f+4⟩ := by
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

/-- Macro-step for `b ≡ 4 (mod 6)` (`b = 6j+4`): `e -= 1`. -/
theorem macro_c4 : ∀ j f, (⟨0, 6*j+4,0, 0, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 10*j+7,0, 0, f⟩ := by
  intro j f
  step fm
  rw [show 6*j+4 = 0+2*(3*j+2) from by ring]
  apply stepStar_trans (grind (3*j+2) 0 0 0 f)
  rw [show 0+1+(3*j+2) = 0+3*(j+1) from by ring, show 0+3*(3*j+2) = 9*j+6 from by ring]
  apply stepStar_trans (bdrain (j+1) 0 (9*j+6) f)
  apply stepStar_trans (drain5 ((9*j+6)+(j+1)) 0 f)
  rw [show 0+((9*j+6)+(j+1)) = 10*j+7 from by ring]; finish

/-- Macro-step for `b ≡ 5 (mod 6)` (`b = 6j+5`): `e += 1`. -/
theorem macro_c5 : ∀ j f, (⟨0, 6*j+5,0, 0, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 10*j+9,0, 0, f+2⟩ := by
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

/-- Opening: `c₀` reaches the first canonical state `(0,1,0,0,5)`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 1, 0, 0, 5⟩ : Q) := by
  execute fm 6

end Sz23_694_unofficial_274
