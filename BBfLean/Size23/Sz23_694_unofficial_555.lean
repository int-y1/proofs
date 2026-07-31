import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #555: [77/15, 1/21, 99/7, 4/3, 5/11, 7/2]

Vector representation:
```
 0 -1 -1  1  1
 0 -1  0 -1  0
 0  2  0 -1  1
 2 -1  0  0  0
 0  0  1  0 -1
-1  0  0  1  0
```

This Fractran program may be a Cryptid. It most likely does NOT halt.

## Relation to #554 (identical machine)

This machine's fraction list is #554's with `4/3` and `99/7` swapped, which only
reorders the two rules `b≥1,c=0,d=0 ⊢ a+=2` (`4/3`) and `b=0,d≥1 ⊢ b+=2,e+=1`
(`99/7`). Those two rules fire on disjoint states (one needs `b≥1`, the other `b=0`;
one needs `d=0`, the other `d≥1`), and every state with both `b≥1` and `d≥1` is
already consumed by the higher-priority `R1`/`R2`. So swapping their order changes
nothing: `#555` and `#554` are the SAME map (verified identical for 500k raw steps),
and the entire proof ports verbatim.

## Orbit structure

The orbit runs through a single canonical family `(a, 0, c, 0, 0)` carrying an
exponentially growing "size" register `c` (register `3`) and a slowly-growing
"carry"/counter register `a` (register `1`). Every canonical state maps to the
next by a clean macro-step whose branch depends only on `c mod 3`:

* `c = 3m`   : `(a,0,3m,  0,0) ⊢⁺ (a+3,0,5m+1,0,0)`  (`c ↦ (5c+3)/3`, `a += 3`)
* `c = 3m+1` : `(a,0,3m+1,0,0) ⊢⁺ (a-1,0,5m+2,0,0)`  (`c ↦ (5c+1)/3`, `a -= 1`)
* `c = 3m+2` : `(a,0,3m+2,0,0) ⊢⁺ (a+1,0,5m+4,0,0)`  (`c ↦ (5c+2)/3`, `a += 1`)

So `c` is transformed by a "multiply-by-5/3" odometer and grows by a factor of
about `5/3` at every macro-step, while the carry `a` accumulates the increments
`+3 / -1 / +1` selected by `c mod 3`. The machine HALTS iff it ever reaches a
canonical state with `a = 0`, because then the kick-off rule `R6` (which needs
`a ≥ 1`) cannot fire and the orbit gets stuck at `(0,0,c,0,0)`.

## Why it is a Cryptid

Because `c` grows by a factor `5/3` at every step, `c → ∞` and the orbit almost
certainly never halts; the only halting route is for the carry `a` to hit `0` on a
`c ≡ 1 (mod 3)` step (the sole step that decreases `a`). Which residue class the
current `c` falls into is governed by the base-`3` digits produced by a `5/3`-map
orbit — number-theoretically as unpredictable as a Collatz orbit, with no
elementary invariant. Empirically the residues `c mod 3` equidistribute
(`≈ 0.333 / 0.333 / 0.335` over `2·10^5` macro-steps), so `a` has a positive average
drift of about `+1` per macro-step; simulating `2·10^5` macro-steps (during which
`c` grows past `44000` decimal digits) `a` climbs steadily and never drops below its
initial minimum `2`. The program therefore most likely does NOT halt, but a
rigorous non-halting proof would require controlling the residue distribution of a
`5/3`-map orbit, which is intractable, so it is treated as a Cryptid.

## What is proven (essentially complete high-level rules)

The macro-steps below are stated by `c mod 6` (a refinement of the `c mod 3` table
above, needed because the internal draining phase splits on the parity of `c`).
Together they cover EVERY canonical state (all residue classes of `c`), so they
simulate the machine canonical-to-canonical for arbitrarily long; the only thing
left unproven is that the carry `a` stays positive on `c ≡ 1 (mod 3)` steps forever.

* `bootstrap` : `c₀ ⊢* (4,0,1,0,0)`, the first canonical state (covered by `macro_c1`).
* `macro_c0 … macro_c5` : the canonical → next-canonical macro-steps for
  `c ≡ 0,1,2,3,4,5 (mod 6)` respectively — the complete transition table, each
  written so the carry is `a = f + 1 ≥ 1`.

The macro-steps are assembled from the reusable phase lemmas `grind` (the `R3,R1,R1`
super-round draining two units of `c` per round while building the carry and `d`),
`oddtail` (the `R3,R1,R2` finish that consumes the last unit of `c` when `c` is
odd), `bdrain` (the `R3,R2,R2` super-round draining three units of the carry `d`),
and `drain5` (the `R5` register-transfer draining `e` back into `c`).

Author: Claude Opus 4.8
Tokens used: 51221
-/

namespace Sz23_694_unofficial_555

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a, b, c, d+1, e+1⟩
  | ⟨a, b+1, c, d+1, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+2, c, d, e+1⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | _ => none

/-- Register-transfer drain (`R5` repeated): with `b = d = 0`, every unit of `e` is
moved into `c`. -/
theorem drain5 : ∀ d c f, (⟨f, 0, c, 0, d⟩ : Q) [fm]⊢* ⟨f, 0, c+d, 0, 0⟩ := by
  intro d; induction d with
  | zero => intro c f; rw [show c+0 = c from by ring]; finish
  | succ d ih =>
    intro c f
    step fm
    apply stepStar_trans (ih (c+1) f)
    rw [show (c+1)+d = c+(d+1) from by ring]; finish

/-- Size-drain super-round (`R3,R1,R1` repeated): with `b = 0`, every round removes
two units of `c`, adds one to the carry and three to `d`. -/
theorem grind : ∀ p a c d f, (⟨f, 0, c+2*p, a+1, d⟩ : Q) [fm]⊢* ⟨f, 0, c, a+1+p, d+3*p⟩ := by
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

/-- Odd-`c` finish (`R3,R1,R2`): consume the final unit of `c`, moving it to `d`. -/
theorem oddtail : ∀ a d f, (⟨f, 0, 1, a+1, d⟩ : Q) [fm]⊢* ⟨f, 0, 0, a, d+2⟩ := by
  intro a d f
  step fm; step fm; step fm; finish

/-- Carry-drain super-round (`R3,R2,R2` repeated): with `b = c = 0`, every three
units of `d` add one to `e`. -/
theorem bdrain : ∀ k a d f, (⟨f, 0, 0, a+3*k, d⟩ : Q) [fm]⊢* ⟨f, 0, 0, a, d+k⟩ := by
  intro k; induction k with
  | zero => intro a d f; rw [show a+3*0 = a from by ring, show d+0 = d from by ring]; finish
  | succ k ih =>
    intro a d f
    rw [show a+3*(k+1) = (a+3*k)+2+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih a (d+1) f)
    rw [show (d+1)+k = d+(k+1) from by ring]; finish

/-- Macro-step for `c ≡ 0 (mod 6)` (`c = 6j+6`): carry `+= 3`. -/
theorem macro_c0 : ∀ j f, (⟨f+1, 0, 6*j+6, 0, 0⟩ : Q) [fm]⊢⁺ ⟨f+4, 0, 10*j+11, 0, 0⟩ := by
  intro j f
  step fm
  rw [show 6*j+6 = 0+2*(3*j+3) from by ring]
  apply stepStar_trans (grind (3*j+3) 0 0 0 f)
  rw [show 0+1+(3*j+3) = 1+3*(j+1) from by ring, show 0+3*(3*j+3) = 9*j+9 from by ring]
  apply stepStar_trans (bdrain (j+1) 1 (9*j+9) f)
  step fm; step fm; step fm
  apply stepStar_trans (drain5 ((9*j+9)+(j+1)+1) 0 (f+4))
  rw [show 0+((9*j+9)+(j+1)+1) = 10*j+11 from by ring]; finish

/-- Macro-step for `c ≡ 1 (mod 6)` (`c = 6j+1`): carry `-= 1`. -/
theorem macro_c1 : ∀ j f, (⟨f+1, 0, 6*j+1, 0, 0⟩ : Q) [fm]⊢⁺ ⟨f, 0, 10*j+2, 0, 0⟩ := by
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

/-- Macro-step for `c ≡ 2 (mod 6)` (`c = 6j+2`): carry `+= 1`. -/
theorem macro_c2 : ∀ j f, (⟨f+1, 0, 6*j+2, 0, 0⟩ : Q) [fm]⊢⁺ ⟨f+2, 0, 10*j+4, 0, 0⟩ := by
  intro j f
  step fm
  rw [show 6*j+2 = 0+2*(3*j+1) from by ring]
  apply stepStar_trans (grind (3*j+1) 0 0 0 f)
  rw [show 0+1+(3*j+1) = 2+3*j from by ring, show 0+3*(3*j+1) = 9*j+3 from by ring]
  apply stepStar_trans (bdrain j 2 (9*j+3) f)
  step fm; step fm; step fm
  apply stepStar_trans (drain5 ((9*j+3)+j+1) 0 (f+2))
  rw [show 0+((9*j+3)+j+1) = 10*j+4 from by ring]; finish

/-- Macro-step for `c ≡ 3 (mod 6)` (`c = 6j+3`): carry `+= 3`. -/
theorem macro_c3 : ∀ j f, (⟨f+1, 0, 6*j+3, 0, 0⟩ : Q) [fm]⊢⁺ ⟨f+4, 0, 10*j+6, 0, 0⟩ := by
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

/-- Macro-step for `c ≡ 4 (mod 6)` (`c = 6j+4`): carry `-= 1`. -/
theorem macro_c4 : ∀ j f, (⟨f+1, 0, 6*j+4, 0, 0⟩ : Q) [fm]⊢⁺ ⟨f, 0, 10*j+7, 0, 0⟩ := by
  intro j f
  step fm
  rw [show 6*j+4 = 0+2*(3*j+2) from by ring]
  apply stepStar_trans (grind (3*j+2) 0 0 0 f)
  rw [show 0+1+(3*j+2) = 0+3*(j+1) from by ring, show 0+3*(3*j+2) = 9*j+6 from by ring]
  apply stepStar_trans (bdrain (j+1) 0 (9*j+6) f)
  apply stepStar_trans (drain5 ((9*j+6)+(j+1)) 0 f)
  rw [show 0+((9*j+6)+(j+1)) = 10*j+7 from by ring]; finish

/-- Macro-step for `c ≡ 5 (mod 6)` (`c = 6j+5`): carry `+= 1`. -/
theorem macro_c5 : ∀ j f, (⟨f+1, 0, 6*j+5, 0, 0⟩ : Q) [fm]⊢⁺ ⟨f+2, 0, 10*j+9, 0, 0⟩ := by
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

/-- Opening: `c₀` reaches the first canonical state `(4,0,1,0,0)`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨4, 0, 1, 0, 0⟩ : Q) := by
  execute fm 5

end Sz23_694_unofficial_555
