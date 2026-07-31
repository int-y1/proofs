import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #154: [14/15, 1/12, 63/2, 11/3, 5/7, 3/11]

Vector representation:
```
 1 -1 -1  1  0
-2 -1  0  0  0
-1  2  0  1  0
 0 -1  0  0  1
 0  0  1 -1  0
 0  1  0  0 -1
```

This Fractran program may be a Cryptid.

## Orbit structure

The orbit runs through a single canonical family `(0, 0, C, 0, e)` carrying an
exponentially growing "size" register `C` and a slowly-moving counter `e`. Each
canonical state with `e ≥ 1` maps to the next canonical state by a clean macro-step
whose behaviour depends only on `C mod 5` (a "multiply-by-8/5 base-5 odometer"). A
parity split makes the intermediate register arithmetic uniform, so the ten rules
below are indexed by `C mod 10` (writing `C = 10j + s`):

* `s = 0` : `C ↦ 16j`,      `e += 0`
* `s = 1` : `C ↦ 16j+2`,    `e += 1`
* `s = 2` : `C ↦ 16j+4`,    `e += 2`
* `s = 3` : `C ↦ 16j+6`,    `e += 3`
* `s = 4` : `C ↦ 16j+6`,    `e -= 1`
* `s = 5` : `C ↦ 16j+8`,    `e += 0`
* `s = 6` : `C ↦ 16j+10`,   `e += 1`
* `s = 7` : `C ↦ 16j+12`,   `e += 2`
* `s = 8` : `C ↦ 16j+14`,   `e += 3`
* `s = 9` : `C ↦ 16j+14`,   `e -= 1`

So `C` grows like `(8/5)ⁿ`, while `e` accumulates increments `+1, +2, +3, -1, 0`
selected by the current base-5 digit `C mod 5`. The machine HALTS iff it ever
reaches a canonical state `(0,0,C,0,0)`, i.e. iff the counter `e` ever hits `0`
(then `R5` empties `d` and no rule can fire).

## Why it is a Cryptid

Whether `e` ever reaches `0` is governed by the base-5 digit sequence of an
exponentially growing orbit, a Collatz-like statement with no elementary
invariant. Averaged over `C mod 5`, `e` has drift `(1+2+3-1+0)/5 = +1` per
macro-step; simulating `2·10⁵` macro-steps (during which `C` grows past `130000`
bits) `e` climbs steadily to about `2·10⁵` and never once drops below its initial
value `2`. The program therefore most likely does NOT halt, but a rigorous
non-halting proof would require controlling the base-5 digit distribution of the
orbit, which is intractable, so it is treated as a Cryptid.

## What is proven (essentially complete high-level rules)

The macros below cover EVERY canonical state (all five residue classes `C mod 5`,
via a parity split into ten `C mod 10` cases), so they simulate the machine
canonical-to-canonical for arbitrarily long. Each is written with a strictly
positive input counter `e+1`; the only thing left unproven is that the counter `e`
stays positive forever (the `s = 4` / `s = 9` rules are the ones that decrement it,
so they are the potential `halt:` boundary when the counter reaches `1`).

* `bootstrap` : `c₀ ⊢* (0,0,1,0,2)`, the first canonical state (`C = 1`, `e = 2`).
* `macro0 … macro9` and `macroC2` : the canonical → next-canonical macro-steps —
  the complete transition table.

The macros are assembled from the reusable phase lemmas `engineChain` (the
`R3,R1,R1` growth super-round), `evenTail`/`evenR2` (parity fix-up), `drainRound`
+ `bdrainJ` (the `R3,R2,R2` drain super-round) with residue tails `tail0…tail4`,
`tail1b`, and `ddrain` (the `R5` register-transfer that reloads `C`).

Author: Claude Opus 4.8
Tokens used: 182783
-/

namespace Sz23_694_unofficial_154

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+1, b, c, d+1, e⟩
  | ⟨a+2, b+1, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+2, c, d+1, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b+1, c, d, e⟩
  | _ => none

/-- Opening: `c₀` reaches the first canonical state `(0,0,1,0,2)` (`C = 1`, counter
`e = 2`) in four steps (`R3, R4, R4, R5`). -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 1, 0, 2⟩ : Q) := by
  execute fm 4

/-- Growth super-round (`R3, R1, R1`): with `b = 0` and `a ≥ 1`, two units of `C`
are consumed while `a` gains `1` and `d` gains `3`. Repeated `t` times. -/
theorem engineChain : ∀ t a d E X, (⟨a+1, 0, 2*t+X, d, E⟩ : Q) [fm]⊢* ⟨a+1+t, 0, X, d+3*t, E⟩ := by
  intro t
  induction t with
  | zero =>
    intro a d E X
    rw [show 2*0+X = X from by ring, show a+1+0 = a+1 from by ring, show d+3*0 = d from by ring]
    finish
  | succ t ih =>
    intro a d E X
    rw [show 2*(t+1)+X = (2*t+X+1)+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (a+1) (d+3) E X)
    rw [show a+1+(t+1) = (a+1)+1+t from by ring, show d+3*(t+1) = (d+3)+3*t from by ring]
    finish

/-- Parity fix-up A (`R3, R1`): consume the leftover single unit of `C`, moving `b`
back to `1` and adding `2` to `d`. -/
theorem evenTail : ∀ a d E, (⟨a+1, 0, 1, d, E⟩ : Q) [fm]⊢* ⟨a+1, 1, 0, d+2, E⟩ := by
  intro a d E; step fm; step fm; finish

/-- Parity fix-up B (`R2`): with `b = 1`, drop `a` by `2` and clear `b`. -/
theorem evenR2 : ∀ a D E, (⟨a+2, 1, 0, D, E⟩ : Q) [fm]⊢* ⟨a, 0, 0, D, E⟩ := by
  intro a D E; step fm; finish

/-- Drain super-round (`R3, R2, R2`): with `b = 0`, five units of `a` are consumed,
adding `1` to `d`. Repeated below. -/
theorem drainRound : ∀ a D E, (⟨a+5, 0, 0, D, E⟩ : Q) [fm]⊢* ⟨a, 0, 0, D+1, E⟩ := by
  intro a D E; step fm; step fm; step fm; finish

/-- Iterated drain: `p` drain super-rounds reduce `a` by `5p` and add `p` to `d`. -/
theorem bdrainJ : ∀ p a D E, (⟨5*p+a, 0, 0, D, E⟩ : Q) [fm]⊢* ⟨a, 0, 0, D+p, E⟩ := by
  intro p
  induction p with
  | zero =>
    intro a D E
    rw [show 5*0+a = a from by ring, show D+0 = D from by ring]; finish
  | succ p ih =>
    intro a D E
    rw [show 5*(p+1)+a = (5*p+a)+5 from by ring]
    apply stepStar_trans (drainRound (5*p+a) D E)
    apply stepStar_trans (ih a (D+1) E)
    rw [show (D+1)+p = D+(p+1) from by ring]; finish

/-- Residue tail `a ≡ 1`: `(1,0,0,D,E) ⊢* (0,0,0,D+1,E+2)`. -/
theorem tail1 : ∀ D E, (⟨1, 0, 0, D, E⟩ : Q) [fm]⊢* ⟨0, 0, 0, D+1, E+2⟩ := by
  intro D E; step fm; step fm; step fm; finish

/-- Residue tail `a ≡ 2`: `(2,0,0,D,E) ⊢* (0,0,0,D+2,E+4)`. -/
theorem tail2 : ∀ D E, (⟨2, 0, 0, D, E⟩ : Q) [fm]⊢* ⟨0, 0, 0, D+2, E+4⟩ := by
  intro D E; step fm; step fm; step fm; step fm; step fm; step fm; finish

/-- Residue tail `a ≡ 3`: `(3,0,0,D,E) ⊢* (0,0,0,D+1,E+1)`. -/
theorem tail3 : ∀ D E, (⟨3, 0, 0, D, E⟩ : Q) [fm]⊢* ⟨0, 0, 0, D+1, E+1⟩ := by
  intro D E; step fm; step fm; step fm; finish

/-- Residue tail `a ≡ 4`: `(4,0,0,D,E) ⊢* (0,0,0,D+2,E+3)`. -/
theorem tail4 : ∀ D E, (⟨4, 0, 0, D, E⟩ : Q) [fm]⊢* ⟨0, 0, 0, D+2, E+3⟩ := by
  intro D E; step fm; step fm; step fm; step fm; step fm; step fm; finish

/-- Special `b = 1` tail used only for `C = 2`: `(1,1,0,D,E) ⊢* (0,0,0,D+1,E+3)`. -/
theorem tail1b : ∀ D E, (⟨1, 1, 0, D, E⟩ : Q) [fm]⊢* ⟨0, 0, 0, D+1, E+3⟩ := by
  intro D E; step fm; step fm; step fm; step fm; finish

/-- Register-transfer (`R5` repeated): reload `C` from `d`. -/
theorem ddrain : ∀ D C e, (⟨0, 0, C, D, e⟩ : Q) [fm]⊢* ⟨0, 0, C+D, 0, e⟩ := by
  intro D
  induction D with
  | zero => intro C e; rw [show C+0 = C from by ring]; finish
  | succ D ih =>
    intro C e
    step fm
    apply stepStar_trans (ih (C+1) e)
    rw [show (C+1)+D = C+(D+1) from by ring]; finish

/-- Macro `C ≡ 0 (mod 10)` (`C = 10j+10 ≥ 10`): `e` unchanged. -/
theorem macro0 : ∀ j e, (⟨0, 0, 10*j+10, 0, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 16*j+16, 0, e+1⟩ := by
  intro j e
  step fm
  rw [show 10*j+10 = (10*j+9)+1 from by ring]
  step fm
  rw [show 10*j+9 = 2*(5*j+4)+1 from by ring]
  apply stepStar_trans (engineChain (5*j+4) 0 1 e 1)
  rw [show 0+1+(5*j+4) = (5*j+4)+1 from by ring]
  apply stepStar_trans (evenTail (5*j+4) (1+3*(5*j+4)) e)
  rw [show (5*j+4)+1 = (5*j+3)+2 from by ring]
  apply stepStar_trans (evenR2 (5*j+3) ((1+3*(5*j+4))+2) e)
  apply stepStar_trans (bdrainJ j 3 ((1+3*(5*j+4))+2) e)
  apply stepStar_trans (tail3 (((1+3*(5*j+4))+2)+j) e)
  apply stepStar_trans (ddrain ((((1+3*(5*j+4))+2)+j)+1) 0 (e+1))
  rw [show 0+((((1+3*(5*j+4))+2)+j)+1) = 16*j+16 from by ring]; finish

/-- Macro `C ≡ 1 (mod 10)` (`C = 10j+1`): `e += 1`. -/
theorem macro1 : ∀ j e, (⟨0, 0, 10*j+1, 0, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 16*j+2, 0, e+2⟩ := by
  intro j e
  step fm; step fm
  rw [show 10*j = 2*(5*j)+0 from by ring]
  apply stepStar_trans (engineChain (5*j) 0 1 e 0)
  rw [show 0+1+5*j = 5*j+1 from by ring]
  apply stepStar_trans (bdrainJ j 1 (1+3*(5*j)) e)
  apply stepStar_trans (tail1 ((1+3*(5*j))+j) e)
  apply stepStar_trans (ddrain (((1+3*(5*j))+j)+1) 0 (e+2))
  rw [show 0+(((1+3*(5*j))+j)+1) = 16*j+2 from by ring]; finish

/-- Macro `C ≡ 2 (mod 10)` (`C = 10j+12 ≥ 12`): `e += 2`. -/
theorem macro2 : ∀ j e, (⟨0, 0, 10*j+12, 0, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 16*j+20, 0, e+3⟩ := by
  intro j e
  step fm
  rw [show 10*j+12 = (10*j+11)+1 from by ring]
  step fm
  rw [show 10*j+11 = 2*(5*j+5)+1 from by ring]
  apply stepStar_trans (engineChain (5*j+5) 0 1 e 1)
  rw [show 0+1+(5*j+5) = (5*j+5)+1 from by ring]
  apply stepStar_trans (evenTail (5*j+5) (1+3*(5*j+5)) e)
  rw [show (5*j+5)+1 = (5*j+4)+2 from by ring]
  apply stepStar_trans (evenR2 (5*j+4) ((1+3*(5*j+5))+2) e)
  apply stepStar_trans (bdrainJ j 4 ((1+3*(5*j+5))+2) e)
  apply stepStar_trans (tail4 (((1+3*(5*j+5))+2)+j) e)
  apply stepStar_trans (ddrain ((((1+3*(5*j+5))+2)+j)+2) 0 (e+3))
  rw [show 0+((((1+3*(5*j+5))+2)+j)+2) = 16*j+20 from by ring]; finish

/-- Macro `C ≡ 3 (mod 10)` (`C = 10j+3`): `e += 3`. -/
theorem macro3 : ∀ j e, (⟨0, 0, 10*j+3, 0, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 16*j+6, 0, e+4⟩ := by
  intro j e
  step fm
  rw [show 10*j+3 = (10*j+2)+1 from by ring]
  step fm
  rw [show 10*j+2 = 2*(5*j+1)+0 from by ring]
  apply stepStar_trans (engineChain (5*j+1) 0 1 e 0)
  rw [show 0+1+(5*j+1) = 5*j+2 from by ring]
  apply stepStar_trans (bdrainJ j 2 (1+3*(5*j+1)) e)
  apply stepStar_trans (tail2 ((1+3*(5*j+1))+j) e)
  apply stepStar_trans (ddrain (((1+3*(5*j+1))+j)+2) 0 (e+4))
  rw [show 0+(((1+3*(5*j+1))+j)+2) = 16*j+6 from by ring]; finish

/-- Macro `C ≡ 4 (mod 10)` (`C = 10j+4`): `e -= 1` (a counter-decrement rule). -/
theorem macro4 : ∀ j e, (⟨0, 0, 10*j+4, 0, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 16*j+6, 0, e⟩ := by
  intro j e
  step fm
  rw [show 10*j+4 = (10*j+3)+1 from by ring]
  step fm
  rw [show 10*j+3 = 2*(5*j+1)+1 from by ring]
  apply stepStar_trans (engineChain (5*j+1) 0 1 e 1)
  rw [show 0+1+(5*j+1) = (5*j+1)+1 from by ring]
  apply stepStar_trans (evenTail (5*j+1) (1+3*(5*j+1)) e)
  rw [show (5*j+1)+1 = (5*j)+2 from by ring]
  apply stepStar_trans (evenR2 (5*j) ((1+3*(5*j+1))+2) e)
  apply stepStar_trans (bdrainJ j 0 ((1+3*(5*j+1))+2) e)
  apply stepStar_trans (ddrain (((1+3*(5*j+1))+2)+j) 0 e)
  rw [show 0+(((1+3*(5*j+1))+2)+j) = 16*j+6 from by ring]; finish

/-- Macro `C ≡ 5 (mod 10)` (`C = 10j+5`): `e` unchanged. -/
theorem macro5 : ∀ j e, (⟨0, 0, 10*j+5, 0, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 16*j+8, 0, e+1⟩ := by
  intro j e
  step fm
  rw [show 10*j+5 = (10*j+4)+1 from by ring]
  step fm
  rw [show 10*j+4 = 2*(5*j+2)+0 from by ring]
  apply stepStar_trans (engineChain (5*j+2) 0 1 e 0)
  rw [show 0+1+(5*j+2) = 5*j+3 from by ring]
  apply stepStar_trans (bdrainJ j 3 (1+3*(5*j+2)) e)
  apply stepStar_trans (tail3 ((1+3*(5*j+2))+j) e)
  apply stepStar_trans (ddrain (((1+3*(5*j+2))+j)+1) 0 (e+1))
  rw [show 0+(((1+3*(5*j+2))+j)+1) = 16*j+8 from by ring]; finish

/-- Macro `C ≡ 6 (mod 10)` (`C = 10j+6`): `e += 1`. -/
theorem macro6 : ∀ j e, (⟨0, 0, 10*j+6, 0, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 16*j+10, 0, e+2⟩ := by
  intro j e
  step fm
  rw [show 10*j+6 = (10*j+5)+1 from by ring]
  step fm
  rw [show 10*j+5 = 2*(5*j+2)+1 from by ring]
  apply stepStar_trans (engineChain (5*j+2) 0 1 e 1)
  rw [show 0+1+(5*j+2) = (5*j+2)+1 from by ring]
  apply stepStar_trans (evenTail (5*j+2) (1+3*(5*j+2)) e)
  rw [show (5*j+2)+1 = (5*j+1)+2 from by ring]
  apply stepStar_trans (evenR2 (5*j+1) ((1+3*(5*j+2))+2) e)
  apply stepStar_trans (bdrainJ j 1 ((1+3*(5*j+2))+2) e)
  apply stepStar_trans (tail1 (((1+3*(5*j+2))+2)+j) e)
  apply stepStar_trans (ddrain ((((1+3*(5*j+2))+2)+j)+1) 0 (e+2))
  rw [show 0+((((1+3*(5*j+2))+2)+j)+1) = 16*j+10 from by ring]; finish

/-- Macro `C ≡ 7 (mod 10)` (`C = 10j+7`): `e += 2`. -/
theorem macro7 : ∀ j e, (⟨0, 0, 10*j+7, 0, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 16*j+12, 0, e+3⟩ := by
  intro j e
  step fm
  rw [show 10*j+7 = (10*j+6)+1 from by ring]
  step fm
  rw [show 10*j+6 = 2*(5*j+3)+0 from by ring]
  apply stepStar_trans (engineChain (5*j+3) 0 1 e 0)
  rw [show 0+1+(5*j+3) = 5*j+4 from by ring]
  apply stepStar_trans (bdrainJ j 4 (1+3*(5*j+3)) e)
  apply stepStar_trans (tail4 ((1+3*(5*j+3))+j) e)
  apply stepStar_trans (ddrain (((1+3*(5*j+3))+j)+2) 0 (e+3))
  rw [show 0+(((1+3*(5*j+3))+j)+2) = 16*j+12 from by ring]; finish

/-- Macro `C ≡ 8 (mod 10)` (`C = 10j+8`): `e += 3`. -/
theorem macro8 : ∀ j e, (⟨0, 0, 10*j+8, 0, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 16*j+14, 0, e+4⟩ := by
  intro j e
  step fm
  rw [show 10*j+8 = (10*j+7)+1 from by ring]
  step fm
  rw [show 10*j+7 = 2*(5*j+3)+1 from by ring]
  apply stepStar_trans (engineChain (5*j+3) 0 1 e 1)
  rw [show 0+1+(5*j+3) = (5*j+3)+1 from by ring]
  apply stepStar_trans (evenTail (5*j+3) (1+3*(5*j+3)) e)
  rw [show (5*j+3)+1 = (5*j+2)+2 from by ring]
  apply stepStar_trans (evenR2 (5*j+2) ((1+3*(5*j+3))+2) e)
  apply stepStar_trans (bdrainJ j 2 ((1+3*(5*j+3))+2) e)
  apply stepStar_trans (tail2 (((1+3*(5*j+3))+2)+j) e)
  apply stepStar_trans (ddrain ((((1+3*(5*j+3))+2)+j)+2) 0 (e+4))
  rw [show 0+((((1+3*(5*j+3))+2)+j)+2) = 16*j+14 from by ring]; finish

/-- Macro `C ≡ 9 (mod 10)` (`C = 10j+9`): `e -= 1` (a counter-decrement rule). -/
theorem macro9 : ∀ j e, (⟨0, 0, 10*j+9, 0, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 16*j+14, 0, e⟩ := by
  intro j e
  step fm; step fm
  rw [show 10*j+8 = 2*(5*j+4)+0 from by ring]
  apply stepStar_trans (engineChain (5*j+4) 0 1 e 0)
  rw [show 0+1+(5*j+4) = 5*(j+1)+0 from by ring]
  apply stepStar_trans (bdrainJ (j+1) 0 (1+3*(5*j+4)) e)
  apply stepStar_trans (ddrain ((1+3*(5*j+4))+(j+1)) 0 e)
  rw [show 0+((1+3*(5*j+4))+(j+1)) = 16*j+14 from by ring]; finish

/-- Macro for the small canonical state `C = 2`: `(0,0,2,0,e+1) ⊢⁺ (0,0,4,0,e+3)`. -/
theorem macroC2 : ∀ e, (⟨0, 0, 2, 0, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 4, 0, e+3⟩ := by
  intro e
  step fm; step fm
  apply stepStar_trans (evenTail 0 1 e)
  apply stepStar_trans (tail1b (1+2) e)
  apply stepStar_trans (ddrain ((1+2)+1) 0 (e+3))
  rw [show 0+((1+2)+1) = 4 from by ring]; finish

end Sz23_694_unofficial_154
