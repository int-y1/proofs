import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #318: [4/15, 1/18, 7/3, 99/2, 5/11, 2/7]

Vector representation:
```
 2 -1 -1  0  0
-1 -2  0  0  0
 0 -1  0  1  0
-1  2  0  0  1
 0  0  1  0 -1
 1  0  0 -1  0
```

This Fractran program may be a Cryptid.

## Orbit structure

The orbit runs through a single canonical family `(0, 0, 0, d, e)` carrying an
exponentially growing "size" `e` and a slowly-moving counter `d`. This machine is
the exact dual of #317: the fraction reordering swaps the roles of `d` and `e`, so
here `e` is the odometer register and `d` is the counter. Every canonical state
with `d ≥ 1` maps to the next canonical state by a clean macro-step whose behaviour
depends only on `e mod 4` (writing `e = 4m + r`):

* `r = 0` : `(0,0,0,d+1,4m)  ⊢⁺ (0,0,0,d+2,5m+1)`  (`e ↦ 5m+1`, `d += 1`)
* `r = 1` : `(0,0,0,d+1,4m+1) ⊢⁺ (0,0,0,d+1,5m+2)`  (`e ↦ 5m+2`, `d += 0`)
* `r = 2` : `(0,0,0,d+1,4m+2) ⊢⁺ (0,0,0,d,5m+3)`    (`e ↦ 5m+3`, `d -= 1`)
* `r = 3` : `(0,0,0,d+1,4m+3) ⊢⁺ (0,0,0,d+3,5m+5)`  (`e ↦ 5m+5`, `d += 2`)

So `e` is transformed by a "multiply-by-5/4 base-4 odometer" and grows like
`(5/4)ⁿ`, while `d` accumulates increments `+1 / +0 / -1 / +2` selected by the
current base-4 digit of `e`. The `e`-recurrence is autonomous (independent of `d`);
`d` is a pure accumulator over the digit sequence of the `e`-orbit. The machine
HALTS iff it ever reaches a canonical state `(0,0,0,0,e)`, i.e. iff the counter `d`
ever hits `0`.

## Why it is a Cryptid

Whether `d` ever reaches `0` is governed by the base-4 digit sequence of an
exponentially growing orbit, a Collatz-like statement with no elementary
invariant: the obvious lower-bound induction on `d` fails exactly at the
`e ≡ 2 (mod 4)` digits (where `d` decreases), and any finite-state potential is
defeated because the digit at step `n+1` depends on `e mod 4ⁿ`, so the residues
are not eventually periodic. Empirically `d` has positive average drift (`≈ +0.5`
per macro-step); simulating `2·10⁵` macro-steps (during which `e` grows past
`10⁴` decimal digits) `d` climbs steadily, starting at `2` and never once hitting
`0`. The program therefore most likely does NOT halt, but a rigorous non-halting
proof would require controlling the base-4 digit distribution of the orbit, which
is intractable, so it is treated as a Cryptid.

## What is proven (essentially complete high-level rules)

The lemmas below cover EVERY canonical state (all four residue classes), so they
simulate the machine canonical-to-canonical for arbitrarily long; the only thing
left unproven is that the counter `d` stays positive forever.

* `bootstrap` : `c₀ ⊢* (0,0,0,2,1)`, the first canonical state.
* `macro0` / `macro1` / `macro2` / `macro3` : the canonical → next-canonical
  macro-steps for `e ≡ 0, 1, 2, 3 (mod 4)` respectively — the complete table.

The macro-steps are assembled from the reusable phase lemmas `edrain` (the `R5`
register-transfer `e → c`), `srchain` (the `R4,R1,R1` growth super-round),
`drain0` (the `R4,R2` drain super-round) and `leftover` (the odd-`c` finish that
routes the final unit of `c` into `d`).

Author: Claude
Tokens used: 103768
-/

namespace Sz23_694_unofficial_318

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b+2, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+2, c, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a+1, b, c, d, e⟩
  | _ => none

/-- Opening: `c₀ = (1,0,0,0,0)` reaches the first canonical state `(0,0,0,2,1)`
(size `e = 1`, counter `d = 2`) via `R4,R3,R3`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 0, 2, 1⟩ : Q) := by
  execute fm 3

/-- Register-transfer drain (`R5` repeated): move register `e` into `c`. -/
theorem edrain : ∀ E C d, (⟨0, 0, C, d, E⟩ : Q) [fm]⊢* ⟨0, 0, C+E, d, 0⟩ := by
  intro E; induction E with
  | zero => intro C d; rw [show C+0 = C from by ring]; finish
  | succ E ih =>
    intro C d
    step fm
    apply stepStar_trans (ih (C+1) d)
    rw [show (C+1)+E = C+(E+1) from by ring]; finish

/-- Growth super-round (`R4,R1,R1`): with `b = 0` and `a ≥ 1`, each pair of units
of `c` is consumed, adding `3` to `a` and `1` to `e`. -/
theorem srchain : ∀ k a c d e, (⟨a+1, 0, c+2*k, d, e⟩ : Q) [fm]⊢* ⟨a+3*k+1, 0, c, d, e+k⟩ := by
  intro k; induction k with
  | zero =>
    intro a c d e
    rw [show c+2*0 = c from by ring, show a+3*0+1 = a+1 from by ring, show e+0 = e from by ring]
    finish
  | succ k ih =>
    intro a c d e
    rw [show c+2*(k+1) = (c+2*k)+2 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (a+3) c d (e+1))
    rw [show (a+3)+3*k+1 = a+3*(k+1)+1 from by ring, show (e+1)+k = e+(k+1) from by ring]
    finish

/-- Drain super-round (`R4,R2`) keeping `b = 0`: with `c = 0`, every two units of
`a` are consumed, adding `1` to `e`. -/
theorem drain0 : ∀ k a d e, (⟨a+2*k, 0, 0, d, e⟩ : Q) [fm]⊢* ⟨a, 0, 0, d, e+k⟩ := by
  intro k; induction k with
  | zero => intro a d e; rw [show a+2*0 = a from by ring, show e+0 = e from by ring]; finish
  | succ k ih =>
    intro a d e
    rw [show a+2*(k+1) = (a+2*k)+2 from by ring]
    step fm; step fm
    apply stepStar_trans (ih a d (e+1))
    rw [show (e+1)+k = e+(k+1) from by ring]; finish

/-- Odd-`c` finish (`R4,R1,R3`): the final single unit of `c` is consumed and
routed into `d`, growing `a` by one and `e` by one. -/
theorem leftover : ∀ a d e, (⟨a+1, 0, 1, d, e⟩ : Q) [fm]⊢* ⟨a+2, 0, 0, d+1, e+1⟩ := by
  intro a d e
  step fm; step fm; step fm
  finish

/-- Macro-step for `e ≡ 0 (mod 4)`: `(0,0,0,d+1,4m) ⊢⁺ (0,0,0,d+2,5m+1)`. -/
theorem macro0 : ∀ m d, (⟨0, 0, 0, d+1, 4*m⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, d+2, 5*m+1⟩ := by
  intro m d
  have hd := edrain (4*m) 0 (d+1)
  rw [show (0:ℕ)+4*m = 4*m from by ring] at hd
  apply stepStar_stepPlus_stepPlus hd
  step fm
  have hs := srchain (2*m) 0 0 d 0
  rw [show (0:ℕ)+1 = 1 from by ring, show (0:ℕ)+2*(2*m) = 4*m from by ring,
      show (0:ℕ)+3*(2*m)+1 = 6*m+1 from by ring, show (0:ℕ)+2*m = 2*m from by ring] at hs
  apply stepStar_trans hs
  have hb := drain0 (3*m) 1 d (2*m)
  rw [show (1:ℕ)+2*(3*m) = 6*m+1 from by ring, show (2*m)+3*m = 5*m from by ring] at hb
  apply stepStar_trans hb
  step fm; step fm; step fm
  finish

/-- Macro-step for `e ≡ 1 (mod 4)`: `(0,0,0,d+1,4m+1) ⊢⁺ (0,0,0,d+1,5m+2)`. -/
theorem macro1 : ∀ m d, (⟨0, 0, 0, d+1, 4*m+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, d+1, 5*m+2⟩ := by
  intro m d
  have hd := edrain (4*m+1) 0 (d+1)
  rw [show (0:ℕ)+(4*m+1) = 4*m+1 from by ring] at hd
  apply stepStar_stepPlus_stepPlus hd
  step fm
  have hs := srchain (2*m) 0 1 d 0
  rw [show (0:ℕ)+1 = 1 from by ring, show (1:ℕ)+2*(2*m) = 4*m+1 from by ring,
      show (0:ℕ)+3*(2*m)+1 = 6*m+1 from by ring, show (0:ℕ)+2*m = 2*m from by ring] at hs
  apply stepStar_trans hs
  have hl := leftover (6*m) d (2*m)
  rw [show (6*m)+1 = 6*m+1 from by ring, show (6*m)+2 = 6*m+2 from by ring,
      show (2*m)+1 = 2*m+1 from by ring] at hl
  apply stepStar_trans hl
  have hb := drain0 (3*m+1) 0 (d+1) (2*m+1)
  rw [show (0:ℕ)+2*(3*m+1) = 6*m+2 from by ring, show (2*m+1)+(3*m+1) = 5*m+2 from by ring] at hb
  apply stepStar_trans hb
  finish

/-- Macro-step for `e ≡ 2 (mod 4)`: `(0,0,0,d+1,4m+2) ⊢⁺ (0,0,0,d,5m+3)`. -/
theorem macro2 : ∀ m d, (⟨0, 0, 0, d+1, 4*m+2⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, d, 5*m+3⟩ := by
  intro m d
  have hd := edrain (4*m+2) 0 (d+1)
  rw [show (0:ℕ)+(4*m+2) = 4*m+2 from by ring] at hd
  apply stepStar_stepPlus_stepPlus hd
  step fm
  have hs := srchain (2*m+1) 0 0 d 0
  rw [show (0:ℕ)+1 = 1 from by ring, show (0:ℕ)+2*(2*m+1) = 4*m+2 from by ring,
      show (0:ℕ)+3*(2*m+1)+1 = 6*m+4 from by ring, show (0:ℕ)+(2*m+1) = 2*m+1 from by ring] at hs
  apply stepStar_trans hs
  have hb := drain0 (3*m+2) 0 d (2*m+1)
  rw [show (0:ℕ)+2*(3*m+2) = 6*m+4 from by ring, show (2*m+1)+(3*m+2) = 5*m+3 from by ring] at hb
  apply stepStar_trans hb
  finish

/-- Macro-step for `e ≡ 3 (mod 4)`: `(0,0,0,d+1,4m+3) ⊢⁺ (0,0,0,d+3,5m+5)`. -/
theorem macro3 : ∀ m d, (⟨0, 0, 0, d+1, 4*m+3⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, d+3, 5*m+5⟩ := by
  intro m d
  have hd := edrain (4*m+3) 0 (d+1)
  rw [show (0:ℕ)+(4*m+3) = 4*m+3 from by ring] at hd
  apply stepStar_stepPlus_stepPlus hd
  step fm
  have hs := srchain (2*m+1) 0 1 d 0
  rw [show (0:ℕ)+1 = 1 from by ring, show (1:ℕ)+2*(2*m+1) = 4*m+3 from by ring,
      show (0:ℕ)+3*(2*m+1)+1 = 6*m+4 from by ring, show (0:ℕ)+(2*m+1) = 2*m+1 from by ring] at hs
  apply stepStar_trans hs
  have hl := leftover (6*m+3) d (2*m+1)
  rw [show (6*m+3)+1 = 6*m+4 from by ring, show (6*m+3)+2 = 6*m+5 from by ring,
      show (2*m+1)+1 = 2*m+2 from by ring] at hl
  apply stepStar_trans hl
  have hb := drain0 (3*m+2) 1 (d+1) (2*m+2)
  rw [show (1:ℕ)+2*(3*m+2) = 6*m+5 from by ring, show (2*m+2)+(3*m+2) = 5*m+4 from by ring] at hb
  apply stepStar_trans hb
  step fm; step fm; step fm
  finish

end Sz23_694_unofficial_318
