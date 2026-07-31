import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #466: [7/15, 1/21, 4/3, 1089/7, 5/11, 7/2]

Vector representation:
```
 0 -1 -1  1  0
 0 -1  0 -1  0
 2 -1  0  0  0
 0  2  0 -1  2
 0  0  1  0 -1
-1  0  0  1  0
```

This Fractran program may be a Cryptid. It most likely does NOT halt.

This machine differs from #465 only by swapping the `4/3` and `1089/7` fractions,
i.e. reordering the two `fm` match arms `⟨a,b+1,c,d,e⟩` (`R4`, guard `b ≥ 1`) and
`⟨a,b,c,d+1,e⟩` (`R3`, guard `b = 0, d ≥ 1`). Those guards are disjoint, so the
reordering does not change the machine's behaviour at all: it is the same program
as #465 and has the identical orbit (verified equal for 200000 raw steps).

## Orbit structure

The orbit runs through a single canonical family `(a, 0, 0, 0, e)` carrying an
exponentially growing "size" register `e` (always even) and a slowly-moving
counter `a`. Every canonical state with `a ≥ 1` maps to the next canonical state
by a clean macro-step whose behaviour depends only on `e mod 6` (writing the
size as `6m`, `6m+2` or `6m+4`):

* `e ≡ 0 (mod 6)` : `(a+1,0,0,0,6m)   ⊢⁺ (a+4,0,0,0,8m+2)`  (`e ↦ 8m+2`, `a += 3`)
* `e ≡ 2 (mod 6)` : `(a+1,0,0,0,6m+2) ⊢⁺ (a+2,0,0,0,8m+4)`  (`e ↦ 8m+4`, `a += 1`)
* `e ≡ 4 (mod 6)` : `(a+1,0,0,0,6m+4) ⊢⁺ (a,0,0,0,8m+6)`    (`e ↦ 8m+6`, `a -= 1`)

So `e` is transformed by a "multiply-by-4/3 base-3 odometer" and grows like
`(4/3)ⁿ`, while `a` accumulates increments `+3 / +1 / -1` selected by the current
base-3 digit of `e/2`. The machine HALTS iff it ever reaches `(0,0,0,0,e)` (which
drains to `(0,0,e,0,0)` and dies), i.e. iff the counter `a` ever hits `0`.

## Why it is a Cryptid

Whether `a` ever reaches `0` is governed by the base-3 digit sequence of an
exponentially growing orbit, a Collatz-like statement with no elementary
invariant. Empirically the residues `e mod 6` equidistribute over `{0,2,4}`, so
`a` has average drift `+1` per macro-step; simulating hundreds of thousands of raw
steps (during which `e` grows past ten thousand) `a` climbs steadily and never
once returns to `0` after leaving the startup. The program therefore most likely
does NOT halt, but a rigorous non-halting proof would require controlling the
base-3 digit distribution of the orbit, which is intractable, so it is treated as
a Cryptid.

## What is proven (essentially complete high-level rules)

The lemmas below cover EVERY canonical state (all three residue classes), so they
simulate the machine canonical-to-canonical for arbitrarily long; the only thing
left unproven is that the counter `a` stays positive forever.

* `bootstrap` : `c₀ ⊢* (4,0,0,0,2)`, the first canonical state (`e = 2`, `a = 4`).
* `macro0` / `macro1` / `macro2` : the canonical → next-canonical macro-steps for
  `e ≡ 0, 2, 4 (mod 6)` respectively — the complete transition table.

The macro-steps are assembled from the reusable phase lemmas `ddrain` (the `R5`
register-transfer `e → c`), `grind` (the `R3,R1,R1` growth super-round that turns
`c` into `d` while filling `e`) and `tdrain` (the `R3,R2,R2` drain super-round
that empties `d`).

Author: Claude
Tokens used: 42772
-/

namespace Sz23_694_unofficial_466

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b+1, c, d+1, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+2, c, d, e+2⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | _ => none

/-- Opening: `c₀` reaches the first canonical state `(4,0,0,0,2)` (size `e = 2`,
counter `a = 4`) via `R6, R3, R4, R4`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨4, 0, 0, 0, 2⟩ : Q) := by
  execute fm 4

/-- Register-transfer drain (`R5` repeated): move register `e` into `c`. -/
theorem ddrain : ∀ D C e, (⟨e, 0, C, 0, D⟩ : Q) [fm]⊢* ⟨e, 0, C+D, 0, 0⟩ := by
  intro D; induction D with
  | zero => intro C e; rw [show C+0 = C from by ring]; finish
  | succ D ih =>
    intro C e
    step fm
    apply stepStar_trans (ih (C+1) e)
    rw [show (C+1)+D = C+(D+1) from by ring]; finish

/-- Growth super-round (`R3, R1, R1`): with `d ≥ 1` and `b = 0`, every two units
of `c` are consumed, adding `2` to `e` and `1` to `d`. -/
theorem grind : ∀ K A D e, (⟨e, 0, 2*K, A+1, D⟩ : Q) [fm]⊢* ⟨e, 0, 0, A+1+K, D+2*K⟩ := by
  intro K; induction K with
  | zero => intro A D e; rw [show 2*0 = 0 from by ring, show A+1+0 = A+1 from by ring,
      show D+2*0 = D from by ring]; finish
  | succ K ih =>
    intro A D e
    rw [show 2*(K+1) = 2*K+1+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (A+1) (D+2) e)
    rw [show (A+1)+1+K = A+1+(K+1) from by ring, show (D+2)+2*K = D+2*(K+1) from by ring]; finish

/-- Drain super-round (`R3, R2, R2`): with `b = c = 0`, every three units of `d`
are consumed, adding `2` to `e`. -/
theorem tdrain : ∀ q A D e, (⟨e, 0, 0, A+3*q, D⟩ : Q) [fm]⊢* ⟨e, 0, 0, A, D+2*q⟩ := by
  intro q; induction q with
  | zero => intro A D e; rw [show A+3*0 = A from by ring, show D+2*0 = D from by ring]; finish
  | succ q ih =>
    intro A D e
    rw [show A+3*(q+1) = (A+3*q)+3 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih A (D+2) e)
    rw [show (D+2)+2*q = D+2*(q+1) from by ring]; finish

/-- Macro-step for `e ≡ 0 (mod 6)`: `(a+1,0,0,0,6m) ⊢⁺ (a+4,0,0,0,8m+2)`. -/
theorem macro0 : ∀ m e, (⟨e+1, 0, 0, 0, 6*m⟩ : Q) [fm]⊢⁺ ⟨e+4, 0, 0, 0, 8*m+2⟩ := by
  intro m e
  apply stepStar_stepPlus_stepPlus (ddrain (6*m) 0 (e+1))
  rw [show (0:ℕ)+6*m = 2*(3*m) from by ring]
  step fm
  apply stepStar_trans (grind (3*m) 0 0 e)
  rw [show (0:ℕ)+1+3*m = 1+3*m from by ring, show (0:ℕ)+2*(3*m) = 6*m from by ring]
  apply stepStar_trans (tdrain m 1 (6*m) e)
  rw [show (6*m)+2*m = 8*m from by ring]
  step fm; step fm; step fm; finish

/-- Macro-step for `e ≡ 2 (mod 6)`: `(a+1,0,0,0,6m+2) ⊢⁺ (a+2,0,0,0,8m+4)`. -/
theorem macro1 : ∀ m e, (⟨e+1, 0, 0, 0, 6*m+2⟩ : Q) [fm]⊢⁺ ⟨e+2, 0, 0, 0, 8*m+4⟩ := by
  intro m e
  apply stepStar_stepPlus_stepPlus (ddrain (6*m+2) 0 (e+1))
  rw [show (0:ℕ)+(6*m+2) = 2*(3*m+1) from by ring]
  step fm
  apply stepStar_trans (grind (3*m+1) 0 0 e)
  rw [show (0:ℕ)+1+(3*m+1) = 2+3*m from by ring, show (0:ℕ)+2*(3*m+1) = 6*m+2 from by ring]
  apply stepStar_trans (tdrain m 2 (6*m+2) e)
  rw [show (6*m+2)+2*m = 8*m+2 from by ring]
  step fm; step fm; step fm; finish

/-- Macro-step for `e ≡ 4 (mod 6)`: `(a+1,0,0,0,6m+4) ⊢⁺ (a,0,0,0,8m+6)`. -/
theorem macro2 : ∀ m e, (⟨e+1, 0, 0, 0, 6*m+4⟩ : Q) [fm]⊢⁺ ⟨e, 0, 0, 0, 8*m+6⟩ := by
  intro m e
  apply stepStar_stepPlus_stepPlus (ddrain (6*m+4) 0 (e+1))
  rw [show (0:ℕ)+(6*m+4) = 2*(3*m+2) from by ring]
  step fm
  apply stepStar_trans (grind (3*m+2) 0 0 e)
  rw [show (0:ℕ)+1+(3*m+2) = 0+3*(m+1) from by ring, show (0:ℕ)+2*(3*m+2) = 6*m+4 from by ring]
  apply stepStar_trans (tdrain (m+1) 0 (6*m+4) e)
  rw [show (6*m+4)+2*(m+1) = 8*m+6 from by ring]; finish

end Sz23_694_unofficial_466
