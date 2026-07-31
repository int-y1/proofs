import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #362: [5/6, 1/10, 49/2, 484/5, 3/11, 5/7]

Vector representation:
```
-1 -1  1  0  0
-1  0 -1  0  0
-1  0  0  2  0
 2  0 -1  0  2
 0  1  0  0 -1
 0  0  1 -1  0
```

This Fractran program may be a Cryptid. It most likely does NOT halt.

## Orbit structure

The orbit runs through a single canonical family `(0, 0, 0, d, E)` carrying an
exponentially growing "size" register `E` (always even) and a slowly-moving
counter `d`. Every canonical state with `d ≥ 1` maps to the next canonical state
by a clean macro-step whose behaviour depends only on `E mod 6` (writing the
size as `6m`, `6m+2` or `6m+4`):

* `E ≡ 0 (mod 6)` : `(0,0,0,d+1,6m)   ⊢⁺ (0,0,0,d+4,8m+2)`  (`E ↦ 8m+2`, `d += 3`)
* `E ≡ 2 (mod 6)` : `(0,0,0,d+1,6m+2) ⊢⁺ (0,0,0,d+2,8m+4)`  (`E ↦ 8m+4`, `d += 1`)
* `E ≡ 4 (mod 6)` : `(0,0,0,d+1,6m+4) ⊢⁺ (0,0,0,d,8m+6)`    (`E ↦ 8m+6`, `d -= 1`)

So `E` is transformed by a "multiply-by-4/3 base-3 odometer" and grows like
`(4/3)ⁿ`, while `d` accumulates increments `+3 / +1 / -1` selected by the current
base-3 digit of `E/2`. The machine HALTS iff it ever reaches `(0,0,0,0,E)` (the
counter drains, `R6` can no longer reinject `c`, and the size then bleeds into a
dead `b`), i.e. iff the counter `d` ever hits `0`. This is the same canonical
dynamics as machine #359 under the register swap `d ↔ e` (the rules of #362 are
literally those of #359 with `d` and `e` interchanged).

## Why it is a Cryptid

Whether `d` ever reaches `0` is governed by the base-3 digit sequence of an
exponentially growing orbit, a Collatz-like statement with no elementary
invariant. Empirically the residues `E mod 6` equidistribute over `{0,2,4}`, so
`d` has average drift `+1` per macro-step; simulating `200000` macro-steps
(during which `E` grows past `24000` decimal digits) `d` climbs steadily and
never once drops below its initial value `5`. The program therefore most likely
does NOT halt, but a rigorous non-halting proof would require controlling the
base-3 digit distribution of the orbit, which is intractable, so it is treated as
a Cryptid.

## What is proven (essentially complete high-level rules)

The lemmas below cover EVERY canonical state (all three residue classes), so they
simulate the machine canonical-to-canonical for arbitrarily long; the only thing
left unproven is that the counter `d` stays positive forever.

* `bootstrap` : `c₀ ⊢* (0,0,0,5,2)`, the first canonical state (`d = 5`, `E = 2`).
* `macro0` / `macro1` / `macro2` : the canonical → next-canonical macro-steps for
  `E ≡ 0, 2, 4 (mod 6)` respectively — the complete transition table.

The macro-steps are assembled from the reusable phase lemmas `edrain` (the `R5`
register-transfer `e → b`), `grind` (the `R4,R1,R1` growth super-round that turns
`b` into `c` while filling `e`) and `tdrain` (the `R4,R2,R2` drain super-round
that empties `c`).

Author: Claude
Tokens used: 63143
-/

namespace Sz23_694_unofficial_362

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a+1, b, c+1, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+2, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+2, b, c, d, e+2⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+1, d, e⟩
  | _ => none

/-- Opening: `c₀` reaches the first canonical state `(0,0,0,5,2)` (counter `d = 5`,
size `E = 2`) via `R3, R6, R4, R3, R3`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 0, 5, 2⟩ : Q) := by
  execute fm 5

/-- Register-transfer drain (`R5` repeated): move register `e` into `b`. -/
theorem edrain : ∀ D C e, (⟨0, C, 0, e, D⟩ : Q) [fm]⊢* ⟨0, C+D, 0, e, 0⟩ := by
  intro D; induction D with
  | zero => intro C e; rw [show C+0 = C from by ring]; finish
  | succ D ih =>
    intro C e
    step fm
    apply stepStar_trans (ih (C+1) e)
    rw [show (C+1)+D = C+(D+1) from by ring]; finish

/-- Growth super-round (`R4, R1, R1`): with `c ≥ 1` and `a = 0`, every two units
of `b` are consumed, adding `2` to `e` and `1` to `c`. -/
theorem grind : ∀ K A D e, (⟨0, 2*K, A+1, e, D⟩ : Q) [fm]⊢* ⟨0, 0, A+1+K, e, D+2*K⟩ := by
  intro K; induction K with
  | zero => intro A D e; rw [show 2*0 = 0 from by ring, show A+1+0 = A+1 from by ring,
      show D+2*0 = D from by ring]; finish
  | succ K ih =>
    intro A D e
    rw [show 2*(K+1) = 2*K+1+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (A+1) (D+2) e)
    rw [show (A+1)+1+K = A+1+(K+1) from by ring, show (D+2)+2*K = D+2*(K+1) from by ring]; finish

/-- Drain super-round (`R4, R2, R2`): with `a = b = 0`, every three units of `c`
are consumed, adding `2` to `e`. -/
theorem tdrain : ∀ q A D e, (⟨0, 0, A+3*q, e, D⟩ : Q) [fm]⊢* ⟨0, 0, A, e, D+2*q⟩ := by
  intro q; induction q with
  | zero => intro A D e; rw [show A+3*0 = A from by ring, show D+2*0 = D from by ring]; finish
  | succ q ih =>
    intro A D e
    rw [show A+3*(q+1) = (A+3*q)+3 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih A (D+2) e)
    rw [show (D+2)+2*q = D+2*(q+1) from by ring]; finish

/-- Macro-step for `E ≡ 0 (mod 6)`: `(0,0,0,e+1,6m) ⊢⁺ (0,0,0,e+4,8m+2)`. -/
theorem macro0 : ∀ m e, (⟨0, 0, 0, e+1, 6*m⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, e+4, 8*m+2⟩ := by
  intro m e
  apply stepStar_stepPlus_stepPlus (edrain (6*m) 0 (e+1))
  rw [show (0:ℕ)+6*m = 2*(3*m) from by ring]
  step fm
  apply stepStar_trans (grind (3*m) 0 0 e)
  rw [show (0:ℕ)+1+3*m = 1+3*m from by ring, show (0:ℕ)+2*(3*m) = 6*m from by ring]
  apply stepStar_trans (tdrain m 1 (6*m) e)
  rw [show (6*m)+2*m = 8*m from by ring]
  step fm; step fm; step fm; finish

/-- Macro-step for `E ≡ 2 (mod 6)`: `(0,0,0,e+1,6m+2) ⊢⁺ (0,0,0,e+2,8m+4)`. -/
theorem macro1 : ∀ m e, (⟨0, 0, 0, e+1, 6*m+2⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, e+2, 8*m+4⟩ := by
  intro m e
  apply stepStar_stepPlus_stepPlus (edrain (6*m+2) 0 (e+1))
  rw [show (0:ℕ)+(6*m+2) = 2*(3*m+1) from by ring]
  step fm
  apply stepStar_trans (grind (3*m+1) 0 0 e)
  rw [show (0:ℕ)+1+(3*m+1) = 2+3*m from by ring, show (0:ℕ)+2*(3*m+1) = 6*m+2 from by ring]
  apply stepStar_trans (tdrain m 2 (6*m+2) e)
  rw [show (6*m+2)+2*m = 8*m+2 from by ring]
  step fm; step fm; step fm; finish

/-- Macro-step for `E ≡ 4 (mod 6)`: `(0,0,0,e+1,6m+4) ⊢⁺ (0,0,0,e,8m+6)`. -/
theorem macro2 : ∀ m e, (⟨0, 0, 0, e+1, 6*m+4⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, e, 8*m+6⟩ := by
  intro m e
  apply stepStar_stepPlus_stepPlus (edrain (6*m+4) 0 (e+1))
  rw [show (0:ℕ)+(6*m+4) = 2*(3*m+2) from by ring]
  step fm
  apply stepStar_trans (grind (3*m+2) 0 0 e)
  rw [show (0:ℕ)+1+(3*m+2) = 0+3*(m+1) from by ring, show (0:ℕ)+2*(3*m+2) = 6*m+4 from by ring]
  apply stepStar_trans (tdrain (m+1) 0 (6*m+4) e)
  rw [show (6*m+4)+2*(m+1) = 8*m+6 from by ring]; finish

end Sz23_694_unofficial_362
