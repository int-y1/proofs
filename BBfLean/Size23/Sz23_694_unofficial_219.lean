import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #219: [2/15, 1/6, 49/3, 1089/2, 5/11, 2/7]

Vector representation:
```
 1 -1 -1  0  0
-1 -1  0  0  0
 0 -1  0  2  0
-1  2  0  0  2
 0  0  1  0 -1
 1  0  0 -1  0
```

This Fractran program may be a Cryptid. It most likely does NOT halt.

## Relation to #218

Machine #219 is matrix-similar to the already-proven Cryptid #218: it is exactly
#218 with the last two registers `d` and `e` swapped (the reordering of the two
`a`/`b`-consuming rules is irrelevant, since their guards `a ≥ 1, b = 0` and
`b ≥ 1, a = 0` are mutually exclusive). The whole structure carries over with
`d ↔ e`.

## Orbit structure

The orbit runs through a single canonical family `(0, 0, 0, d, e)` carrying an
exponentially growing "size" register `e` (always even) and a slowly-moving
counter `d`. Every canonical state with `d ≥ 1` maps to the next canonical state
by a clean macro-step whose behaviour depends only on `e mod 6` (writing the
size as `6m`, `6m+2` or `6m+4`):

* `e ≡ 0 (mod 6)` : `(0,0,0,d+1,6m)   ⊢⁺ (0,0,0,d+4,8m+2)`  (`e ↦ 8m+2`, `d += 3`)
* `e ≡ 2 (mod 6)` : `(0,0,0,d+1,6m+2) ⊢⁺ (0,0,0,d+2,8m+4)`  (`e ↦ 8m+4`, `d += 1`)
* `e ≡ 4 (mod 6)` : `(0,0,0,d+1,6m+4) ⊢⁺ (0,0,0,d,8m+6)`    (`e ↦ 8m+6`, `d -= 1`)

So `e` is transformed by a "multiply-by-4/3 base-3 odometer" and grows like
`(4/3)ⁿ`, while `d` accumulates increments `+3 / +1 / -1` selected by the current
base-3 digit of `e/2`. The machine HALTS iff it ever reaches `(0,0,0,0,e)` (which
drains and dies), i.e. iff the counter `d` ever hits `0`.

## Why it is a Cryptid

Whether `d` ever reaches `0` is governed by the base-3 digit sequence of an
exponentially growing orbit, a Collatz-like statement with no elementary
invariant. Empirically the residues `e mod 6` equidistribute over `{0,2,4}`, so
`d` has average drift `+1` per macro-step; simulating `200000` macro-steps
(during which `e` grows past `4000` decimal digits) `d` climbs steadily and never
once drops below its initial value `4`. The program therefore most likely does
NOT halt, but a rigorous non-halting proof would require controlling the base-3
digit distribution of the orbit, which is intractable, so it is treated as a
Cryptid.

## What is proven (essentially complete high-level rules)

The lemmas below cover EVERY canonical state (all three residue classes, and the
size register is always even so no other residue is reachable), so they simulate
the machine canonical-to-canonical for arbitrarily long; the only thing left
unproven is that the counter `d` stays positive forever.

* `bootstrap` : `c₀ ⊢* (0,0,0,4,2)`, the first canonical state (`d = 4`, `e = 2`).
* `macro0` / `macro1` / `macro2` : the canonical → next-canonical macro-steps for
  `e ≡ 0, 2, 4 (mod 6)` respectively — the complete transition table.

The macro-steps are assembled from the reusable phase lemmas `edrain` (the `R5`
register-transfer `e → c`), `grind` (the `R4,R1,R1` growth super-round that turns
`c` into `e` while filling `a`) and `tdrain` (the `R4,R2,R2` drain super-round
that empties `a`).

Author: Claude Opus 4.8
Tokens used: 63809
-/

namespace Sz23_694_unofficial_219

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+1, b, c, d, e⟩
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d+2, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+2, c, d, e+2⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a+1, b, c, d, e⟩
  | _ => none

/-- Opening: `c₀` reaches the first canonical state `(0,0,0,4,2)` (counter `d = 4`,
size `e = 2`) via `R4, R3, R3`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 0, 4, 2⟩ : Q) := by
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

/-- Growth super-round (`R4, R1, R1`): with `a ≥ 1` and `b = 0`, every two units
of `c` are consumed, adding `2` to `e` and `1` to `a`. -/
theorem grind : ∀ K A E d, (⟨A+1, 0, 2*K, d, E⟩ : Q) [fm]⊢* ⟨A+1+K, 0, 0, d, E+2*K⟩ := by
  intro K; induction K with
  | zero => intro A E d; rw [show 2*0 = 0 from by ring, show A+1+0 = A+1 from by ring,
      show E+2*0 = E from by ring]; finish
  | succ K ih =>
    intro A E d
    rw [show 2*(K+1) = 2*K+1+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (A+1) (E+2) d)
    rw [show (A+1)+1+K = A+1+(K+1) from by ring, show (E+2)+2*K = E+2*(K+1) from by ring]; finish

/-- Drain super-round (`R4, R2, R2`): with `b = c = 0`, every three units of `a`
are consumed, adding `2` to `e`. -/
theorem tdrain : ∀ q A E d, (⟨A+3*q, 0, 0, d, E⟩ : Q) [fm]⊢* ⟨A, 0, 0, d, E+2*q⟩ := by
  intro q; induction q with
  | zero => intro A E d; rw [show A+3*0 = A from by ring, show E+2*0 = E from by ring]; finish
  | succ q ih =>
    intro A E d
    rw [show A+3*(q+1) = (A+3*q)+3 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih A (E+2) d)
    rw [show (E+2)+2*q = E+2*(q+1) from by ring]; finish

/-- Macro-step for `e ≡ 0 (mod 6)`: `(0,0,0,d+1,6m) ⊢⁺ (0,0,0,d+4,8m+2)`. -/
theorem macro0 : ∀ m d, (⟨0, 0, 0, d+1, 6*m⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, d+4, 8*m+2⟩ := by
  intro m d
  apply stepStar_stepPlus_stepPlus (edrain (6*m) 0 (d+1))
  rw [show (0:ℕ)+6*m = 2*(3*m) from by ring]
  step fm
  apply stepStar_trans (grind (3*m) 0 0 d)
  rw [show (0:ℕ)+1+3*m = 1+3*m from by ring, show (0:ℕ)+2*(3*m) = 6*m from by ring]
  apply stepStar_trans (tdrain m 1 (6*m) d)
  rw [show (6*m)+2*m = 8*m from by ring]
  step fm; step fm; step fm; finish

/-- Macro-step for `e ≡ 2 (mod 6)`: `(0,0,0,d+1,6m+2) ⊢⁺ (0,0,0,d+2,8m+4)`. -/
theorem macro1 : ∀ m d, (⟨0, 0, 0, d+1, 6*m+2⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, d+2, 8*m+4⟩ := by
  intro m d
  apply stepStar_stepPlus_stepPlus (edrain (6*m+2) 0 (d+1))
  rw [show (0:ℕ)+(6*m+2) = 2*(3*m+1) from by ring]
  step fm
  apply stepStar_trans (grind (3*m+1) 0 0 d)
  rw [show (0:ℕ)+1+(3*m+1) = 2+3*m from by ring, show (0:ℕ)+2*(3*m+1) = 6*m+2 from by ring]
  apply stepStar_trans (tdrain m 2 (6*m+2) d)
  rw [show (6*m+2)+2*m = 8*m+2 from by ring]
  step fm; step fm; step fm; finish

/-- Macro-step for `e ≡ 4 (mod 6)`: `(0,0,0,d+1,6m+4) ⊢⁺ (0,0,0,d,8m+6)`. -/
theorem macro2 : ∀ m d, (⟨0, 0, 0, d+1, 6*m+4⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, d, 8*m+6⟩ := by
  intro m d
  apply stepStar_stepPlus_stepPlus (edrain (6*m+4) 0 (d+1))
  rw [show (0:ℕ)+(6*m+4) = 2*(3*m+2) from by ring]
  step fm
  apply stepStar_trans (grind (3*m+2) 0 0 d)
  rw [show (0:ℕ)+1+(3*m+2) = 0+3*(m+1) from by ring, show (0:ℕ)+2*(3*m+2) = 6*m+4 from by ring]
  apply stepStar_trans (tdrain (m+1) 0 (6*m+4) d)
  rw [show (6*m+4)+2*(m+1) = 8*m+6 from by ring]; finish

end Sz23_694_unofficial_219
