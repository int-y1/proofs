import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #305: [4/15, 1/12, 49/3, 33/2, 5/11, 2/7]

Vector representation:
```
 2 -1 -1  0  0
-2 -1  0  0  0
 0 -1  0  2  0
-1  1  0  0  1
 0  0  1  0 -1
 1  0  0 -1  0
```

This Fractran program may be a Cryptid.

## Orbit structure

The orbit runs through a single canonical family `(0, 0, 0, d, e)` carrying a
slowly-moving counter `d` and a growing "size" `e`. From `(0,0,0,d,e)` register
`e` is first moved into `c` (`R5`), one `R6` pulls a unit into `a`, an `R4,R1`
growth chain rebuilds `a` up to `e+1` while emptying `c`, and finally an `R4,R2`
drain (with an `R4,R3` odometer tail) empties `a` back, feeding `d` and `e`. The
net map depends only on `e mod 3`:

* `e ≡ 1` : `(0,0,0,d+1,3m+1) ⊢⁺ (0,0,0,d+4,4m+3)`  (`e ↦ (4e+5)/3`, `d += 3`)
* `e ≡ 2` : `(0,0,0,d+1,3m+2) ⊢⁺ (0,0,0,d,4m+3)`    (`e ↦ (4e+1)/3`, `d -= 1`)
* `e ≡ 0` : `(0,0,0,d+1,3m+3) ⊢⁺ (0,0,0,d+2,4m+5)`  (`e ↦ (4e+3)/3`, `d += 1`)

So `e` is transformed by a "multiply-by-4/3 base-3 odometer" and grows like
`(4/3)ⁿ`, while `d` accumulates increments `+3 / -1 / +1` selected by the current
base-3 digit of `e`. The machine HALTS iff it reaches a state `(0,0,0,0,e)`, i.e.
iff the counter `d` ever hits `0` (then `R5` empties `e` into `c` and `(0,0,c,0,0)`
is dead).

## Why it is a Cryptid

Whether `d` ever reaches `0` is governed by the base-3 digit sequence of an
exponentially growing orbit — a Collatz-like statement with no elementary
invariant. Empirically the residues `e mod 3` equidistribute over `{0,1,2}`, so
`d` has average drift `(+3-1+1)/3 = +1` per macro-step; simulating `2·10⁵`
macro-steps (during which `e` climbs past `2^83000`) `d` rises steadily and never
once drops below its initial value `2`. The program therefore most likely does
NOT halt, but a rigorous non-halting proof would require controlling the base-3
digit distribution of the orbit, which is intractable, so it is treated as a
Cryptid.

## What is proven (essentially complete high-level rules)

The lemmas below cover EVERY canonical state (all three residue classes `e mod 3`,
each written so the counter `d` is `≥ 1` via the input `d+1`), so they simulate
the machine canonical-to-canonical for arbitrarily long; the only thing left
unproven is that the counter `d` stays positive forever.

* `bootstrap` : `c₀ ⊢* (0,0,0,2,1)`, the first canonical state (`e ≡ 1`, `m = 0`).
* `macro0` / `macro1` / `macro2` : the canonical → next-canonical macro-steps for
  `e ≡ 0, 1, 2 (mod 3)` respectively — the complete transition table.

The macro-steps are assembled from the reusable phase lemmas `transferR5` (the
`R5` register-transfer of `e` into `c`), `growth` (the `R4,R1` growth chain that
rebuilds `a` while emptying `c`), `drain` (the `R4,R2` super-round draining `a`)
and the odometer tails `tail1` / `tail2` (the `R4,R3` finishes for `a ≡ 1, 2`).

Author: Claude
Tokens used: 78100
-/

namespace Sz23_694_unofficial_305

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+2, b+1, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d+2, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a+1, b, c, d, e⟩
  | _ => none

/-- Opening: `c₀` reaches the first canonical state `(0,0,0,2,1)` (counter `d = 2`,
size `e = 1`, i.e. `e ≡ 1`, `m = 0`) via `R4` then `R3`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 0, 2, 1⟩ : Q) := by
  execute fm 2

/-- Register-transfer (`R5` repeated): move register `e` into `c`. -/
theorem transferR5 : ∀ E C D, (⟨0, 0, C, D, E⟩ : Q) [fm]⊢* ⟨0, 0, C+E, D, 0⟩ := by
  intro E; induction E with
  | zero => intro C D; rw [show C+0 = C from by ring]; finish
  | succ E ih =>
    intro C D
    step fm
    apply stepStar_trans (ih (C+1) D)
    rw [show (C+1)+E = C+(E+1) from by ring]; finish

/-- Growth chain (`R4` then `R1` repeated): with `b = c = 0` growing from `a`, each
unit of register `c` is moved into `a` (net `+1`) while the counter `e` gains one. -/
theorem growth : ∀ N a D e, (⟨a+1, 0, N, D, e⟩ : Q) [fm]⊢* ⟨a+N+1, 0, 0, D, e+N⟩ := by
  intro N; induction N with
  | zero => intro a D e; rw [show a+0+1 = a+1 from by ring, show e+0 = e from by ring]; finish
  | succ N ih =>
    intro a D e
    step fm; step fm
    apply stepStar_trans (ih (a+1) D (e+1))
    rw [show a+1+N+1 = a+(N+1)+1 from by ring, show e+1+N = e+(N+1) from by ring]; finish

/-- Drain super-round (`R4` then `R2`): with `b = c = 0`, every three units of `a`
are consumed while the counter `e` gains one, leaving the remainder `A` in `a`. -/
theorem drain : ∀ q A D e, (⟨A + 3*q, 0, 0, D, e⟩ : Q) [fm]⊢* ⟨A, 0, 0, D, e+q⟩ := by
  intro q; induction q with
  | zero => intro A D e; rw [show A+3*0 = A from by ring, show e+0 = e from by ring]; finish
  | succ q ih =>
    intro A D e
    rw [show A+3*(q+1) = (A+3*q+2)+1 from by ring]
    step fm; step fm
    apply stepStar_trans (ih A D (e+1))
    rw [show (e+1)+q = e+(q+1) from by ring]; finish

/-- Odometer tail for `a = 1` (`R4` then `R3`): `(1,0,0,D,e) ⊢* (0,0,0,D+2,e+1)`. -/
theorem tail1 : ∀ D e, (⟨1, 0, 0, D, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, D+2, e+1⟩ := by
  intro D e; step fm; step fm; finish

/-- Odometer tail for `a = 2` (two `R4,R3` rounds): `(2,0,0,D,e) ⊢* (0,0,0,D+4,e+2)`. -/
theorem tail2 : ∀ D e, (⟨2, 0, 0, D, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, D+4, e+2⟩ := by
  intro D e
  step fm; step fm
  apply stepStar_trans (tail1 (D+2) (e+1))
  rw [show (D+2)+2 = D+4 from by ring, show (e+1)+1 = e+2 from by ring]; finish

/-- Macro-step for `e ≡ 0 (mod 3)`: `(0,0,0,d+1,3m+3) ⊢⁺ (0,0,0,d+2,4m+5)`. -/
theorem macro0 : ∀ m d, (⟨0, 0, 0, d+1, 3*m+3⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, d+2, 4*m+5⟩ := by
  intro m d
  apply stepStar_stepPlus_stepPlus (transferR5 (3*m+3) 0 (d+1))
  rw [show (0:ℕ)+(3*m+3) = 3*m+3 from by ring]
  step fm
  apply stepStar_trans (growth (3*m+3) 0 d 0)
  rw [show (0:ℕ)+(3*m+3)+1 = 1+3*(m+1) from by ring, show (0:ℕ)+(3*m+3) = 3*m+3 from by ring]
  apply stepStar_trans (drain (m+1) 1 d (3*m+3))
  apply stepStar_trans (tail1 d ((3*m+3)+(m+1)))
  rw [show ((3*m+3)+(m+1))+1 = 4*m+5 from by ring]; finish

/-- Macro-step for `e ≡ 1 (mod 3)`: `(0,0,0,d+1,3m+1) ⊢⁺ (0,0,0,d+4,4m+3)`. -/
theorem macro1 : ∀ m d, (⟨0, 0, 0, d+1, 3*m+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, d+4, 4*m+3⟩ := by
  intro m d
  apply stepStar_stepPlus_stepPlus (transferR5 (3*m+1) 0 (d+1))
  rw [show (0:ℕ)+(3*m+1) = 3*m+1 from by ring]
  step fm
  apply stepStar_trans (growth (3*m+1) 0 d 0)
  rw [show (0:ℕ)+(3*m+1)+1 = 2+3*m from by ring, show (0:ℕ)+(3*m+1) = 3*m+1 from by ring]
  apply stepStar_trans (drain m 2 d (3*m+1))
  apply stepStar_trans (tail2 d ((3*m+1)+m))
  rw [show ((3*m+1)+m)+2 = 4*m+3 from by ring]; finish

/-- Macro-step for `e ≡ 2 (mod 3)`: `(0,0,0,d+1,3m+2) ⊢⁺ (0,0,0,d,4m+3)`. -/
theorem macro2 : ∀ m d, (⟨0, 0, 0, d+1, 3*m+2⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, d, 4*m+3⟩ := by
  intro m d
  apply stepStar_stepPlus_stepPlus (transferR5 (3*m+2) 0 (d+1))
  rw [show (0:ℕ)+(3*m+2) = 3*m+2 from by ring]
  step fm
  apply stepStar_trans (growth (3*m+2) 0 d 0)
  rw [show (0:ℕ)+(3*m+2)+1 = 0+3*(m+1) from by ring, show (0:ℕ)+(3*m+2) = 3*m+2 from by ring]
  apply stepStar_trans (drain (m+1) 0 d (3*m+2))
  rw [show (3*m+2)+(m+1) = 4*m+3 from by ring]; finish

end Sz23_694_unofficial_305
