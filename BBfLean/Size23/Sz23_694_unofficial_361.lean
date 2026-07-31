import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #361: [5/6, 1/10, 49/2, 44/5, 9/11, 5/7]

Vector representation:
```
-1 -1  1  0  0
-1  0 -1  0  0
-1  0  0  2  0
 2  0 -1  0  1
 0  2  0  0 -1
 0  0  1 -1  0
```

This Fractran program may be a Cryptid.

## Orbit structure

The orbit runs through a single canonical family `(0, 0, 0, d, e)` carrying an
exponentially growing "size" `e` and a slowly-moving counter `d`. Every canonical
state with `e ≥ 1` and `d ≥ 1` maps to the next canonical state by a clean
macro-step whose behaviour depends only on `e mod 3` (writing `e = 3m + r`):

* `r = 0` : `(0,0,0,d,3m+3) ⊢⁺ (0,0,0,d+3,4m+5)`  (`e ↦ 4m+5`, `d += 3`)
* `r = 1` : `(0,0,0,d,3m+1) ⊢⁺ (0,0,0,d+1,4m+2)`  (`e ↦ 4m+2`, `d += 1`)
* `r = 2` : `(0,0,0,d,3m+2) ⊢⁺ (0,0,0,d-1,4m+3)`  (`e ↦ 4m+3`, `d -= 1`)

So `e` is transformed by a "multiply-by-4/3 base-3 odometer" (`e = 3m+r ↦ 4m+r+1`)
and grows like `(4/3)ⁿ`, while `d` accumulates increments `+3 / +1 / -1` selected by
the current base-3 digit of `e`. The machine HALTS iff it ever reaches
`(0,0,0,0,e)`, i.e. iff the counter `d` ever hits `0` (that state drains `e` into
`b` and dead-ends at `(0,2e,0,0,0)`).

This is the mirror image of #360: there `d` was the exponentially growing size and
`e` the counter; here the two roles are swapped. Concretely `fm₃₆₁ = σ ∘ fm₃₆₀ ∘ σ`
where `σ` transposes registers `d` and `e`, so the phase decomposition is #360's
under that relabelling and the high-level odometer is identical.

## Why it is a Cryptid

Whether `d` ever reaches `0` is governed by the base-3 digit sequence of an
exponentially growing orbit, a Collatz-like statement with no elementary
invariant. Empirically the residues `e mod 3` equidistribute over `{0,1,2}`, so
`d` has average drift `+1` per macro-step; simulating `10⁵` macro-steps (during
which `e` grows past `12000` digits) `d` climbs steadily and never once drops to
`0`. The program therefore most likely does NOT halt, but a rigorous non-halting
proof would require controlling the base-3 digit distribution of the orbit, which
is intractable, so it is treated as a Cryptid.

## What is proven (essentially complete high-level rules)

The lemmas below cover EVERY canonical state (all three residue classes), so they
simulate the machine canonical-to-canonical for arbitrarily long; the only thing
left unproven is that the counter `d` stays positive forever.

* `bootstrap` : `c₀ ⊢* (0,0,0,5,1)`, the first canonical state.
* `macro0` / `macro1` / `macro2` : the canonical → next-canonical macro-steps for
  `e ≡ 0, 1, 2 (mod 3)` respectively — the complete transition table. Each input
  is written with `d = E+1` so the counter is manifestly `≥ 1`.

The macro-steps are assembled from the reusable phase lemmas `phaseA` (the `R5`
register-transfer drain of `e` into `b`), `phaseC` (the `R1,R1,R4` growth chain
that pumps `b` into `c` while `e` climbs) and `phaseD` (the `R2,R2,R4` three-step
drain of `c`).

Author: Claude
Tokens used: 60866
-/

namespace Sz23_694_unofficial_361

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a+1, b, c+1, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+2, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+2, b, c, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+1, d, e⟩
  | _ => none

/-- Opening: `c₀` reaches the first canonical state `(0,0,0,5,1)`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 0, 5, 1⟩ : Q) := by
  execute fm 5

/-- Register-transfer drain (`R5` repeated): with `a = c = 0`, move register `e`
into `b` two units at a time. -/
theorem phaseA : ∀ D B E, (⟨0, B, 0, E, D⟩ : Q) [fm]⊢* ⟨0, B+2*D, 0, E, 0⟩ := by
  intro D
  induction D with
  | zero => intro B E; rw [show B+2*0 = B from by ring]; finish
  | succ D ih =>
    intro B E
    step fm
    apply stepStar_trans (ih (B+2) E)
    rw [show (B+2)+2*D = B+2*(D+1) from by ring]; finish

/-- Growth chain (`R1,R1,R4` repeated): each two units of `b` are pumped into `c`
while `e` climbs by one, keeping `a = 2`. -/
theorem phaseC : ∀ K C D E, (⟨2, 2*K, C, E, D⟩ : Q) [fm]⊢* ⟨2, 0, C+K, E, D+K⟩ := by
  intro K
  induction K with
  | zero => intro C D E; rw [show 2*0 = 0 from by ring, show C+0 = C from by ring,
      show D+0 = D from by ring]; finish
  | succ K ih =>
    intro C D E
    rw [show 2*(K+1) = 2*K+1+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (C+1) (D+1) E)
    rw [show (C+1)+K = C+(K+1) from by ring, show (D+1)+K = D+(K+1) from by ring]; finish

/-- Three-step drain (`R2,R2,R4` repeated): with `a = 2` and `b = 0`, every three
units of `c` are consumed while `e` climbs by one. -/
theorem phaseD : ∀ K C D E, (⟨2, 0, C+3*K, E, D⟩ : Q) [fm]⊢* ⟨2, 0, C, E, D+K⟩ := by
  intro K
  induction K with
  | zero => intro C D E; rw [show C+3*0 = C from by ring, show D+0 = D from by ring]; finish
  | succ K ih =>
    intro C D E
    rw [show C+3*(K+1) = C+3*K+2+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih C (D+1) E)
    rw [show (D+1)+K = D+(K+1) from by ring]; finish

/-- Macro-step for `e ≡ 0 (mod 3)`: `(0,0,0,E+1,3m+3) ⊢⁺ (0,0,0,E+4,4m+5)`. -/
theorem macro0 : ∀ m E, (⟨0, 0, 0, E+1, 3*m+3⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, E+4, 4*m+5⟩ := by
  intro m E
  apply stepStar_stepPlus_stepPlus (phaseA (3*m+3) 0 (E+1))
  rw [show (0:ℕ)+2*(3*m+3) = 2*(3*m+3) from by ring]
  step fm; step fm
  apply stepStar_trans (phaseC (3*m+3) 0 1 E)
  rw [show 0+(3*m+3) = 0+3*(m+1) from by ring, show 1+(3*m+3) = 3*m+4 from by ring]
  apply stepStar_trans (phaseD (m+1) 0 (3*m+4) E)
  rw [show (3*m+4)+(m+1) = 4*m+5 from by ring]
  step fm; step fm
  finish

/-- Macro-step for `e ≡ 1 (mod 3)`: `(0,0,0,E+1,3m+1) ⊢⁺ (0,0,0,E+2,4m+2)`. -/
theorem macro1 : ∀ m E, (⟨0, 0, 0, E+1, 3*m+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, E+2, 4*m+2⟩ := by
  intro m E
  apply stepStar_stepPlus_stepPlus (phaseA (3*m+1) 0 (E+1))
  rw [show (0:ℕ)+2*(3*m+1) = 2*(3*m+1) from by ring]
  step fm; step fm
  apply stepStar_trans (phaseC (3*m+1) 0 1 E)
  rw [show 0+(3*m+1) = 1+3*m from by ring, show 1+(3*m+1) = 3*m+2 from by ring]
  apply stepStar_trans (phaseD m 1 (3*m+2) E)
  rw [show (3*m+2)+m = 4*m+2 from by ring]
  step fm; step fm
  finish

/-- Macro-step for `e ≡ 2 (mod 3)`: `(0,0,0,E+1,3m+2) ⊢⁺ (0,0,0,E,4m+3)`. -/
theorem macro2 : ∀ m E, (⟨0, 0, 0, E+1, 3*m+2⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, E, 4*m+3⟩ := by
  intro m E
  apply stepStar_stepPlus_stepPlus (phaseA (3*m+2) 0 (E+1))
  rw [show (0:ℕ)+2*(3*m+2) = 2*(3*m+2) from by ring]
  step fm; step fm
  apply stepStar_trans (phaseC (3*m+2) 0 1 E)
  rw [show 0+(3*m+2) = 2+3*m from by ring, show 1+(3*m+2) = 3*m+3 from by ring]
  apply stepStar_trans (phaseD m 2 (3*m+3) E)
  rw [show (3*m+3)+m = 4*m+3 from by ring]
  step fm; step fm
  finish

end Sz23_694_unofficial_361
