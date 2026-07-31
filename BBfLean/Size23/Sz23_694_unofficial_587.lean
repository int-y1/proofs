import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #587: [9/10, 1/12, 14/3, 121/2, 5/7, 3/11]

Vector representation:
```
-1  2 -1  0  0
-2 -1  0  0  0
 1 -1  0  1  0
-1  0  0  0  2
 0  0  1 -1  0
 0  1  0  0 -1
```

This Fractran program may be a Cryptid.

## Relation to #10

This machine has exactly the same six rules as `Sz23_694_unofficial_10`, but with
the first two fractions swapped (`9/10` and `1/12`), i.e. the relative priority of
the `R1` rule (`⟨a+1,b,c+1,d,e⟩`, needs `a ≥ 1 ∧ c ≥ 1`) and the `R2` rule
(`⟨a+2,b+1,c,d,e⟩`, needs `a ≥ 2 ∧ b ≥ 1`) is reversed. These two rules only
disagree on a state that satisfies BOTH guards simultaneously, i.e.
`a ≥ 2 ∧ b ≥ 1 ∧ c ≥ 1`. Simulating the orbit for over `6·10⁶` raw steps, that
overlapping state is NEVER reached (register `a` stays `≤ 2`, and whenever `a = 2`
either `b = 0` or `c = 0`). Consequently this machine behaves identically to #10 on
its entire reachable orbit, and the phase lemmas below traverse the exact same
states, so the whole proof carries over verbatim.

## Orbit structure

The orbit runs through a single canonical family `(0, 0, c, 0, e)` carrying an
exponentially growing "size" `c` and a slowly-moving counter `e`. Every canonical
state with `e ≥ 1` maps to the next canonical state by a clean macro-step whose
behaviour depends only on `c mod 3` (writing `c = 3q + r`):

* `r = 0` : `(0,0,3q,0,e+1)   ⊢⁺ (0,0,5q+1,0,e+2)`  (`c ↦ 5q+1`, `e += 1`)
* `r = 1` : `(0,0,3q+1,0,e+1) ⊢⁺ (0,0,5q+3,0,e+4)`  (`c ↦ 5q+3`, `e += 3`)
* `r = 2` : `(0,0,3q+2,0,e+1) ⊢⁺ (0,0,5q+4,0,e)`    (`c ↦ 5q+4`, `e -= 1`)

So `c` is transformed by a "multiply-by-5/3 base-3 odometer" and grows like
`(5/3)ⁿ`, while `e` accumulates increments `+1 / +3 / -1` selected by the current
base-3 digit of `c`. The machine HALTS iff it ever reaches `(0,0,c,0,0)`, i.e. iff
the counter `e` ever hits `0`.

## Why it is a Cryptid

Whether `e` ever reaches `0` is governed by the base-3 digit sequence of an
exponentially growing orbit, a Collatz-like statement with no elementary
invariant. Empirically the residues `c mod 3` equidistribute over `{0,1,2}`, so
`e` has average drift `+1` per macro-step; simulating `6·10⁶` raw steps (during
which `c` grows past `350000`) `e` climbs steadily and never once drops below its
initial value `2` at a canonical state. The program therefore most likely does
NOT halt, but a rigorous non-halting proof would require controlling the base-3
digit distribution of the orbit, which is intractable, so it is treated as a
Cryptid.

## What is proven (essentially complete high-level rules)

The lemmas below cover EVERY canonical state (all three residue classes), so they
simulate the machine canonical-to-canonical for arbitrarily long; the only thing
left unproven is that the counter `e` stays positive forever.

* `bootstrap` : `c₀ ⊢* (0,0,0,0,2)`, the first canonical state.
* `macro0` / `macro1` / `macro2` : the canonical → next-canonical macro-steps for
  `c ≡ 0, 1, 2 (mod 3)` respectively — the complete transition table.

The macro-steps are assembled from the reusable phase lemmas `chainB` (the
`R1,R3` growth chain), `bdrain` (the `R3,R2,R3` three-step drain super-round) and
`ddrain` (the `R5` register-transfer drain).

Author: Claude
Tokens used: 54889
-/

namespace Sz23_694_unofficial_587

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b, c+1, d, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a+2, b+1, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+1, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d, e+2⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b+1, c, d, e⟩
  | _ => none

/-- Opening: `c₀` reaches the first canonical state `(0,0,0,0,2)` (index `c = 0`,
counter `e = 2`) via a single `R4`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 0, 0, 2⟩ : Q) := by
  execute fm 1

/-- Growth chain (`R1` then `R3` repeated): with `a = 1`, each unit of register
`c` is moved into `b` and `d` while `a` returns to `1`. -/
theorem chainB : ∀ N B D e, (⟨1, B, N, D, e⟩ : Q) [fm]⊢* ⟨1, B+N, 0, D+N, e⟩ := by
  intro N; induction N with
  | zero => intro B D e; rw [show B+0 = B from by ring, show D+0 = D from by ring]; finish
  | succ N ih =>
    intro B D e
    step fm; step fm
    apply stepStar_trans (ih (B+1) (D+1) e)
    rw [show B+1+N = B+(N+1) from by ring, show D+1+N = D+(N+1) from by ring]; finish

/-- Drain super-round (`R3`, `R2`, `R3`): with the `c` register empty, every three
units of `b` are consumed, adding `2` to `d`, while `a` returns to `1`. -/
theorem bdrain : ∀ q b D e, (⟨1, b+3*q, 0, D, e⟩ : Q) [fm]⊢* ⟨1, b, 0, D+2*q, e⟩ := by
  intro q; induction q with
  | zero => intro b D e; rw [show b+3*0 = b from by ring, show D+2*0 = D from by ring]; finish
  | succ q ih =>
    intro b D e
    rw [show b+3*(q+1) = (b+3*q)+3 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih b (D+2) e)
    rw [show (D+2)+2*q = D+2*(q+1) from by ring]; finish

/-- Register-transfer drain (`R5` repeated): move register `d` into `c`. -/
theorem ddrain : ∀ D C e, (⟨0, 0, C, D, e⟩ : Q) [fm]⊢* ⟨0, 0, C+D, 0, e⟩ := by
  intro D; induction D with
  | zero => intro C e; rw [show C+0 = C from by ring]; finish
  | succ D ih =>
    intro C e
    step fm
    apply stepStar_trans (ih (C+1) e)
    rw [show (C+1)+D = C+(D+1) from by ring]; finish

/-- Macro-step for `c ≡ 0 (mod 3)`: `(0,0,3q,0,e+1) ⊢⁺ (0,0,5q+1,0,e+2)`. -/
theorem macro0 : ∀ q e, (⟨0, 0, 3*q, 0, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 5*q+1, 0, e+2⟩ := by
  intro q e
  step fm; step fm
  apply stepStar_trans (chainB (3*q) 0 1 e)
  apply stepStar_trans (bdrain q 0 (1+3*q) e)
  step fm
  apply stepStar_trans (ddrain ((1+3*q)+2*q) 0 (e+2))
  rw [show (0:ℕ)+((1+3*q)+2*q) = 5*q+1 from by ring]; finish

/-- Macro-step for `c ≡ 1 (mod 3)`: `(0,0,3q+1,0,e+1) ⊢⁺ (0,0,5q+3,0,e+4)`. -/
theorem macro1 : ∀ q e, (⟨0, 0, 3*q+1, 0, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 5*q+3, 0, e+4⟩ := by
  intro q e
  step fm; step fm
  apply stepStar_trans (chainB (3*q+1) 0 1 e)
  rw [show (0:ℕ)+(3*q+1) = 1+3*q from by ring]
  apply stepStar_trans (bdrain q 1 (1+(3*q+1)) e)
  step fm; step fm; step fm
  apply stepStar_trans (ddrain ((1+(3*q+1))+2*q+1) 0 (e+4))
  rw [show (0:ℕ)+((1+(3*q+1))+2*q+1) = 5*q+3 from by ring]; finish

/-- Macro-step for `c ≡ 2 (mod 3)`: `(0,0,3q+2,0,e+1) ⊢⁺ (0,0,5q+4,0,e)`. -/
theorem macro2 : ∀ q e, (⟨0, 0, 3*q+2, 0, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 5*q+4, 0, e⟩ := by
  intro q e
  step fm; step fm
  apply stepStar_trans (chainB (3*q+2) 0 1 e)
  rw [show (0:ℕ)+(3*q+2) = 2+3*q from by ring]
  apply stepStar_trans (bdrain q 2 (1+(3*q+2)) e)
  step fm; step fm
  apply stepStar_trans (ddrain ((1+(3*q+2))+2*q+1) 0 e)
  rw [show (0:ℕ)+((1+(3*q+2))+2*q+1) = 5*q+4 from by ring]; finish

end Sz23_694_unofficial_587
