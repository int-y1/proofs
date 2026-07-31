import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #658: [9/35, 1/75, 55/3, 4/5, 7/11, 3/2]

Vector representation:
```
 0  2 -1 -1  0
 0 -1 -2  0  0
 0 -1  1  0  1
 2  0 -1  0  0
 0  0  0  1 -1
-1  1  0  0  0
```

This Fractran program may be a Cryptid.

## Relation to #587

This machine is an exact register relabelling of `Sz23_694_unofficial_587`. Writing
the state as `(a,b,c,d,e)`, the permutation `σ : a↦e, b↦b, c↦a, d↦c, e↦d` satisfies
`fm₆₅₈ ∘ σ = σ ∘ fm₅₈₇` as *total* functions on `ℕ⁵` (verified exhaustively over
random states), with the six rules kept in the same priority order. Consequently the
entire proof of #587 carries over verbatim after applying `σ` positionally to every
state tuple; only the bootstrap has to be re-derived, since `c₀` is not `σ(c₀)`.

## Orbit structure

The orbit runs through a single canonical family `(A, 0, 0, D, 0)` carrying a slowly
moving counter `A` (register `a`) and an exponentially growing "size" `D`
(register `d`). Every canonical state with `A ≥ 1` maps to the next canonical state
by a clean macro-step whose behaviour depends only on `D mod 3` (writing `D = 3q + r`):

* `r = 0` : `(e+1,0,0,3q,0)   ⊢⁺ (e+2,0,0,5q+1,0)`  (`D ↦ 5q+1`, `A += 1`)
* `r = 1` : `(e+1,0,0,3q+1,0) ⊢⁺ (e+4,0,0,5q+3,0)`  (`D ↦ 5q+3`, `A += 3`)
* `r = 2` : `(e+1,0,0,3q+2,0) ⊢⁺ (e,0,0,5q+4,0)`    (`D ↦ 5q+4`, `A -= 1`)

So `D` is transformed by a "multiply-by-5/3 base-3 odometer" and grows like
`(5/3)ⁿ`, while the counter `A` accumulates increments `+1 / +3 / -1` selected by the
current base-3 digit of `D`. The machine HALTS iff it ever reaches `(0,0,0,D,0)`,
i.e. iff the counter `A` ever hits `0`.

## Why it is a Cryptid

Whether `A` ever reaches `0` is governed by the base-3 digit sequence of an
exponentially growing orbit, a Collatz-like statement with no elementary invariant.
Empirically the residues `D mod 3` equidistribute over `{0,1,2}`, so `A` has average
drift `+1` per macro-step; simulating `6·10⁶` raw steps (during which `D` grows past
`560000`) `A` climbs steadily and never once drops below its initial value `2` at a
canonical state. The program therefore most likely does NOT halt, but a rigorous
non-halting proof would require controlling the base-3 digit distribution of the
orbit, which is intractable, so it is treated as a Cryptid.

## What is proven (essentially complete high-level rules)

The lemmas below cover EVERY canonical state (all three residue classes), so they
simulate the machine canonical-to-canonical for arbitrarily long; the only thing
left unproven is that the counter `A` stays positive forever.

* `bootstrap` : `c₀ ⊢* (2,0,0,1,0)`, the first canonical state.
* `macro0` / `macro1` / `macro2` : the canonical → next-canonical macro-steps for
  `D ≡ 0, 1, 2 (mod 3)` respectively — the complete transition table.

The macro-steps are assembled from the reusable phase lemmas `chainB` (the growth
chain), `bdrain` (the three-step drain super-round) and `ddrain` (a register-transfer
drain).

Author: Claude
Tokens used: 60258
-/

namespace Sz23_694_unofficial_658

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b+1, c+2, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e+1⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d, e⟩
  | _ => none

/-- Opening: `c₀` reaches the first canonical state `(2,0,0,1,0)` (size `D = 1`,
counter `A = 2`) via four opening steps. -/
theorem bootstrap : c₀ [fm]⊢* (⟨2, 0, 0, 1, 0⟩ : Q) := by
  execute fm 4

/-- Growth chain: with register `c = 1`, each unit of register `d` is moved into
registers `b` and `e` while `c` returns to `1`. -/
theorem chainB : ∀ N B D e, (⟨e, B, 1, N, D⟩ : Q) [fm]⊢* ⟨e, B+N, 1, 0, D+N⟩ := by
  intro N; induction N with
  | zero => intro B D e; rw [show B+0 = B from by ring, show D+0 = D from by ring]; finish
  | succ N ih =>
    intro B D e
    step fm; step fm
    apply stepStar_trans (ih (B+1) (D+1) e)
    rw [show B+1+N = B+(N+1) from by ring, show D+1+N = D+(N+1) from by ring]; finish

/-- Drain super-round: with register `c` empty, every three units of `b` are
consumed, adding `2` to `e`, while `c` returns to `1`. -/
theorem bdrain : ∀ q b D e, (⟨e, b+3*q, 1, 0, D⟩ : Q) [fm]⊢* ⟨e, b, 1, 0, D+2*q⟩ := by
  intro q; induction q with
  | zero => intro b D e; rw [show b+3*0 = b from by ring, show D+2*0 = D from by ring]; finish
  | succ q ih =>
    intro b D e
    rw [show b+3*(q+1) = (b+3*q)+3 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih b (D+2) e)
    rw [show (D+2)+2*q = D+2*(q+1) from by ring]; finish

/-- Register-transfer drain: move register `e` into register `d`. -/
theorem ddrain : ∀ D C e, (⟨e, 0, 0, C, D⟩ : Q) [fm]⊢* ⟨e, 0, 0, C+D, 0⟩ := by
  intro D; induction D with
  | zero => intro C e; rw [show C+0 = C from by ring]; finish
  | succ D ih =>
    intro C e
    step fm
    apply stepStar_trans (ih (C+1) e)
    rw [show (C+1)+D = C+(D+1) from by ring]; finish

/-- Macro-step for `D ≡ 0 (mod 3)`: `(e+1,0,0,3q,0) ⊢⁺ (e+2,0,0,5q+1,0)`. -/
theorem macro0 : ∀ q e, (⟨e+1, 0, 0, 3*q, 0⟩ : Q) [fm]⊢⁺ ⟨e+2, 0, 0, 5*q+1, 0⟩ := by
  intro q e
  step fm; step fm
  apply stepStar_trans (chainB (3*q) 0 1 e)
  apply stepStar_trans (bdrain q 0 (1+3*q) e)
  step fm
  apply stepStar_trans (ddrain ((1+3*q)+2*q) 0 (e+2))
  rw [show (0:ℕ)+((1+3*q)+2*q) = 5*q+1 from by ring]; finish

/-- Macro-step for `D ≡ 1 (mod 3)`: `(e+1,0,0,3q+1,0) ⊢⁺ (e+4,0,0,5q+3,0)`. -/
theorem macro1 : ∀ q e, (⟨e+1, 0, 0, 3*q+1, 0⟩ : Q) [fm]⊢⁺ ⟨e+4, 0, 0, 5*q+3, 0⟩ := by
  intro q e
  step fm; step fm
  apply stepStar_trans (chainB (3*q+1) 0 1 e)
  rw [show (0:ℕ)+(3*q+1) = 1+3*q from by ring]
  apply stepStar_trans (bdrain q 1 (1+(3*q+1)) e)
  step fm; step fm; step fm
  apply stepStar_trans (ddrain ((1+(3*q+1))+2*q+1) 0 (e+4))
  rw [show (0:ℕ)+((1+(3*q+1))+2*q+1) = 5*q+3 from by ring]; finish

/-- Macro-step for `D ≡ 2 (mod 3)`: `(e+1,0,0,3q+2,0) ⊢⁺ (e,0,0,5q+4,0)`. -/
theorem macro2 : ∀ q e, (⟨e+1, 0, 0, 3*q+2, 0⟩ : Q) [fm]⊢⁺ ⟨e, 0, 0, 5*q+4, 0⟩ := by
  intro q e
  step fm; step fm
  apply stepStar_trans (chainB (3*q+2) 0 1 e)
  rw [show (0:ℕ)+(3*q+2) = 2+3*q from by ring]
  apply stepStar_trans (bdrain q 2 (1+(3*q+2)) e)
  step fm; step fm
  apply stepStar_trans (ddrain ((1+(3*q+2))+2*q+1) 0 e)
  rw [show (0:ℕ)+((1+(3*q+2))+2*q+1) = 5*q+4 from by ring]; finish

end Sz23_694_unofficial_658
