import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #157: [14/15, 1/18, 63/2, 11/3, 5/7, 2/11]

Vector representation:
```
 1 -1 -1  1  0
-1 -2  0  0  0
-1  2  0  1  0
 0 -1  0  0  1
 0  0  1 -1  0
 1  0  0  0 -1
```

This Fractran program may be a Cryptid.

## Orbit structure

The orbit runs through a single canonical family `(0, 0, 0, D, e)` carrying an
exponentially growing "size" register `D` and a slowly-moving counter `e`. Every
canonical state with `e ≥ 1` maps to the next canonical state by a clean
macro-step whose behaviour depends only on `D mod 4` (writing `D = 4k + r`):

* `r = 0` : `(0,0,0,4k,  e+1) ⊢⁺ (0,0,0,7k+1, e+2)`  (`D ↦ (7D+4)/4`, `e += 1`)
* `r = 1` : `(0,0,0,4k+1,e+1) ⊢⁺ (0,0,0,7k+3, e+3)`  (`D ↦ (7D+5)/4`, `e += 2`)
* `r = 2` : `(0,0,0,4k+2,e+1) ⊢⁺ (0,0,0,7k+4, e)`    (`D ↦ (7D+2)/4`, `e -= 1`)
* `r = 3` : `(0,0,0,4k+3,e+1) ⊢⁺ (0,0,0,7k+6, e+1)`  (`D ↦ (7D+3)/4`, `e += 0`)

So `D` is transformed by a "multiply-by-7/4 base-4 odometer" and grows like
`(7/4)ⁿ`, while `e` accumulates increments `+1 / +2 / -1 / 0` selected by the
current base-4 digit of `D`. The machine HALTS iff it ever reaches
`(0,0,0,0,0)`, i.e. iff the counter `e` (which is decremented by the `r = 2` rule)
ever hits `0`.

## Why it is a Cryptid

Whether `e` ever reaches `0` is governed by the base-4 digit sequence of an
exponentially growing orbit, a Collatz-like statement with no elementary
invariant. Empirically the residues `D mod 4` equidistribute, so `e` has average
drift `+1/2` per macro-step; simulating `10⁶` macro-steps (during which `D` grows
past `240000` digits) `e` climbs steadily to about `5·10⁵` and never once drops
below its initial value `2`. The program therefore most likely does NOT halt, but
a rigorous non-halting proof would require controlling the base-4 digit
distribution of the orbit, which is intractable, so it is treated as a Cryptid.

## What is proven (essentially complete high-level rules)

The lemmas below cover EVERY canonical state (all four residue classes), so they
simulate the machine canonical-to-canonical for arbitrarily long; the only thing
left unproven is that the counter `e` stays positive forever.

* `bootstrap` : `c₀ ⊢* (0,0,0,1,2)`, the first canonical state (`D = 1`, `e = 2`).
* `macro0` / `macro1` / `macro2` / `macro3` : the canonical → next-canonical
  macro-steps for `D ≡ 0, 1, 2, 3 (mod 4)` respectively — the complete transition
  table (each written with counter `e+1 ≥ 1`).

The macro-steps are assembled from the reusable phase lemmas `dtoc` (the `R5`
register-transfer `d → c`), `chainC` (the `R3,R1,R1` growth super-round consuming
two units of `c`) and the four tails `tailE0`/`tailE1`/`tailO0`/`tailO1` (the
`R3,R2` drains of register `a`, selected by the parities of `a` and `b`).

Author: Claude Opus 4.8
Tokens used: 135479
-/

namespace Sz23_694_unofficial_157

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+1, b, c, d+1, e⟩
  | ⟨a+1, b+2, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+2, c, d+1, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a+1, b, c, d, e⟩
  | _ => none

/-- Opening: `c₀` reaches the first canonical state `(0,0,0,1,2)` via `R3,R4,R4`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 0, 1, 2⟩ : Q) := by
  execute fm 3

/-- Register-transfer (`R5` repeated): move register `d` into `c`. -/
theorem dtoc : ∀ D C e, (⟨0, 0, C, D, e⟩ : Q) [fm]⊢* ⟨0, 0, C+D, 0, e⟩ := by
  intro D
  induction D with
  | zero => intro C e; rw [show C+0 = C from by ring]; finish
  | succ D ih =>
    intro C e
    step fm
    apply stepStar_trans (ih (C+1) e)
    rw [show C+1+D = C+(D+1) from by ring]; finish

/-- Growth super-round (`R3,R1,R1`): with `a ≥ 1` and `b = 0`, every two units of
`c` are consumed, adding `1` to `a` and `3` to `d`; the residue `cc` is untouched. -/
theorem chainC : ∀ k A d f cc,
    (⟨A+1, 0, 2*k+cc, d, f⟩ : Q) [fm]⊢* ⟨A+1+k, 0, cc, d+3*k, f⟩ := by
  intro k
  induction k with
  | zero => intro A d f cc; rw [show 2*0+cc = cc from by ring]; finish
  | succ k ih =>
    intro A d f cc
    rw [show 2*(k+1)+cc = 2*k+cc+1+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (A+1) (d+3) f cc)
    rw [show A+1+1+k = A+1+(k+1) from by ring, show d+3+3*k = d+3*(k+1) from by ring]
    finish

/-- Tail drain, `a` even and `b = 0` (`R3,R2` pairs empty `a`). -/
theorem tailE0 : ∀ n d f, (⟨2*n, 0, 0, d, f⟩ : Q) [fm]⊢* ⟨0, 0, 0, d+n, f⟩ := by
  intro n
  induction n with
  | zero => intro d f; rw [show d+0 = d from by ring]; finish
  | succ n ih =>
    intro d f
    rw [show 2*(n+1) = 2*n+1+1 from by ring]
    step fm; step fm
    apply stepStar_trans (ih (d+1) f)
    rw [show d+1+n = d+(n+1) from by ring]; finish

/-- Tail drain, `a` odd and `b = 0` (`R3,R2` pairs then `R3,R4,R4`). -/
theorem tailE1 : ∀ n d f, (⟨2*n+1, 0, 0, d, f⟩ : Q) [fm]⊢* ⟨0, 0, 0, d+n+1, f+2⟩ := by
  intro n
  induction n with
  | zero =>
    intro d f
    step fm; step fm; step fm
    rw [show d+0+1 = d+1 from by ring]; finish
  | succ n ih =>
    intro d f
    rw [show 2*(n+1)+1 = 2*n+1+1+1 from by ring]
    step fm; step fm
    apply stepStar_trans (ih (d+1) f)
    rw [show d+1+n+1 = d+(n+1)+1 from by ring]; finish

/-- Tail drain, `a` even and `b = 1` (`R3,R2` pairs then `R4`). -/
theorem tailO0 : ∀ n d f, (⟨2*n, 1, 0, d, f⟩ : Q) [fm]⊢* ⟨0, 0, 0, d+n, f+1⟩ := by
  intro n
  induction n with
  | zero => intro d f; step fm; rw [show d+0 = d from by ring]; finish
  | succ n ih =>
    intro d f
    rw [show 2*(n+1) = 2*n+1+1 from by ring]
    step fm; step fm
    apply stepStar_trans (ih (d+1) f)
    rw [show d+1+n = d+(n+1) from by ring]; finish

/-- Tail drain, `a` odd and `b = 1` (`R3,R2` pairs then `R3,R4,R4,R4`). -/
theorem tailO1 : ∀ n d f, (⟨2*n+1, 1, 0, d, f⟩ : Q) [fm]⊢* ⟨0, 0, 0, d+n+1, f+3⟩ := by
  intro n
  induction n with
  | zero =>
    intro d f
    step fm; step fm; step fm; step fm
    rw [show d+0+1 = d+1 from by ring]; finish
  | succ n ih =>
    intro d f
    rw [show 2*(n+1)+1 = 2*n+1+1+1 from by ring]
    step fm; step fm
    apply stepStar_trans (ih (d+1) f)
    rw [show d+1+n+1 = d+(n+1)+1 from by ring]; finish

/-- Macro-step for `D ≡ 0 (mod 4)`: `(0,0,0,4k,e+1) ⊢⁺ (0,0,0,7k+1,e+2)`. -/
theorem macro0 : ∀ k e, (⟨0, 0, 0, 4*k, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 7*k+1, e+2⟩ := by
  intro k e
  apply stepStar_stepPlus_stepPlus (dtoc (4*k) 0 (e+1))
  rw [show (0:ℕ)+4*k = 2*(2*k) from by ring]
  step fm
  apply stepStar_trans (chainC (2*k) 0 0 e 0)
  rw [show (0:ℕ)+1+2*k = 2*k+1 from by ring, show (0:ℕ)+3*(2*k) = 6*k from by ring]
  apply stepStar_trans (tailE1 k (6*k) e)
  rw [show 6*k+k+1 = 7*k+1 from by ring]; finish

/-- Macro-step for `D ≡ 1 (mod 4)`: `(0,0,0,4k+1,e+1) ⊢⁺ (0,0,0,7k+3,e+3)`. -/
theorem macro1 : ∀ k e, (⟨0, 0, 0, 4*k+1, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 7*k+3, e+3⟩ := by
  intro k e
  apply stepStar_stepPlus_stepPlus (dtoc (4*k+1) 0 (e+1))
  rw [show (0:ℕ)+(4*k+1) = 2*(2*k)+1 from by ring]
  step fm
  apply stepStar_trans (chainC (2*k) 0 0 e 1)
  rw [show (0:ℕ)+1+2*k = 2*k+1 from by ring, show (0:ℕ)+3*(2*k) = 6*k from by ring]
  step fm; step fm
  apply stepStar_trans (tailO1 k (6*k+2) e)
  rw [show 6*k+2+k+1 = 7*k+3 from by ring]; finish

/-- Macro-step for `D ≡ 2 (mod 4)`: `(0,0,0,4k+2,e+1) ⊢⁺ (0,0,0,7k+4,e)`.
This is the halt-boundary rule: the counter drops from `e+1` to `e`. -/
theorem macro2 : ∀ k e, (⟨0, 0, 0, 4*k+2, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 7*k+4, e⟩ := by
  intro k e
  apply stepStar_stepPlus_stepPlus (dtoc (4*k+2) 0 (e+1))
  rw [show (0:ℕ)+(4*k+2) = 2*(2*k+1) from by ring]
  step fm
  apply stepStar_trans (chainC (2*k+1) 0 0 e 0)
  rw [show (0:ℕ)+1+(2*k+1) = 2*(k+1) from by ring, show (0:ℕ)+3*(2*k+1) = 6*k+3 from by ring]
  apply stepStar_trans (tailE0 (k+1) (6*k+3) e)
  rw [show 6*k+3+(k+1) = 7*k+4 from by ring]; finish

/-- Macro-step for `D ≡ 3 (mod 4)`: `(0,0,0,4k+3,e+1) ⊢⁺ (0,0,0,7k+6,e+1)`. -/
theorem macro3 : ∀ k e, (⟨0, 0, 0, 4*k+3, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 7*k+6, e+1⟩ := by
  intro k e
  apply stepStar_stepPlus_stepPlus (dtoc (4*k+3) 0 (e+1))
  rw [show (0:ℕ)+(4*k+3) = 2*(2*k+1)+1 from by ring]
  step fm
  apply stepStar_trans (chainC (2*k+1) 0 0 e 1)
  rw [show (0:ℕ)+1+(2*k+1) = 2*k+1+1 from by ring, show (0:ℕ)+3*(2*k+1) = 6*k+3 from by ring]
  step fm; step fm
  rw [show 2*k+1+1 = 2*(k+1) from by ring]
  apply stepStar_trans (tailO0 (k+1) (6*k+5) e)
  rw [show 6*k+5+(k+1) = 7*k+6 from by ring]; finish

end Sz23_694_unofficial_157
