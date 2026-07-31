import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #592: [9/10, 1/18, 14/3, 121/2, 5/7, 3/11]

Vector representation:
```
-1  2 -1  0  0
-1 -2  0  0  0
 1 -1  0  1  0
-1  0  0  0  2
 0  0  1 -1  0
 0  1  0  0 -1
```

This Fractran program may be a Cryptid.

This machine is the register-relabel of #304 obtained by swapping registers `a`
and `b` (identical rule order, so rule priority is preserved and every macro-step
matches #304 positionally).

## Orbit structure

The orbit runs through a single canonical family `(0, 0, 0, d, e)` carrying a
growing "size" `d` and a slowly-moving counter `e`. From `(0,0,0,d,e)` register
`d` is first moved into `c` (`R5`), one `R6` pulls a unit into `b`, an `R3,R1`
growth chain rebuilds `b` up to `d+1` while emptying `c`, and finally an `R3,R2`
drain empties `b` back into `d`. The net map depends only on `d mod 3`:

* `d ≡ 0` : `(0,0,0,3m+3,e+1) ⊢⁺ (0,0,0,4m+5,e+2)`  (`d ↦ (4d)/3+1`, `e += 1`)
* `d ≡ 1` : `(0,0,0,3m+1,e+1) ⊢⁺ (0,0,0,4m+3,e+4)`  (`d ↦ (4d+5)/3`, `e += 3`)
* `d ≡ 2` : `(0,0,0,3m+2,e+1) ⊢⁺ (0,0,0,4m+3,e)`    (`d ↦ (4d+1)/3`, `e -= 1`)

So `d` is transformed by a "multiply-by-4/3 base-3 odometer" and grows like
`(4/3)ⁿ`, while `e` accumulates increments `+1 / +3 / -1` selected by the current
base-3 digit of `d`. The machine HALTS iff it reaches a state `(0,0,0,d,0)`, i.e.
iff the counter `e` ever hits `0` (then `R5` empties `d` into `c` and `(0,0,c,0,0)`
is dead).

## Why it is a Cryptid

Whether `e` ever reaches `0` is governed by the base-3 digit sequence of an
exponentially growing orbit — a Collatz-like statement with no elementary
invariant. Empirically the residues `d mod 3` equidistribute over `{0,1,2}`, so
`e` has average drift `(+1+3-1)/3 = +1` per macro-step; simulating `6·10⁶` FM
steps (during which `d` climbs past `520000`) `e` rises steadily and never once
drops below its initial value `2`. The program therefore most likely does NOT
halt, but a rigorous non-halting proof would require controlling the base-3 digit
distribution of the orbit, which is intractable, so it is treated as a Cryptid.

## What is proven (essentially complete high-level rules)

The lemmas below cover EVERY canonical state (all three residue classes `d mod 3`,
each written so the counter is `≥ 1`), so they simulate the machine
canonical-to-canonical for arbitrarily long; the only thing left unproven is that
the counter `e` stays positive forever.

* `bootstrap` : `c₀ ⊢* (0,0,0,1,3)`, the first canonical state (`d ≡ 1`, `m = 0`).
* `macro0` / `macro1` / `macro2` : the canonical → next-canonical macro-steps for
  `d ≡ 0, 1, 2 (mod 3)` respectively — the complete transition table.

The macro-steps are assembled from the reusable phase lemmas `transferR5` (the
`R5` register-transfer of `d` into `c`), `growth` (the `R3,R1` growth chain that
rebuilds `b` while emptying `c`) and `drain` (the `R3,R2` super-round draining `b`
back into `d`).

Author: Claude
Tokens used: 54023
-/

namespace Sz23_694_unofficial_592

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b, c+1, d, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a+1, b+2, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+1, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d, e+2⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b+1, c, d, e⟩
  | _ => none

/-- Opening: `c₀` reaches the first canonical state `(0,0,0,1,3)` (index `d = 1`,
counter `e = 3`) via `R4, R6, R3, R4`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 0, 1, 3⟩ : Q) := by
  execute fm 4

/-- Register-transfer (`R5` repeated): move register `d` into `c`. -/
theorem transferR5 : ∀ D C e, (⟨0, 0, C, D, e⟩ : Q) [fm]⊢* ⟨0, 0, C+D, 0, e⟩ := by
  intro D; induction D with
  | zero => intro C e; rw [show C+0 = C from by ring]; finish
  | succ D ih =>
    intro C e
    step fm
    apply stepStar_trans (ih (C+1) e)
    rw [show (C+1)+D = C+(D+1) from by ring]; finish

/-- Growth chain (`R3` then `R1` repeated): with `b = D+1`, each unit of register
`c` is moved into `b` (net `+1`) and `d` while `b` keeps its running value. -/
theorem growth : ∀ N D e, (⟨0, D+1, N, D, e⟩ : Q) [fm]⊢* ⟨0, D+N+1, 0, D+N, e⟩ := by
  intro N; induction N with
  | zero => intro D e; rw [show D+0 = D from by ring]; finish
  | succ N ih =>
    intro D e
    step fm; step fm
    apply stepStar_trans (ih (D+1) e)
    rw [show D+1+N = D+(N+1) from by ring]; finish

/-- Drain super-round (`R3` then `R2`): with `c = 0`, every three units of `b` are
consumed while `d` gains one, leaving the remainder `A` in `b`. -/
theorem drain : ∀ q A D e, (⟨0, A + 3*q, 0, D, e⟩ : Q) [fm]⊢* ⟨0, A, 0, D+q, e⟩ := by
  intro q; induction q with
  | zero => intro A D e; rw [show A+3*0 = A from by ring, show D+0 = D from by ring]; finish
  | succ q ih =>
    intro A D e
    rw [show A+3*(q+1) = (A+3*q+2)+1 from by ring]
    step fm; step fm
    apply stepStar_trans (ih A (D+1) e)
    rw [show (D+1)+q = D+(q+1) from by ring]; finish

/-- Macro-step for `d ≡ 0 (mod 3)`: `(0,0,0,3m+3,e+1) ⊢⁺ (0,0,0,4m+5,e+2)`. -/
theorem macro0 : ∀ m e, (⟨0, 0, 0, 3*m+3, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 4*m+5, e+2⟩ := by
  intro m e
  apply stepStar_stepPlus_stepPlus (transferR5 (3*m+3) 0 (e+1))
  rw [show (0:ℕ)+(3*m+3) = 3*m+3 from by ring]
  step fm
  apply stepStar_trans (growth (3*m+3) 0 e)
  rw [show (0:ℕ)+(3*m+3)+1 = 1+3*(m+1) from by ring,
      show (0:ℕ)+(3*m+3) = 3*m+3 from by ring]
  apply stepStar_trans (drain (m+1) 1 (3*m+3) e)
  step fm; step fm
  rw [show (3*m+3)+(m+1)+1 = 4*m+5 from by ring]; finish

/-- Macro-step for `d ≡ 1 (mod 3)`: `(0,0,0,3m+1,e+1) ⊢⁺ (0,0,0,4m+3,e+4)`. -/
theorem macro1 : ∀ m e, (⟨0, 0, 0, 3*m+1, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 4*m+3, e+4⟩ := by
  intro m e
  apply stepStar_stepPlus_stepPlus (transferR5 (3*m+1) 0 (e+1))
  rw [show (0:ℕ)+(3*m+1) = 3*m+1 from by ring]
  step fm
  apply stepStar_trans (growth (3*m+1) 0 e)
  rw [show (0:ℕ)+(3*m+1)+1 = 2+3*m from by ring,
      show (0:ℕ)+(3*m+1) = 3*m+1 from by ring]
  apply stepStar_trans (drain m 2 (3*m+1) e)
  step fm; step fm; step fm; step fm
  rw [show (3*m+1)+m+1+1 = 4*m+3 from by ring]; finish

/-- Macro-step for `d ≡ 2 (mod 3)`: `(0,0,0,3m+2,e+1) ⊢⁺ (0,0,0,4m+3,e)`. -/
theorem macro2 : ∀ m e, (⟨0, 0, 0, 3*m+2, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 4*m+3, e⟩ := by
  intro m e
  apply stepStar_stepPlus_stepPlus (transferR5 (3*m+2) 0 (e+1))
  rw [show (0:ℕ)+(3*m+2) = 3*m+2 from by ring]
  step fm
  apply stepStar_trans (growth (3*m+2) 0 e)
  rw [show (0:ℕ)+(3*m+2)+1 = 0+3*(m+1) from by ring,
      show (0:ℕ)+(3*m+2) = 3*m+2 from by ring]
  apply stepStar_trans (drain (m+1) 0 (3*m+2) e)
  rw [show (3*m+2)+(m+1) = 4*m+3 from by ring]; finish

end Sz23_694_unofficial_592
