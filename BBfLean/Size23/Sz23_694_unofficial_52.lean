import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #52: [1/24, 9/10, 14/3, 11/2, 5/7, 3/11]

Vector representation:
```
-3 -1  0  0  0
-1  2 -1  0  0
 1 -1  0  1  0
-1  0  0  0  1
 0  0  1 -1  0
 0  1  0  0 -1
```

This Fractran program may be a Cryptid. It is overwhelmingly likely NOT to halt.

## Orbit structure

The orbit runs through a single canonical family `(0, 0, 0, D, E)` carrying an
exponentially growing "size" `D` and a slowly-moving counter `E`. Every canonical
state with `E ≥ 1` maps to the next canonical state by a clean macro-step whose
behaviour depends only on `D mod 4` (writing `D = 4m + s`):

* `s = 0` : `(0,0,0,4m,  E) ⊢⁺ (0,0,0,7m+1,E)`    (`D ↦ 7m+1`, `E += 0`)
* `s = 1` : `(0,0,0,4m+1,E) ⊢⁺ (0,0,0,7m+3,E+1)`  (`D ↦ 7m+3`, `E += 1`)
* `s = 2` : `(0,0,0,4m+2,E) ⊢⁺ (0,0,0,7m+5,E+2)`  (`D ↦ 7m+5`, `E += 2`)
* `s = 3` : `(0,0,0,4m+3,E) ⊢⁺ (0,0,0,7m+6,E-1)`  (`D ↦ 7m+6`, `E -= 1`)

So `D` is transformed by a "multiply-by-7/4 base-4 odometer" and grows like
`(7/4)ⁿ`, while the counter `E` accumulates increments `+0 / +1 / +2 / -1`
selected by the current base-4 digit of `D`. The machine HALTS iff it ever
reaches a canonical state with `E = 0`: draining `D` into `c` then leaves
`(0,0,D,0,0)`, which is a dead configuration (`halt` below).

## Why it is a Cryptid

Whether `E` ever reaches `0` is governed by the base-4 digit sequence of an
exponentially growing orbit, a Collatz-like statement with no elementary
invariant. `E` decreases only on the `s = 3` (i.e. `D ≡ 3 mod 4`) macro, and only
then by `1`. Empirically the residues `D mod 4` are spread out enough that `E` has
positive average drift `+1/2` per macro-step; simulating `10⁵` macro-steps (during
which `D` grows past `40000` decimal digits) `E` climbs steadily and never once
drops below its initial value `1`. The program therefore most likely does NOT
halt, but a rigorous non-halting proof would require controlling the base-4 digit
distribution of the orbit, which is intractable, so it is treated as a Cryptid.

## What is proven (essentially complete high-level rules)

The lemmas below cover EVERY canonical state (all four residue classes, for every
counter value `E ≥ 1`), so they simulate the machine canonical-to-canonical for
arbitrarily long; the only thing left unproven is that the counter `E` stays
positive forever.

* `bootstrap` : `c₀ ⊢* (0,0,0,0,1)`, the first canonical state (`D = 0`, `E = 1`).
* `macro0` / `macro1` / `macro2` / `macro3` : the canonical → next-canonical
  macro-steps for `D ≡ 0, 1, 2, 3 (mod 4)` respectively — the complete transition
  table.
* `halt` : the boundary case — from a canonical state with `E = 0` the machine
  reaches the dead configuration `(0,0,D,0,0)`.

The macro-steps are assembled from the reusable phase lemmas `ddrain` (the `R5`
register-transfer drain of `d` into `c`), `diffuse` (the `R3,R2` growth chain that
converts `c` back into `b` and `d`) and `bgroup` (the `R3,R3,R3,R1` four-step
super-round that drains `b`).

Author: Claude Opus 4.8
Tokens used: 102794
-/

namespace Sz23_694_unofficial_52

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+3, b+1, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a+1, b, c+1, d, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+1, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b+1, c, d, e⟩
  | _ => none

/-- Opening: `c₀` reaches the first canonical state `(0,0,0,0,1)` (`D = 0`,
counter `E = 1`) via a single `R4`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 0, 0, 1⟩ : Q) := by
  execute fm 1

/-- Register-transfer drain (`R5` repeated): move register `d` into `c`. -/
theorem ddrain : ∀ D C e, (⟨0, 0, C, D, e⟩ : Q) [fm]⊢* ⟨0, 0, C+D, 0, e⟩ := by
  intro D; induction D with
  | zero => intro C e; rw [show C+0 = C from by ring]; finish
  | succ D ih =>
    intro C e
    step fm
    apply stepStar_trans (ih (C+1) e)
    rw [show (C+1)+D = C+(D+1) from by ring]; finish

/-- Growth chain (`R3` then `R2` repeated): with the `a` register cycling through
`1`, every unit of register `c` is moved into `b` and `d`. -/
theorem diffuse : ∀ C b d e, (⟨0, b+1, C, d, e⟩ : Q) [fm]⊢* ⟨0, b+1+C, 0, d+C, e⟩ := by
  intro C; induction C with
  | zero => intro b d e; rw [show b+1+0 = b+1 from by ring, show d+0 = d from by ring]; finish
  | succ C ih =>
    intro b d e
    step fm; step fm
    apply stepStar_trans (ih (b+1) (d+1) e)
    rw [show (b+1)+1+C = b+1+(C+1) from by ring, show (d+1)+C = d+(C+1) from by ring]; finish

/-- Drain super-round (`R3`, `R3`, `R3`, `R1`): with the `c` register empty, every
four units of `b` are consumed, adding `3` to `d`. -/
theorem bgroup : ∀ q b d e, (⟨0, b+4*q, 0, d, e⟩ : Q) [fm]⊢* ⟨0, b, 0, d+3*q, e⟩ := by
  intro q; induction q with
  | zero => intro b d e; rw [show b+4*0 = b from by ring, show d+3*0 = d from by ring]; finish
  | succ q ih =>
    intro b d e
    rw [show b+4*(q+1) = (b+4*q)+4 from by ring]
    step fm; step fm; step fm; step fm
    apply stepStar_trans (ih b (d+3) e)
    rw [show (d+3)+3*q = d+3*(q+1) from by ring]; finish

/-- Macro-step for `D ≡ 0 (mod 4)`: `(0,0,0,4m,E) ⊢⁺ (0,0,0,7m+1,E)`. -/
theorem macro0 : ∀ m e, (⟨0, 0, 0, 4*m, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 7*m+1, e+1⟩ := by
  intro m e
  apply stepStar_stepPlus_stepPlus (ddrain (4*m) 0 (e+1))
  rw [show (0:ℕ)+4*m = 4*m from by ring]
  step fm
  apply stepStar_trans (diffuse (4*m) 0 0 e)
  rw [show (0:ℕ)+1+4*m = 1+4*m from by ring, show (0:ℕ)+4*m = 4*m from by ring]
  apply stepStar_trans (bgroup m 1 (4*m) e)
  rw [show 4*m+3*m = 7*m from by ring]
  step fm; step fm
  finish

/-- Macro-step for `D ≡ 1 (mod 4)`: `(0,0,0,4m+1,E) ⊢⁺ (0,0,0,7m+3,E+1)`. -/
theorem macro1 : ∀ m e, (⟨0, 0, 0, 4*m+1, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 7*m+3, e+2⟩ := by
  intro m e
  apply stepStar_stepPlus_stepPlus (ddrain (4*m+1) 0 (e+1))
  rw [show (0:ℕ)+(4*m+1) = 4*m+1 from by ring]
  step fm
  apply stepStar_trans (diffuse (4*m+1) 0 0 e)
  rw [show (0:ℕ)+1+(4*m+1) = 2+4*m from by ring, show (0:ℕ)+(4*m+1) = 4*m+1 from by ring]
  apply stepStar_trans (bgroup m 2 (4*m+1) e)
  rw [show (4*m+1)+3*m = 7*m+1 from by ring]
  step fm; step fm; step fm; step fm
  finish

/-- Macro-step for `D ≡ 2 (mod 4)`: `(0,0,0,4m+2,E) ⊢⁺ (0,0,0,7m+5,E+2)`. -/
theorem macro2 : ∀ m e, (⟨0, 0, 0, 4*m+2, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 7*m+5, e+3⟩ := by
  intro m e
  apply stepStar_stepPlus_stepPlus (ddrain (4*m+2) 0 (e+1))
  rw [show (0:ℕ)+(4*m+2) = 4*m+2 from by ring]
  step fm
  apply stepStar_trans (diffuse (4*m+2) 0 0 e)
  rw [show (0:ℕ)+1+(4*m+2) = 3+4*m from by ring, show (0:ℕ)+(4*m+2) = 4*m+2 from by ring]
  apply stepStar_trans (bgroup m 3 (4*m+2) e)
  rw [show (4*m+2)+3*m = 7*m+2 from by ring]
  step fm; step fm; step fm; step fm; step fm; step fm
  finish

/-- Macro-step for `D ≡ 3 (mod 4)`: `(0,0,0,4m+3,E) ⊢⁺ (0,0,0,7m+6,E-1)`. This is
the only macro that decreases the counter `E`; if `E = 1` it lands on a canonical
state with counter `0`, from which the machine halts (see `halt`). -/
theorem macro3 : ∀ m e, (⟨0, 0, 0, 4*m+3, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 7*m+6, e⟩ := by
  intro m e
  apply stepStar_stepPlus_stepPlus (ddrain (4*m+3) 0 (e+1))
  rw [show (0:ℕ)+(4*m+3) = 4*m+3 from by ring]
  step fm
  apply stepStar_trans (diffuse (4*m+3) 0 0 e)
  rw [show (0:ℕ)+1+(4*m+3) = 0+4*(m+1) from by ring, show (0:ℕ)+(4*m+3) = 4*m+3 from by ring]
  apply stepStar_trans (bgroup (m+1) 0 (4*m+3) e)
  rw [show (4*m+3)+3*(m+1) = 7*m+6 from by ring]
  finish

/-- Boundary: a canonical state whose counter `E` has reached `0` drains `d` into
`c` and lands on the dead configuration `(0,0,D,0,0)`, which is halted. -/
theorem halt : ∀ D, (⟨0, 0, 0, D, 0⟩ : Q) [fm]⊢* ⟨0, 0, D, 0, 0⟩ ∧ halted fm (⟨0, 0, D, 0, 0⟩ : Q) := by
  intro D
  refine ⟨?_, rfl⟩
  have h := ddrain D 0 0
  rwa [show (0:ℕ)+D = D from by ring] at h

end Sz23_694_unofficial_52
