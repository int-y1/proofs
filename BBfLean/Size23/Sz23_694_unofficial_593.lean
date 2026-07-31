import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #593: [9/10, 1/18, 49/2, 22/3, 5/11, 3/7]

Vector representation:
```
-1  2 -1  0  0
-1 -2  0  0  0
-1  0  0  2  0
 1 -1  0  0  1
 0  0  1  0 -1
 0  1  0 -1  0
```

This Fractran program may be a Cryptid.

This machine has the same "multiply-by-4/3 base-3 odometer" structure as the
#592 cluster, but with the size register and the counter register interchanged
(here `e` is the growing size and `d` is the small counter that does a `±` walk).

## Orbit structure

The orbit runs through a single canonical family `(0, 0, 0, d, e)` carrying a
growing "size" `e` and a slowly-moving counter `d`. From `(0,0,0,d,e)` register
`e` is first moved into `c` (`R5`), one `R6` pulls a unit into `b`, an `R4,R1`
growth chain rebuilds `b` up to `e+1` while emptying `c` (each round bumping the
size), and finally an `R4,R2` drain empties `b` while a short `R4,R3` tail refills
`d`. The net map depends only on `e mod 3`:

* `e ≡ 0` : `(0,0,0,d+1,3m+3) ⊢⁺ (0,0,0,d+2,4m+5)`  (`e ↦ (4e)/3+1`, `d += 1`)
* `e ≡ 1` : `(0,0,0,d+1,3m+1) ⊢⁺ (0,0,0,d+4,4m+3)`  (`e ↦ (4e+5)/3`, `d += 3`)
* `e ≡ 2` : `(0,0,0,d+1,3m+2) ⊢⁺ (0,0,0,d,4m+3)`    (`e ↦ (4e+1)/3`, `d -= 1`)

So `e` is transformed by a "multiply-by-4/3 base-3 odometer" and grows like
`(4/3)ⁿ`, while `d` accumulates increments `+1 / +3 / -1` selected by the current
base-3 digit of `e`. The machine HALTS iff it reaches a state `(0,0,0,0,e)`, i.e.
iff the counter `d` ever hits `0` (then `R5` empties `e` into `c` and `(0,0,c,0,0)`
is dead).

## Why it is a Cryptid

Whether `d` ever reaches `0` is governed by the base-3 digit sequence of an
exponentially growing orbit — a Collatz-like statement with no elementary
invariant. Empirically the residues `e mod 3` equidistribute over `{0,1,2}`, so
`d` has average drift `(+1+3-1)/3 = +1` per macro-step; simulating `6·10⁶` FM
steps (during which `e` climbs past `412000`) the counter `d` rises steadily and
never once drops below its initial value `2`. The program therefore most likely
does NOT halt, but a rigorous non-halting proof would require controlling the
base-3 digit distribution of the orbit, which is intractable, so it is treated as
a Cryptid.

## What is proven (essentially complete high-level rules)

The lemmas below cover EVERY canonical state (all three residue classes `e mod 3`,
each written so the counter is `≥ 1`), so they simulate the machine
canonical-to-canonical for arbitrarily long; the only thing left unproven is that
the counter `d` stays positive forever.

* `bootstrap` : `c₀ ⊢* (0,0,0,3,1)`, the first canonical state (`e ≡ 1`, `m = 0`).
* `macro0` / `macro1` / `macro2` : the canonical → next-canonical macro-steps for
  `e ≡ 0, 1, 2 (mod 3)` respectively — the complete transition table.

The macro-steps are assembled from the reusable phase lemmas `transferR5` (the
`R5` register-transfer of `e` into `c`), `growth` (the `R4,R1` growth chain that
rebuilds `b` while emptying `c`) and `drain` (the `R4,R2` super-round draining `b`
back down).

Author: Claude
Tokens used: 81815
-/

namespace Sz23_694_unofficial_593

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b, c+1, d, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a+1, b+2, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+2, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+1, b, c, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+1, c, d, e⟩
  | _ => none

/-- Opening: `c₀` reaches the first canonical state `(0,0,0,3,1)` (size `e = 1`,
counter `d = 3`) via `R3, R6, R4, R3`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 0, 3, 1⟩ : Q) := by
  execute fm 4

/-- Register-transfer (`R5` repeated): move register `e` into `c`. -/
theorem transferR5 : ∀ E C D, (⟨0, 0, C, D, E⟩ : Q) [fm]⊢* ⟨0, 0, C+E, D, 0⟩ := by
  intro E; induction E with
  | zero => intro C D; rw [show C+0 = C from by ring]; finish
  | succ E ih =>
    intro C D
    step fm
    apply stepStar_trans (ih (C+1) D)
    rw [show (C+1)+E = C+(E+1) from by ring]; finish

/-- Growth chain (`R4` then `R1` repeated): each unit of register `c` is moved into
`b` (net `+1`) while the size register `e` gains one. -/
theorem growth : ∀ C B D E, (⟨0, B+1, C, D, E⟩ : Q) [fm]⊢* ⟨0, B+1+C, 0, D, E+C⟩ := by
  intro C; induction C with
  | zero => intro B D E; rw [show B+1+0 = B+1 from by ring, show E+0 = E from by ring]; finish
  | succ C ih =>
    intro B D E
    step fm; step fm
    apply stepStar_trans (ih (B+1) D (E+1))
    rw [show (B+1)+1+C = B+1+(C+1) from by ring, show (E+1)+C = E+(C+1) from by ring]; finish

/-- Drain super-round (`R4` then `R2`): with `c = 0`, every three units of `b` are
consumed while `e` gains one, leaving the remainder `A` in `b`. -/
theorem drain : ∀ q A D E, (⟨0, A + 3*q, 0, D, E⟩ : Q) [fm]⊢* ⟨0, A, 0, D, E+q⟩ := by
  intro q; induction q with
  | zero => intro A D E; rw [show A+3*0 = A from by ring, show E+0 = E from by ring]; finish
  | succ q ih =>
    intro A D E
    rw [show A+3*(q+1) = (A+3*q+2)+1 from by ring]
    step fm; step fm
    apply stepStar_trans (ih A D (E+1))
    rw [show E+1+q = E+(q+1) from by ring]; finish

/-- Macro-step for `e ≡ 0 (mod 3)`: `(0,0,0,d+1,3m+3) ⊢⁺ (0,0,0,d+2,4m+5)`. -/
theorem macro0 : ∀ m d, (⟨0, 0, 0, d+1, 3*m+3⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, d+2, 4*m+5⟩ := by
  intro m d
  apply stepStar_stepPlus_stepPlus (transferR5 (3*m+3) 0 (d+1))
  rw [show (0:ℕ)+(3*m+3) = 3*m+3 from by ring]
  step fm
  apply stepStar_trans (growth (3*m+3) 0 d 0)
  rw [show (0:ℕ)+1+(3*m+3) = 1+3*(m+1) from by ring,
      show (0:ℕ)+(3*m+3) = 3*m+3 from by ring]
  apply stepStar_trans (drain (m+1) 1 d (3*m+3))
  step fm; step fm
  rw [show (3*m+3)+(m+1)+1 = 4*m+5 from by ring]; finish

/-- Macro-step for `e ≡ 1 (mod 3)`: `(0,0,0,d+1,3m+1) ⊢⁺ (0,0,0,d+4,4m+3)`. -/
theorem macro1 : ∀ m d, (⟨0, 0, 0, d+1, 3*m+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, d+4, 4*m+3⟩ := by
  intro m d
  apply stepStar_stepPlus_stepPlus (transferR5 (3*m+1) 0 (d+1))
  rw [show (0:ℕ)+(3*m+1) = 3*m+1 from by ring]
  step fm
  apply stepStar_trans (growth (3*m+1) 0 d 0)
  rw [show (0:ℕ)+1+(3*m+1) = 2+3*m from by ring,
      show (0:ℕ)+(3*m+1) = 3*m+1 from by ring]
  apply stepStar_trans (drain m 2 d (3*m+1))
  step fm; step fm; step fm; step fm
  rw [show (3*m+1)+m+2 = 4*m+3 from by ring]; finish

/-- Macro-step for `e ≡ 2 (mod 3)`: `(0,0,0,d+1,3m+2) ⊢⁺ (0,0,0,d,4m+3)`. -/
theorem macro2 : ∀ m d, (⟨0, 0, 0, d+1, 3*m+2⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, d, 4*m+3⟩ := by
  intro m d
  apply stepStar_stepPlus_stepPlus (transferR5 (3*m+2) 0 (d+1))
  rw [show (0:ℕ)+(3*m+2) = 3*m+2 from by ring]
  step fm
  apply stepStar_trans (growth (3*m+2) 0 d 0)
  rw [show (0:ℕ)+1+(3*m+2) = 0+3*(m+1) from by ring,
      show (0:ℕ)+(3*m+2) = 3*m+2 from by ring]
  apply stepStar_trans (drain (m+1) 0 d (3*m+2))
  rw [show (3*m+2)+(m+1) = 4*m+3 from by ring]; finish

end Sz23_694_unofficial_593
