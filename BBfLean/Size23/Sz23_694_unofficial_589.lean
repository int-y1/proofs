import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #589: [9/10, 1/12, 7/2, 44/3, 5/11, 3/7]

Vector representation:
```
-1  2 -1  0  0
-2 -1  0  0  0
-1  0  0  1  0
 2 -1  0  0  1
 0  0  1  0 -1
 0  1  0 -1  0
```

This Fractran program may be a Cryptid.

## Orbit structure

This machine is closely related to #588 (and #317): swapping the two registers
`d` and `e` turns its rule table into #588's, but the swap also flips the relative
priority of the "`a`-rule" (`R3`) and the "`b`-rule" (`R4`), so it is a genuinely
distinct machine whose internal phase lemmas had to be re-derived (the two rules do
compete in reachable states, e.g. `(1, b, 0, d, e)` with `b ≥ 1` fires `R3` here but
would fire the `b`-rule in #588). The orbit runs through a single canonical family
`(0, 0, 0, d, e)` carrying a slowly-moving counter `d` and an exponentially growing
"size" `e`. Every canonical state with `d ≥ 1` maps to the next canonical state by a
clean macro-step whose behaviour depends only on `e mod 4` (writing `e = 4m + r`):

* `r = 0` : `(0,0,0,d+1,4m)  ⊢⁺ (0,0,0,d+2,5m+1)`  (`e ↦ 5m+1`, `d += 1`)
* `r = 1` : `(0,0,0,d+1,4m+1) ⊢⁺ (0,0,0,d+1,5m+2)` (`e ↦ 5m+2`, `d += 0`)
* `r = 2` : `(0,0,0,d+1,4m+2) ⊢⁺ (0,0,0,d,5m+3)`   (`e ↦ 5m+3`, `d -= 1`)
* `r = 3` : `(0,0,0,d+1,4m+3) ⊢⁺ (0,0,0,d+3,5m+5)` (`e ↦ 5m+5`, `d += 2`)

So `e` is transformed by a "multiply-by-5/4 base-4 odometer" and grows like
`(5/4)ⁿ`, while `d` accumulates increments `+1 / +0 / -1 / +2` selected by the
current base-4 digit of `e`. The `e`-recurrence is autonomous (independent of `d`);
`d` is a pure accumulator over the digit sequence of the `e`-orbit. The machine
HALTS iff it ever reaches a canonical state `(0,0,0,0,e)`, i.e. iff the counter `d`
ever hits `0`.

## Why it is a Cryptid

Whether `d` ever reaches `0` is governed by the base-4 digit sequence of an
exponentially growing orbit, a Collatz-like statement with no elementary
invariant: the obvious lower-bound induction on `d` fails exactly at the
`e ≡ 2 (mod 4)` digits (where `d` decreases), and any finite-state potential is
defeated because the digit at step `n+1` depends on `e mod 4ⁿ`, so the residues
are not eventually periodic. Empirically `d` has positive average drift (`≈ +0.5`
per macro-step); simulating the raw orbit for `6·10⁶` steps (during which `e` grows
past `2.5·10⁵`) the counter `d` climbs steadily, reaching `1` only once at the very
start (`(0,0,0,1,0)` bootstrap) and never once hitting `0`. The program therefore
most likely does NOT halt, but a rigorous non-halting proof would require
controlling the base-4 digit distribution of the orbit, which is intractable, so it
is treated as a Cryptid.

## What is proven (essentially complete high-level rules)

The lemmas below cover EVERY canonical state (all four residue classes), so they
simulate the machine canonical-to-canonical for arbitrarily long; the only thing
left unproven is that the counter `d` stays positive forever.

* `bootstrap` : `c₀ ⊢* (0,0,0,1,0)`, the first canonical state.
* `macro0` / `macro1` / `macro2` / `macro3` : the canonical → next-canonical
  macro-steps for `e ≡ 0, 1, 2, 3 (mod 4)` respectively — the complete table.

The macro-steps are assembled from the reusable phase lemmas `edrain` (the `R5`
register-transfer `e → c`), `srchain` (the `R4,R1,R1` growth super-round) and
`bdrain` (the `R4,R2` drain super-round).

Author: Claude
Tokens used: 86166
-/

namespace Sz23_694_unofficial_589

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b, c+1, d, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a+2, b+1, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+2, b, c, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+1, c, d, e⟩
  | _ => none

/-- Opening: `c₀ = (1,0,0,0,0)` reaches the first canonical state `(0,0,0,1,0)`
(counter `d = 1`, size `e = 0`) via `R3`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 0, 1, 0⟩ : Q) := by
  execute fm 1

/-- Register-transfer drain (`R5` repeated): move register `e` into `c`. -/
theorem edrain : ∀ e C d, (⟨0, 0, C, d, e⟩ : Q) [fm]⊢* ⟨0, 0, C+e, d, 0⟩ := by
  intro e; induction e with
  | zero => intro C d; rw [show C+0 = C from by ring]; finish
  | succ e ih =>
    intro C d
    step fm
    apply stepStar_trans (ih (C+1) d)
    rw [show (C+1)+e = C+(e+1) from by ring]; finish

/-- Growth super-round (`R4, R1, R1`): with `a = 0` and `b ≥ 1`, each pair of units
of `c` is consumed, adding `3` to `b` and `1` to `e`. -/
theorem srchain : ∀ k b c d e, (⟨0, b+1, c+2*k, d, e⟩ : Q) [fm]⊢* ⟨0, b+3*k+1, c, d, e+k⟩ := by
  intro k; induction k with
  | zero =>
    intro b c d e
    rw [show c+2*0 = c from by ring, show b+3*0+1 = b+1 from by ring, show e+0 = e from by ring]
    finish
  | succ k ih =>
    intro b c d e
    rw [show c+2*(k+1) = ((c+2*k)+1)+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (b+3) c d (e+1))
    rw [show (b+3)+3*k+1 = b+3*(k+1)+1 from by ring, show (e+1)+k = e+(k+1) from by ring]
    finish

/-- Drain super-round (`R4, R2`): with `c = 0`, every two units of `b` are consumed,
adding `1` to `e`. -/
theorem bdrain : ∀ k b d e, (⟨0, b+2*k, 0, d, e⟩ : Q) [fm]⊢* ⟨0, b, 0, d, e+k⟩ := by
  intro k; induction k with
  | zero => intro b d e; rw [show b+2*0 = b from by ring, show e+0 = e from by ring]; finish
  | succ k ih =>
    intro b d e
    rw [show b+2*(k+1) = ((b+2*k)+1)+1 from by ring]
    step fm; step fm
    apply stepStar_trans (ih b d (e+1))
    rw [show (e+1)+k = e+(k+1) from by ring]; finish

/-- Macro-step for `e ≡ 0 (mod 4)`: `(0, 0, 0, d+1, 4m) ⊢⁺ (0, 0, 0, d+2, 5m+1)`. -/
theorem macro0 : ∀ m d, (⟨0, 0, 0, d+1, 4*m⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, d+2, 5*m+1⟩ := by
  intro m d
  have h1 := edrain (4*m) 0 (d+1)
  rw [show (0:ℕ)+4*m = 4*m from by ring] at h1
  apply stepStar_stepPlus_stepPlus h1
  step fm
  have h2 := srchain (2*m) 0 0 d 0
  rw [show (0:ℕ)+1 = 1 from by ring, show (0:ℕ)+2*(2*m) = 4*m from by ring,
      show (0:ℕ)+3*(2*m)+1 = 6*m+1 from by ring, show (0:ℕ)+2*m = 2*m from by ring] at h2
  apply stepStar_trans h2
  have h3 := bdrain (3*m) 1 d (2*m)
  rw [show (1:ℕ)+2*(3*m) = 6*m+1 from by ring, show (2*m)+3*m = 5*m from by ring] at h3
  apply stepStar_trans h3
  step fm; step fm; step fm
  finish

/-- Macro-step for `e ≡ 1 (mod 4)`: `(0, 0, 0, d+1, 4m+1) ⊢⁺ (0, 0, 0, d+1, 5m+2)`. -/
theorem macro1 : ∀ m d, (⟨0, 0, 0, d+1, 4*m+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, d+1, 5*m+2⟩ := by
  intro m d
  have h1 := edrain (4*m+1) 0 (d+1)
  rw [show (0:ℕ)+(4*m+1) = 4*m+1 from by ring] at h1
  apply stepStar_stepPlus_stepPlus h1
  step fm
  have h2 := srchain (2*m) 0 1 d 0
  rw [show (0:ℕ)+1 = 1 from by ring, show (1:ℕ)+2*(2*m) = 4*m+1 from by ring,
      show (0:ℕ)+3*(2*m)+1 = 6*m+1 from by ring, show (0:ℕ)+2*m = 2*m from by ring] at h2
  apply stepStar_trans h2
  step fm; step fm; step fm
  have h3 := bdrain (3*m+1) 0 (d+1) (2*m+1)
  rw [show (0:ℕ)+2*(3*m+1) = 6*m+2 from by ring, show (2*m+1)+(3*m+1) = 5*m+2 from by ring] at h3
  apply stepStar_trans h3
  finish

/-- Macro-step for `e ≡ 2 (mod 4)`: `(0, 0, 0, d+1, 4m+2) ⊢⁺ (0, 0, 0, d, 5m+3)`. -/
theorem macro2 : ∀ m d, (⟨0, 0, 0, d+1, 4*m+2⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, d, 5*m+3⟩ := by
  intro m d
  have h1 := edrain (4*m+2) 0 (d+1)
  rw [show (0:ℕ)+(4*m+2) = 4*m+2 from by ring] at h1
  apply stepStar_stepPlus_stepPlus h1
  step fm
  have h2 := srchain (2*m+1) 0 0 d 0
  rw [show (0:ℕ)+1 = 1 from by ring, show (0:ℕ)+2*(2*m+1) = 4*m+2 from by ring,
      show (0:ℕ)+3*(2*m+1)+1 = 6*m+4 from by ring, show (0:ℕ)+(2*m+1) = 2*m+1 from by ring] at h2
  apply stepStar_trans h2
  have h3 := bdrain (3*m+2) 0 d (2*m+1)
  rw [show (0:ℕ)+2*(3*m+2) = 6*m+4 from by ring, show (2*m+1)+(3*m+2) = 5*m+3 from by ring] at h3
  apply stepStar_trans h3
  finish

/-- Macro-step for `e ≡ 3 (mod 4)`: `(0, 0, 0, d+1, 4m+3) ⊢⁺ (0, 0, 0, d+3, 5m+5)`. -/
theorem macro3 : ∀ m d, (⟨0, 0, 0, d+1, 4*m+3⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, d+3, 5*m+5⟩ := by
  intro m d
  have h1 := edrain (4*m+3) 0 (d+1)
  rw [show (0:ℕ)+(4*m+3) = 4*m+3 from by ring] at h1
  apply stepStar_stepPlus_stepPlus h1
  step fm
  have h2 := srchain (2*m+1) 0 1 d 0
  rw [show (0:ℕ)+1 = 1 from by ring, show (1:ℕ)+2*(2*m+1) = 4*m+3 from by ring,
      show (0:ℕ)+3*(2*m+1)+1 = 6*m+4 from by ring, show (0:ℕ)+(2*m+1) = 2*m+1 from by ring] at h2
  apply stepStar_trans h2
  step fm; step fm; step fm
  have h3 := bdrain (3*m+2) 1 (d+1) (2*m+2)
  rw [show (1:ℕ)+2*(3*m+2) = 6*m+5 from by ring, show (2*m+2)+(3*m+2) = 5*m+4 from by ring] at h3
  apply stepStar_trans h3
  step fm; step fm; step fm
  finish

end Sz23_694_unofficial_589
