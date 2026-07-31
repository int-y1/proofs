import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #601: [9/10, 1/42, 22/3, 49/2, 5/11, 3/7]

Vector representation:
```
-1  2 -1  0  0
-1 -1  0 -1  0
 1 -1  0  0  1
-1  0  0  2  0
 0  0  1  0 -1
 0  1  0 -1  0
```

This Fractran program may be a Cryptid.

## Orbit structure

The orbit runs through a single canonical family `(0, 0, 0, d, e)`: a counter
`d ≥ 1` together with an exponentially growing "size" `e`. Every canonical state
maps to the next canonical state by a clean, piecewise-affine macro-step selected
by the parity of `e` and by whether `d` is "large" (≥ e/2) or "small":

* even/large : `(0,0,0, m+t+1, 2m)   ⊢⁺ (0,0,0, t+2,      3m+1)`      (`macroEven`)
* odd/large  : `(0,0,0, m+t+2, 2m+1) ⊢⁺ (0,0,0, t,        3m+2)`      (`macroOdd`)
* small      : `(0,0,0, D+1,   2D+s) ⊢⁺ (0,0,0, 2s+2,     3D+2s+1)`   (`macroSmall`)

These three rules **cover every canonical state** `(0,0,0,d,e)` with `d ≥ 1`: for
`e = 2m` the even rule handles `d ≥ m+1` and the small rule handles `d ≤ m+1`; for
`e = 2m+1` the odd rule handles `d ≥ m+2` and the small rule handles `d ≤ m+1`. So
they simulate the machine canonical-to-canonical for arbitrarily long. `e` is
transformed by a "multiply-by-≈3/2 (or ×2 in the small regime) odometer" and grows
without bound, while the counter `d` performs a Collatz-like walk. The machine
HALTS iff a canonical state ever produces `d' = 0`, which can only happen via the
odd rule with `t = 0`, i.e. iff the orbit ever reaches an odd-`e` state with
`d = (e+3)/2` exactly.

## Why it is a Cryptid

The even and small rules always output `d' ≥ 2`, so the only halting opportunity is
the odd rule landing exactly on `d = (e+3)/2`; whether the orbit ever hits that
exact value is governed by the digit distribution of an exponentially growing
Collatz-like orbit, with no elementary invariant. Empirically the machine does not
halt: a raw simulation runs `6·10⁶` steps without halting, and iterating the macro
map for `2·10⁵` canonical steps (during which `e` grows past `44000` decimal digits)
`d` dips as low as `1` but never reaches `0`. Heuristically the exact-hit halting
condition has probability `≈ c/e` per odd step and `e` grows exponentially, so the
expected number of halting hits is finite and small; the program therefore most
likely does NOT halt. A rigorous proof would require controlling the orbit's digit
distribution, which is intractable, so it is treated as a Cryptid.

## What is proven (essentially complete high-level rules)

The lemmas below cover EVERY canonical state, so the only thing left unproven is the
single global positivity invariant (the counter `d` stays positive forever).

* `bootstrap` : `c₀ ⊢* (0,0,0,2,0)`, the first canonical state.
* `macroEven` / `macroOdd` / `macroSmall` : the complete canonical → next-canonical
  transition table.

The macro-steps are assembled from the reusable phase lemmas `drainE` (the `R5`
register-transfer drain of `e` into `c`), `phaseB` (the `R6` then `R3,R1` chain that
moves `c` back into `b` and `e`), `pairR3R2` (the `R3,R2` drain super-round) and
`partD1`/`partD2` (the `R3` / `R4` register-transfer tails).

Author: Claude Opus 4.8
Tokens used: 140864
-/

namespace Sz23_694_unofficial_601

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b, c+1, d, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a+1, b+1, c, d+1, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+1, b, c, d, e+1⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+2, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+1, c, d, e⟩
  | _ => none

/-- Opening: `c₀` reaches the first canonical state `(0,0,0,2,0)` via a single `R4`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 0, 2, 0⟩ : Q) := by
  execute fm 1

/-- `R3` with `c = d = 0` and a symbolic `a` (needs a case split on `a`). -/
theorem stepR3D : ∀ a b E, (⟨a, b+1, 0, 0, E⟩ : Q) [fm]⊢ ⟨a+1, b, 0, 0, E+1⟩ := by
  intro a b E; rcases a with _ | a <;> rfl

/-- `R4` with `b = c = 0`. -/
theorem stepR4 : ∀ a d E, (⟨a+1, 0, 0, d, E⟩ : Q) [fm]⊢ ⟨a, 0, 0, d+2, E⟩ := by
  intro a d E; rcases a with _ | a <;> rcases d with _ | d <;> rfl

/-- Register-transfer drain (`R5` repeated): move register `e` into `c`. -/
theorem drainE : ∀ E d, (⟨0, 0, 0, d, E⟩ : Q) [fm]⊢* ⟨0, 0, E, d, 0⟩ := by
  have gen : ∀ E c d, (⟨0, 0, c, d, E⟩ : Q) [fm]⊢* ⟨0, 0, c+E, d, 0⟩ := by
    intro E; induction E with
    | zero => intro c d; rw [show c+0 = c from by ring]; finish
    | succ E ih =>
      intro c d
      step fm
      apply stepStar_trans (ih (c+1) d)
      rw [show (c+1)+E = c+(E+1) from by ring]; finish
  intro E d
  have h := gen E 0 d
  rwa [show (0:ℕ)+E = E from by ring] at h

/-- `R3,R1` chain: with `a = 0`, every unit of register `c` is moved into `b` and
`e` while `a` returns to `0`. -/
theorem chainR3R1 : ∀ c b D E, (⟨0, b+1, c, D, E⟩ : Q) [fm]⊢* ⟨0, b+1+c, 0, D, E+c⟩ := by
  intro c; induction c with
  | zero => intro b D E; rw [show b+1+0 = b+1 from by ring, show E+0 = E from by ring]; finish
  | succ c ih =>
    intro b D E
    step fm; step fm
    apply stepStar_trans (ih (b+1) D (E+1))
    rw [show (b+1)+1+c = b+1+(c+1) from by ring, show (E+1)+c = E+(c+1) from by ring]; finish

/-- Phase B (`R6` then the `R3,R1` chain): from `(0,0,c,D+1,0)` move `c` into `b`
and `e`, leaving `(0,1+c,0,D,c)`. -/
theorem phaseB : ∀ c D, (⟨0, 0, c, D+1, 0⟩ : Q) [fm]⊢⁺ ⟨0, 1+c, 0, D, c⟩ := by
  intro c D
  step fm
  apply stepStar_trans (chainR3R1 c 0 D 0)
  rw [show 0+1+c = 1+c from by ring, show (0:ℕ)+c = c from by ring]; finish

/-- Drain super-round (`R3,R2` repeated): each round removes `2` from `b` and `1`
from the `d` register while adding `1` to `e`. -/
theorem pairR3R2 : ∀ k b D E, (⟨0, b+2*k, 0, D+k, E⟩ : Q) [fm]⊢* ⟨0, b, 0, D, E+k⟩ := by
  intro k; induction k with
  | zero =>
    intro b D E
    rw [show b+2*0 = b from by ring, show D+0 = D from by ring, show E+0 = E from by ring]; finish
  | succ k ih =>
    intro b D E
    rw [show b+2*(k+1) = (b+2*k)+2 from by ring, show D+(k+1) = (D+k)+1 from by ring]
    step fm; step fm
    apply stepStar_trans (ih b D (E+1))
    rw [show (E+1)+k = E+(k+1) from by ring]; finish

/-- The `R3,R2` drain super-round with the `d` register drained fully to `0`. -/
theorem pairDrain : ∀ k b E, (⟨0, b+2*k, 0, k, E⟩ : Q) [fm]⊢* ⟨0, b, 0, 0, E+k⟩ := by
  intro k; induction k with
  | zero => intro b E; rw [show b+2*0 = b from by ring, show E+0 = E from by ring]; finish
  | succ k ih =>
    intro b E
    rw [show b+2*(k+1) = (b+2*k)+2 from by ring]
    step fm; step fm
    apply stepStar_trans (ih b (E+1))
    rw [show (E+1)+k = E+(k+1) from by ring]; finish

/-- Register-transfer tail (`R3` repeated with `c = d = 0`): move register `b`
into `a` and `e`. -/
theorem partD1 : ∀ b a E, (⟨a, b, 0, 0, E⟩ : Q) [fm]⊢* ⟨a+b, 0, 0, 0, E+b⟩ := by
  intro b; induction b with
  | zero => intro a E; rw [show a+0 = a from by ring, show E+0 = E from by ring]; finish
  | succ b ih =>
    intro a E
    apply stepStar_trans (step_stepStar (stepR3D a b E))
    apply stepStar_trans (ih (a+1) (E+1))
    rw [show (a+1)+b = a+(b+1) from by ring, show (E+1)+b = E+(b+1) from by ring]; finish

/-- Register-transfer tail (`R4` repeated with `b = c = 0`): move register `a`
into `d` (two per unit). -/
theorem partD2 : ∀ a d E, (⟨a, 0, 0, d, E⟩ : Q) [fm]⊢* ⟨0, 0, 0, d+2*a, E⟩ := by
  intro a; induction a with
  | zero => intro d E; rw [show d+2*0 = d from by ring]; finish
  | succ a ih =>
    intro d E
    apply stepStar_trans (step_stepStar (stepR4 a d E))
    apply stepStar_trans (ih (d+2) E)
    rw [show (d+2)+2*a = d+2*(a+1) from by ring]; finish

/-- Macro-step, even/large regime: `(0,0,0,m+t+1,2m) ⊢⁺ (0,0,0,t+2,3m+1)`. -/
theorem macroEven : ∀ m t, (⟨0, 0, 0, m+t+1, 2*m⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, t+2, 3*m+1⟩ := by
  intro m t
  apply stepStar_stepPlus_stepPlus (drainE (2*m) (m+t+1))
  apply stepPlus_stepStar_stepPlus (phaseB (2*m) (m+t))
  rw [show m+t = t+m from by ring]
  apply stepStar_trans (pairR3R2 m 1 t (2*m))
  rw [show 2*m+m = 3*m from by ring]
  step fm
  apply stepStar_trans (partD2 1 t (3*m+1))
  rw [show t+2*1 = t+2 from by ring]; finish

/-- Macro-step, odd/large regime: `(0,0,0,m+t+2,2m+1) ⊢⁺ (0,0,0,t,3m+2)`. -/
theorem macroOdd : ∀ m t, (⟨0, 0, 0, m+t+2, 2*m+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, t, 3*m+2⟩ := by
  intro m t
  apply stepStar_stepPlus_stepPlus (drainE (2*m+1) (m+t+2))
  apply stepPlus_stepStar_stepPlus (phaseB (2*m+1) (m+t+1))
  rw [show m+t+1 = t+(m+1) from by ring, show 1+(2*m+1) = 0+2*(m+1) from by ring]
  apply stepStar_trans (pairR3R2 (m+1) 0 t (2*m+1))
  rw [show (2*m+1)+(m+1) = 3*m+2 from by ring]; finish

/-- Macro-step, small regime: `(0,0,0,D+1,2D+s) ⊢⁺ (0,0,0,2s+2,3D+2s+1)`. -/
theorem macroSmall : ∀ D s, (⟨0, 0, 0, D+1, 2*D+s⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 2*s+2, 3*D+2*s+1⟩ := by
  intro D s
  apply stepStar_stepPlus_stepPlus (drainE (2*D+s) (D+1))
  apply stepPlus_stepStar_stepPlus (phaseB (2*D+s) D)
  rw [show 1+(2*D+s) = (s+1)+2*D from by ring]
  apply stepStar_trans (pairDrain D (s+1) (2*D+s))
  apply stepStar_trans (partD1 (s+1) 0 ((2*D+s)+D))
  rw [show (0:ℕ)+(s+1) = s+1 from by ring]
  apply stepStar_trans (partD2 (s+1) 0 (((2*D+s)+D)+(s+1)))
  rw [show (0:ℕ)+2*(s+1) = 2*s+2 from by ring,
     show ((2*D+s)+D)+(s+1) = 3*D+2*s+1 from by ring]; finish

end Sz23_694_unofficial_601
