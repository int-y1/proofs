import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #72: [1/45, 25/21, 33/5, 4/3, 7/11, 5/2]

Vector representation:
```
 0 -2 -1  0  0
 0 -1  2 -1  0
 0  1 -1  0  1
 2 -1  0  0  0
 0  0  0  1 -1
-1  0  1  0  0
```

This Fractran program may be a Cryptid. It is more likely to NOT halt.

## Orbit structure

The orbit runs through the single canonical family `(a, 0, 0, 0, e)`, carrying an
exponentially growing counter `e` and a slowly-moving "carry" `a`. Every
canonical state with `a ≥ 1` maps to the next canonical state by a clean macro
whose behaviour depends only on `(e+1) mod 3`. Writing the carry of the incoming
state as `a+1` (so `a ≥ 0`):

* `e = 3m`   : `(a+1,0,0,0,3m)   ⊢⁺ (a+2,0,0,0,5m+1)`  (carry `+1`)
* `e = 3m+1` : `(a+1,0,0,0,3m+1) ⊢⁺ (a+4,0,0,0,5m+3)`  (carry `+3`)
* `e = 3m+2` : `(a+1,0,0,0,3m+2) ⊢⁺ (a,0,0,0,5m+4)`    (carry `−1`)

together with the opening `(a+1,0,0,0,0) ⊢⁺ (a+2,0,0,0,1)` for `e = 0`. So `e` is
transformed by a "multiply-by-5/3 base-3 odometer" (`e ↦ (5e+2+r)/3`, growing
like `(5/3)ⁿ`), while the carry `a` moves by `2r − 1` where `r = (e+1) mod 3`.

Each macro first drains `e` into `d` (`R5`), then runs an up-diagonal that spends
one unit of the carry via `R6` to build `c = e+1` (the `R3,R2` chain), then drains
`c` back into `e` three-at-a-time (the `R3,R3,R1` super-round) and finishes the
leftover digit with `R3`/`R4`.

## Why it is a Cryptid

Non-halting is equivalent to the carry `a` staying `≥ 1` forever: if a canonical
state has `a = 0`, the first phase (`R5`) reaches `(0,0,0,e,0)`, which is a dead
state (`carry0_halts` / `halt_state` below), so the machine halts. The carry
moves `−1` exactly on the `e ≡ 2 (mod 3)` steps and `+1`/`+3` otherwise, so its
positivity is governed by the base-3 digit sequence of an exponentially growing
orbit — a Collatz-like statement with no elementary invariant (an exact
telescoping shows `aₙ` is the near-cancellation of two geometric terms). Numerically
the residues equidistribute, giving `a ≈ 2·ln e → ∞`; simulating thousands of
macro-steps (with `e` past `10⁴⁰⁰⁰`) the carry climbs steadily and never returns
to its initial value `1`. So the program almost certainly does NOT halt, but a
rigorous proof would require controlling the digit distribution, which is
intractable, so it is treated as a Cryptid.

## What is proven (essentially complete high-level rules)

The lemmas below cover EVERY canonical state (all three residue classes plus the
`e = 0` opening), so they simulate the machine canonical-to-canonical for
arbitrarily long; the only thing left unproven is that the carry `a` stays
positive forever.

* `macro_base` : the `e = 0` opening `(a+1,0,0,0,0) ⊢⁺ (a+2,0,0,0,1)` (so `c₀`
  reaches the first canonical state `(2,0,0,0,1)`).
* `macro_r1` / `macro_r2` / `macro_r0` : the canonical → next-canonical macros for
  `e ≡ 0, 1, 2 (mod 3)` — the complete transition table (`a ≥ 1` assumed).
* `carry0_halts` / `halt_state` : the boundary case — when the carry reaches `0`
  the machine halts.

The macros are assembled from the reusable phase lemmas `drainE` (`R5`
register-transfer), `open_up` (`R6` then the `R3,R2` up-diagonal `urounds`),
`drounds` (the `R3,R3,R1` drain super-round) and the leftover tails `tail_r1`,
`tail_r2`.

Author: Claude Opus 4.8
Tokens used: 102732
-/

namespace Sz23_694_unofficial_72

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+2, c+1, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d+1, e⟩ => some ⟨a, b, c+2, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b+1, c, d, e+1⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | _ => none

/-- `R5` register-transfer: with `b = c = 0`, register `e` drains into `d`. -/
theorem drainE : ∀ a e d, (⟨a, 0, 0, d, e⟩ : Q) [fm]⊢* ⟨a, 0, 0, d+e, 0⟩ := by
  intro a e
  induction e with
  | zero => intro d; rw [show d+0 = d from by ring]; finish
  | succ e ih =>
    intro d
    step fm
    apply stepStar_trans (ih (d+1))
    rw [show (d+1)+e = d+(e+1) from by ring]; finish

/-- Up-diagonal rounds (`R3` then `R2`): each round moves one unit of `d` into
`c` (net `c += 1`, `d -= 1`, `e += 1`), leaving the carry untouched. -/
theorem urounds : ∀ a d k e, (⟨a, 0, k+1, d, e⟩ : Q) [fm]⊢* ⟨a, 0, k+1+d, 0, e+d⟩ := by
  intro a d
  induction d with
  | zero => intro k e; rw [show k+1+0 = k+1 from by ring, show e+0 = e from by ring]; finish
  | succ d ih =>
    intro k e
    step fm; step fm
    apply stepStar_trans (ih (k+1) (e+1))
    rw [show (k+1)+1+d = k+1+(d+1) from by ring, show (e+1)+d = e+(d+1) from by ring]; finish

/-- Opening of a macro: spend one unit of the carry (`R6`) then run the
up-diagonal, building `c = d+1` while draining `d` into `e`. -/
theorem open_up : ∀ a d, (⟨a+1, 0, 0, d, 0⟩ : Q) [fm]⊢⁺ ⟨a, 0, d+1, 0, d⟩ := by
  intro a d
  step fm
  apply stepStar_trans (urounds a d 0 0)
  rw [show 0+1+d = d+1 from by ring, show 0+d = d from by ring]; finish

/-- Drain super-round (`R3`, `R3`, `R1`): with `d = 0`, every three units of `c`
are consumed, adding `2` to `e`. -/
theorem drounds : ∀ a q c e, (⟨a, 0, 3*q+c, 0, e⟩ : Q) [fm]⊢* ⟨a, 0, c, 0, e+2*q⟩ := by
  intro a q
  induction q with
  | zero => intro c e; rw [show 3*0+c = c from by ring, show e+2*0 = e from by ring]; finish
  | succ q ih =>
    intro c e
    rw [show 3*(q+1)+c = 3*q+c+3 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih c (e+2))
    rw [show (e+2)+2*q = e+2*(q+1) from by ring]; finish

/-- Leftover digit `1` (`R3`, `R4`): finishes with carry `+2`, `e += 1`. -/
theorem tail_r1 : ∀ a e, (⟨a, 0, 1, 0, e⟩ : Q) [fm]⊢⁺ ⟨a+2, 0, 0, 0, e+1⟩ := by
  intro a e; step fm; step fm; finish

/-- Leftover digit `2` (`R3`, `R3`, `R4`, `R4`): finishes with carry `+4`, `e += 2`. -/
theorem tail_r2 : ∀ a e, (⟨a, 0, 2, 0, e⟩ : Q) [fm]⊢⁺ ⟨a+4, 0, 0, 0, e+2⟩ := by
  intro a e; step fm; step fm; step fm; step fm; finish

/-- Opening macro for `e = 0`: `(a+1,0,0,0,0) ⊢⁺ (a+2,0,0,0,1)`. -/
theorem macro_base : ∀ a, (⟨a+1, 0, 0, 0, 0⟩ : Q) [fm]⊢⁺ ⟨a+2, 0, 0, 0, 1⟩ := by
  intro a
  exact stepPlus_trans (open_up a 0) (tail_r1 a 0)

/-- Macro for `e ≡ 0 (mod 3)`: `(a+1,0,0,0,3m) ⊢⁺ (a+2,0,0,0,5m+1)`. -/
theorem macro_r1 : ∀ a m, (⟨a+1, 0, 0, 0, 3*m+3⟩ : Q) [fm]⊢⁺ ⟨a+2, 0, 0, 0, 5*m+6⟩ := by
  intro a m
  apply stepStar_stepPlus_stepPlus (drainE (a+1) (3*m+3) 0)
  rw [show (0:ℕ)+(3*m+3) = 3*m+3 from by ring]
  apply stepPlus_stepStar_stepPlus (open_up a (3*m+3))
  rw [show (3*m+3)+1 = 3*(m+1)+1 from by ring]
  apply stepStar_trans (drounds a (m+1) 1 (3*m+3))
  rw [show (3*m+3)+2*(m+1) = 5*m+5 from by ring]
  exact stepPlus_stepStar (tail_r1 a (5*m+5))

/-- Macro for `e ≡ 1 (mod 3)`: `(a+1,0,0,0,3m+1) ⊢⁺ (a+4,0,0,0,5m+3)`. -/
theorem macro_r2 : ∀ a m, (⟨a+1, 0, 0, 0, 3*m+1⟩ : Q) [fm]⊢⁺ ⟨a+4, 0, 0, 0, 5*m+3⟩ := by
  intro a m
  apply stepStar_stepPlus_stepPlus (drainE (a+1) (3*m+1) 0)
  rw [show (0:ℕ)+(3*m+1) = 3*m+1 from by ring]
  apply stepPlus_stepStar_stepPlus (open_up a (3*m+1))
  rw [show (3*m+1)+1 = 3*m+2 from by ring]
  apply stepStar_trans (drounds a m 2 (3*m+1))
  rw [show (3*m+1)+2*m = 5*m+1 from by ring]
  exact stepPlus_stepStar (tail_r2 a (5*m+1))

/-- Macro for `e ≡ 2 (mod 3)`: `(a+1,0,0,0,3m+2) ⊢⁺ (a,0,0,0,5m+4)`. -/
theorem macro_r0 : ∀ a m, (⟨a+1, 0, 0, 0, 3*m+2⟩ : Q) [fm]⊢⁺ ⟨a, 0, 0, 0, 5*m+4⟩ := by
  intro a m
  apply stepStar_stepPlus_stepPlus (drainE (a+1) (3*m+2) 0)
  rw [show (0:ℕ)+(3*m+2) = 3*m+2 from by ring]
  apply stepPlus_stepStar_stepPlus (open_up a (3*m+2))
  rw [show (3*m+2)+1 = 3*(m+1)+0 from by ring]
  apply stepStar_trans (drounds a (m+1) 0 (3*m+2))
  rw [show (3*m+2)+2*(m+1) = 5*m+4 from by ring]; finish

/-- Boundary: any state `(0,0,0,d,0)` (empty carry after the `R5` drain) is dead. -/
theorem halt_state : ∀ d, halted fm (⟨0, 0, 0, d, 0⟩ : Q) := by
  intro d; rfl

/-- The halt rule: whenever the carry is `0`, the machine halts (the `R5` drain
reaches the dead state `(0,0,0,e,0)`). This is the boundary the Cryptid invariant
must avoid. -/
theorem carry0_halts : ∀ e, halts fm (⟨0, 0, 0, 0, e⟩ : Q) := by
  intro e
  exact stepStar_halts (drainE 0 e 0) (halted_halts (halt_state (0+e)))

/-- `c₀` reaches the first canonical state `(2,0,0,0,1)` (carry `2`, `e = 1`). -/
theorem bootstrap : c₀ [fm]⊢⁺ (⟨2, 0, 0, 0, 1⟩ : Q) := macro_base 0

end Sz23_694_unofficial_72
