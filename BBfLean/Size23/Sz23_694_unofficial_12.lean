import BBfLean.FM
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# sz23_694_unofficial #12: [1/135, 686/15, 3/49, 25/2, 3/5]

Vector representation:
```
 0 -3 -1  0
 1 -1 -1  3
 0  1  0 -2
-1  0  2  0
 0  1 -1  0
```

This Fractran program does NOT halt.

## Orbit structure

The reachable orbit runs through the canonical family `(0, 0, c, d)` with `d ∈
{0, 1}` (registers `a` and `b` empty). A previous analysis restricted attention
to the sub-family `d = 0`, whose index map is Collatz-like; but on the *full*
family `(0, 0, c, d)` the machine advances by a clean affine map that depends only
on `c mod 12` and `d`. Writing `c = 12·k + j`, every canonical state with `c ≥ 2`
steps to another canonical state with `c' = 22·k + β(j,d) ≥ 2` (and `d' ∈ {0,1}`):
the size register `c` grows by a factor `≈ 22/12 = 11/6` on every macro-step and
never collapses, so the machine runs forever.

## Proof structure

Each canonical macro-step `(0,0,c,d) ⊢⁺ (0,0,c',d')` decomposes into four phases,
captured by the reusable lemmas below:

* **Up phase** (`upPhase0`/`upPhase1`): `R5` then the `R2,R3` growth chain moves
  all of `c` into `a` while `d` grows: `(0,0,m+2,d) ⊢⁺ (m+1,0,0,m+3+d)`.
* **`d`-drain** (`bdrain`, `R3` repeated): halves `d` into `b`.
* **`b`-drain super-round** (`breduce0`/`breduce1`, `R4,R1,R1`): each round spends
  one unit of `a` to remove six units of `b`.
* **Base case** (`base_s?_r?`) followed by the **`a`-escalator**
  (`escalator0`/`escalator1`, `R4` repeated): refills `c`.

`macro_dD_jJ` assembles these into the canonical advance for every residue class
`j = c mod 12` and parity `d`, `advance` dispatches on `(c mod 12, d)`, and
`progress_nonhalt` turns the covered transition table into `¬halts`.

Author: Claude Opus 4.8
Tokens used: 200294
-/

namespace Sz23_694_unofficial_12

def Q := ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+3, c+1, d⟩ => some ⟨a, b, c, d⟩
  | ⟨a, b+1, c+1, d⟩ => some ⟨a+1, b, c, d+3⟩
  | ⟨a, b, c, d+2⟩ => some ⟨a, b+1, c, d⟩
  | ⟨a+1, b, c, d⟩ => some ⟨a, b, c+2, d⟩
  | ⟨a, b, c+1, d⟩ => some ⟨a, b+1, c, d⟩
  | _ => none

/-- `a`-escalator (`R4` repeated) with `d = 0`: all of `a` is moved into `c`. -/
theorem escalator0 : ∀ a c, (⟨a, 0, c, 0⟩ : Q) [fm]⊢* ⟨0, 0, c + 2 * a, 0⟩ := by
  intro a; induction a with
  | zero => intro c; rw [show c + 2 * 0 = c from by ring]; finish
  | succ a ih =>
    intro c
    step fm
    apply stepStar_trans (ih (c + 2))
    rw [show (c + 2) + 2 * a = c + 2 * (a + 1) from by ring]; finish

/-- `a`-escalator (`R4` repeated) with `d = 1`. -/
theorem escalator1 : ∀ a c, (⟨a, 0, c, 1⟩ : Q) [fm]⊢* ⟨0, 0, c + 2 * a, 1⟩ := by
  intro a; induction a with
  | zero => intro c; rw [show c + 2 * 0 = c from by ring]; finish
  | succ a ih =>
    intro c
    step fm
    apply stepStar_trans (ih (c + 2))
    rw [show (c + 2) + 2 * a = c + 2 * (a + 1) from by ring]; finish

/-- Up-chain (`R2` then `R3` repeated): each unit of `c` is consumed to grow `a`
and `d`, finishing with `c = 0`. -/
theorem chainUp : ∀ m a d, (⟨a, 1, m + 1, d⟩ : Q) [fm]⊢* ⟨a + m + 1, 0, 0, d + m + 3⟩ := by
  intro m; induction m with
  | zero => intro a d; step fm; rw [show a + 0 + 1 = a + 1 from by ring,
      show d + 0 + 3 = d + 3 from by ring]; finish
  | succ m ih =>
    intro a d
    step fm; step fm
    apply stepStar_trans (ih (a + 1) (d + 1))
    rw [show a + 1 + m + 1 = a + (m + 1) + 1 from by ring,
      show d + 1 + m + 3 = d + (m + 1) + 3 from by ring]; finish

/-- `d`-drain (`R3` repeated): with `c = 0`, every two units of `d` move one unit
into `b`. -/
theorem bdrain : ∀ k a b d, (⟨a, b, 0, d + 2 * k⟩ : Q) [fm]⊢* ⟨a, b + k, 0, d⟩ := by
  intro k; induction k with
  | zero => intro a b d; rw [show d + 2 * 0 = d from by ring, show b + 0 = b from by ring]; finish
  | succ k ih =>
    intro a b d
    rw [show d + 2 * (k + 1) = (d + 2 * k) + 2 from by ring]
    step fm
    apply stepStar_trans (ih a (b + 1) d)
    rw [show b + 1 + k = b + (k + 1) from by ring]; finish

/-- `b`-drain super-round (`R4,R1,R1`) with `d = 0`: each round spends one unit of
`a` to remove six units of `b`. -/
theorem breduce0 : ∀ k a b, (⟨a + k, b + 6 * k, 0, 0⟩ : Q) [fm]⊢* ⟨a, b, 0, 0⟩ := by
  intro k; induction k with
  | zero => intro a b; rw [show a + 0 = a from by ring, show b + 6 * 0 = b from by ring]; finish
  | succ k ih =>
    intro a b
    rw [show a + (k + 1) = (a + k) + 1 from by ring,
      show b + 6 * (k + 1) = ((b + 6 * k) + 3) + 3 from by ring]
    step fm; step fm; step fm
    exact ih a b

/-- `b`-drain super-round (`R4,R1,R1`) with `d = 1`. -/
theorem breduce1 : ∀ k a b, (⟨a + k, b + 6 * k, 0, 1⟩ : Q) [fm]⊢* ⟨a, b, 0, 1⟩ := by
  intro k; induction k with
  | zero => intro a b; rw [show a + 0 = a from by ring, show b + 6 * 0 = b from by ring]; finish
  | succ k ih =>
    intro a b
    rw [show a + (k + 1) = (a + k) + 1 from by ring,
      show b + 6 * (k + 1) = ((b + 6 * k) + 3) + 3 from by ring]
    step fm; step fm; step fm
    exact ih a b

/-- Up macro with `d = 0`: `(0,0,m+2,0) ⊢⁺ (m+1,0,0,m+3)`. -/
theorem upPhase0 : ∀ m, (⟨0, 0, m + 2, 0⟩ : Q) [fm]⊢⁺ ⟨m + 1, 0, 0, m + 3⟩ := by
  intro m
  step fm
  apply stepStar_trans (chainUp m 0 0)
  rw [show 0 + m + 1 = m + 1 from by ring, show 0 + m + 3 = m + 3 from by ring]; finish

/-- Up macro with `d = 1`: `(0,0,m+2,1) ⊢⁺ (m+1,0,0,m+4)`. -/
theorem upPhase1 : ∀ m, (⟨0, 0, m + 2, 1⟩ : Q) [fm]⊢⁺ ⟨m + 1, 0, 0, m + 4⟩ := by
  intro m
  step fm
  apply stepStar_trans (chainUp m 0 1)
  rw [show 0 + m + 1 = m + 1 from by ring, show 1 + m + 3 = m + 4 from by ring]; finish

/-- Race base case `s=1`, `r=0`. -/
theorem base_s1_r0 (a : ℕ) : (⟨a + 1, 1, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, 2 * a + 5, 0⟩ := by
  step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm
  apply stepStar_trans (escalator0 (a + 2) 1)
  rw [show 2 * a + 5 = 1 + 2 * (a + 2) from by ring]; finish

/-- Race base case `s=2`, `r=0`. -/
theorem base_s2_r0 (a : ℕ) : (⟨a + 1, 2, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, 2 * a + 3, 0⟩ := by
  step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm
  apply stepStar_trans (escalator0 (a + 1) 1)
  rw [show 2 * a + 3 = 1 + 2 * (a + 1) from by ring]; finish

/-- Race base case `s=3`, `r=0`. -/
theorem base_s3_r0 (a : ℕ) : (⟨a + 1, 3, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, 2 * a + 1, 0⟩ := by
  step fm; step fm
  apply stepStar_trans (escalator0 (a + 0) 1)
  rw [show 2 * a + 1 = 1 + 2 * (a + 0) from by ring]; finish

/-- Race base case `s=4`, `r=0`. -/
theorem base_s4_r0 (a : ℕ) : (⟨a + 1, 4, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, 2 * a + 5, 1⟩ := by
  step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm
  apply stepStar_trans (escalator1 (a + 2) 1)
  rw [show 2 * a + 5 = 1 + 2 * (a + 2) from by ring]; finish

/-- Race base case `s=5`, `r=0`. -/
theorem base_s5_r0 (a : ℕ) : (⟨a + 1, 5, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, 2 * a + 3, 1⟩ := by
  step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm
  apply stepStar_trans (escalator1 (a + 1) 1)
  rw [show 2 * a + 3 = 1 + 2 * (a + 1) from by ring]; finish

/-- Race base case `s=1`, `r=1`. -/
theorem base_s1_r1 (a : ℕ) : (⟨a + 1, 1, 0, 1⟩ : Q) [fm]⊢* ⟨0, 0, 2 * a + 5, 1⟩ := by
  step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm
  apply stepStar_trans (escalator1 (a + 2) 1)
  rw [show 2 * a + 5 = 1 + 2 * (a + 2) from by ring]; finish

/-- Race base case `s=2`, `r=1`. -/
theorem base_s2_r1 (a : ℕ) : (⟨a + 1, 2, 0, 1⟩ : Q) [fm]⊢* ⟨0, 0, 2 * a + 3, 1⟩ := by
  step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm
  apply stepStar_trans (escalator1 (a + 1) 1)
  rw [show 2 * a + 3 = 1 + 2 * (a + 1) from by ring]; finish

/-- Race base case `s=3`, `r=1`. -/
theorem base_s3_r1 (a : ℕ) : (⟨a + 1, 3, 0, 1⟩ : Q) [fm]⊢* ⟨0, 0, 2 * a + 1, 1⟩ := by
  step fm; step fm
  apply stepStar_trans (escalator1 (a + 0) 1)
  rw [show 2 * a + 1 = 1 + 2 * (a + 0) from by ring]; finish

/-- Race base case `s=4`, `r=1`. -/
theorem base_s4_r1 (a : ℕ) : (⟨a + 1, 4, 0, 1⟩ : Q) [fm]⊢* ⟨0, 0, 2 * a + 3, 0⟩ := by
  step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm
  apply stepStar_trans (escalator0 (a + 1) 1)
  rw [show 2 * a + 3 = 1 + 2 * (a + 1) from by ring]; finish

/-- Race base case `s=5`, `r=1`. -/
theorem base_s5_r1 (a : ℕ) : (⟨a + 1, 5, 0, 1⟩ : Q) [fm]⊢* ⟨0, 0, 2 * a + 1, 0⟩ := by
  step fm; step fm; step fm; step fm; step fm; step fm; step fm
  apply stepStar_trans (escalator0 (a + 0) 1)
  rw [show 2 * a + 1 = 1 + 2 * (a + 0) from by ring]; finish

/-- Canonical advance for `c ≡ 0 (mod 12)`, `d = 0`: `c = 12k+12 ↦ 22k+20`. -/
theorem macro_d0_j0 (k : ℕ) : (⟨0, 0, 12 * k + 12, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 22 * k + 20, 1⟩ := by
  rw [show (12 * k + 12 : ℕ) = (12 * k + 10) + 2 from by ring]
  apply stepPlus_stepStar_stepPlus (upPhase0 (12 * k + 10))
  rw [show ((12 * k + 10) + 3 : ℕ) = 1 + 2 * (6 * k + 6) from by ring]
  apply stepStar_trans (bdrain (6 * k + 6) ((12 * k + 10) + 1) 0 1)
  rw [show ((12 * k + 10) + 1 : ℕ) = (11 * k + 10) + (k + 1) from by ring,
     show (0 : ℕ) + (6 * k + 6) = 0 + 6 * (k + 1) from by ring]
  apply stepStar_trans (breduce1 (k + 1) (11 * k + 10) 0)
  apply stepStar_trans (escalator1 (11 * k + 10) 0)
  rw [show 22 * k + 20 = 0 + 2 * (11 * k + 10) from by ring]; finish

/-- Canonical advance for `c ≡ 1 (mod 12)`, `d = 0`: `c = 12k+13 ↦ 22k+25`. -/
theorem macro_d0_j1 (k : ℕ) : (⟨0, 0, 12 * k + 13, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 22 * k + 25, 0⟩ := by
  rw [show (12 * k + 13 : ℕ) = (12 * k + 11) + 2 from by ring]
  apply stepPlus_stepStar_stepPlus (upPhase0 (12 * k + 11))
  rw [show ((12 * k + 11) + 3 : ℕ) = 0 + 2 * (6 * k + 7) from by ring]
  apply stepStar_trans (bdrain (6 * k + 7) ((12 * k + 11) + 1) 0 0)
  rw [show ((12 * k + 11) + 1 : ℕ) = (11 * k + 11) + (k + 1) from by ring,
     show (0 : ℕ) + (6 * k + 7) = 1 + 6 * (k + 1) from by ring]
  apply stepStar_trans (breduce0 (k + 1) (11 * k + 11) 1)
  rw [show (11 * k + 11 : ℕ) = (11 * k + 10) + 1 from by ring]
  apply stepStar_trans (base_s1_r0 (11 * k + 10))
  rw [show 22 * k + 25 = 2 * (11 * k + 10) + 5 from by ring]; finish

/-- Canonical advance for `c ≡ 2 (mod 12)`, `d = 0`: `c = 12k+2 ↦ 22k+5`. -/
theorem macro_d0_j2 (k : ℕ) : (⟨0, 0, 12 * k + 2, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 22 * k + 5, 1⟩ := by
  rw [show (12 * k + 2 : ℕ) = (12 * k + 0) + 2 from by ring]
  apply stepPlus_stepStar_stepPlus (upPhase0 (12 * k + 0))
  rw [show ((12 * k + 0) + 3 : ℕ) = 1 + 2 * (6 * k + 1) from by ring]
  apply stepStar_trans (bdrain (6 * k + 1) ((12 * k + 0) + 1) 0 1)
  rw [show ((12 * k + 0) + 1 : ℕ) = (11 * k + 1) + (k + 0) from by ring,
     show (0 : ℕ) + (6 * k + 1) = 1 + 6 * (k + 0) from by ring]
  apply stepStar_trans (breduce1 (k + 0) (11 * k + 1) 1)
  rw [show (11 * k + 1 : ℕ) = (11 * k + 0) + 1 from by ring]
  apply stepStar_trans (base_s1_r1 (11 * k + 0))
  rw [show 22 * k + 5 = 2 * (11 * k + 0) + 5 from by ring]; finish

/-- Canonical advance for `c ≡ 3 (mod 12)`, `d = 0`: `c = 12k+3 ↦ 22k+5`. -/
theorem macro_d0_j3 (k : ℕ) : (⟨0, 0, 12 * k + 3, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 22 * k + 5, 0⟩ := by
  rw [show (12 * k + 3 : ℕ) = (12 * k + 1) + 2 from by ring]
  apply stepPlus_stepStar_stepPlus (upPhase0 (12 * k + 1))
  rw [show ((12 * k + 1) + 3 : ℕ) = 0 + 2 * (6 * k + 2) from by ring]
  apply stepStar_trans (bdrain (6 * k + 2) ((12 * k + 1) + 1) 0 0)
  rw [show ((12 * k + 1) + 1 : ℕ) = (11 * k + 2) + (k + 0) from by ring,
     show (0 : ℕ) + (6 * k + 2) = 2 + 6 * (k + 0) from by ring]
  apply stepStar_trans (breduce0 (k + 0) (11 * k + 2) 2)
  rw [show (11 * k + 2 : ℕ) = (11 * k + 1) + 1 from by ring]
  apply stepStar_trans (base_s2_r0 (11 * k + 1))
  rw [show 22 * k + 5 = 2 * (11 * k + 1) + 3 from by ring]; finish

/-- Canonical advance for `c ≡ 4 (mod 12)`, `d = 0`: `c = 12k+4 ↦ 22k+7`. -/
theorem macro_d0_j4 (k : ℕ) : (⟨0, 0, 12 * k + 4, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 22 * k + 7, 1⟩ := by
  rw [show (12 * k + 4 : ℕ) = (12 * k + 2) + 2 from by ring]
  apply stepPlus_stepStar_stepPlus (upPhase0 (12 * k + 2))
  rw [show ((12 * k + 2) + 3 : ℕ) = 1 + 2 * (6 * k + 2) from by ring]
  apply stepStar_trans (bdrain (6 * k + 2) ((12 * k + 2) + 1) 0 1)
  rw [show ((12 * k + 2) + 1 : ℕ) = (11 * k + 3) + (k + 0) from by ring,
     show (0 : ℕ) + (6 * k + 2) = 2 + 6 * (k + 0) from by ring]
  apply stepStar_trans (breduce1 (k + 0) (11 * k + 3) 2)
  rw [show (11 * k + 3 : ℕ) = (11 * k + 2) + 1 from by ring]
  apply stepStar_trans (base_s2_r1 (11 * k + 2))
  rw [show 22 * k + 7 = 2 * (11 * k + 2) + 3 from by ring]; finish

/-- Canonical advance for `c ≡ 5 (mod 12)`, `d = 0`: `c = 12k+5 ↦ 22k+7`. -/
theorem macro_d0_j5 (k : ℕ) : (⟨0, 0, 12 * k + 5, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 22 * k + 7, 0⟩ := by
  rw [show (12 * k + 5 : ℕ) = (12 * k + 3) + 2 from by ring]
  apply stepPlus_stepStar_stepPlus (upPhase0 (12 * k + 3))
  rw [show ((12 * k + 3) + 3 : ℕ) = 0 + 2 * (6 * k + 3) from by ring]
  apply stepStar_trans (bdrain (6 * k + 3) ((12 * k + 3) + 1) 0 0)
  rw [show ((12 * k + 3) + 1 : ℕ) = (11 * k + 4) + (k + 0) from by ring,
     show (0 : ℕ) + (6 * k + 3) = 3 + 6 * (k + 0) from by ring]
  apply stepStar_trans (breduce0 (k + 0) (11 * k + 4) 3)
  rw [show (11 * k + 4 : ℕ) = (11 * k + 3) + 1 from by ring]
  apply stepStar_trans (base_s3_r0 (11 * k + 3))
  rw [show 22 * k + 7 = 2 * (11 * k + 3) + 1 from by ring]; finish

/-- Canonical advance for `c ≡ 6 (mod 12)`, `d = 0`: `c = 12k+6 ↦ 22k+9`. -/
theorem macro_d0_j6 (k : ℕ) : (⟨0, 0, 12 * k + 6, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 22 * k + 9, 1⟩ := by
  rw [show (12 * k + 6 : ℕ) = (12 * k + 4) + 2 from by ring]
  apply stepPlus_stepStar_stepPlus (upPhase0 (12 * k + 4))
  rw [show ((12 * k + 4) + 3 : ℕ) = 1 + 2 * (6 * k + 3) from by ring]
  apply stepStar_trans (bdrain (6 * k + 3) ((12 * k + 4) + 1) 0 1)
  rw [show ((12 * k + 4) + 1 : ℕ) = (11 * k + 5) + (k + 0) from by ring,
     show (0 : ℕ) + (6 * k + 3) = 3 + 6 * (k + 0) from by ring]
  apply stepStar_trans (breduce1 (k + 0) (11 * k + 5) 3)
  rw [show (11 * k + 5 : ℕ) = (11 * k + 4) + 1 from by ring]
  apply stepStar_trans (base_s3_r1 (11 * k + 4))
  rw [show 22 * k + 9 = 2 * (11 * k + 4) + 1 from by ring]; finish

/-- Canonical advance for `c ≡ 7 (mod 12)`, `d = 0`: `c = 12k+7 ↦ 22k+15`. -/
theorem macro_d0_j7 (k : ℕ) : (⟨0, 0, 12 * k + 7, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 22 * k + 15, 1⟩ := by
  rw [show (12 * k + 7 : ℕ) = (12 * k + 5) + 2 from by ring]
  apply stepPlus_stepStar_stepPlus (upPhase0 (12 * k + 5))
  rw [show ((12 * k + 5) + 3 : ℕ) = 0 + 2 * (6 * k + 4) from by ring]
  apply stepStar_trans (bdrain (6 * k + 4) ((12 * k + 5) + 1) 0 0)
  rw [show ((12 * k + 5) + 1 : ℕ) = (11 * k + 6) + (k + 0) from by ring,
     show (0 : ℕ) + (6 * k + 4) = 4 + 6 * (k + 0) from by ring]
  apply stepStar_trans (breduce0 (k + 0) (11 * k + 6) 4)
  rw [show (11 * k + 6 : ℕ) = (11 * k + 5) + 1 from by ring]
  apply stepStar_trans (base_s4_r0 (11 * k + 5))
  rw [show 22 * k + 15 = 2 * (11 * k + 5) + 5 from by ring]; finish

/-- Canonical advance for `c ≡ 8 (mod 12)`, `d = 0`: `c = 12k+8 ↦ 22k+15`. -/
theorem macro_d0_j8 (k : ℕ) : (⟨0, 0, 12 * k + 8, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 22 * k + 15, 0⟩ := by
  rw [show (12 * k + 8 : ℕ) = (12 * k + 6) + 2 from by ring]
  apply stepPlus_stepStar_stepPlus (upPhase0 (12 * k + 6))
  rw [show ((12 * k + 6) + 3 : ℕ) = 1 + 2 * (6 * k + 4) from by ring]
  apply stepStar_trans (bdrain (6 * k + 4) ((12 * k + 6) + 1) 0 1)
  rw [show ((12 * k + 6) + 1 : ℕ) = (11 * k + 7) + (k + 0) from by ring,
     show (0 : ℕ) + (6 * k + 4) = 4 + 6 * (k + 0) from by ring]
  apply stepStar_trans (breduce1 (k + 0) (11 * k + 7) 4)
  rw [show (11 * k + 7 : ℕ) = (11 * k + 6) + 1 from by ring]
  apply stepStar_trans (base_s4_r1 (11 * k + 6))
  rw [show 22 * k + 15 = 2 * (11 * k + 6) + 3 from by ring]; finish

/-- Canonical advance for `c ≡ 9 (mod 12)`, `d = 0`: `c = 12k+9 ↦ 22k+17`. -/
theorem macro_d0_j9 (k : ℕ) : (⟨0, 0, 12 * k + 9, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 22 * k + 17, 1⟩ := by
  rw [show (12 * k + 9 : ℕ) = (12 * k + 7) + 2 from by ring]
  apply stepPlus_stepStar_stepPlus (upPhase0 (12 * k + 7))
  rw [show ((12 * k + 7) + 3 : ℕ) = 0 + 2 * (6 * k + 5) from by ring]
  apply stepStar_trans (bdrain (6 * k + 5) ((12 * k + 7) + 1) 0 0)
  rw [show ((12 * k + 7) + 1 : ℕ) = (11 * k + 8) + (k + 0) from by ring,
     show (0 : ℕ) + (6 * k + 5) = 5 + 6 * (k + 0) from by ring]
  apply stepStar_trans (breduce0 (k + 0) (11 * k + 8) 5)
  rw [show (11 * k + 8 : ℕ) = (11 * k + 7) + 1 from by ring]
  apply stepStar_trans (base_s5_r0 (11 * k + 7))
  rw [show 22 * k + 17 = 2 * (11 * k + 7) + 3 from by ring]; finish

/-- Canonical advance for `c ≡ 10 (mod 12)`, `d = 0`: `c = 12k+10 ↦ 22k+17`. -/
theorem macro_d0_j10 (k : ℕ) : (⟨0, 0, 12 * k + 10, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 22 * k + 17, 0⟩ := by
  rw [show (12 * k + 10 : ℕ) = (12 * k + 8) + 2 from by ring]
  apply stepPlus_stepStar_stepPlus (upPhase0 (12 * k + 8))
  rw [show ((12 * k + 8) + 3 : ℕ) = 1 + 2 * (6 * k + 5) from by ring]
  apply stepStar_trans (bdrain (6 * k + 5) ((12 * k + 8) + 1) 0 1)
  rw [show ((12 * k + 8) + 1 : ℕ) = (11 * k + 9) + (k + 0) from by ring,
     show (0 : ℕ) + (6 * k + 5) = 5 + 6 * (k + 0) from by ring]
  apply stepStar_trans (breduce1 (k + 0) (11 * k + 9) 5)
  rw [show (11 * k + 9 : ℕ) = (11 * k + 8) + 1 from by ring]
  apply stepStar_trans (base_s5_r1 (11 * k + 8))
  rw [show 22 * k + 17 = 2 * (11 * k + 8) + 1 from by ring]; finish

/-- Canonical advance for `c ≡ 11 (mod 12)`, `d = 0`: `c = 12k+11 ↦ 22k+18`. -/
theorem macro_d0_j11 (k : ℕ) : (⟨0, 0, 12 * k + 11, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 22 * k + 18, 0⟩ := by
  rw [show (12 * k + 11 : ℕ) = (12 * k + 9) + 2 from by ring]
  apply stepPlus_stepStar_stepPlus (upPhase0 (12 * k + 9))
  rw [show ((12 * k + 9) + 3 : ℕ) = 0 + 2 * (6 * k + 6) from by ring]
  apply stepStar_trans (bdrain (6 * k + 6) ((12 * k + 9) + 1) 0 0)
  rw [show ((12 * k + 9) + 1 : ℕ) = (11 * k + 9) + (k + 1) from by ring,
     show (0 : ℕ) + (6 * k + 6) = 0 + 6 * (k + 1) from by ring]
  apply stepStar_trans (breduce0 (k + 1) (11 * k + 9) 0)
  apply stepStar_trans (escalator0 (11 * k + 9) 0)
  rw [show 22 * k + 18 = 0 + 2 * (11 * k + 9) from by ring]; finish

/-- Canonical advance for `c ≡ 0 (mod 12)`, `d = 1`: `c = 12k+12 ↦ 22k+23`. -/
theorem macro_d1_j0 (k : ℕ) : (⟨0, 0, 12 * k + 12, 1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 22 * k + 23, 0⟩ := by
  rw [show (12 * k + 12 : ℕ) = (12 * k + 10) + 2 from by ring]
  apply stepPlus_stepStar_stepPlus (upPhase1 (12 * k + 10))
  rw [show ((12 * k + 10) + 4 : ℕ) = 0 + 2 * (6 * k + 7) from by ring]
  apply stepStar_trans (bdrain (6 * k + 7) ((12 * k + 10) + 1) 0 0)
  rw [show ((12 * k + 10) + 1 : ℕ) = (11 * k + 10) + (k + 1) from by ring,
     show (0 : ℕ) + (6 * k + 7) = 1 + 6 * (k + 1) from by ring]
  apply stepStar_trans (breduce0 (k + 1) (11 * k + 10) 1)
  rw [show (11 * k + 10 : ℕ) = (11 * k + 9) + 1 from by ring]
  apply stepStar_trans (base_s1_r0 (11 * k + 9))
  rw [show 22 * k + 23 = 2 * (11 * k + 9) + 5 from by ring]; finish

/-- Canonical advance for `c ≡ 1 (mod 12)`, `d = 1`: `c = 12k+13 ↦ 22k+25`. -/
theorem macro_d1_j1 (k : ℕ) : (⟨0, 0, 12 * k + 13, 1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 22 * k + 25, 1⟩ := by
  rw [show (12 * k + 13 : ℕ) = (12 * k + 11) + 2 from by ring]
  apply stepPlus_stepStar_stepPlus (upPhase1 (12 * k + 11))
  rw [show ((12 * k + 11) + 4 : ℕ) = 1 + 2 * (6 * k + 7) from by ring]
  apply stepStar_trans (bdrain (6 * k + 7) ((12 * k + 11) + 1) 0 1)
  rw [show ((12 * k + 11) + 1 : ℕ) = (11 * k + 11) + (k + 1) from by ring,
     show (0 : ℕ) + (6 * k + 7) = 1 + 6 * (k + 1) from by ring]
  apply stepStar_trans (breduce1 (k + 1) (11 * k + 11) 1)
  rw [show (11 * k + 11 : ℕ) = (11 * k + 10) + 1 from by ring]
  apply stepStar_trans (base_s1_r1 (11 * k + 10))
  rw [show 22 * k + 25 = 2 * (11 * k + 10) + 5 from by ring]; finish

/-- Canonical advance for `c ≡ 2 (mod 12)`, `d = 1`: `c = 12k+2 ↦ 22k+3`. -/
theorem macro_d1_j2 (k : ℕ) : (⟨0, 0, 12 * k + 2, 1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 22 * k + 3, 0⟩ := by
  rw [show (12 * k + 2 : ℕ) = (12 * k + 0) + 2 from by ring]
  apply stepPlus_stepStar_stepPlus (upPhase1 (12 * k + 0))
  rw [show ((12 * k + 0) + 4 : ℕ) = 0 + 2 * (6 * k + 2) from by ring]
  apply stepStar_trans (bdrain (6 * k + 2) ((12 * k + 0) + 1) 0 0)
  rw [show ((12 * k + 0) + 1 : ℕ) = (11 * k + 1) + (k + 0) from by ring,
     show (0 : ℕ) + (6 * k + 2) = 2 + 6 * (k + 0) from by ring]
  apply stepStar_trans (breduce0 (k + 0) (11 * k + 1) 2)
  rw [show (11 * k + 1 : ℕ) = (11 * k + 0) + 1 from by ring]
  apply stepStar_trans (base_s2_r0 (11 * k + 0))
  rw [show 22 * k + 3 = 2 * (11 * k + 0) + 3 from by ring]; finish

/-- Canonical advance for `c ≡ 3 (mod 12)`, `d = 1`: `c = 12k+3 ↦ 22k+5`. -/
theorem macro_d1_j3 (k : ℕ) : (⟨0, 0, 12 * k + 3, 1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 22 * k + 5, 1⟩ := by
  rw [show (12 * k + 3 : ℕ) = (12 * k + 1) + 2 from by ring]
  apply stepPlus_stepStar_stepPlus (upPhase1 (12 * k + 1))
  rw [show ((12 * k + 1) + 4 : ℕ) = 1 + 2 * (6 * k + 2) from by ring]
  apply stepStar_trans (bdrain (6 * k + 2) ((12 * k + 1) + 1) 0 1)
  rw [show ((12 * k + 1) + 1 : ℕ) = (11 * k + 2) + (k + 0) from by ring,
     show (0 : ℕ) + (6 * k + 2) = 2 + 6 * (k + 0) from by ring]
  apply stepStar_trans (breduce1 (k + 0) (11 * k + 2) 2)
  rw [show (11 * k + 2 : ℕ) = (11 * k + 1) + 1 from by ring]
  apply stepStar_trans (base_s2_r1 (11 * k + 1))
  rw [show 22 * k + 5 = 2 * (11 * k + 1) + 3 from by ring]; finish

/-- Canonical advance for `c ≡ 4 (mod 12)`, `d = 1`: `c = 12k+4 ↦ 22k+5`. -/
theorem macro_d1_j4 (k : ℕ) : (⟨0, 0, 12 * k + 4, 1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 22 * k + 5, 0⟩ := by
  rw [show (12 * k + 4 : ℕ) = (12 * k + 2) + 2 from by ring]
  apply stepPlus_stepStar_stepPlus (upPhase1 (12 * k + 2))
  rw [show ((12 * k + 2) + 4 : ℕ) = 0 + 2 * (6 * k + 3) from by ring]
  apply stepStar_trans (bdrain (6 * k + 3) ((12 * k + 2) + 1) 0 0)
  rw [show ((12 * k + 2) + 1 : ℕ) = (11 * k + 3) + (k + 0) from by ring,
     show (0 : ℕ) + (6 * k + 3) = 3 + 6 * (k + 0) from by ring]
  apply stepStar_trans (breduce0 (k + 0) (11 * k + 3) 3)
  rw [show (11 * k + 3 : ℕ) = (11 * k + 2) + 1 from by ring]
  apply stepStar_trans (base_s3_r0 (11 * k + 2))
  rw [show 22 * k + 5 = 2 * (11 * k + 2) + 1 from by ring]; finish

/-- Canonical advance for `c ≡ 5 (mod 12)`, `d = 1`: `c = 12k+5 ↦ 22k+7`. -/
theorem macro_d1_j5 (k : ℕ) : (⟨0, 0, 12 * k + 5, 1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 22 * k + 7, 1⟩ := by
  rw [show (12 * k + 5 : ℕ) = (12 * k + 3) + 2 from by ring]
  apply stepPlus_stepStar_stepPlus (upPhase1 (12 * k + 3))
  rw [show ((12 * k + 3) + 4 : ℕ) = 1 + 2 * (6 * k + 3) from by ring]
  apply stepStar_trans (bdrain (6 * k + 3) ((12 * k + 3) + 1) 0 1)
  rw [show ((12 * k + 3) + 1 : ℕ) = (11 * k + 4) + (k + 0) from by ring,
     show (0 : ℕ) + (6 * k + 3) = 3 + 6 * (k + 0) from by ring]
  apply stepStar_trans (breduce1 (k + 0) (11 * k + 4) 3)
  rw [show (11 * k + 4 : ℕ) = (11 * k + 3) + 1 from by ring]
  apply stepStar_trans (base_s3_r1 (11 * k + 3))
  rw [show 22 * k + 7 = 2 * (11 * k + 3) + 1 from by ring]; finish

/-- Canonical advance for `c ≡ 6 (mod 12)`, `d = 1`: `c = 12k+6 ↦ 22k+13`. -/
theorem macro_d1_j6 (k : ℕ) : (⟨0, 0, 12 * k + 6, 1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 22 * k + 13, 1⟩ := by
  rw [show (12 * k + 6 : ℕ) = (12 * k + 4) + 2 from by ring]
  apply stepPlus_stepStar_stepPlus (upPhase1 (12 * k + 4))
  rw [show ((12 * k + 4) + 4 : ℕ) = 0 + 2 * (6 * k + 4) from by ring]
  apply stepStar_trans (bdrain (6 * k + 4) ((12 * k + 4) + 1) 0 0)
  rw [show ((12 * k + 4) + 1 : ℕ) = (11 * k + 5) + (k + 0) from by ring,
     show (0 : ℕ) + (6 * k + 4) = 4 + 6 * (k + 0) from by ring]
  apply stepStar_trans (breduce0 (k + 0) (11 * k + 5) 4)
  rw [show (11 * k + 5 : ℕ) = (11 * k + 4) + 1 from by ring]
  apply stepStar_trans (base_s4_r0 (11 * k + 4))
  rw [show 22 * k + 13 = 2 * (11 * k + 4) + 5 from by ring]; finish

/-- Canonical advance for `c ≡ 7 (mod 12)`, `d = 1`: `c = 12k+7 ↦ 22k+13`. -/
theorem macro_d1_j7 (k : ℕ) : (⟨0, 0, 12 * k + 7, 1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 22 * k + 13, 0⟩ := by
  rw [show (12 * k + 7 : ℕ) = (12 * k + 5) + 2 from by ring]
  apply stepPlus_stepStar_stepPlus (upPhase1 (12 * k + 5))
  rw [show ((12 * k + 5) + 4 : ℕ) = 1 + 2 * (6 * k + 4) from by ring]
  apply stepStar_trans (bdrain (6 * k + 4) ((12 * k + 5) + 1) 0 1)
  rw [show ((12 * k + 5) + 1 : ℕ) = (11 * k + 6) + (k + 0) from by ring,
     show (0 : ℕ) + (6 * k + 4) = 4 + 6 * (k + 0) from by ring]
  apply stepStar_trans (breduce1 (k + 0) (11 * k + 6) 4)
  rw [show (11 * k + 6 : ℕ) = (11 * k + 5) + 1 from by ring]
  apply stepStar_trans (base_s4_r1 (11 * k + 5))
  rw [show 22 * k + 13 = 2 * (11 * k + 5) + 3 from by ring]; finish

/-- Canonical advance for `c ≡ 8 (mod 12)`, `d = 1`: `c = 12k+8 ↦ 22k+15`. -/
theorem macro_d1_j8 (k : ℕ) : (⟨0, 0, 12 * k + 8, 1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 22 * k + 15, 1⟩ := by
  rw [show (12 * k + 8 : ℕ) = (12 * k + 6) + 2 from by ring]
  apply stepPlus_stepStar_stepPlus (upPhase1 (12 * k + 6))
  rw [show ((12 * k + 6) + 4 : ℕ) = 0 + 2 * (6 * k + 5) from by ring]
  apply stepStar_trans (bdrain (6 * k + 5) ((12 * k + 6) + 1) 0 0)
  rw [show ((12 * k + 6) + 1 : ℕ) = (11 * k + 7) + (k + 0) from by ring,
     show (0 : ℕ) + (6 * k + 5) = 5 + 6 * (k + 0) from by ring]
  apply stepStar_trans (breduce0 (k + 0) (11 * k + 7) 5)
  rw [show (11 * k + 7 : ℕ) = (11 * k + 6) + 1 from by ring]
  apply stepStar_trans (base_s5_r0 (11 * k + 6))
  rw [show 22 * k + 15 = 2 * (11 * k + 6) + 3 from by ring]; finish

/-- Canonical advance for `c ≡ 9 (mod 12)`, `d = 1`: `c = 12k+9 ↦ 22k+15`. -/
theorem macro_d1_j9 (k : ℕ) : (⟨0, 0, 12 * k + 9, 1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 22 * k + 15, 0⟩ := by
  rw [show (12 * k + 9 : ℕ) = (12 * k + 7) + 2 from by ring]
  apply stepPlus_stepStar_stepPlus (upPhase1 (12 * k + 7))
  rw [show ((12 * k + 7) + 4 : ℕ) = 1 + 2 * (6 * k + 5) from by ring]
  apply stepStar_trans (bdrain (6 * k + 5) ((12 * k + 7) + 1) 0 1)
  rw [show ((12 * k + 7) + 1 : ℕ) = (11 * k + 8) + (k + 0) from by ring,
     show (0 : ℕ) + (6 * k + 5) = 5 + 6 * (k + 0) from by ring]
  apply stepStar_trans (breduce1 (k + 0) (11 * k + 8) 5)
  rw [show (11 * k + 8 : ℕ) = (11 * k + 7) + 1 from by ring]
  apply stepStar_trans (base_s5_r1 (11 * k + 7))
  rw [show 22 * k + 15 = 2 * (11 * k + 7) + 1 from by ring]; finish

/-- Canonical advance for `c ≡ 10 (mod 12)`, `d = 1`: `c = 12k+10 ↦ 22k+16`. -/
theorem macro_d1_j10 (k : ℕ) : (⟨0, 0, 12 * k + 10, 1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 22 * k + 16, 0⟩ := by
  rw [show (12 * k + 10 : ℕ) = (12 * k + 8) + 2 from by ring]
  apply stepPlus_stepStar_stepPlus (upPhase1 (12 * k + 8))
  rw [show ((12 * k + 8) + 4 : ℕ) = 0 + 2 * (6 * k + 6) from by ring]
  apply stepStar_trans (bdrain (6 * k + 6) ((12 * k + 8) + 1) 0 0)
  rw [show ((12 * k + 8) + 1 : ℕ) = (11 * k + 8) + (k + 1) from by ring,
     show (0 : ℕ) + (6 * k + 6) = 0 + 6 * (k + 1) from by ring]
  apply stepStar_trans (breduce0 (k + 1) (11 * k + 8) 0)
  apply stepStar_trans (escalator0 (11 * k + 8) 0)
  rw [show 22 * k + 16 = 0 + 2 * (11 * k + 8) from by ring]; finish

/-- Canonical advance for `c ≡ 11 (mod 12)`, `d = 1`: `c = 12k+11 ↦ 22k+18`. -/
theorem macro_d1_j11 (k : ℕ) : (⟨0, 0, 12 * k + 11, 1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 22 * k + 18, 1⟩ := by
  rw [show (12 * k + 11 : ℕ) = (12 * k + 9) + 2 from by ring]
  apply stepPlus_stepStar_stepPlus (upPhase1 (12 * k + 9))
  rw [show ((12 * k + 9) + 4 : ℕ) = 1 + 2 * (6 * k + 6) from by ring]
  apply stepStar_trans (bdrain (6 * k + 6) ((12 * k + 9) + 1) 0 1)
  rw [show ((12 * k + 9) + 1 : ℕ) = (11 * k + 9) + (k + 1) from by ring,
     show (0 : ℕ) + (6 * k + 6) = 0 + 6 * (k + 1) from by ring]
  apply stepStar_trans (breduce1 (k + 1) (11 * k + 9) 0)
  apply stepStar_trans (escalator1 (11 * k + 9) 0)
  rw [show 22 * k + 18 = 0 + 2 * (11 * k + 9) from by ring]; finish

/-- Every canonical state `(0,0,c,d)` with `c ≥ 2`, `d ≤ 1` advances to another
such canonical state. -/
theorem advance (c d : ℕ) (hc : 2 ≤ c) (hd : d ≤ 1) :
    ∃ c' d', 2 ≤ c' ∧ d' ≤ 1 ∧ (⟨0, 0, c, d⟩ : Q) [fm]⊢⁺ ⟨0, 0, c', d'⟩ := by
  obtain ⟨k, j, hj, rfl⟩ : ∃ k j, j < 12 ∧ c = 12 * k + j :=
    ⟨c / 12, c % 12, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod c 12).symm⟩
  interval_cases d <;> interval_cases j
  · obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [show 12 * (k + 1) + 0 = 12 * k + 12 from by ring]
    exact ⟨22 * k + 20, 1, by omega, by omega, macro_d0_j0 k⟩
  · obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [show 12 * (k + 1) + 1 = 12 * k + 13 from by ring]
    exact ⟨22 * k + 25, 0, by omega, by omega, macro_d0_j1 k⟩
  · exact ⟨22 * k + 5, 1, by omega, by omega, macro_d0_j2 k⟩
  · exact ⟨22 * k + 5, 0, by omega, by omega, macro_d0_j3 k⟩
  · exact ⟨22 * k + 7, 1, by omega, by omega, macro_d0_j4 k⟩
  · exact ⟨22 * k + 7, 0, by omega, by omega, macro_d0_j5 k⟩
  · exact ⟨22 * k + 9, 1, by omega, by omega, macro_d0_j6 k⟩
  · exact ⟨22 * k + 15, 1, by omega, by omega, macro_d0_j7 k⟩
  · exact ⟨22 * k + 15, 0, by omega, by omega, macro_d0_j8 k⟩
  · exact ⟨22 * k + 17, 1, by omega, by omega, macro_d0_j9 k⟩
  · exact ⟨22 * k + 17, 0, by omega, by omega, macro_d0_j10 k⟩
  · exact ⟨22 * k + 18, 0, by omega, by omega, macro_d0_j11 k⟩
  · obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [show 12 * (k + 1) + 0 = 12 * k + 12 from by ring]
    exact ⟨22 * k + 23, 0, by omega, by omega, macro_d1_j0 k⟩
  · obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [show 12 * (k + 1) + 1 = 12 * k + 13 from by ring]
    exact ⟨22 * k + 25, 1, by omega, by omega, macro_d1_j1 k⟩
  · exact ⟨22 * k + 3, 0, by omega, by omega, macro_d1_j2 k⟩
  · exact ⟨22 * k + 5, 1, by omega, by omega, macro_d1_j3 k⟩
  · exact ⟨22 * k + 5, 0, by omega, by omega, macro_d1_j4 k⟩
  · exact ⟨22 * k + 7, 1, by omega, by omega, macro_d1_j5 k⟩
  · exact ⟨22 * k + 13, 1, by omega, by omega, macro_d1_j6 k⟩
  · exact ⟨22 * k + 13, 0, by omega, by omega, macro_d1_j7 k⟩
  · exact ⟨22 * k + 15, 1, by omega, by omega, macro_d1_j8 k⟩
  · exact ⟨22 * k + 15, 0, by omega, by omega, macro_d1_j9 k⟩
  · exact ⟨22 * k + 16, 0, by omega, by omega, macro_d1_j10 k⟩
  · exact ⟨22 * k + 18, 1, by omega, by omega, macro_d1_j11 k⟩

/-- Opening: `c₀` reaches the first canonical state `(0,0,2,0)` via a single `R4`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 2, 0⟩ : Q) := by
  execute fm 1

/-- The machine does not halt. -/
theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts bootstrap
  apply progress_nonhalt (fun q => ∃ c d, 2 ≤ c ∧ d ≤ 1 ∧ q = (⟨0, 0, c, d⟩ : Q))
  · rintro q ⟨c, d, hc, hd, rfl⟩
    obtain ⟨c', d', hc', hd', htr⟩ := advance c d hc hd
    exact ⟨⟨0, 0, c', d'⟩, ⟨c', d', hc', hd', rfl⟩, htr⟩
  · exact ⟨2, 0, by norm_num, by norm_num, rfl⟩

end Sz23_694_unofficial_12
