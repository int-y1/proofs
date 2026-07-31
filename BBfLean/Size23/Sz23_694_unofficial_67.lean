import BBfLean.FM
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# sz23_694_unofficial #67: [1/45, 1372/15, 3/49, 55/2, 3/11]

Vector representation:
```
 0 -2 -1  0  0
 2 -1 -1  3  0
 0  1  0 -2  0
-1  0  1  0  1
 0  1  0  0 -1
```

This Fractran program doesn't halt.

## Orbit structure

The reachable orbit runs through the canonical family `(0, 0, c, d, e)` with
`d ∈ {0, 1}` (registers `a` and `b` empty). Restricting attention to the
sub-family `d = 0` makes the index map on `c` look Collatz-like (a factor
`≈ 7/4` with irregular rounding); but on the *full* family `(0, 0, c, d, e)` the
machine advances by a clean affine map that depends only on `c mod 4` and `d`.
Writing `c = 4·k + j`, every canonical state steps to another canonical state
with `c' ≈ 7·c/4 ≥ 1`, `d' ∈ {0, 1}`, and `e` strictly increasing: the size
register `c` grows on every macro-step and never collapses, so the machine runs
forever.

## Proof structure

Each canonical macro-step `(0,0,c,d,e) ⊢⁺ (0,0,c',d',e')` decomposes into phases,
captured by the reusable lemmas below:

* **Up phase** (`upPhase0`/`upPhase1`, `R5` then the `R2,R3` growth chain
  `chainUp`): moves all of `c` into `a` (doubling it) while `d` grows.
* **`d`-drain** (`bdrain`, `R3` repeated): halves the accumulated `d` into `b`.
* **`b`-reduce super-round** (`breduce0`/`breduce1`, `R4,R1`): each round spends
  one unit of `a` to remove two units of `b`, leaving `b ∈ {0,1}`.
* **Base case** (`base_r0`/`base_r1`) for an odd leftover `b`, followed by the
  **`a`-escalator** (`escalator0`/`escalator1`, `R4` repeated) that refills `c`.

`macro_jJ_dD` assembles these into the canonical advance for every residue class
`j = c mod 4` and parity `d`, `advance` dispatches on `(c mod 4, d)`, and
`progress_nonhalt` turns the covered transition table into `¬halts`.

Author: Claude Opus 4.8
Tokens used: 188677
-/

namespace Sz23_694_unofficial_67

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+2, c+1, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+2, b, c, d+3, e⟩
  | ⟨a, b, c, d+2, e⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+1, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b+1, c, d, e⟩
  | _ => none

/-- Up-chain (`R2` then `R3` repeated): each unit of `c` is consumed to grow `a`
by two and `d` by one, finishing with `c = 0`. -/
theorem chainUp : ∀ m a d e, (⟨a, 1, m + 1, d, e⟩ : Q) [fm]⊢* ⟨a + 2 * (m + 1), 0, 0, d + m + 3, e⟩ := by
  intro m; induction m with
  | zero =>
    intro a d e
    step fm
    rw [show a + 2 * (0 + 1) = a + 2 from by ring, show d + 0 + 3 = d + 3 from by ring]; finish
  | succ m ih =>
    intro a d e
    step fm; step fm
    apply stepStar_trans (ih (a + 2) (d + 1) e)
    rw [show a + 2 + 2 * (m + 1) = a + 2 * (m + 1 + 1) from by ring,
      show d + 1 + m + 3 = d + (m + 1) + 3 from by ring]; finish

/-- `d`-drain (`R3` repeated): with `c = 0`, every two units of `d` move one unit
into `b`. -/
theorem bdrain : ∀ k a b r e, (⟨a, b, 0, r + 2 * k, e⟩ : Q) [fm]⊢* ⟨a, b + k, 0, r, e⟩ := by
  intro k; induction k with
  | zero => intro a b r e; rw [show r + 2 * 0 = r from by ring, show b + 0 = b from by ring]; finish
  | succ k ih =>
    intro a b r e
    rw [show r + 2 * (k + 1) = (r + 2 * k) + 2 from by ring]
    step fm
    apply stepStar_trans (ih a (b + 1) r e)
    rw [show b + 1 + k = b + (k + 1) from by ring]; finish

/-- `b`-reduce super-round (`R4,R1`) with `d = 0`: each round spends one unit of
`a` to remove two units of `b`. -/
theorem breduce0 : ∀ k a b e, (⟨a + k, b + 2 * k, 0, 0, e⟩ : Q) [fm]⊢* ⟨a, b, 0, 0, e + k⟩ := by
  intro k; induction k with
  | zero => intro a b e; rw [show a + 0 = a from by ring, show b + 2 * 0 = b from by ring,
      show e + 0 = e from by ring]; finish
  | succ k ih =>
    intro a b e
    rw [show a + (k + 1) = (a + k) + 1 from by ring,
      show b + 2 * (k + 1) = (b + 2 * k) + 2 from by ring]
    step fm; step fm
    rw [show e + (k + 1) = (e + 1) + k from by ring]
    exact ih a b (e + 1)

/-- `b`-reduce super-round (`R4,R1`) with `d = 1`. -/
theorem breduce1 : ∀ k a b e, (⟨a + k, b + 2 * k, 0, 1, e⟩ : Q) [fm]⊢* ⟨a, b, 0, 1, e + k⟩ := by
  intro k; induction k with
  | zero => intro a b e; rw [show a + 0 = a from by ring, show b + 2 * 0 = b from by ring,
      show e + 0 = e from by ring]; finish
  | succ k ih =>
    intro a b e
    rw [show a + (k + 1) = (a + k) + 1 from by ring,
      show b + 2 * (k + 1) = (b + 2 * k) + 2 from by ring]
    step fm; step fm
    rw [show e + (k + 1) = (e + 1) + k from by ring]
    exact ih a b (e + 1)

/-- `a`-escalator (`R4` repeated) with `d = 0`: all of `a` is moved into `c`. -/
theorem escalator0 : ∀ a c e, (⟨a, 0, c, 0, e⟩ : Q) [fm]⊢* ⟨0, 0, c + a, 0, e + a⟩ := by
  intro a; induction a with
  | zero => intro c e; rw [show c + 0 = c from by ring, show e + 0 = e from by ring]; finish
  | succ a ih =>
    intro c e
    step fm
    apply stepStar_trans (ih (c + 1) (e + 1))
    rw [show c + 1 + a = c + (a + 1) from by ring, show e + 1 + a = e + (a + 1) from by ring]; finish

/-- `a`-escalator (`R4` repeated) with `d = 1`. -/
theorem escalator1 : ∀ a c e, (⟨a, 0, c, 1, e⟩ : Q) [fm]⊢* ⟨0, 0, c + a, 1, e + a⟩ := by
  intro a; induction a with
  | zero => intro c e; rw [show c + 0 = c from by ring, show e + 0 = e from by ring]; finish
  | succ a ih =>
    intro c e
    step fm
    apply stepStar_trans (ih (c + 1) (e + 1))
    rw [show c + 1 + a = c + (a + 1) from by ring, show e + 1 + a = e + (a + 1) from by ring]; finish

/-- Base case for an odd leftover `b = 1` with `d = 0`. -/
theorem base_r0 (a e : ℕ) : (⟨a + 1, 1, 0, 0, e⟩ : Q) [fm]⊢* ⟨a + 2, 0, 0, 0, e + 3⟩ := by
  step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm; finish

/-- Base case for an odd leftover `b = 1` with `d = 1`. -/
theorem base_r1 (a e : ℕ) : (⟨a + 1, 1, 0, 1, e⟩ : Q) [fm]⊢* ⟨a + 1, 0, 0, 0, e + 2⟩ := by
  step fm; step fm; step fm; step fm; step fm; step fm; finish

/-- Up macro with `d = 0`: `R5` then the growth chain. -/
theorem upPhase0 (m e : ℕ) : (⟨0, 0, m + 1, 0, e + 1⟩ : Q) [fm]⊢⁺ ⟨2 * (m + 1), 0, 0, m + 3, e⟩ := by
  step fm
  apply stepStar_trans (chainUp m 0 0 e)
  rw [show 0 + 2 * (m + 1) = 2 * (m + 1) from by ring, show 0 + m + 3 = m + 3 from by ring]; finish

/-- Up macro with `d = 1`. -/
theorem upPhase1 (m e : ℕ) : (⟨0, 0, m + 1, 1, e + 1⟩ : Q) [fm]⊢⁺ ⟨2 * (m + 1), 0, 0, m + 4, e⟩ := by
  step fm
  apply stepStar_trans (chainUp m 0 1 e)
  rw [show 0 + 2 * (m + 1) = 2 * (m + 1) from by ring, show 1 + m + 3 = m + 4 from by ring]; finish

/-- Canonical advance for `c ≡ 0 (mod 4)`, `d = 0`: `c = 4k+4 ↦ 7k+8`. -/
theorem macro_j0_d0 (k e : ℕ) :
    (⟨0, 0, 4 * k + 4, 0, e + 1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 7 * k + 8, 0, e + 8 * k + 12⟩ := by
  apply stepPlus_stepStar_stepPlus (upPhase0 (4 * k + 3) e)
  rw [show 2 * (4 * k + 3 + 1) = 8 * k + 8 from by ring,
    show 4 * k + 3 + 3 = 0 + 2 * (2 * k + 3) from by ring]
  apply stepStar_trans (bdrain (2 * k + 3) (8 * k + 8) 0 0 e)
  rw [show 8 * k + 8 = (7 * k + 7) + (k + 1) from by ring,
    show 0 + (2 * k + 3) = 1 + 2 * (k + 1) from by ring]
  apply stepStar_trans (breduce0 (k + 1) (7 * k + 7) 1 e)
  apply stepStar_trans (base_r0 (7 * k + 6) (e + (k + 1)))
  apply stepStar_trans (escalator0 (7 * k + 6 + 2) 0 (e + (k + 1) + 3))
  rw [show 0 + (7 * k + 6 + 2) = 7 * k + 8 from by ring,
    show e + (k + 1) + 3 + (7 * k + 6 + 2) = e + 8 * k + 12 from by ring]; finish

/-- Canonical advance for `c ≡ 0 (mod 4)`, `d = 1`: `c = 4k+4 ↦ 7k+7`. -/
theorem macro_j0_d1 (k e : ℕ) :
    (⟨0, 0, 4 * k + 4, 1, e + 1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 7 * k + 7, 0, e + 8 * k + 10⟩ := by
  apply stepPlus_stepStar_stepPlus (upPhase1 (4 * k + 3) e)
  rw [show 2 * (4 * k + 3 + 1) = 8 * k + 8 from by ring,
    show 4 * k + 3 + 4 = 1 + 2 * (2 * k + 3) from by ring]
  apply stepStar_trans (bdrain (2 * k + 3) (8 * k + 8) 0 1 e)
  rw [show 8 * k + 8 = (7 * k + 7) + (k + 1) from by ring,
    show 0 + (2 * k + 3) = 1 + 2 * (k + 1) from by ring]
  apply stepStar_trans (breduce1 (k + 1) (7 * k + 7) 1 e)
  apply stepStar_trans (base_r1 (7 * k + 6) (e + (k + 1)))
  apply stepStar_trans (escalator0 (7 * k + 6 + 1) 0 (e + (k + 1) + 2))
  rw [show 0 + (7 * k + 6 + 1) = 7 * k + 7 from by ring,
    show e + (k + 1) + 2 + (7 * k + 6 + 1) = e + 8 * k + 10 from by ring]; finish

/-- Canonical advance for `c ≡ 1 (mod 4)`, `d = 0`: `c = 4k+1 ↦ 7k+2`. -/
theorem macro_j1_d0 (k e : ℕ) :
    (⟨0, 0, 4 * k + 1, 0, e + 1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 7 * k + 2, 0, e + 8 * k + 4⟩ := by
  apply stepPlus_stepStar_stepPlus (upPhase0 (4 * k) e)
  rw [show 2 * (4 * k + 1) = 8 * k + 2 from by ring,
    show 4 * k + 3 = 1 + 2 * (2 * k + 1) from by ring]
  apply stepStar_trans (bdrain (2 * k + 1) (8 * k + 2) 0 1 e)
  rw [show 8 * k + 2 = (7 * k + 2) + k from by ring,
    show 0 + (2 * k + 1) = 1 + 2 * k from by ring]
  apply stepStar_trans (breduce1 k (7 * k + 2) 1 e)
  apply stepStar_trans (base_r1 (7 * k + 1) (e + k))
  apply stepStar_trans (escalator0 (7 * k + 1 + 1) 0 (e + k + 2))
  rw [show 0 + (7 * k + 1 + 1) = 7 * k + 2 from by ring,
    show e + k + 2 + (7 * k + 1 + 1) = e + 8 * k + 4 from by ring]; finish

/-- Canonical advance for `c ≡ 1 (mod 4)`, `d = 1`: `c = 4k+1 ↦ 7k+1`. -/
theorem macro_j1_d1 (k e : ℕ) :
    (⟨0, 0, 4 * k + 1, 1, e + 1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 7 * k + 1, 0, e + 8 * k + 2⟩ := by
  apply stepPlus_stepStar_stepPlus (upPhase1 (4 * k) e)
  rw [show 2 * (4 * k + 1) = 8 * k + 2 from by ring,
    show 4 * k + 4 = 0 + 2 * (2 * k + 2) from by ring]
  apply stepStar_trans (bdrain (2 * k + 2) (8 * k + 2) 0 0 e)
  rw [show 8 * k + 2 = (7 * k + 1) + (k + 1) from by ring,
    show 0 + (2 * k + 2) = 0 + 2 * (k + 1) from by ring]
  apply stepStar_trans (breduce0 (k + 1) (7 * k + 1) 0 e)
  apply stepStar_trans (escalator0 (7 * k + 1) 0 (e + (k + 1)))
  rw [show 0 + (7 * k + 1) = 7 * k + 1 from by ring,
    show e + (k + 1) + (7 * k + 1) = e + 8 * k + 2 from by ring]; finish

/-- Canonical advance for `c ≡ 2 (mod 4)`, `d = 0`: `c = 4k+2 ↦ 7k+3`. -/
theorem macro_j2_d0 (k e : ℕ) :
    (⟨0, 0, 4 * k + 2, 0, e + 1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 7 * k + 3, 0, e + 8 * k + 4⟩ := by
  apply stepPlus_stepStar_stepPlus (upPhase0 (4 * k + 1) e)
  rw [show 2 * (4 * k + 1 + 1) = 8 * k + 4 from by ring,
    show 4 * k + 1 + 3 = 0 + 2 * (2 * k + 2) from by ring]
  apply stepStar_trans (bdrain (2 * k + 2) (8 * k + 4) 0 0 e)
  rw [show 8 * k + 4 = (7 * k + 3) + (k + 1) from by ring,
    show 0 + (2 * k + 2) = 0 + 2 * (k + 1) from by ring]
  apply stepStar_trans (breduce0 (k + 1) (7 * k + 3) 0 e)
  apply stepStar_trans (escalator0 (7 * k + 3) 0 (e + (k + 1)))
  rw [show 0 + (7 * k + 3) = 7 * k + 3 from by ring,
    show e + (k + 1) + (7 * k + 3) = e + 8 * k + 4 from by ring]; finish

/-- Canonical advance for `c ≡ 2 (mod 4)`, `d = 1`: `c = 4k+2 ↦ 7k+3`. -/
theorem macro_j2_d1 (k e : ℕ) :
    (⟨0, 0, 4 * k + 2, 1, e + 1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 7 * k + 3, 1, e + 8 * k + 4⟩ := by
  apply stepPlus_stepStar_stepPlus (upPhase1 (4 * k + 1) e)
  rw [show 2 * (4 * k + 1 + 1) = 8 * k + 4 from by ring,
    show 4 * k + 1 + 4 = 1 + 2 * (2 * k + 2) from by ring]
  apply stepStar_trans (bdrain (2 * k + 2) (8 * k + 4) 0 1 e)
  rw [show 8 * k + 4 = (7 * k + 3) + (k + 1) from by ring,
    show 0 + (2 * k + 2) = 0 + 2 * (k + 1) from by ring]
  apply stepStar_trans (breduce1 (k + 1) (7 * k + 3) 0 e)
  apply stepStar_trans (escalator1 (7 * k + 3) 0 (e + (k + 1)))
  rw [show 0 + (7 * k + 3) = 7 * k + 3 from by ring,
    show e + (k + 1) + (7 * k + 3) = e + 8 * k + 4 from by ring]; finish

/-- Canonical advance for `c ≡ 3 (mod 4)`, `d = 0`: `c = 4k+3 ↦ 7k+5`. -/
theorem macro_j3_d0 (k e : ℕ) :
    (⟨0, 0, 4 * k + 3, 0, e + 1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 7 * k + 5, 1, e + 8 * k + 6⟩ := by
  apply stepPlus_stepStar_stepPlus (upPhase0 (4 * k + 2) e)
  rw [show 2 * (4 * k + 2 + 1) = 8 * k + 6 from by ring,
    show 4 * k + 2 + 3 = 1 + 2 * (2 * k + 2) from by ring]
  apply stepStar_trans (bdrain (2 * k + 2) (8 * k + 6) 0 1 e)
  rw [show 8 * k + 6 = (7 * k + 5) + (k + 1) from by ring,
    show 0 + (2 * k + 2) = 0 + 2 * (k + 1) from by ring]
  apply stepStar_trans (breduce1 (k + 1) (7 * k + 5) 0 e)
  apply stepStar_trans (escalator1 (7 * k + 5) 0 (e + (k + 1)))
  rw [show 0 + (7 * k + 5) = 7 * k + 5 from by ring,
    show e + (k + 1) + (7 * k + 5) = e + 8 * k + 6 from by ring]; finish

/-- Canonical advance for `c ≡ 3 (mod 4)`, `d = 1`: `c = 4k+3 ↦ 7k+6`. -/
theorem macro_j3_d1 (k e : ℕ) :
    (⟨0, 0, 4 * k + 3, 1, e + 1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 7 * k + 6, 0, e + 8 * k + 10⟩ := by
  apply stepPlus_stepStar_stepPlus (upPhase1 (4 * k + 2) e)
  rw [show 2 * (4 * k + 2 + 1) = 8 * k + 6 from by ring,
    show 4 * k + 2 + 4 = 0 + 2 * (2 * k + 3) from by ring]
  apply stepStar_trans (bdrain (2 * k + 3) (8 * k + 6) 0 0 e)
  rw [show 8 * k + 6 = (7 * k + 5) + (k + 1) from by ring,
    show 0 + (2 * k + 3) = 1 + 2 * (k + 1) from by ring]
  apply stepStar_trans (breduce0 (k + 1) (7 * k + 5) 1 e)
  apply stepStar_trans (base_r0 (7 * k + 4) (e + (k + 1)))
  apply stepStar_trans (escalator0 (7 * k + 4 + 2) 0 (e + (k + 1) + 3))
  rw [show 0 + (7 * k + 4 + 2) = 7 * k + 6 from by ring,
    show e + (k + 1) + 3 + (7 * k + 4 + 2) = e + 8 * k + 10 from by ring]; finish

/-- Every canonical state `(0,0,c,d,e)` with `c ≥ 1`, `d ≤ 1`, `e ≥ 1` advances to
another such canonical state. -/
theorem advance (c d e : ℕ) (hc : 1 ≤ c) (hd : d ≤ 1) (he : 1 ≤ e) :
    ∃ c' d' e', 1 ≤ c' ∧ d' ≤ 1 ∧ 1 ≤ e' ∧ (⟨0, 0, c, d, e⟩ : Q) [fm]⊢⁺ ⟨0, 0, c', d', e'⟩ := by
  obtain ⟨e, rfl⟩ : ∃ ep, e = ep + 1 := ⟨e - 1, by omega⟩
  obtain ⟨k, j, hj, rfl⟩ : ∃ k j, j < 4 ∧ c = 4 * k + j :=
    ⟨c / 4, c % 4, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod c 4).symm⟩
  interval_cases d <;> interval_cases j
  · obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [show 4 * (k + 1) + 0 = 4 * k + 4 from by ring]
    exact ⟨7 * k + 8, 0, e + 8 * k + 12, by omega, by omega, by omega, macro_j0_d0 k e⟩
  · exact ⟨7 * k + 2, 0, e + 8 * k + 4, by omega, by omega, by omega, macro_j1_d0 k e⟩
  · exact ⟨7 * k + 3, 0, e + 8 * k + 4, by omega, by omega, by omega, macro_j2_d0 k e⟩
  · exact ⟨7 * k + 5, 1, e + 8 * k + 6, by omega, by omega, by omega, macro_j3_d0 k e⟩
  · obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [show 4 * (k + 1) + 0 = 4 * k + 4 from by ring]
    exact ⟨7 * k + 7, 0, e + 8 * k + 10, by omega, by omega, by omega, macro_j0_d1 k e⟩
  · exact ⟨7 * k + 1, 0, e + 8 * k + 2, by omega, by omega, by omega, macro_j1_d1 k e⟩
  · exact ⟨7 * k + 3, 1, e + 8 * k + 4, by omega, by omega, by omega, macro_j2_d1 k e⟩
  · exact ⟨7 * k + 6, 0, e + 8 * k + 10, by omega, by omega, by omega, macro_j3_d1 k e⟩

/-- Opening: `c₀` reaches the first canonical state `(0,0,1,0,1)` via a single `R4`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 1, 0, 1⟩ : Q) := by
  execute fm 1

/-- The machine does not halt. -/
theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts bootstrap
  apply progress_nonhalt (fun q => ∃ c d e, 1 ≤ c ∧ d ≤ 1 ∧ 1 ≤ e ∧ q = (⟨0, 0, c, d, e⟩ : Q))
  · rintro q ⟨c, d, e, hc, hd, he, rfl⟩
    obtain ⟨c', d', e', hc', hd', he', htr⟩ := advance c d e hc hd he
    exact ⟨⟨0, 0, c', d', e'⟩, ⟨c', d', e', hc', hd', he', rfl⟩, htr⟩
  · exact ⟨1, 0, 1, by norm_num, by norm_num, by norm_num, rfl⟩

end Sz23_694_unofficial_67
