import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #13: [1/15, 14/3, 9/55, 5/7, 121/2, 25/11]

Vector representation:
```
 0 -1 -1  0  0
 1 -1  0  1  0
 0  2 -1  0 -1
 0  0  1 -1  0
-1  0  0  0  2
 0  0  2  0 -1
```

This Fractran program doesn't halt.

## Orbit structure

Writing states as `(a,b,c,d,e)`, the orbit passes through the canonical family
`(0,0,0,0,E)` (only register `e` nonzero). From such a state a fully understood
cascade runs:

* **Churn** (`R6,R3,R1,R2`, then an `R4,R3,R2,R2` inner loop, then an `R4` drain):
  `(0,0,0,0,E+2) ⊢⁺ (2E+1, 0, E+1, 0, 0)`.
* **Drain round** (`R5` then `R3,R1,R1,R3,R1,R1`): each round spends one unit of
  `a` to remove six units of `c`, `(X+1,0,C+6,0,0) ⊢* (X,0,C,0,0)`.
* **Small-`c` handlers** turn the leftover `c ∈ {0,1,3}` into the next canonical
  state (an `(a,0,0,0,0)` that `R5`-drains back to `(0,0,0,0,2a)`).

The reachable `E`-sequence is `2, 7, 20, 73, 262, 955, 3496, 12813, …`.  After
`E = 12813` the leftover residue is `c = 2`, and the drain enters a genuine
infinite loop `(X,0,2,0,0) ⊢⁺ (X+3,0,2,0,0)` in which `a` grows by two forever.
Following the finite canonical chain into this loop proves non-halting.

Author: Claude Opus 4.8
Tokens used: 140919
-/

namespace Sz23_694_unofficial_13

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+1, b, c, d+1, e⟩
  | ⟨a, b, c+1, d, e+1⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d, e+2⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+2, d, e⟩
  | _ => none

/-- Inner loop (`R4,R3,R2,R2`): each round moves one unit of `e` into `a`/`d`. -/
theorem inner : ∀ X A D, (⟨A, 0, 0, D + 1, X⟩ : Q) [fm]⊢* ⟨A + 2 * X, 0, 0, D + 1 + X, 0⟩ := by
  intro X
  induction X with
  | zero =>
    intro A D
    rw [show A + 2 * 0 = A from by ring, show D + 1 + 0 = D + 1 from by ring]
    finish
  | succ X ih =>
    intro A D
    step fm; step fm; step fm; step fm
    apply stepStar_trans (ih (A + 2) (D + 1))
    rw [show (A + 2) + 2 * X = A + 2 * (X + 1) from by ring,
      show (D + 1) + 1 + X = D + 1 + (X + 1) from by ring]
    finish

/-- `d`-drain (`R4` repeated): with `b = e = 0`, all of `d` moves into `c`. -/
theorem r4drain : ∀ D A C, (⟨A, 0, C, D, 0⟩ : Q) [fm]⊢* ⟨A, 0, C + D, 0, 0⟩ := by
  intro D
  induction D with
  | zero =>
    intro A C
    rw [show C + 0 = C from by ring]
    finish
  | succ D ih =>
    intro A C
    step fm
    apply stepStar_trans (ih A (C + 1))
    rw [show (C + 1) + D = C + (D + 1) from by ring]
    finish

/-- `a`-drain (`R5` repeated): with `b = c = d = 0`, all of `a` moves into `e`. -/
theorem r5drain : ∀ Y E, (⟨Y, 0, 0, 0, E⟩ : Q) [fm]⊢* ⟨0, 0, 0, 0, E + 2 * Y⟩ := by
  intro Y
  induction Y with
  | zero =>
    intro E
    rw [show E + 2 * 0 = E from by ring]
    finish
  | succ Y ih =>
    intro E
    step fm
    apply stepStar_trans (ih (E + 2))
    rw [show (E + 2) + 2 * Y = E + 2 * (Y + 1) from by ring]
    finish

/-- Churn: move all of `e` into `a` (doubled) and `c`. -/
theorem churn : ∀ E, (⟨0, 0, 0, 0, E + 2⟩ : Q) [fm]⊢⁺ ⟨2 * E + 1, 0, E + 1, 0, 0⟩ := by
  intro E
  step fm; step fm; step fm; step fm
  apply stepStar_trans (inner E 1 0)
  apply stepStar_trans (r4drain (0 + 1 + E) (1 + 2 * E) 0)
  rw [show (1 + 2 * E) = 2 * E + 1 from by ring, show 0 + (0 + 1 + E) = E + 1 from by ring]
  finish

/-- One drain round: spend one unit of `a` to remove six units of `c`. -/
theorem round : ∀ X C, (⟨X + 1, 0, C + 6, 0, 0⟩ : Q) [fm]⊢* ⟨X, 0, C, 0, 0⟩ := by
  intro X C
  step fm; step fm; step fm; step fm; step fm; step fm; step fm
  finish

/-- Iterated drain rounds. -/
theorem rounds : ∀ m X C, (⟨X + m, 0, C + 6 * m, 0, 0⟩ : Q) [fm]⊢* ⟨X, 0, C, 0, 0⟩ := by
  intro m
  induction m with
  | zero =>
    intro X C
    rw [show X + 0 = X from by ring, show C + 6 * 0 = C from by ring]
    finish
  | succ m ih =>
    intro X C
    rw [show X + (m + 1) = (X + m) + 1 from by ring,
      show C + 6 * (m + 1) = (C + 6 * m) + 6 from by ring]
    apply stepStar_trans (round (X + m) (C + 6 * m))
    exact ih X C

/-- Leftover `c = 1`: reaches a leftover `c = 3` state. -/
theorem handler1 : ∀ Y, (⟨Y + 1, 0, 1, 0, 0⟩ : Q) [fm]⊢⁺ ⟨Y + 4, 0, 3, 0, 0⟩ := by
  intro Y
  step fm; step fm; step fm; step fm
  apply stepStar_trans (inner 1 (Y + 2) 1)
  rw [show (Y + 2) + 2 * 1 = Y + 4 from by ring, show 1 + 1 + 1 = 3 from by ring]
  apply stepStar_trans (r4drain 3 (Y + 4) 0)
  rw [show (0 : ℕ) + 3 = 3 from by ring]
  finish

/-- Leftover `c = 3`: reaches the next canonical `e`-state. -/
theorem handler3 : ∀ Z, (⟨Z + 1, 0, 3, 0, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 0, 2 * Z + 1⟩ := by
  intro Z
  step fm; step fm; step fm; step fm
  apply stepStar_trans (r5drain Z 1)
  rw [show 1 + 2 * Z = 2 * Z + 1 from by ring]
  finish

/-- The escape loop: `a` grows by two forever with `c` stuck at `2`. -/
theorem escape : ∀ X, (⟨X + 1, 0, 2, 0, 0⟩ : Q) [fm]⊢⁺ ⟨X + 3, 0, 2, 0, 0⟩ := by
  intro X
  step fm; step fm; step fm; step fm; step fm
  step fm; step fm; step fm; step fm; step fm
  finish

/-- Bootstrap: `c₀` reaches the first canonical `e`-state. -/
theorem boot : c₀ [fm]⊢* (⟨0, 0, 0, 0, 2⟩ : Q) := by
  execute fm 1

theorem l1 : (⟨0, 0, 0, 0, 2⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 0, 7⟩ :=
  stepPlus_trans (churn 0) (stepPlus_trans (handler1 0) (handler3 3))

theorem l2 : (⟨0, 0, 0, 0, 7⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 0, 20⟩ :=
  stepPlus_stepStar_stepPlus (churn 5) (stepStar_trans (rounds 1 10 0) (r5drain 10 0))

theorem l3 : (⟨0, 0, 0, 0, 20⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 0, 73⟩ :=
  stepPlus_trans (churn 18)
    (stepStar_stepPlus_stepPlus (rounds 3 34 1)
      (stepPlus_trans (handler1 33) (handler3 36)))

theorem l4 : (⟨0, 0, 0, 0, 73⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 0, 262⟩ :=
  stepPlus_stepStar_stepPlus (churn 71) (stepStar_trans (rounds 12 131 0) (r5drain 131 0))

theorem l5 : (⟨0, 0, 0, 0, 262⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 0, 955⟩ :=
  stepPlus_trans (churn 260)
    (stepStar_stepPlus_stepPlus (rounds 43 478 3) (handler3 477))

theorem l6 : (⟨0, 0, 0, 0, 955⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 0, 3496⟩ :=
  stepPlus_stepStar_stepPlus (churn 953) (stepStar_trans (rounds 159 1748 0) (r5drain 1748 0))

theorem l7 : (⟨0, 0, 0, 0, 3496⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 0, 12813⟩ :=
  stepPlus_trans (churn 3494)
    (stepStar_stepPlus_stepPlus (rounds 582 6407 3) (handler3 6406))

theorem l8 : (⟨0, 0, 0, 0, 12813⟩ : Q) [fm]⊢⁺ ⟨23488, 0, 2, 0, 0⟩ :=
  stepPlus_stepStar_stepPlus (churn 12811) (rounds 2135 23488 2)

/-- The full finite chain from `c₀` into the escape loop. -/
theorem chain : c₀ [fm]⊢* (⟨23488, 0, 2, 0, 0⟩ : Q) := by
  apply stepStar_trans boot
  apply stepPlus_stepStar
  exact stepPlus_trans l1 (stepPlus_trans l2 (stepPlus_trans l3 (stepPlus_trans l4
    (stepPlus_trans l5 (stepPlus_trans l6 (stepPlus_trans l7 l8))))))

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts chain
  apply progress_nonhalt_simple (fm := fm) (fun n => (⟨n + 1, 0, 2, 0, 0⟩ : Q)) 23487
  intro n
  exact ⟨n + 2, escape n⟩

end Sz23_694_unofficial_13
