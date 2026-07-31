import BBfLean.FM
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# sz23_694_unofficial #69: [1/45, 196/15, 3/7, 125/2, 21/5]

Vector representation:
```
 0 -2 -1  0
 2 -1 -1  2
 0  1  0 -1
-1  0  3  0
 0  1 -1  1
```

This Fractran program doesn't halt.

## Orbit structure

The reachable orbit runs through the canonical family `(0, 0, c, 0)` (registers
`a`, `b`, `d` empty). Restricting attention to those states, the index map is
Collatz-like. But every canonical state `(0,0,c,0)` with `c ≥ 3` makes a clean
macro-step whose form depends only on `c mod 6`:

* For `c mod 6 ∈ {0,1,3,4,5}` it advances to another canonical state
  `(0,0,c',0)` with `c' ≥ 3` (and `c' ≈ 11 c / 2`), so the size register grows.
* For `c mod 6 = 2` the drain funnels into a genuine growing loop of states
  `(a,3,0,0) ⊢⁺ (a+3,3,0,0)` (register `a` grows by `3` forever), which never
  returns to the canonical family but also never halts.

Widening the invariant `P` to the union of both families makes every reachable
state advance to another `P`-state, so the machine runs forever.

## Proof structure

Each macro-step decomposes into reusable phases:

* **`phase1`** (`R5` then the `R2,R3` growth chain and the `R3` `d`-drain):
  `(0,0,m+1,0) ⊢⁺ (2m, m+2, 0, 0)`.
* **`breduce`** (`R4,R1,R1,R1` super-round): each round spends one unit of `a` to
  remove six units of `b`.
* **`baseR?`** followed by the **`escal`** `a`-escalator (`R4` repeated): the small
  leftover of `b` is processed and all of `a` is poured back into `c`.
* **`loopStep`** realises the `(a,3,0,0) ⊢⁺ (a+3,3,0,0)` loop.

`macro_j?` assembles these into the canonical advance for each residue class,
`advance` dispatches on `c mod 6`, and `progress_nonhalt` turns the covered
transition table into `¬halts`.

Author: Claude Opus 4.8
Tokens used: 166298
-/

namespace Sz23_694_unofficial_69

def Q := ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+2, c+1, d⟩ => some ⟨a, b, c, d⟩
  | ⟨a, b+1, c+1, d⟩ => some ⟨a+2, b, c, d+2⟩
  | ⟨a, b, c, d+1⟩ => some ⟨a, b+1, c, d⟩
  | ⟨a+1, b, c, d⟩ => some ⟨a, b, c+3, d⟩
  | ⟨a, b, c+1, d⟩ => some ⟨a, b+1, c, d+1⟩
  | _ => none

/-- `a`-escalator (`R4` repeated): all of `a` is poured into `c` (three per unit). -/
theorem escal : ∀ a c, (⟨a, 0, c, 0⟩ : Q) [fm]⊢* ⟨0, 0, c + 3 * a, 0⟩ := by
  intro a; induction a with
  | zero => intro c; rw [show c + 3 * 0 = c from by ring]; finish
  | succ a ih =>
    intro c
    step fm
    apply stepStar_trans (ih (c + 3))
    rw [show (c + 3) + 3 * a = c + 3 * (a + 1) from by ring]; finish

/-- Up-chain (`R2` then `R3` repeated): each unit of `c` is consumed to grow `a`
and `d`, finishing with `c = 0`. -/
theorem chainUp : ∀ m a d, (⟨a, 1, m, d⟩ : Q) [fm]⊢* ⟨a + 2 * m, 1, 0, d + m⟩ := by
  intro m; induction m with
  | zero => intro a d; rw [show a + 2 * 0 = a from by ring, show d + 0 = d from by ring]; finish
  | succ m ih =>
    intro a d
    step fm; step fm
    apply stepStar_trans (ih (a + 2) (d + 1))
    rw [show a + 2 + 2 * m = a + 2 * (m + 1) from by ring,
      show d + 1 + m = d + (m + 1) from by ring]; finish

/-- `d`-drain (`R3` repeated): with `c = 0`, every unit of `d` moves into `b`. -/
theorem ddrain : ∀ k a b, (⟨a, b, 0, k⟩ : Q) [fm]⊢* ⟨a, b + k, 0, 0⟩ := by
  intro k; induction k with
  | zero => intro a b; rw [show b + 0 = b from by ring]; finish
  | succ k ih =>
    intro a b
    step fm
    apply stepStar_trans (ih a (b + 1))
    rw [show b + 1 + k = b + (k + 1) from by ring]; finish

/-- `b`-drain super-round (`R4,R1,R1,R1`): each round spends one unit of `a` to
remove six units of `b`. -/
theorem breduce : ∀ k a b, (⟨a + k, b + 6 * k, 0, 0⟩ : Q) [fm]⊢* ⟨a, b, 0, 0⟩ := by
  intro k; induction k with
  | zero => intro a b; rw [show a + 0 = a from by ring, show b + 6 * 0 = b from by ring]; finish
  | succ k ih =>
    intro a b
    rw [show a + (k + 1) = (a + k) + 1 from by ring,
      show b + 6 * (k + 1) = (((b + 6 * k) + 2) + 2) + 2 from by ring]
    step fm; step fm; step fm; step fm
    exact ih a b

/-- Opening phase: `(0,0,m+1,0) ⊢⁺ (2m, m+2, 0, 0)`. -/
theorem phase1 : ∀ m, (⟨0, 0, m + 1, 0⟩ : Q) [fm]⊢⁺ ⟨2 * m, m + 2, 0, 0⟩ := by
  intro m
  step fm
  apply stepStar_trans (chainUp m 0 1)
  apply stepStar_trans (ddrain (1 + m) (0 + 2 * m) 1)
  rw [show (0 : ℕ) + 2 * m = 2 * m from by ring, show (1 : ℕ) + (1 + m) = m + 2 from by ring]
  finish

/-- Base drain for leftover `b = 1`. -/
theorem baseR1 : ∀ a, (⟨a + 1, 1, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, 3 * a + 16, 0⟩ := by
  intro a
  step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm
  step fm; step fm; step fm; step fm
  apply stepStar_trans (escal (a + 5) 1)
  rw [show 3 * a + 16 = 1 + 3 * (a + 5) from by ring]; finish

/-- Base drain for leftover `b = 2`. -/
theorem baseR2 : ∀ a, (⟨a + 1, 2, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, 3 * a + 2, 0⟩ := by
  intro a
  step fm; step fm
  apply stepStar_trans (escal a 2)
  rw [show 3 * a + 2 = 2 + 3 * a from by ring]; finish

/-- Base drain for leftover `b = 4`. -/
theorem baseR4 : ∀ a, (⟨a + 1, 4, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, 3 * a + 1, 0⟩ := by
  intro a
  step fm; step fm; step fm
  apply stepStar_trans (escal a 1)
  rw [show 3 * a + 1 = 1 + 3 * a from by ring]; finish

/-- Base drain for leftover `b = 5`. -/
theorem baseR5 : ∀ a, (⟨a + 1, 5, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, 3 * a + 5, 0⟩ := by
  intro a
  step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm
  apply stepStar_trans (escal (a + 1) 2)
  rw [show 3 * a + 5 = 2 + 3 * (a + 1) from by ring]; finish

/-- The `(a,3,0,0)` loop: register `a` grows by three and never halts. -/
theorem loopStep : ∀ a, (⟨a + 1, 3, 0, 0⟩ : Q) [fm]⊢⁺ ⟨a + 4, 3, 0, 0⟩ := by
  intro a
  execute fm 8

/-- Canonical advance for `c ≡ 0 (mod 6)`: `c = 6k+6 ↦ 33k+40`. -/
theorem macro_j0 (k : ℕ) : (⟨0, 0, 6 * k + 6, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 33 * k + 40, 0⟩ := by
  rw [show (6 * k + 6 : ℕ) = (6 * k + 5) + 1 from by ring]
  apply stepPlus_stepStar_stepPlus (phase1 (6 * k + 5))
  rw [show (2 * (6 * k + 5) : ℕ) = (11 * k + 9) + (k + 1) from by ring,
    show ((6 * k + 5) + 2 : ℕ) = 1 + 6 * (k + 1) from by ring]
  apply stepStar_trans (breduce (k + 1) (11 * k + 9) 1)
  rw [show (11 * k + 9 : ℕ) = (11 * k + 8) + 1 from by ring]
  apply stepStar_trans (baseR1 (11 * k + 8))
  rw [show (33 * k + 40 : ℕ) = 3 * (11 * k + 8) + 16 from by ring]; finish

/-- Canonical advance for `c ≡ 1 (mod 6)`: `c = 6k+7 ↦ 33k+32`. -/
theorem macro_j1 (k : ℕ) : (⟨0, 0, 6 * k + 7, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 33 * k + 32, 0⟩ := by
  rw [show (6 * k + 7 : ℕ) = (6 * k + 6) + 1 from by ring]
  apply stepPlus_stepStar_stepPlus (phase1 (6 * k + 6))
  rw [show (2 * (6 * k + 6) : ℕ) = (11 * k + 11) + (k + 1) from by ring,
    show ((6 * k + 6) + 2 : ℕ) = 2 + 6 * (k + 1) from by ring]
  apply stepStar_trans (breduce (k + 1) (11 * k + 11) 2)
  rw [show (11 * k + 11 : ℕ) = (11 * k + 10) + 1 from by ring]
  apply stepStar_trans (baseR2 (11 * k + 10))
  rw [show (33 * k + 32 : ℕ) = 3 * (11 * k + 10) + 2 from by ring]; finish

/-- Loop routing for `c ≡ 2 (mod 6)`: `c = 6k+8 ↦ (11k+13, 3, 0, 0)`. -/
theorem macro_j2 (k : ℕ) : (⟨0, 0, 6 * k + 8, 0⟩ : Q) [fm]⊢⁺ ⟨11 * k + 13, 3, 0, 0⟩ := by
  rw [show (6 * k + 8 : ℕ) = (6 * k + 7) + 1 from by ring]
  apply stepPlus_stepStar_stepPlus (phase1 (6 * k + 7))
  rw [show (2 * (6 * k + 7) : ℕ) = (11 * k + 13) + (k + 1) from by ring,
    show ((6 * k + 7) + 2 : ℕ) = 3 + 6 * (k + 1) from by ring]
  apply stepStar_trans (breduce (k + 1) (11 * k + 13) 3)
  finish

/-- Canonical advance for `c ≡ 3 (mod 6)`: `c = 6k+3 ↦ 33k+10`. -/
theorem macro_j3 (k : ℕ) : (⟨0, 0, 6 * k + 3, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 33 * k + 10, 0⟩ := by
  rw [show (6 * k + 3 : ℕ) = (6 * k + 2) + 1 from by ring]
  apply stepPlus_stepStar_stepPlus (phase1 (6 * k + 2))
  rw [show (2 * (6 * k + 2) : ℕ) = (11 * k + 4) + k from by ring,
    show ((6 * k + 2) + 2 : ℕ) = 4 + 6 * k from by ring]
  apply stepStar_trans (breduce k (11 * k + 4) 4)
  rw [show (11 * k + 4 : ℕ) = (11 * k + 3) + 1 from by ring]
  apply stepStar_trans (baseR4 (11 * k + 3))
  rw [show (33 * k + 10 : ℕ) = 3 * (11 * k + 3) + 1 from by ring]; finish

/-- Canonical advance for `c ≡ 4 (mod 6)`: `c = 6k+4 ↦ 33k+20`. -/
theorem macro_j4 (k : ℕ) : (⟨0, 0, 6 * k + 4, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 33 * k + 20, 0⟩ := by
  rw [show (6 * k + 4 : ℕ) = (6 * k + 3) + 1 from by ring]
  apply stepPlus_stepStar_stepPlus (phase1 (6 * k + 3))
  rw [show (2 * (6 * k + 3) : ℕ) = (11 * k + 6) + k from by ring,
    show ((6 * k + 3) + 2 : ℕ) = 5 + 6 * k from by ring]
  apply stepStar_trans (breduce k (11 * k + 6) 5)
  rw [show (11 * k + 6 : ℕ) = (11 * k + 5) + 1 from by ring]
  apply stepStar_trans (baseR5 (11 * k + 5))
  rw [show (33 * k + 20 : ℕ) = 3 * (11 * k + 5) + 5 from by ring]; finish

/-- Canonical advance for `c ≡ 5 (mod 6)`: `c = 6k+5 ↦ 33k+21`. -/
theorem macro_j5 (k : ℕ) : (⟨0, 0, 6 * k + 5, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 33 * k + 21, 0⟩ := by
  rw [show (6 * k + 5 : ℕ) = (6 * k + 4) + 1 from by ring]
  apply stepPlus_stepStar_stepPlus (phase1 (6 * k + 4))
  rw [show (2 * (6 * k + 4) : ℕ) = (11 * k + 7) + (k + 1) from by ring,
    show ((6 * k + 4) + 2 : ℕ) = 0 + 6 * (k + 1) from by ring]
  apply stepStar_trans (breduce (k + 1) (11 * k + 7) 0)
  apply stepStar_trans (escal (11 * k + 7) 0)
  rw [show (33 * k + 21 : ℕ) = 0 + 3 * (11 * k + 7) from by ring]; finish

/-- Every canonical state `(0,0,c,0)` with `c ≥ 3` advances either to another
canonical state (with `c' ≥ 3`) or into the `(a,3,0,0)` loop family. -/
theorem advance (c : ℕ) (hc : 3 ≤ c) :
    (∃ c', 3 ≤ c' ∧ (⟨0, 0, c, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, c', 0⟩) ∨
    (∃ a, 1 ≤ a ∧ (⟨0, 0, c, 0⟩ : Q) [fm]⊢⁺ ⟨a, 3, 0, 0⟩) := by
  obtain ⟨k, j, hj, rfl⟩ : ∃ k j, j < 6 ∧ c = 6 * k + j :=
    ⟨c / 6, c % 6, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod c 6).symm⟩
  interval_cases j
  · obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    refine Or.inl ⟨33 * k + 40, by omega, ?_⟩
    rw [show 6 * (k + 1) + 0 = 6 * k + 6 from by ring]; exact macro_j0 k
  · obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    refine Or.inl ⟨33 * k + 32, by omega, ?_⟩
    rw [show 6 * (k + 1) + 1 = 6 * k + 7 from by ring]; exact macro_j1 k
  · obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    refine Or.inr ⟨11 * k + 13, by omega, ?_⟩
    rw [show 6 * (k + 1) + 2 = 6 * k + 8 from by ring]; exact macro_j2 k
  · exact Or.inl ⟨33 * k + 10, by omega, macro_j3 k⟩
  · exact Or.inl ⟨33 * k + 20, by omega, macro_j4 k⟩
  · exact Or.inl ⟨33 * k + 21, by omega, macro_j5 k⟩

/-- Opening: `c₀` reaches the first canonical state `(0,0,3,0)` via a single `R4`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 3, 0⟩ : Q) := by
  execute fm 1

/-- The machine does not halt. -/
theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts bootstrap
  apply progress_nonhalt (fun q => (∃ c, 3 ≤ c ∧ q = (⟨0, 0, c, 0⟩ : Q)) ∨
    (∃ a, 1 ≤ a ∧ q = (⟨a, 3, 0, 0⟩ : Q)))
  · rintro q (⟨c, hc, rfl⟩ | ⟨a, ha, rfl⟩)
    · rcases advance c hc with ⟨c', hc', htr⟩ | ⟨a', ha', htr⟩
      · exact ⟨⟨0, 0, c', 0⟩, Or.inl ⟨c', hc', rfl⟩, htr⟩
      · exact ⟨⟨a', 3, 0, 0⟩, Or.inr ⟨a', ha', rfl⟩, htr⟩
    · obtain ⟨a, rfl⟩ : ∃ m, a = m + 1 := ⟨a - 1, by omega⟩
      exact ⟨⟨a + 4, 3, 0, 0⟩, Or.inr ⟨a + 4, by omega, rfl⟩, loopStep a⟩
  · exact Or.inl ⟨3, by norm_num, rfl⟩

end Sz23_694_unofficial_69
