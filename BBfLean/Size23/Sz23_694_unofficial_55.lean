import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #55: [1/270, 98/15, 3/7, 125/2, 3/5]

Vector representation:
```
-1 -3 -1  0
 1 -1 -1  2
 0  1  0 -1
-1  0  3  0
 0  1 -1  0
```

This Fractran program doesn't halt.

## Orbit structure

The reachable orbit runs through the canonical family `(0, 0, c, 0)` (registers
`a`, `b`, `d` empty) with `c ≡ 2 (mod 3)`. Writing `c = 9·m + j` for `j ∈ {2, 5,
8}`, every canonical state advances by a clean affine map:

* `c = 9m+2 ↦ c' = 15m+5`
* `c = 9m+5 ↦ c' = 15m+8`
* `c = 9m+8 ↦ c' = 15m+11`

so `c` grows by a factor `≈ 15/9 = 5/3` on every macro-step and never collapses:
the machine runs forever. (Restricting attention only to the `(0,0,c,0)`
subsequence makes the index map look Collatz-like, but the map on `c mod 9` above
is perfectly regular.)

## Proof structure

Each canonical macro-step `(0,0,c,0) ⊢⁺ (0,0,c',0)` decomposes into four phases,
captured by the reusable lemmas below:

* **Up phase** (`phaseA`, via `pairs` and `d3drain`): `R5` then an `R2,R3` growth
  chain moves all of `c` into `a`, then `R3` drains `d` into `b`, giving
  `(0,0,n+1,0) ⊢⁺ (n, n+1, 0, 0)`.
* **`b`-drain super-round** (`superS`/`superIter`, `R4,R1,R1,R1`): each round spends
  four units of `a` to remove nine units of `b`, reducing `b` to its residue in
  `{2,5,8}`.
* **Base cleanup** (`base2`/`base5`/`base8`): fixed-length runs that drain the
  residual `b` down to zero, leaving `c = 2`.
* **`a`-escalator** (`escalator`, `R4` repeated): refills `c` to `c' = 2 + 3·A`.

`macro_j2`/`macro_j5`/`macro_j8` assemble these for the three residue classes,
`advance` dispatches on `c mod 9`, and `progress_nonhalt` turns the covered
transition table into `¬halts`.

Author: Claude Opus 4.8
Tokens used: 141449
-/

namespace Sz23_694_unofficial_55

def Q := ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+3, c+1, d⟩ => some ⟨a, b, c, d⟩
  | ⟨a, b+1, c+1, d⟩ => some ⟨a+1, b, c, d+2⟩
  | ⟨a, b, c, d+1⟩ => some ⟨a, b+1, c, d⟩
  | ⟨a+1, b, c, d⟩ => some ⟨a, b, c+3, d⟩
  | ⟨a, b, c+1, d⟩ => some ⟨a, b+1, c, d⟩
  | _ => none

/-- `R2,R3` growth chain: each unit of `c` grows `a` and `d`. -/
theorem pairs : ∀ c a d, (⟨a, 1, c, d⟩ : Q) [fm]⊢* ⟨a + c, 1, 0, d + c⟩ := by
  intro c; induction c with
  | zero => intro a d; simp only [Nat.add_zero]; finish
  | succ c ih =>
    intro a d
    step fm; step fm
    apply stepStar_trans (ih (a + 1) (d + 1))
    rw [show a + 1 + c = a + (c + 1) from by ring,
      show d + 1 + c = d + (c + 1) from by ring]; finish

/-- `d`-drain (`R3` repeated): all of `d` moves into `b`. -/
theorem d3drain : ∀ d a b, (⟨a, b, 0, d⟩ : Q) [fm]⊢* ⟨a, b + d, 0, 0⟩ := by
  intro d; induction d with
  | zero => intro a b; simp only [Nat.add_zero]; finish
  | succ d ih =>
    intro a b
    step fm
    apply stepStar_trans (ih a (b + 1))
    rw [show b + 1 + d = b + (d + 1) from by ring]; finish

/-- Up phase: `(0,0,n+1,0) ⊢⁺ (n, n+1, 0, 0)`. -/
theorem phaseA (n : ℕ) : (⟨0, 0, n + 1, 0⟩ : Q) [fm]⊢⁺ ⟨n, n + 1, 0, 0⟩ := by
  step fm
  apply stepStar_trans (pairs n 0 0)
  simp only [Nat.zero_add]
  apply stepStar_trans (d3drain n n 1)
  rw [show 1 + n = n + 1 from by ring]; finish

/-- `b`-drain super-round (`R4,R1,R1,R1`): four units of `a` remove nine of `b`. -/
theorem superS (a b : ℕ) : (⟨a + 4, b + 9, 0, 0⟩ : Q) [fm]⊢⁺ ⟨a, b, 0, 0⟩ := by
  step fm; step fm; step fm; step fm; finish

/-- Iterated super-round. -/
theorem superIter : ∀ m a b, (⟨a + 4 * m, b + 9 * m, 0, 0⟩ : Q) [fm]⊢* ⟨a, b, 0, 0⟩ := by
  intro m; induction m with
  | zero => intro a b; simp only [Nat.mul_zero, Nat.add_zero]; finish
  | succ m ih =>
    intro a b
    rw [show a + 4 * (m + 1) = (a + 4 * m) + 4 from by ring,
      show b + 9 * (m + 1) = (b + 9 * m) + 9 from by ring]
    apply stepStar_trans (stepPlus_stepStar (superS (a + 4 * m) (b + 9 * m)))
    exact ih a b

/-- `a`-escalator (`R4` repeated): all of `a` is moved into `c`. -/
theorem escalator : ∀ a c, (⟨a, 0, c, 0⟩ : Q) [fm]⊢* ⟨0, 0, c + 3 * a, 0⟩ := by
  intro a; induction a with
  | zero => intro c; simp only [Nat.mul_zero, Nat.add_zero]; finish
  | succ a ih =>
    intro c
    step fm
    apply stepStar_trans (ih (c + 3))
    rw [show (c + 3) + 3 * a = c + 3 * (a + 1) from by ring]; finish

/-- Base cleanup, residue `b = 2`: `(a+1, 2, 0, 0) ⊢⁺ (a+1, 0, 2, 0)`. -/
theorem base2 (a : ℕ) : (⟨a + 1, 2, 0, 0⟩ : Q) [fm]⊢⁺ ⟨a + 1, 0, 2, 0⟩ := by
  execute fm 28

/-- Base cleanup, residue `b = 5`: `(a+2, 5, 0, 0) ⊢⁺ (a, 0, 2, 0)`. -/
theorem base5 (a : ℕ) : (⟨a + 2, 5, 0, 0⟩ : Q) [fm]⊢⁺ ⟨a, 0, 2, 0⟩ := by
  execute fm 18

/-- Base cleanup, residue `b = 8`: `(a+4, 8, 0, 0) ⊢⁺ (a, 0, 2, 0)`. -/
theorem base8 (a : ℕ) : (⟨a + 4, 8, 0, 0⟩ : Q) [fm]⊢⁺ ⟨a, 0, 2, 0⟩ := by
  execute fm 8

/-- Canonical advance for `c ≡ 2 (mod 9)`: `c = 9m+2 ↦ 15m+5`. -/
theorem macro_j2 (m : ℕ) : (⟨0, 0, 9 * m + 2, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 15 * m + 5, 0⟩ := by
  apply stepPlus_stepStar_stepPlus (phaseA (9 * m + 1))
  rw [show (9 * m + 1) + 1 = 2 + 9 * m from by ring,
    show 9 * m + 1 = (5 * m + 1) + 4 * m from by ring]
  apply stepStar_trans (superIter m (5 * m + 1) 2)
  apply stepStar_trans (stepPlus_stepStar (base2 (5 * m)))
  apply stepStar_trans (escalator (5 * m + 1) 2)
  rw [show 2 + 3 * (5 * m + 1) = 15 * m + 5 from by ring]; finish

/-- Canonical advance for `c ≡ 5 (mod 9)`: `c = 9m+5 ↦ 15m+8`. -/
theorem macro_j5 (m : ℕ) : (⟨0, 0, 9 * m + 5, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 15 * m + 8, 0⟩ := by
  apply stepPlus_stepStar_stepPlus (phaseA (9 * m + 4))
  rw [show (9 * m + 4) + 1 = 5 + 9 * m from by ring,
    show 9 * m + 4 = (5 * m + 4) + 4 * m from by ring]
  apply stepStar_trans (superIter m (5 * m + 4) 5)
  apply stepStar_trans (stepPlus_stepStar (base5 (5 * m + 2)))
  apply stepStar_trans (escalator (5 * m + 2) 2)
  rw [show 2 + 3 * (5 * m + 2) = 15 * m + 8 from by ring]; finish

/-- Canonical advance for `c ≡ 8 (mod 9)`: `c = 9m+8 ↦ 15m+11`. -/
theorem macro_j8 (m : ℕ) : (⟨0, 0, 9 * m + 8, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 15 * m + 11, 0⟩ := by
  apply stepPlus_stepStar_stepPlus (phaseA (9 * m + 7))
  rw [show (9 * m + 7) + 1 = 8 + 9 * m from by ring,
    show 9 * m + 7 = (5 * m + 7) + 4 * m from by ring]
  apply stepStar_trans (superIter m (5 * m + 7) 8)
  apply stepStar_trans (stepPlus_stepStar (base8 (5 * m + 3)))
  apply stepStar_trans (escalator (5 * m + 3) 2)
  rw [show 2 + 3 * (5 * m + 3) = 15 * m + 11 from by ring]; finish

/-- Every canonical state `(0,0,c,0)` with `c ≡ 2 (mod 3)` and `c ≥ 2` advances to
another such canonical state. -/
theorem advance (c : ℕ) (hc3 : c % 3 = 2) (hc : 2 ≤ c) :
    ∃ c', c' % 3 = 2 ∧ 2 ≤ c' ∧ (⟨0, 0, c, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, c', 0⟩ := by
  obtain ⟨m, hm⟩ : ∃ m, c = 9 * m + c % 9 := ⟨c / 9, by omega⟩
  have h9 : c % 9 = 2 ∨ c % 9 = 5 ∨ c % 9 = 8 := by omega
  rcases h9 with h | h | h <;> rw [h] at hm <;> subst hm
  · exact ⟨15 * m + 5, by omega, by omega, macro_j2 m⟩
  · exact ⟨15 * m + 8, by omega, by omega, macro_j5 m⟩
  · exact ⟨15 * m + 11, by omega, by omega, macro_j8 m⟩

/-- Opening: `c₀` reaches the first canonical state `(0,0,2,0)`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 2, 0⟩ : Q) := by
  execute fm 10

/-- The machine does not halt. -/
theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts bootstrap
  apply progress_nonhalt (fun q => ∃ c, c % 3 = 2 ∧ 2 ≤ c ∧ q = (⟨0, 0, c, 0⟩ : Q))
  · rintro q ⟨c, hc3, hc, rfl⟩
    obtain ⟨c', hc3', hc', htr⟩ := advance c hc3 hc
    exact ⟨⟨0, 0, c', 0⟩, ⟨c', hc3', hc', rfl⟩, htr⟩
  · exact ⟨2, by norm_num, by norm_num, rfl⟩

end Sz23_694_unofficial_55
