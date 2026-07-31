import BBfLean.FM
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# sz23_694_unofficial #129: [1/945, 2/15, 63/2, 125/7, 3/5]

Vector representation:
```
 0 -3 -1 -1
 1 -1 -1  0
-1  2  0  1
 0  0  3 -1
 0  1 -1  0
```

This Fractran program does NOT halt.

## Orbit structure

The reachable orbit runs through the canonical family `(0, 0, c, 0)` with `c ≥ 5`
and `c ≡ 2 (mod 3)`. Sampling only the sub-family `(0,0,c,0)` naively makes the
index map look Collatz-like (the size register `c` grows by a factor `≈ 5/3`).
But widening the analysis to residues `c mod 9` reveals a clean affine odometer:
writing `c = 9k + j` with `j ∈ {2, 5, 8}`, every canonical state advances to
another canonical state with

* `c ≡ 2 (mod 9)`: `c ↦ (5c + 5)/3 = 15k + 5`,
* `c ≡ 5 (mod 9)`: `c ↦ (5c - 1)/3 = 15k + 8`,
* `c ≡ 8 (mod 9)`: `c ↦ (5c - 7)/3 = 15k + 11`.

Since `c ≡ 2 (mod 3)` is preserved and `c` strictly grows on every macro-step and
never collapses, the machine runs forever.

## Proof structure

Each canonical macro `(0,0,c,0) ⊢⁺ (0,0,c',0)` decomposes into four reusable phases:

* **Climb** (`climbTo`): opens with `R5,R2` then the `R3,R2,R2` growth chain
  (`climb`) drains `c` into `a`; a parity-dependent turn and the `R3` `a`-drain
  (`adrain`) assemble `(0,0,C,0) ⊢⁺ (0,C,0,C-1)`.
* **`b`-drain super-round** (`breduce`, `R4,R1,R1,R1`): each round removes nine
  units of `b` and four of `d`, reducing `b` to its residue `c mod 9 ∈ {2,5,8}`.
* **Odometer tail** (`tail2`/`tail5`/`tail8`): a fixed residue-specific finish that
  moves the remaining digit into `c`, landing on `(0,0,2,D)`.
* **Escalator drain** (`drain`, `R4` repeated): `(0,0,2,D) ⊢* (0,0,2+3D,0)`.

`advance` dispatches on `c mod 9` and `progress_nonhalt` turns the covered
transition table into `¬halts`.

Author: Claude Opus 4.8
Tokens used: 172978
-/

namespace Sz23_694_unofficial_129

def Q := ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+3, c+1, d+1⟩ => some ⟨a, b, c, d⟩
  | ⟨a, b+1, c+1, d⟩ => some ⟨a+1, b, c, d⟩
  | ⟨a+1, b, c, d⟩ => some ⟨a, b+2, c, d+1⟩
  | ⟨a, b, c, d+1⟩ => some ⟨a, b, c+3, d⟩
  | ⟨a, b, c+1, d⟩ => some ⟨a, b+1, c, d⟩
  | _ => none

/-- Growth chain (`R3,R2,R2` repeated): each round moves two units of `c` into one
of `a` and one of `d`. -/
theorem climb : ∀ j a c d, (⟨a + 1, 0, 2 * j + c, d⟩ : Q) [fm]⊢* ⟨a + 1 + j, 0, c, d + j⟩ := by
  intro j
  induction j with
  | zero => intro a c d; simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero]; finish
  | succ j ih =>
    intro a c d
    rw [show 2 * (j + 1) + c = (2 * j + c + 1) + 1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (a + 1) c (d + 1))
    rw [show a + 1 + (j + 1) = a + 1 + 1 + j from by ring, show d + (j + 1) = d + 1 + j from by ring]
    finish

/-- `a`-drain (`R3` repeated): with `c = 0`, all of `a` is moved into `b` and `d`. -/
theorem adrain : ∀ a b d, (⟨a, b, 0, d⟩ : Q) [fm]⊢* ⟨0, b + 2 * a, 0, d + a⟩ := by
  intro a
  induction a with
  | zero => intro b d; simp only [Nat.mul_zero, Nat.add_zero]; finish
  | succ a ih =>
    intro b d
    step fm
    apply stepStar_trans (ih (b + 2) (d + 1))
    rw [show b + 2 + 2 * a = b + 2 * (a + 1) from by ring, show d + 1 + a = d + (a + 1) from by ring]
    finish

/-- Climb macro: `(0,0,C+2,0) ⊢⁺ (0,C+2,0,C+1)` for any `C`. -/
theorem climbTo : ∀ C, (⟨0, 0, C + 2, 0⟩ : Q) [fm]⊢⁺ ⟨0, C + 2, 0, C + 1⟩ := by
  intro C
  obtain ⟨e, rfl | rfl⟩ := Nat.even_or_odd' C
  · -- C = 2 * e
    step fm; step fm
    have hcl := climb e 0 0 0
    simp only [Nat.zero_add, Nat.add_zero] at hcl
    apply stepStar_trans hcl
    have had := adrain (1 + e) 0 e
    simp only [Nat.zero_add] at had
    apply stepStar_trans had
    rw [show 2 * (1 + e) = 2 * e + 2 from by ring, show e + (1 + e) = 2 * e + 1 from by ring]
    finish
  · -- C = 2 * e + 1
    step fm; step fm
    have hcl := climb e 0 1 0
    simp only [Nat.zero_add] at hcl
    apply stepStar_trans hcl
    rw [show (1 + e : ℕ) = e + 1 from by ring]
    step fm; step fm
    have had := adrain (e + 1) 1 (e + 1)
    apply stepStar_trans had
    rw [show 1 + 2 * (e + 1) = 2 * e + 1 + 2 from by ring,
      show e + 1 + (e + 1) = 2 * e + 1 + 1 from by ring]
    finish

/-- `b`-drain super-round (`R4,R1,R1,R1`): each round removes nine units of `b` and
four of `d`. -/
theorem breduce : ∀ q b d, (⟨0, b + 9 * q, 0, d + 4 * q⟩ : Q) [fm]⊢* ⟨0, b, 0, d⟩ := by
  intro q
  induction q with
  | zero => intro b d; simp only [Nat.mul_zero, Nat.add_zero]; finish
  | succ q ih =>
    intro b d
    rw [show b + 9 * (q + 1) = (b + 9 * q) + 3 + 3 + 3 from by ring,
      show d + 4 * (q + 1) = ((d + 4 * q) + 3) + 1 from by ring]
    step fm; step fm; step fm; step fm
    exact ih b d

/-- Escalator drain (`R4` repeated): `(0,0,c,d) ⊢* (0,0,c+3d,0)`. -/
theorem drain : ∀ d c, (⟨0, 0, c, d⟩ : Q) [fm]⊢* ⟨0, 0, c + 3 * d, 0⟩ := by
  intro d
  induction d with
  | zero => intro c; simp only [Nat.mul_zero, Nat.add_zero]; finish
  | succ d ih =>
    intro c
    step fm
    apply stepStar_trans (ih (c + 3))
    rw [show c + 3 + 3 * d = c + 3 * (d + 1) from by ring]
    finish

/-- Odometer tail for digit `2`: `(0,2,0,d+1) ⊢* (0,0,2,d+1)`. -/
theorem tail2 : ∀ d, (⟨0, 2, 0, d + 1⟩ : Q) [fm]⊢* ⟨0, 0, 2, d + 1⟩ := by
  intro d; execute fm 21

/-- Odometer tail for digit `5`: `(0,5,0,d+2) ⊢* (0,0,2,d)`. -/
theorem tail5 : ∀ d, (⟨0, 5, 0, d + 2⟩ : Q) [fm]⊢* ⟨0, 0, 2, d⟩ := by
  intro d; execute fm 14

/-- Odometer tail for digit `8`: `(0,8,0,d+4) ⊢* (0,0,2,d)`. -/
theorem tail8 : ∀ d, (⟨0, 8, 0, d + 4⟩ : Q) [fm]⊢* ⟨0, 0, 2, d⟩ := by
  intro d; execute fm 7

/-- Canonical advance for `c ≡ 2 (mod 9)`: `c = 9k+2 ↦ 15k+5`. -/
theorem macro_j2 (k : ℕ) : (⟨0, 0, 9 * k + 2, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 15 * k + 5, 0⟩ := by
  apply stepPlus_stepStar_stepPlus (climbTo (9 * k))
  rw [show (9 * k + 2 : ℕ) = 2 + 9 * k from by ring,
    show (9 * k + 1 : ℕ) = (5 * k + 1) + 4 * k from by ring]
  apply stepStar_trans (breduce k 2 (5 * k + 1))
  apply stepStar_trans (tail2 (5 * k))
  rw [show (15 * k + 5 : ℕ) = 2 + 3 * (5 * k + 1) from by ring]
  exact drain (5 * k + 1) 2

/-- Canonical advance for `c ≡ 5 (mod 9)`: `c = 9k+5 ↦ 15k+8`. -/
theorem macro_j5 (k : ℕ) : (⟨0, 0, 9 * k + 5, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 15 * k + 8, 0⟩ := by
  rw [show (9 * k + 5 : ℕ) = (9 * k + 3) + 2 from by ring]
  apply stepPlus_stepStar_stepPlus (climbTo (9 * k + 3))
  rw [show ((9 * k + 3) + 2 : ℕ) = 5 + 9 * k from by ring,
    show ((9 * k + 3) + 1 : ℕ) = (5 * k + 4) + 4 * k from by ring]
  apply stepStar_trans (breduce k 5 (5 * k + 4))
  rw [show (5 * k + 4 : ℕ) = (5 * k + 2) + 2 from by ring]
  apply stepStar_trans (tail5 (5 * k + 2))
  rw [show (15 * k + 8 : ℕ) = 2 + 3 * (5 * k + 2) from by ring]
  exact drain (5 * k + 2) 2

/-- Canonical advance for `c ≡ 8 (mod 9)`: `c = 9k+8 ↦ 15k+11`. -/
theorem macro_j8 (k : ℕ) : (⟨0, 0, 9 * k + 8, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 15 * k + 11, 0⟩ := by
  rw [show (9 * k + 8 : ℕ) = (9 * k + 6) + 2 from by ring]
  apply stepPlus_stepStar_stepPlus (climbTo (9 * k + 6))
  rw [show ((9 * k + 6) + 2 : ℕ) = 8 + 9 * k from by ring,
    show ((9 * k + 6) + 1 : ℕ) = (5 * k + 7) + 4 * k from by ring]
  apply stepStar_trans (breduce k 8 (5 * k + 7))
  rw [show (5 * k + 7 : ℕ) = (5 * k + 3) + 4 from by ring]
  apply stepStar_trans (tail8 (5 * k + 3))
  rw [show (15 * k + 11 : ℕ) = 2 + 3 * (5 * k + 3) from by ring]
  exact drain (5 * k + 3) 2

/-- Every canonical state `(0,0,c,0)` with `c ≥ 5`, `c ≡ 2 (mod 3)` advances to
another such canonical state. -/
theorem advance (c : ℕ) (hc : 5 ≤ c) (hm : c % 3 = 2) :
    ∃ c', 5 ≤ c' ∧ c' % 3 = 2 ∧ (⟨0, 0, c, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, c', 0⟩ := by
  obtain ⟨k, j, hj, rfl⟩ : ∃ k j, j < 9 ∧ c = 9 * k + j :=
    ⟨c / 9, c % 9, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod c 9).symm⟩
  interval_cases j
  · exfalso; omega
  · exfalso; omega
  · exact ⟨15 * k + 5, by omega, by omega, macro_j2 k⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨15 * k + 8, by omega, by omega, macro_j5 k⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨15 * k + 11, by omega, by omega, macro_j8 k⟩

/-- Opening: `c₀` reaches the first canonical state `(0,0,5,0)`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 5, 0⟩ : Q) := by execute fm 23

/-- The machine does not halt. -/
theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts bootstrap
  apply progress_nonhalt (fun q => ∃ c, 5 ≤ c ∧ c % 3 = 2 ∧ q = (⟨0, 0, c, 0⟩ : Q))
  · rintro q ⟨c, hc, hm, rfl⟩
    obtain ⟨c', hc', hm', htr⟩ := advance c hc hm
    exact ⟨⟨0, 0, c', 0⟩, ⟨c', hc', hm', rfl⟩, htr⟩
  · exact ⟨5, by norm_num, by norm_num, rfl⟩

end Sz23_694_unofficial_129
