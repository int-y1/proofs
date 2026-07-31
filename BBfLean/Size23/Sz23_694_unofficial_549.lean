import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #549: [72/35, 25/22, 21/2, 11/3, 5/11]

Vector representation:
```
 3  2 -1 -1  0
-1  0  2  0 -1
-1  1  0  1  0
 0 -1  0  0  1
 0  0  1  0 -1
```

This Fractran program doesn't halt.

## Orbit structure

Starting from `c₀`, the orbit settles into the canonical family `(0, b, 0, d, 0)`, where
both `b` and `d` stay odd. Writing `b = 2p+1` and `d = 2q+1`, one macro-step of the
machine drains `b` into `e` (via `R4`), regenerates `c` from `e` and grinds `d` down to
`0` with an interleaved `R2,R1,R1` super-round (each round removing `2` from `d` and `1`
from `e`), pumps the leftover `e` back into `c` (`R2`), and finally folds `c` and `a` back
into `b` and `d` with `R3,R1` pairs and an `R3` tail. The net map on `(p, q)` is the clean
affine odometer `p ↦ 9p+2`, `q ↦ 3p+q+1`, so `b` grows by a factor `9` per macro-step and
the orbit escapes to infinity. The two invariants `p ≤ 3q+1` (keeps `a` positive through
the fold-back) and `q ≤ 2p` (keeps `e` positive through the super-round) are preserved by
the map, so the canonical family is closed and the program never halts.

## The proof

The phase lemmas `L1`..`L7` are the reusable building blocks (`R4` drain, `R2,R1,R1`
super-round, `R2` pump, `R3,R1` pairs, `R3` tail), each proven by induction. `macroStep`
composes them into the single canonical → canonical transition, `progress` shows the
invariant predicate `P` is inductive, and `progress_nonhalt` closes the goal after a
one-step bootstrap from `c₀`.

Author: Claude
Tokens used: 138757
-/

namespace Sz23_694_unofficial_549

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a+3, b+2, c, d, e⟩
  | ⟨a+1, b, c, d, e+1⟩ => some ⟨a, b, c+2, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d+1, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+1, d, e⟩
  | _ => none

/-- Phase 1 (`R4` repeated): with `a = c = 0`, drain `b` into `e`. -/
theorem L1 : ∀ n d e, ((0, n, 0, d, e) : Q) [fm]⊢* (0, 0, 0, d, e+n) := by
  intro n; induction n with
  | zero => intro d e; rw [show e+0 = e from by ring]; finish
  | succ n ih =>
    intro d e
    step fm
    apply stepStar_trans (ih d (e+1))
    rw [show (e+1)+n = e+(n+1) from by ring]; finish

/-- Phase 4 (`R2,R1,R1` super-round repeated): each round removes `2` from `d` and `1`
from `e`, adding `5` to `a` and `4` to `b`. -/
theorem L4 : ∀ k a b e, ((a+1, b, 0, 2*k, e+k) : Q) [fm]⊢* (a+1+5*k, b+4*k, 0, 0, e) := by
  intro k; induction k with
  | zero => intro a b e; simp only [Nat.mul_zero, Nat.add_zero]; finish
  | succ k ih =>
    intro a b e
    rw [show 2*(k+1) = 2*k+1+1 from by ring, show e+(k+1) = e+k+1 from by ring]
    step fm
    step fm
    step fm
    apply stepStar_trans (ih (a+5) (b+4) e)
    rw [show a+5+1+5*k = a+1+5*(k+1) from by ring, show b+4+4*k = b+4*(k+1) from by ring]
    finish

/-- Phase II (`R2` repeated, `d = 0`): pump the leftover `e` back into `c`. -/
theorem L5 : ∀ n A b c, ((A+n, b, c, 0, n) : Q) [fm]⊢* (A, b, c+2*n, 0, 0) := by
  intro n; induction n with
  | zero => intro A b c; simp only [Nat.add_zero, Nat.mul_zero]; finish
  | succ n ih =>
    intro A b c
    rw [show A+(n+1) = (A+n)+1 from by ring]
    step fm
    apply stepStar_trans (ih A b (c+2))
    rw [show (c+2)+2*n = c+2*(n+1) from by ring]; finish

/-- Phase 5 (`R3,R1` pairs, `d = e = 0`): drain `c` into `a` and `b`. -/
theorem L6 : ∀ m A b, ((A+1, b, m, 0, 0) : Q) [fm]⊢* (A+1+2*m, b+3*m, 0, 0, 0) := by
  intro m; induction m with
  | zero => intro A b; simp only [Nat.add_zero, Nat.mul_zero]; finish
  | succ m ih =>
    intro A b
    step fm
    step fm
    apply stepStar_trans (ih (A+2) (b+3))
    rw [show A+2+1+2*m = A+1+2*(m+1) from by ring, show b+3+3*m = b+3*(m+1) from by ring]
    finish

/-- Phase 6 (`R3` repeated, `c = e = 0`): drain `a` into `b` and `d`. -/
theorem L7 : ∀ n b d, ((n, b, 0, d, 0) : Q) [fm]⊢* (0, b+n, 0, d+n, 0) := by
  intro n; induction n with
  | zero => intro b d; simp only [Nat.add_zero]; finish
  | succ n ih =>
    intro b d
    step fm
    apply stepStar_trans (ih (b+1) (d+1))
    rw [show (b+1)+n = b+(n+1) from by ring, show (d+1)+n = d+(n+1) from by ring]
    finish

/-- The canonical → canonical macro-step: `(0,2p+1,0,2q+1,0) ⊢⁺ (0,2(9p+2)+1,0,2(3p+q+1)+1,0)`. -/
theorem macroStep (p q : ℕ) (h1 : p ≤ 3*q+1) (h2 : q ≤ 2*p) :
    ((0, 2*p+1, 0, 2*q+1, 0) : Q) [fm]⊢⁺ (0, 2*(9*p+2)+1, 0, 2*(3*p+q+1)+1, 0) := by
  obtain ⟨α, hα⟩ : ∃ α, 2*p = q + α := ⟨2*p - q, by omega⟩
  obtain ⟨A, hA⟩ : ∃ A, 3 + 5*q = A + α := ⟨3 + 5*q - α, by omega⟩
  obtain ⟨A0, hA0⟩ : ∃ A0, A = A0 + 1 := ⟨A - 1, by omega⟩
  apply stepStar_stepPlus_stepPlus (L1 (2*p+1) (2*q+1) 0)
  rw [show (0:ℕ)+(2*p+1) = 2*p+1 from by ring]
  step fm
  step fm
  rw [show 2*p = α+q from by omega]
  apply stepStar_trans (L4 q 2 2 α)
  rw [show 2+1+5*q = A+α from by omega]
  apply stepStar_trans (L5 α A (2+4*q) 0)
  rw [show (0:ℕ)+2*α = 2*α from by ring, hA0]
  apply stepStar_trans (L6 (2*α) A0 (2+4*q))
  apply stepStar_trans (L7 (A0+1+2*(2*α)) (2+4*q+3*(2*α)) 0)
  rw [show (2+4*q+3*(2*α))+(A0+1+2*(2*α)) = 2*(9*p+2)+1 from by omega,
      show (0:ℕ)+(A0+1+2*(2*α)) = 2*(3*p+q+1)+1 from by omega]
  finish

/-- Invariant predicate: a canonical state `(0, 2p+1, 0, 2q+1, 0)` with `p ≤ 3q+1` and
`q ≤ 2p`. -/
def P (st : Q) : Prop := ∃ p q, st = (⟨0, 2*p+1, 0, 2*q+1, 0⟩ : Q) ∧ p ≤ 3*q+1 ∧ q ≤ 2*p

theorem progress : ∀ st, P st → ∃ st', P st' ∧ st [fm]⊢⁺ st' := by
  intro st hst
  obtain ⟨p, q, rfl, h1, h2⟩ := hst
  refine ⟨(⟨0, 2*(9*p+2)+1, 0, 2*(3*p+q+1)+1, 0⟩ : Q),
    ⟨9*p+2, 3*p+q+1, rfl, by omega, by omega⟩, macroStep p q h1 h2⟩

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨0, 1, 0, 1, 0⟩ : Q)) (by execute fm 1)
  exact progress_nonhalt P progress ⟨0, 0, rfl, by omega, by omega⟩

end Sz23_694_unofficial_549
