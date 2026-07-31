import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #312: [4/15, 1/14, 9/2, 539/3, 5/11, 3/7]

Vector representation:
```
 2 -1 -1  0  0
-1  0  0 -1  0
-1  2  0  0  0
 0 -1  0  2  1
 0  0  1  0 -1
 0  1  0 -1  0
```

This Fractran program doesn't halt.

The canonical states have the form `(0, b, 0, 0, 0)`, where `b` ranges over the
positive integers that are not multiples of 3. From such a state the machine first
converts `b` into `(0, 0, b, 2b, 0)` (via `R4` then `R5`), then a `(R6,R1,R2,R2)`
drain removes `(1, 3)` from `(c, d)` per round, and a short residue-specific endgame
rebuilds the register `b`. The net effect returns to the next canonical state with
`b → b+1` when `b ≡ 1 (mod 3)` and `b → b+2` when `b ≡ 2 (mod 3)`, so `b` grows
without bound. Parameterizing the family by `b = 3j+2` and composing the two residue
transitions gives a clean macro `(0,3j+2,…) ⊢⁺ (0,3(j+1)+2,…)`, proving non-halting.

Author: Claude
Tokens used: 126847
-/

namespace Sz23_694_unofficial_312

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d+1, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d+2, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+1, c, d, e⟩
  | _ => none

/-- Phase B: repeatedly fire `R4`, draining `b` into `d` (×2) and `e`. -/
theorem phaseB : ∀ b d e, (⟨0, b, 0, d, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, d+2*b, e+b⟩ := by
  intro b; induction b with
  | zero => intro d e; exists 0
  | succ b ih =>
    intro d e
    step fm
    apply stepStar_trans (ih (d+2) (e+1))
    rw [show d+2+2*b = d+2*(b+1) from by ring, show e+1+b = e+(b+1) from by ring]
    finish

/-- Phase C: repeatedly fire `R5`, moving `e` into `c`. -/
theorem phaseC : ∀ e c d, (⟨0, 0, c, d, e⟩ : Q) [fm]⊢* ⟨0, 0, c+e, d, 0⟩ := by
  intro e; induction e with
  | zero => intro c d; exists 0
  | succ e ih =>
    intro c d
    step fm
    apply stepStar_trans (ih (c+1) d)
    rw [show c+1+e = c+(e+1) from by ring]
    finish

/-- Drain rounds: each round `(R6,R1,R2,R2)` removes 1 from `c` and 3 from `d`. -/
theorem rounds : ∀ n c d, (⟨0, 0, c+n, d+3*n, 0⟩ : Q) [fm]⊢* ⟨0, 0, c, d, 0⟩ := by
  intro n; induction n with
  | zero => intro c d; exists 0
  | succ n ih =>
    intro c d
    rw [show c+(n+1) = (c+n)+1 from by ring, show d+3*(n+1) = (d+3*n)+3 from by ring]
    step fm; step fm; step fm; step fm
    exact ih c d

/-- Super-round `(R3,R1,R1)` on `(a,0,c,0,0)`: adds 3 to `a`, removes 2 from `c`.
Even leftover: `c` runs out exactly. -/
theorem drainEven : ∀ m a, (⟨a+1, 0, 2*m, 0, 0⟩ : Q) [fm]⊢* ⟨a+1+3*m, 0, 0, 0, 0⟩ := by
  intro m; induction m with
  | zero => intro a; exists 0
  | succ m ih =>
    intro a
    rw [show 2*(m+1) = 2*m+2 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (a+3))
    rw [show a+3+1+3*m = a+1+3*(m+1) from by ring]
    finish

/-- Same super-round with an odd leftover: `c` bottoms out at 1. -/
theorem drainOdd : ∀ m a, (⟨a+1, 0, 2*m+1, 0, 0⟩ : Q) [fm]⊢* ⟨a+1+3*m, 0, 1, 0, 0⟩ := by
  intro m; induction m with
  | zero => intro a; exists 0
  | succ m ih =>
    intro a
    rw [show 2*(m+1)+1 = (2*m+1)+2 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (a+3))
    rw [show a+3+1+3*m = a+1+3*(m+1) from by ring]
    finish

/-- Final drain: each `R3` converts one `a` into two `b`. -/
theorem aToB : ∀ a b, (⟨a, b, 0, 0, 0⟩ : Q) [fm]⊢* ⟨0, b+2*a, 0, 0, 0⟩ := by
  intro a; induction a with
  | zero => intro b; exists 0
  | succ a ih =>
    intro b
    step fm
    apply stepStar_trans (ih (b+2))
    rw [show b+2+2*a = b+2*(a+1) from by ring]
    finish

/-- Endgame with a single leftover `c`: consume it and rebuild `b`. -/
theorem c1Term : ∀ A, (⟨A+1, 0, 1, 0, 0⟩ : Q) [fm]⊢* ⟨0, 2*A+5, 0, 0, 0⟩ := by
  intro A
  step fm; step fm
  have h := aToB (A+2) 1
  rw [show 1+2*(A+2) = 2*A+5 from by ring] at h
  exact h

/-- Endgame for the `b ≡ 1 (mod 3)` case: `d` runs out at 2. -/
theorem endgame1 : ∀ j, (⟨0, 0, j+1, 2, 0⟩ : Q) [fm]⊢⁺ ⟨0, 3*j+2, 0, 0, 0⟩ := by
  intro j
  rcases Nat.even_or_odd' j with ⟨m, hm | hm⟩ <;> subst hm
  · step fm; step fm; step fm
    have hd := drainEven m 0
    rw [show (0:ℕ)+1+3*m = 3*m+1 from by ring] at hd
    apply stepStar_trans hd
    have h := aToB (3*m+1) 0
    rw [show (0:ℕ)+2*(3*m+1) = 3*(2*m)+2 from by ring] at h
    exact h
  · step fm; step fm; step fm
    have hd := drainOdd m 0
    rw [show (0:ℕ)+1+3*m = 3*m+1 from by ring] at hd
    apply stepStar_trans hd
    have h := c1Term (3*m)
    rw [show 2*(3*m)+5 = 3*(2*m+1)+2 from by ring] at h
    exact h

/-- Endgame for the `b ≡ 2 (mod 3)` case: `d` runs out at 1. -/
theorem endgame2 : ∀ j, (⟨0, 0, j+1, 1, 0⟩ : Q) [fm]⊢⁺ ⟨0, 3*j+4, 0, 0, 0⟩ := by
  intro j
  rcases Nat.even_or_odd' j with ⟨m, hm | hm⟩ <;> subst hm
  · step fm; step fm
    have hd := drainEven m 1
    rw [show (1:ℕ)+1+3*m = 3*m+2 from by ring] at hd
    apply stepStar_trans hd
    have h := aToB (3*m+2) 0
    rw [show (0:ℕ)+2*(3*m+2) = 3*(2*m)+4 from by ring] at h
    exact h
  · step fm; step fm
    have hd := drainOdd m 1
    rw [show (1:ℕ)+1+3*m = 3*m+2 from by ring] at hd
    apply stepStar_trans hd
    have h := c1Term (3*m+1)
    rw [show 2*(3*m+1)+5 = 3*(2*m+1)+4 from by ring] at h
    exact h

/-- Canonical transition from a `b ≡ 1 (mod 3)` state: `b → b+1`. -/
theorem transA : ∀ j, (⟨0, 3*j+1, 0, 0, 0⟩ : Q) [fm]⊢⁺ ⟨0, 3*j+2, 0, 0, 0⟩ := by
  intro j
  have pB := phaseB (3*j+1) 0 0
  rw [show (0:ℕ)+2*(3*j+1) = 6*j+2 from by ring, show (0:ℕ)+(3*j+1) = 3*j+1 from by ring] at pB
  have pC := phaseC (3*j+1) 0 (6*j+2)
  rw [show (0:ℕ)+(3*j+1) = 3*j+1 from by ring] at pC
  have pR := rounds (2*j) (j+1) 2
  rw [show (j+1)+2*j = 3*j+1 from by ring, show 2+3*(2*j) = 6*j+2 from by ring] at pR
  exact stepStar_stepPlus_stepPlus (stepStar_trans pB (stepStar_trans pC pR)) (endgame1 j)

/-- Canonical transition from a `b ≡ 2 (mod 3)` state: `b → b+2`. -/
theorem transB : ∀ j, (⟨0, 3*j+2, 0, 0, 0⟩ : Q) [fm]⊢⁺ ⟨0, 3*j+4, 0, 0, 0⟩ := by
  intro j
  have pB := phaseB (3*j+2) 0 0
  rw [show (0:ℕ)+2*(3*j+2) = 6*j+4 from by ring, show (0:ℕ)+(3*j+2) = 3*j+2 from by ring] at pB
  have pC := phaseC (3*j+2) 0 (6*j+4)
  rw [show (0:ℕ)+(3*j+2) = 3*j+2 from by ring] at pC
  have pR := rounds (2*j+1) (j+1) 1
  rw [show (j+1)+(2*j+1) = 3*j+2 from by ring, show 1+3*(2*j+1) = 6*j+4 from by ring] at pR
  exact stepStar_stepPlus_stepPlus (stepStar_trans pB (stepStar_trans pC pR)) (endgame2 j)

/-- Two canonical steps map the family `(0,3j+2,…)` to `(0,3(j+1)+2,…)`. -/
theorem main_trans : ∀ j, (⟨0, 3*j+2, 0, 0, 0⟩ : Q) [fm]⊢⁺ ⟨0, 3*(j+1)+2, 0, 0, 0⟩ := by
  intro j
  have hB := transB j
  have hA := transA (j+1)
  rw [show 3*(j+1)+1 = 3*j+4 from by ring] at hA
  exact stepPlus_trans hB hA

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨0, 2, 0, 0, 0⟩) (by execute fm 1)
  apply progress_nonhalt_simple (fm := fm) (A := ℕ)
    (fun j ↦ (⟨0, 3*j+2, 0, 0, 0⟩ : Q)) 0
  intro j
  exact ⟨j+1, main_trans j⟩

end Sz23_694_unofficial_312
