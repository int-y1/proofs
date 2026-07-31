import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #31: [1/15, 9/14, 11/2, 4/3, 175/11, 2/5]

Vector representation:
```
 0 -1 -1  0  0
-1  2  0 -1  0
-1  0  0  0  1
 2 -1  0  0  0
 0  0  2  1 -1
 1  0 -1  0  0
```

This Fractran program doesn't halt.

The orbit stays on the canonical family `(0,0,0,0,e)` whose `e`-values run through
`1,2,4,5,7,8,10,11,…` — exactly the integers not divisible by `3`.  Each canonical
step drains `e` into `(c,d) = (2e,e)`, grinds `(c,d)` down by repeated `(3,1)`
subtraction, then transfers the remainder back into `e`, giving the map
`e ↦ e+1` when `e ≡ 1 (mod 3)` and `e ↦ e+2` when `e ≡ 2 (mod 3)`.  Composing the two
phases yields `3k+1 ⊢⁺ 3(k+1)+1`, so `e` grows without bound.  (States with
`e ≡ 0 (mod 3)` do halt, but they are never reached.)

Author: Claude Opus 4.8
Tokens used: 111630
-/

namespace Sz23_694_unofficial_31

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a+1, b, c, d+1, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+2, d+1, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+1, b, c, d, e⟩
  | _ => none

/-- e-drain: each R5 moves one unit of `e` into two of `c` and one of `d`. -/
theorem edrain : ∀ e c d, (⟨0, 0, c, d, e⟩ : Q) [fm]⊢* ⟨0, 0, c + 2 * e, d + e, 0⟩ := by
  intro e; induction e with
  | zero =>
    intro c d
    rw [show c + 2 * 0 = c from by ring, show d + 0 = d from by ring]; exists 0
  | succ e ih =>
    intro c d
    step fm
    apply stepStar_trans (ih (c + 2) (d + 1))
    rw [show c + 2 + 2 * e = c + 2 * (e + 1) from by ring,
        show d + 1 + e = d + (e + 1) from by ring]; finish

/-- Grind: each round (R6,R2,R1,R1) subtracts `3` from `c` and `1` from `d`. -/
theorem grind : ∀ m c d, (⟨0, 0, c + 3 * m, d + m, 0⟩ : Q) [fm]⊢* ⟨0, 0, c, d, 0⟩ := by
  intro m; induction m with
  | zero =>
    intro c d
    rw [show c + 3 * 0 = c from by ring, show d + 0 = d from by ring]; exists 0
  | succ m ih =>
    intro c d
    rw [show c + 3 * (m + 1) = c + 3 * m + 3 from by ring,
        show d + (m + 1) = d + m + 1 from by ring]
    step fm; step fm; step fm; step fm
    exact ih c d

/-- b-drain: each round (R4,R3,R3) moves one unit of `b` into two of `e`. -/
theorem bdrain : ∀ b E, (⟨0, b, 0, 0, E⟩ : Q) [fm]⊢* ⟨0, 0, 0, 0, E + 2 * b⟩ := by
  intro b; induction b with
  | zero =>
    intro E
    rw [show E + 2 * 0 = E from by ring]; exists 0
  | succ b ih =>
    intro E
    step fm; step fm; step fm
    apply stepStar_trans (ih (E + 2))
    rw [show E + 2 + 2 * b = E + 2 * (b + 1) from by ring]; finish

/-- Tail A: from `(2,b,0,d,0)` drain `d` (into `b`) and then `b` into `e`. -/
theorem tailA : ∀ d b, (⟨2, b, 0, d, 0⟩ : Q) [fm]⊢* ⟨0, 0, 0, 0, 3 * d + 2 * b + 2⟩ := by
  intro d
  induction' d using Nat.strongRecOn with d ih
  intro b
  rcases d with _ | _ | d
  · step fm; step fm
    apply stepStar_trans (bdrain b 2)
    rw [show 2 + 2 * b = 3 * 0 + 2 * b + 2 from by ring]; finish
  · step fm; step fm
    apply stepStar_trans (bdrain (b + 2) 1)
    rw [show 1 + 2 * (b + 2) = 3 * 1 + 2 * b + 2 from by ring]; finish
  · step fm; step fm; step fm
    apply stepStar_trans (ih d (by omega) (b + 3))
    rw [show 3 * d + 2 * (b + 3) + 2 = 3 * (d + 2) + 2 * b + 2 from by ring]; finish

/-- Tail B: from `(0,b+1,0,d,0)` drain `d` (into `b`) and then `b` into `e`. -/
theorem tailB : ∀ d b, (⟨0, b + 1, 0, d, 0⟩ : Q) [fm]⊢* ⟨0, 0, 0, 0, 3 * d + 2 * (b + 1)⟩ := by
  intro d
  induction' d using Nat.strongRecOn with d ih
  intro b
  rcases d with _ | _ | d
  · apply stepStar_trans (bdrain (b + 1) 0)
    rw [show 0 + 2 * (b + 1) = 3 * 0 + 2 * (b + 1) from by ring]; finish
  · step fm; step fm; step fm
    apply stepStar_trans (bdrain (b + 2) 1)
    rw [show 1 + 2 * (b + 2) = 3 * 1 + 2 * (b + 1) from by ring]; finish
  · step fm; step fm; step fm
    apply stepStar_trans (ih d (by omega) (b + 3))
    rw [show 3 * d + 2 * (b + 3 + 1) = 3 * (d + 2) + 2 * (b + 1) from by ring]; finish

/-- One canonical macro step: `(0,0,0,0,3k+1) ⊢* (0,0,0,0,3(k+1)+1)`. -/
theorem advance (k : ℕ) :
    (⟨0, 0, 0, 0, 3 * k + 1⟩ : Q) [fm]⊢* ⟨0, 0, 0, 0, 3 * (k + 1) + 1⟩ := by
  have p1 : (⟨0, 0, 0, 0, 3 * k + 1⟩ : Q) [fm]⊢* ⟨0, 0, 0, 0, 3 * k + 2⟩ := by
    have e1 := edrain (3 * k + 1) 0 0
    rw [show 0 + 2 * (3 * k + 1) = 6 * k + 2 from by ring,
        show 0 + (3 * k + 1) = 3 * k + 1 from by ring] at e1
    have g1 := grind (2 * k) 2 (k + 1)
    rw [show 2 + 3 * (2 * k) = 6 * k + 2 from by ring,
        show k + 1 + 2 * k = 3 * k + 1 from by ring] at g1
    have m1 : (⟨0, 0, 2, k + 1, 0⟩ : Q) [fm]⊢* ⟨2, 0, 0, k, 0⟩ := by
      step fm; step fm; step fm; step fm; finish
    have t1 := tailA k 0
    rw [show 3 * k + 2 * 0 + 2 = 3 * k + 2 from by ring] at t1
    exact stepStar_trans e1 (stepStar_trans g1 (stepStar_trans m1 t1))
  have p2 : (⟨0, 0, 0, 0, 3 * k + 2⟩ : Q) [fm]⊢* ⟨0, 0, 0, 0, 3 * (k + 1) + 1⟩ := by
    have e2 := edrain (3 * k + 2) 0 0
    rw [show 0 + 2 * (3 * k + 2) = 6 * k + 4 from by ring,
        show 0 + (3 * k + 2) = 3 * k + 2 from by ring] at e2
    have g2 := grind (2 * k + 1) 1 (k + 1)
    rw [show 1 + 3 * (2 * k + 1) = 6 * k + 4 from by ring,
        show k + 1 + (2 * k + 1) = 3 * k + 2 from by ring] at g2
    have m2 : (⟨0, 0, 1, k + 1, 0⟩ : Q) [fm]⊢* ⟨0, 2, 0, k, 0⟩ := by
      step fm; step fm; finish
    have t2 := tailB k 1
    rw [show 3 * k + 2 * (1 + 1) = 3 * (k + 1) + 1 from by ring] at t2
    exact stepStar_trans e2 (stepStar_trans g2 (stepStar_trans m2 t2))
  exact stepStar_trans p1 p2

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨0, 0, 0, 0, 1⟩ : Q)) (by execute fm 1)
  apply progress_nonhalt_simple (fm := fm) (A := ℕ)
    (fun k ↦ (⟨0, 0, 0, 0, 3 * k + 1⟩ : Q)) 0
  intro k
  refine ⟨k + 1, stepStar_stepPlus (advance k) ?_⟩
  intro h
  injection h with _ h; injection h with _ h; injection h with _ h; injection h with _ h
  omega

end Sz23_694_unofficial_31
