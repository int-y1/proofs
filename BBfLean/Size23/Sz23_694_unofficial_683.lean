import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #683: [99/35, 1/6, 275/3, 2/55, 147/2]

Vector representation:
```
 0  2 -1 -1  1
-1 -1  0  0  0
 0 -1  2  0  1
 1  0 -1  0 -1
-1  1  0  2  0
```

This Fractran program doesn't halt.

This machine is the fraction-order swap of #121 (rules R1/R2 exchanged, i.e. the
`99/35` and `1/6` fractions swap priority), so the priority flip changes which rule
realizes each step, but the reachable orbit passes through the *same* canonical
intermediate states. The reachable orbit is the single clean canonical family
`(A, 0, 0, 0, 0)` with the linear recurrence `A ↦ 9A + 8`, realized by an eight-phase
macro cycle. Starting from `A = 1`, every reachable `A` is odd (since `9·odd + 8` is
odd), so parameterizing `A = 2k+1` the macro `(2k+1,0,0,0,0) ⊢⁺ (2(9k+8)+1,0,0,0,0)`
closes the family under `progress_nonhalt_simple`. (Even `A` would halt at
`(0,0,0,A,0)`, but no even `A` is ever reached.)

Author: Claude Opus 4.8
Tokens used: 86782
-/

namespace Sz23_694_unofficial_683

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a, b+2, c, d, e+1⟩
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c+2, d, e+1⟩
  | ⟨a, b, c+1, d, e+1⟩ => some ⟨a+1, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d+2, e⟩
  | _ => none

/-- Pair drain: `k` rounds of `R5,R2` move `2k` from `a` into `d` (`c = 0`). -/
theorem pair : ∀ k d e, ((2*k+1, 0, 0, d, e) : Q) [fm]⊢* (1, 0, 0, d+2*k, e) := by
  intro k; induction k with
  | zero => intro d e; exists 0
  | succ k ih =>
    intro d e
    rw [show 2*(k+1)+1 = (2*k+1)+1+1 from by ring, show d+2*(k+1) = (d+2)+2*k from by ring]
    step fm; step fm
    apply stepStar_trans (ih (d+2) e); finish

/-- Super-round `R3,R1,R1`: each round takes `2` from `d`, adds `3` to `b` and `e`. -/
theorem round : ∀ k b d e, ((0, b+1, 0, d+2*k, e) : Q) [fm]⊢* (0, b+1+3*k, 0, d, e+3*k) := by
  intro k; induction k with
  | zero => intro b d e; exists 0
  | succ k ih =>
    intro b d e
    rw [show d+2*(k+1) = (d+2*k)+2 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (b+3) d (e+3))
    rw [show b+1+3*(k+1) = b+3+1+3*k from by ring, show e+3*(k+1) = e+3+3*k from by ring]; finish

/-- `b`-drain via `R3` (when `d = 0`): `k` steps move `b` into `c` (×2) and `e`. -/
theorem bdrain : ∀ k c e, ((0, k, c, 0, e) : Q) [fm]⊢* (0, 0, c+2*k, 0, e+k) := by
  intro k; induction k with
  | zero => intro c e; exists 0
  | succ k ih =>
    intro c e
    step fm
    apply stepStar_trans (ih (c+2) (e+1))
    rw [show (c+2)+2*k = c+2*(k+1) from by ring, show (e+1)+k = e+(k+1) from by ring]; finish

/-- `c`-drain via `R4`: `k` steps move `c` and `e` into `a`. -/
theorem cdrain : ∀ k a c e, ((a, 0, c+k, 0, e+k) : Q) [fm]⊢* (a+k, 0, c, 0, e) := by
  intro k; induction k with
  | zero => intro a c e; exists 0
  | succ k ih =>
    intro a c e
    rw [show c+(k+1) = (c+k)+1 from by ring, show e+(k+1) = (e+k)+1 from by ring]
    step fm
    apply stepStar_trans (ih (a+1) c e)
    rw [show (a+1)+k = a+(k+1) from by ring]; finish

/-- One canonical macro step: `(2k+1,0,0,0,0) ⊢⁺ (18k+17,0,0,0,0)`. -/
theorem cycle (k : ℕ) : ((2*k+1, 0, 0, 0, 0) : Q) [fm]⊢⁺ (18*k+17, 0, 0, 0, 0) := by
  -- P1: (2k+1,0,0,0,0) ⊢⁺ (0,1,0,2k+2,0)
  have hpair := pair k 0 0
  rw [show (0:ℕ)+2*k = 2*k from by ring] at hpair
  have p1 : ((2*k+1, 0, 0, 0, 0) : Q) [fm]⊢⁺ (0, 1, 0, 2*k+2, 0) :=
    stepStar_step_stepPlus hpair rfl
  -- P2: (0,1,0,2k+2,0) ⊢* (0,3k+4,0,0,3k+3)
  have p2 : ((0, 1, 0, 2*k+2, 0) : Q) [fm]⊢* (0, 3*k+4, 0, 0, 3*k+3) := by
    have h := round (k+1) 0 0 0
    rw [show 0+2*(k+1) = 2*k+2 from by ring, show 0+1+3*(k+1) = 3*k+4 from by ring,
        show 0+3*(k+1) = 3*k+3 from by ring] at h
    exact h
  -- P3: (0,3k+4,0,0,3k+3) ⊢* (0,0,6k+8,0,6k+7)
  have p3 : ((0, 3*k+4, 0, 0, 3*k+3) : Q) [fm]⊢* (0, 0, 6*k+8, 0, 6*k+7) := by
    have h := bdrain (3*k+4) 0 (3*k+3)
    rw [show 0+2*(3*k+4) = 6*k+8 from by ring, show (3*k+3)+(3*k+4) = 6*k+7 from by ring] at h
    exact h
  -- P4: (0,0,6k+8,0,6k+7) ⊢* (6k+7,0,1,0,0)
  have p4 : ((0, 0, 6*k+8, 0, 6*k+7) : Q) [fm]⊢* (6*k+7, 0, 1, 0, 0) := by
    have h := cdrain (6*k+7) 0 1 0
    rw [show (1:ℕ)+(6*k+7) = 6*k+8 from by ring, show (0:ℕ)+(6*k+7) = 6*k+7 from by ring] at h
    exact h
  -- P5a: (6k+7,0,1,0,0) ⊢* (6k+3,0,0,1,1)
  have p5a : ((6*k+7, 0, 1, 0, 0) : Q) [fm]⊢* (6*k+3, 0, 0, 1, 1) := by
    step fm; step fm; step fm; step fm; step fm; finish
  -- P5b: (6k+3,0,0,1,1) ⊢* (0,1,0,6k+5,1)
  have p5b : ((6*k+3, 0, 0, 1, 1) : Q) [fm]⊢* (0, 1, 0, 6*k+5, 1) := by
    have h := pair (3*k+1) 1 1
    rw [show 2*(3*k+1)+1 = 6*k+3 from by ring, show 1+2*(3*k+1) = 6*k+3 from by ring] at h
    exact stepStar_trans h (step_stepStar rfl)
  -- P6a: (0,1,0,6k+5,1) ⊢* (0,9k+7,0,1,9k+7)
  have p6a : ((0, 1, 0, 6*k+5, 1) : Q) [fm]⊢* (0, 9*k+7, 0, 1, 9*k+7) := by
    have h := round (3*k+2) 0 1 1
    rw [show 1+2*(3*k+2) = 6*k+5 from by ring, show 0+1+3*(3*k+2) = 9*k+7 from by ring] at h
    exact h
  -- P6b: (0,9k+7,0,1,9k+7) ⊢* (0,9k+8,1,0,9k+9)
  have p6b : ((0, 9*k+7, 0, 1, 9*k+7) : Q) [fm]⊢* (0, 9*k+8, 1, 0, 9*k+9) := by
    step fm; step fm; finish
  -- P7: (0,9k+8,1,0,9k+9) ⊢* (0,0,18k+17,0,18k+17)
  have p7 : ((0, 9*k+8, 1, 0, 9*k+9) : Q) [fm]⊢* (0, 0, 18*k+17, 0, 18*k+17) := by
    have h := bdrain (9*k+8) 1 (9*k+9)
    rw [show 1+2*(9*k+8) = 18*k+17 from by ring, show (9*k+9)+(9*k+8) = 18*k+17 from by ring] at h
    exact h
  -- P8: (0,0,18k+17,0,18k+17) ⊢* (18k+17,0,0,0,0)
  have p8 : ((0, 0, 18*k+17, 0, 18*k+17) : Q) [fm]⊢* (18*k+17, 0, 0, 0, 0) := by
    have h := cdrain (18*k+17) 0 0 0
    rw [show (0:ℕ)+(18*k+17) = 18*k+17 from by ring] at h
    exact h
  exact stepPlus_stepStar_stepPlus p1
    (stepStar_trans p2 (stepStar_trans p3 (stepStar_trans p4
      (stepStar_trans p5a (stepStar_trans p5b (stepStar_trans p6a
        (stepStar_trans p6b (stepStar_trans p7 p8))))))))

theorem nonhalt : ¬halts fm c₀ := by
  apply progress_nonhalt_simple (fm := fm) (C := fun k ↦ ((2*k+1, 0, 0, 0, 0) : Q)) (i₀ := 0)
  intro k
  refine ⟨9*k+8, ?_⟩
  rw [show 2*(9*k+8)+1 = 18*k+17 from by ring]
  exact cycle k

end Sz23_694_unofficial_683
