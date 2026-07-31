import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #61: [1/30, 49/15, 22/3, 9/7, 5/11, 7/2]

Vector representation:
```
-1 -1 -1  0  0
 0 -1 -1  2  0
 1 -1  0  0  1
 0  2  0 -1  0
 0  0  1  0 -1
-1  0  0  1  0
```

This Fractran program doesn't halt.

The reachable orbit passes through the canonical family `(0, 0, 0, D, 0)` where `D`
ranges over the values that are not divisible by `3` (i.e. `1, 2, 4, 5, 7, 8, 10, …`).
Each macro-cycle opens `D` into `(2D, 0, 0, 0, 2D)`, folds `e` into `c` to reach
`(2D, 0, 2D, 0, 0)`, drains `a`/`c` by `(3, 2)` per round, and finishes by draining `c`
into `d`. The net effect on `D` is a clean mod-`3` odometer: `D ↦ D+1` when `D ≡ 1`
and `D ↦ D+2` when `D ≡ 2`, so `D` grows without bound and the program never halts.

Author: Claude
Tokens used: 92905
-/

namespace Sz23_694_unofficial_61

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c+1, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a, b, c, d+2, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+1, b, c, d, e+1⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | _ => none

/-- Opening phase (R4, R3, R3 per round): drain `d` into `a` and `e`, sending
`(a, 0, 0, D, e)` to `(a+2D, 0, 0, 0, e+2D)`. -/
theorem opening : ∀ D a e, (⟨a, 0, 0, D, e⟩ : Q) [fm]⊢* ⟨a + 2 * D, 0, 0, 0, e + 2 * D⟩ := by
  intro D
  induction D with
  | zero => intro a e; rw [show a + 2 * 0 = a from by ring, show e + 2 * 0 = e from by ring]; exists 0
  | succ D ih =>
    intro a e
    step fm; step fm; step fm
    apply stepStar_trans (ih (a + 2) (e + 2))
    rw [show a + 2 + 2 * D = a + 2 * (D + 1) from by ring,
        show e + 2 + 2 * D = e + 2 * (D + 1) from by ring]
    exists 0

/-- Fold phase (R5 repeated): move `e` into `c`, sending `(a, 0, c, 0, e)` to
`(a, 0, c+e, 0, 0)`. -/
theorem edrain : ∀ e a c, (⟨a, 0, c, 0, e⟩ : Q) [fm]⊢* ⟨a, 0, c + e, 0, 0⟩ := by
  intro e
  induction e with
  | zero => intro a c; rw [show c + 0 = c from by ring]; exists 0
  | succ e ih =>
    intro a c
    step fm
    apply stepStar_trans (ih a (c + 1))
    rw [show c + 1 + e = c + (e + 1) from by ring]; exists 0

/-- Round phase (R6, R4, R1, R1 repeated): drain `(a, c)` by `(3, 2)` per round,
sending `(a+3k, 0, c+2k, 0, 0)` to `(a, 0, c, 0, 0)`. -/
theorem rounds : ∀ k a c, (⟨a + 3 * k, 0, c + 2 * k, 0, 0⟩ : Q) [fm]⊢* ⟨a, 0, c, 0, 0⟩ := by
  intro k
  induction k with
  | zero => intro a c; rw [show a + 3 * 0 = a from by ring, show c + 2 * 0 = c from by ring]; exists 0
  | succ k ih =>
    intro a c
    rw [show a + 3 * (k + 1) = a + 3 * k + 3 from by ring,
        show c + 2 * (k + 1) = c + 2 * k + 2 from by ring]
    step fm; step fm; step fm; step fm
    apply stepStar_trans (ih a c); exists 0

/-- Final drain (R4, R2, R2 repeated): move `c` into `d`, sending `(0, 0, 2t, d+1, 0)`
to `(0, 0, 0, d+1+3t, 0)`. -/
theorem drain_c : ∀ t d, (⟨0, 0, 2 * t, d + 1, 0⟩ : Q) [fm]⊢* ⟨0, 0, 0, d + 1 + 3 * t, 0⟩ := by
  intro t
  induction t with
  | zero => intro d; rw [show 2 * 0 = 0 from by ring, show d + 1 + 3 * 0 = d + 1 from by ring]; exists 0
  | succ t ih =>
    intro d
    rw [show 2 * (t + 1) = 2 * t + 2 from by ring]
    step fm; step fm; step fm
    rw [show d + 2 + 2 = (d + 3) + 1 from by ring]
    apply stepStar_trans (ih (d + 3))
    rw [show (d + 3) + 1 + 3 * t = d + 1 + 3 * (t + 1) from by ring]; exists 0

/-- Boundary for the `D ≡ 1` case: `(2, 0, 2m+2, 0, 0)` reaches `(0, 0, 2m, 2, 0)`. -/
theorem tailA : ∀ m, (⟨2, 0, 2 * m + 2, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, 2 * m, 2, 0⟩ := by
  intro m; step fm; step fm; step fm; step fm; exists 0

/-- Boundary for the `D ≡ 2` case: `(1, 0, 2m+2, 0, 0)` reaches `(0, 0, 2m, 4, 0)`. -/
theorem tailB : ∀ m, (⟨1, 0, 2 * m + 2, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, 2 * m, 4, 0⟩ := by
  intro m; step fm; step fm; step fm; step fm; exists 0

/-- First half of the macro: `(0, 0, 0, 3m+1, 0)` reaches `(0, 0, 0, 3m+2, 0)`. -/
theorem stepA : ∀ m, (⟨0, 0, 0, 3 * m + 1, 0⟩ : Q) [fm]⊢* ⟨0, 0, 0, 3 * m + 2, 0⟩ := by
  intro m
  apply stepStar_trans (opening (3 * m + 1) 0 0)
  rw [show (0 : ℕ) + 2 * (3 * m + 1) = 6 * m + 2 from by ring]
  apply stepStar_trans (edrain (6 * m + 2) (6 * m + 2) 0)
  rw [show (0 : ℕ) + (6 * m + 2) = 6 * m + 2 from by ring]
  nth_rewrite 1 [show (6 * m + 2 : ℕ) = 2 + 3 * (2 * m) from by ring]
  nth_rewrite 1 [show (6 * m + 2 : ℕ) = (2 * m + 2) + 2 * (2 * m) from by ring]
  apply stepStar_trans (rounds (2 * m) 2 (2 * m + 2))
  apply stepStar_trans (tailA m)
  apply stepStar_trans (drain_c m 1)
  rw [show 1 + 1 + 3 * m = 3 * m + 2 from by ring]; exists 0

/-- Second half of the macro: `(0, 0, 0, 3m+2, 0)` reaches `(0, 0, 0, 3m+4, 0)`. -/
theorem stepB : ∀ m, (⟨0, 0, 0, 3 * m + 2, 0⟩ : Q) [fm]⊢* ⟨0, 0, 0, 3 * m + 4, 0⟩ := by
  intro m
  apply stepStar_trans (opening (3 * m + 2) 0 0)
  rw [show (0 : ℕ) + 2 * (3 * m + 2) = 6 * m + 4 from by ring]
  apply stepStar_trans (edrain (6 * m + 4) (6 * m + 4) 0)
  rw [show (0 : ℕ) + (6 * m + 4) = 6 * m + 4 from by ring]
  nth_rewrite 1 [show (6 * m + 4 : ℕ) = 1 + 3 * (2 * m + 1) from by ring]
  nth_rewrite 1 [show (6 * m + 4 : ℕ) = (2 * m + 2) + 2 * (2 * m + 1) from by ring]
  apply stepStar_trans (rounds (2 * m + 1) 1 (2 * m + 2))
  apply stepStar_trans (tailB m)
  apply stepStar_trans (drain_c m 3)
  rw [show 3 + 1 + 3 * m = 3 * m + 4 from by ring]; exists 0

/-- Full macro transition on the canonical family `(0, 0, 0, 3m+1, 0)`. -/
theorem main : ∀ m, (⟨0, 0, 0, 3 * m + 1, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 3 * (m + 1) + 1, 0⟩ := by
  intro m
  rw [show 3 * (m + 1) + 1 = 3 * m + 4 from by ring]
  refine stepStar_stepPlus (stepStar_trans (stepA m) (stepB m)) (fun heq => ?_)
  have h4 : (3 * m + 1 : ℕ) = 3 * m + 4 := congrArg (fun q : Q => q.2.2.2.1) heq
  omega

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨0, 0, 0, 1, 0⟩ : Q)) (by execute fm 1)
  apply progress_nonhalt_simple (fm := fm) (A := ℕ)
    (fun m ↦ (⟨0, 0, 0, 3 * m + 1, 0⟩ : Q)) 0
  intro m; exact ⟨m + 1, main m⟩

end Sz23_694_unofficial_61
