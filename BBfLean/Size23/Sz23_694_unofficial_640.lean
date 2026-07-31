import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #640: [9/2, 1/105, 4/15, 77/3, 5/11, 2/7]

Vector representation:
```
-1  2  0  0  0
 0 -1 -1 -1  0
 2 -1 -1  0  0
 0 -1  0  1  1
 0  0  1  0 -1
 1  0  0 -1  0
```

This Fractran program doesn't halt.

The reachable orbit passes through the canonical family `(0, 0, 0, D, D)` where `D`
runs over the values that are not divisible by `3` (i.e. `2, 4, 8, 10, 14, 16, …`).
Each macro-cycle folds `e` into `c` to reach `(0, 0, D, D, 0)`, drains `(c, d)` by
`(2, 3)` per round, finishes the residue-specific tail into `b`, replays super-rounds
`(R3, R1, R1)` that convert `c` into `b` (each removing `1` from `c` and adding `3` to
`b`), and finally drains `b` back into `(d, e)` to reach the next canonical state. The
net effect on `D` is a clean mod-`6` odometer: `D ↦ D+2` when `D ≡ 2 (mod 6)` and
`D ↦ D+4` when `D ≡ 4 (mod 6)`, so `D` grows without bound and the program never halts.
(This machine has the same six rules as #7 with rule `R1`/`R2` priority swapped; since
the reachable orbit never visits a state with `a, b, c, d` all positive, the two orbits
are identical and #7's macro decomposition transfers verbatim.)

Author: Claude
Tokens used: 67541
-/

namespace Sz23_694_unofficial_640

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b+1, c+1, d+1, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d+1, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a+1, b, c, d, e⟩
  | _ => none

/-- Phase 1: rule R5 moves `e` into `c` one unit at a time. -/
theorem r5_chain : ∀ n c d e, (⟨0, 0, c, d, e+n⟩ : Q) [fm]⊢* ⟨0, 0, c+n, d, e⟩ := by
  intro n; induction n with
  | zero => intro c d e; simp only [Nat.add_zero]; finish
  | succ n ih =>
    intro c d e
    rw [show e+(n+1) = (e+n)+1 from by ring]
    step fm
    apply stepStar_trans (ih (c+1) d e)
    rw [show (c+1)+n = c+(n+1) from by ring]; finish

/-- Phase 2: each drain round (R6,R1,R2,R2) removes 2 from `c` and 3 from `d`. -/
theorem drain_chain : ∀ j c d, (⟨0, 0, c+2*j, d+3*j, 0⟩ : Q) [fm]⊢* ⟨0, 0, c, d, 0⟩ := by
  intro j; induction j with
  | zero => intro c d; simp only [Nat.mul_zero, Nat.add_zero]; finish
  | succ j ih =>
    intro c d
    rw [show c+2*(j+1) = (c+2*j)+2 from by ring,
        show d+3*(j+1) = (d+3*j)+3 from by ring]
    step fm; step fm; step fm; step fm
    exact ih c d

/-- One super-round (R3,R1,R1) removes 1 from `c` and adds 3 to `b`. -/
theorem superround_step (b c : ℕ) : (⟨0, b+1, c+1, 0, 0⟩ : Q) [fm]⊢* ⟨0, b+4, c, 0, 0⟩ := by
  refine stepStar_trans (step_stepStar
    (show (⟨0, b+1, c+1, 0, 0⟩ : Q) [fm]⊢ ⟨2, b, c, 0, 0⟩ from by simp [fm])) ?_
  refine stepStar_trans (step_stepStar
    (show (⟨2, b, c, 0, 0⟩ : Q) [fm]⊢ ⟨1, b+2, c, 0, 0⟩ from by simp [fm])) ?_
  exact step_stepStar (show (⟨1, b+2, c, 0, 0⟩ : Q) [fm]⊢ ⟨0, b+4, c, 0, 0⟩ from by simp [fm])

/-- Phase 4: repeated super-rounds drain `c` into `b`. -/
theorem superround_chain : ∀ j b c, (⟨0, b+1, c+j, 0, 0⟩ : Q) [fm]⊢* ⟨0, b+1+3*j, c, 0, 0⟩ := by
  intro j; induction j with
  | zero => intro b c; simp only [Nat.mul_zero, Nat.add_zero]; finish
  | succ j ih =>
    intro b c
    rw [show c+(j+1) = (c+j)+1 from by ring]
    apply stepStar_trans (superround_step b (c+j))
    apply stepStar_trans (ih (b+3) c)
    rw [show (b+3)+1+3*j = b+1+3*(j+1) from by ring]; finish

/-- Phase 5: rule R4 drains `b` into both `d` and `e`. -/
theorem r4_chain : ∀ n d e, (⟨0, n, 0, d, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, d+n, e+n⟩ := by
  intro n; induction n with
  | zero => intro d e; simp only [Nat.add_zero]; finish
  | succ n ih =>
    intro d e
    step fm
    apply stepStar_trans (ih (d+1) (e+1))
    rw [show (d+1)+n = d+(n+1) from by ring, show (e+1)+n = e+(n+1) from by ring]; finish

/-- Canonical step from `D = 6k+2`: increases `D` by 2. -/
theorem transA (k : ℕ) :
    (⟨0, 0, 0, 6*k+2, 6*k+2⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 6*k+4, 6*k+4⟩ := by
  have p1 : (⟨0, 0, 0, 6*k+2, 6*k+2⟩ : Q) [fm]⊢* ⟨0, 0, 6*k+2, 6*k+2, 0⟩ := by
    have h := r5_chain (6*k+2) 0 (6*k+2) 0
    simp only [Nat.zero_add] at h; exact h
  have p2 : (⟨0, 0, 6*k+2, 6*k+2, 0⟩ : Q) [fm]⊢* ⟨0, 0, 2*k+2, 2, 0⟩ := by
    have h := drain_chain (2*k) (2*k+2) 2
    rw [show (2*k+2)+2*(2*k) = 6*k+2 from by ring, show 2+3*(2*k) = 6*k+2 from by ring] at h
    exact h
  have p34 : (⟨0, 0, 2*k+2, 2, 0⟩ : Q) [fm]⊢⁺ ⟨0, 4, 2*k, 0, 0⟩ := by
    step fm; step fm; step fm; step fm; step fm
    exact step_stepStar (show (⟨1, 2, 2*k, 0, 0⟩ : Q) [fm]⊢ ⟨0, 4, 2*k, 0, 0⟩ from by simp [fm])
  have p5 : (⟨0, 4, 2*k, 0, 0⟩ : Q) [fm]⊢* ⟨0, 6*k+4, 0, 0, 0⟩ := by
    have h := superround_chain (2*k) 3 0
    rw [show (0:ℕ)+2*k = 2*k from by ring, show (3:ℕ)+1 = 4 from by ring,
        show (4:ℕ)+3*(2*k) = 6*k+4 from by ring] at h
    exact h
  have p6 : (⟨0, 6*k+4, 0, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, 0, 6*k+4, 6*k+4⟩ := by
    have h := r4_chain (6*k+4) 0 0
    simp only [Nat.zero_add] at h; exact h
  exact stepStar_stepPlus_stepPlus (stepStar_trans p1 p2)
    (stepPlus_stepStar_stepPlus p34 (stepStar_trans p5 p6))

/-- Canonical step from `D = 6k+4`: increases `D` by 4. -/
theorem transB (k : ℕ) :
    (⟨0, 0, 0, 6*k+4, 6*k+4⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 6*k+8, 6*k+8⟩ := by
  have p1 : (⟨0, 0, 0, 6*k+4, 6*k+4⟩ : Q) [fm]⊢* ⟨0, 0, 6*k+4, 6*k+4, 0⟩ := by
    have h := r5_chain (6*k+4) 0 (6*k+4) 0
    simp only [Nat.zero_add] at h; exact h
  have p2 : (⟨0, 0, 6*k+4, 6*k+4, 0⟩ : Q) [fm]⊢* ⟨0, 0, 2*k+2, 1, 0⟩ := by
    have h := drain_chain (2*k+1) (2*k+2) 1
    rw [show (2*k+2)+2*(2*k+1) = 6*k+4 from by ring, show 1+3*(2*k+1) = 6*k+4 from by ring] at h
    exact h
  have p3 : (⟨0, 0, 2*k+2, 1, 0⟩ : Q) [fm]⊢⁺ ⟨0, 2, 2*k+2, 0, 0⟩ := by
    step fm; step fm; finish
  have p4 : (⟨0, 2, 2*k+2, 0, 0⟩ : Q) [fm]⊢* ⟨0, 6*k+8, 0, 0, 0⟩ := by
    have h := superround_chain (2*k+2) 1 0
    rw [show (0:ℕ)+(2*k+2) = 2*k+2 from by ring, show (1:ℕ)+1 = 2 from by ring,
        show (2:ℕ)+3*(2*k+2) = 6*k+8 from by ring] at h
    exact h
  have p5 : (⟨0, 6*k+8, 0, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, 0, 6*k+8, 6*k+8⟩ := by
    have h := r4_chain (6*k+8) 0 0
    simp only [Nat.zero_add] at h; exact h
  exact stepStar_stepPlus_stepPlus (stepStar_trans p1 p2)
    (stepPlus_stepStar_stepPlus p3 (stepStar_trans p4 p5))

/-- Two canonical steps map the canonical family `D = 6k+2` to `D = 6(k+1)+2`. -/
theorem main_trans (k : ℕ) :
    (⟨0, 0, 0, 6*k+2, 6*k+2⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 6*(k+1)+2, 6*(k+1)+2⟩ := by
  rw [show 6*(k+1)+2 = 6*k+8 from by ring]
  exact stepPlus_trans (transA k) (transB k)

theorem nonhalt : ¬halts fm c₀ := by
  have key : ¬halts fm (⟨0, 0, 0, 2, 2⟩ : Q) := by
    apply progress_nonhalt_simple (fm := fm) (A := ℕ)
      (fun k ↦ ⟨0, 0, 0, 6*k+2, 6*k+2⟩) 0
    intro k
    exact ⟨k+1, main_trans k⟩
  exact stepStar_not_halts_not_halts (c₂ := ⟨0, 0, 0, 2, 2⟩) (by execute fm 3) key
