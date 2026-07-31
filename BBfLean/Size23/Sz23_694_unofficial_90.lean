import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #90: [1/6, 25/3, 9/35, 22/5, 14/11, 5/2]

Vector representation:
```
-1 -1  0  0  0
 0 -1  2  0  0
 0  2 -1 -1  0
 1  0 -1  0  1
 1  0  0  1 -1
-1  0  1  0  0
```

This Fractran program doesn't halt.

The reachable orbit passes through canonical states `⟨0, 0, c, 0, 0⟩`. Simulation shows
`c` only ever takes values `≡ 1` or `≡ 2 (mod 3)` (never `≡ 0`), and the transition rule is:
from `c ≡ 1 (mod 3)` the machine reaches `c+1`, and from `c ≡ 2 (mod 3)` it reaches `c+2`.
Composing these two half-steps gives a clean macro `⟨0,0,3n+1,0,0⟩ ⊢⁺ ⟨0,0,3(n+1)+1,0,0⟩`,
so `c` grows without bound and the machine never halts.

Author: Claude Opus 4.8
Tokens used: 90753
-/

namespace Sz23_694_unofficial_90

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c+2, d, e⟩
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+1, b, c, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a+1, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | _ => none

/-- Phase 1: rule R4 drains `c` into `a` and `e`. -/
theorem r4_chain : ∀ k a e, (⟨a, 0, k, 0, e⟩ : Q) [fm]⊢* ⟨a+k, 0, 0, 0, e+k⟩ := by
  intro k; induction k with
  | zero => intro a e; exists 0
  | succ k ih =>
    intro a e
    step fm
    apply stepStar_trans (ih (a+1) (e+1))
    rw [show a+1+k = a+(k+1) from by ring, show e+1+k = e+(k+1) from by ring]; finish

/-- Phase 2: rule R5 drains `e` into `a` and `d`. -/
theorem r5_chain : ∀ k a d, (⟨a, 0, 0, d, k⟩ : Q) [fm]⊢* ⟨a+k, 0, 0, d+k, 0⟩ := by
  intro k; induction k with
  | zero => intro a d; exists 0
  | succ k ih =>
    intro a d
    step fm
    apply stepStar_trans (ih (a+1) (d+1))
    rw [show a+1+k = a+(k+1) from by ring, show d+1+k = d+(k+1) from by ring]; finish

/-- Phase 3: the R6,R3,R1,R1 round removes 3 from `a` and 1 from `d`. -/
theorem subloop : ∀ k a d, (⟨a+3*k, 0, 0, d+k, 0⟩ : Q) [fm]⊢* ⟨a, 0, 0, d, 0⟩ := by
  intro k; induction k with
  | zero => intro a d; exists 0
  | succ k ih =>
    intro a d
    rw [show a+3*(k+1) = a+3*k+3 from by ring, show d+(k+1) = d+k+1 from by ring]
    step fm; step fm; step fm; step fm
    exact ih a d

/-- Phase 4: the R3,R2,R2 round drains `d` into `c`. -/
theorem dloop : ∀ D C, (⟨0, 0, C+1, D, 0⟩ : Q) [fm]⊢* ⟨0, 0, C+1+3*D, 0, 0⟩ := by
  intro D; induction D with
  | zero => intro C; exists 0
  | succ D ih =>
    intro C
    step fm; step fm; step fm
    apply stepStar_trans (ih (C+3))
    rw [show C+1+3*(D+1) = C+3+1+3*D from by ring]; finish

/-- One canonical step from a `c ≡ 1 (mod 3)` state: `3n+1 → 3n+2`. -/
theorem transA (n : ℕ) : (⟨0, 0, 3*n+1, 0, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 3*n+2, 0, 0⟩ := by
  have p1 : (⟨0, 0, 3*n+1, 0, 0⟩ : Q) [fm]⊢* ⟨3*n+1, 0, 0, 0, 3*n+1⟩ := by
    have h := r4_chain (3*n+1) 0 0; simp only [Nat.zero_add] at h; exact h
  have p2 : (⟨3*n+1, 0, 0, 0, 3*n+1⟩ : Q) [fm]⊢* ⟨6*n+2, 0, 0, 3*n+1, 0⟩ := by
    have h := r5_chain (3*n+1) (3*n+1) 0
    rw [show (3*n+1)+(3*n+1) = 6*n+2 from by ring, Nat.zero_add] at h; exact h
  have p3 : (⟨6*n+2, 0, 0, 3*n+1, 0⟩ : Q) [fm]⊢* ⟨2, 0, 0, n+1, 0⟩ := by
    have h := subloop (2*n) 2 (n+1)
    rw [show 2+3*(2*n) = 6*n+2 from by ring, show (n+1)+2*n = 3*n+1 from by ring] at h
    exact h
  have p4 : (⟨2, 0, 0, n+1, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 2, n, 0⟩ := by
    step fm; step fm; step fm; step fm; finish
  have p5 : (⟨0, 0, 2, n, 0⟩ : Q) [fm]⊢* ⟨0, 0, 3*n+2, 0, 0⟩ := by
    have h := dloop n 1
    rw [show (1:ℕ)+1 = 2 from rfl, show 2+3*n = 3*n+2 from by ring] at h; exact h
  exact stepStar_stepPlus_stepPlus (stepStar_trans p1 (stepStar_trans p2 p3))
    (stepPlus_stepStar_stepPlus p4 p5)

/-- One canonical step from a `c ≡ 2 (mod 3)` state: `3n+2 → 3n+4`. -/
theorem transB (n : ℕ) : (⟨0, 0, 3*n+2, 0, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 3*n+4, 0, 0⟩ := by
  have p1 : (⟨0, 0, 3*n+2, 0, 0⟩ : Q) [fm]⊢* ⟨3*n+2, 0, 0, 0, 3*n+2⟩ := by
    have h := r4_chain (3*n+2) 0 0; simp only [Nat.zero_add] at h; exact h
  have p2 : (⟨3*n+2, 0, 0, 0, 3*n+2⟩ : Q) [fm]⊢* ⟨6*n+4, 0, 0, 3*n+2, 0⟩ := by
    have h := r5_chain (3*n+2) (3*n+2) 0
    rw [show (3*n+2)+(3*n+2) = 6*n+4 from by ring, Nat.zero_add] at h; exact h
  have p3 : (⟨6*n+4, 0, 0, 3*n+2, 0⟩ : Q) [fm]⊢* ⟨1, 0, 0, n+1, 0⟩ := by
    have h := subloop (2*n+1) 1 (n+1)
    rw [show 1+3*(2*n+1) = 6*n+4 from by ring, show (n+1)+(2*n+1) = 3*n+2 from by ring] at h
    exact h
  have p4 : (⟨1, 0, 0, n+1, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 4, n, 0⟩ := by
    step fm; step fm; step fm; step fm; finish
  have p5 : (⟨0, 0, 4, n, 0⟩ : Q) [fm]⊢* ⟨0, 0, 3*n+4, 0, 0⟩ := by
    have h := dloop n 3
    rw [show (3:ℕ)+1 = 4 from rfl, show 4+3*n = 3*n+4 from by ring] at h; exact h
  exact stepStar_stepPlus_stepPlus (stepStar_trans p1 (stepStar_trans p2 p3))
    (stepPlus_stepStar_stepPlus p4 p5)

/-- Two half-steps compose into a single canonical macro `3n+1 → 3n+4`. -/
theorem main_trans (n : ℕ) : (⟨0, 0, 3*n+1, 0, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 3*n+4, 0, 0⟩ :=
  stepPlus_trans (transA n) (transB n)

theorem nonhalt : ¬halts fm c₀ := by
  have key : ¬halts fm (⟨0, 0, 1, 0, 0⟩ : Q) := by
    apply progress_nonhalt_simple (fm := fm) (A := ℕ)
      (fun n ↦ ⟨0, 0, 3*n+1, 0, 0⟩) 0
    intro n
    refine ⟨n+1, ?_⟩
    show (⟨0, 0, 3*n+1, 0, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 3*(n+1)+1, 0, 0⟩
    rw [show 3*(n+1)+1 = 3*n+4 from by ring]
    exact main_trans n
  exact stepStar_not_halts_not_halts (c₂ := ⟨0, 0, 1, 0, 0⟩) (by execute fm 1) key
