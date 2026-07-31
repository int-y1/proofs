import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #27: [1/15, 49/3, 9/77, 10/7, 55/2, 7/5]

Vector representation:
```
 0 -1 -1  0  0
 0 -1  0  2  0
 0  2  0 -1 -1
 1  0  1 -1  0
-1  0  1  0  1
 0  0 -1  1  0
```

This Fractran program doesn't halt.

The reachable orbit passes through canonical states `(0,0,0,D,0)`. From such a
state the machine builds `a` and `c` up to `D` (rule R4), converts `a` into `c`
and `e` (rule R5), drains `c` three at a time against `e` (rounds R6,R3,R1,R1),
and finally drains `e` back into `d` (rounds R3,R2,R2). The net effect is
`D → D+1` when `D ≡ 1 (mod 3)` and `D → D+2` when `D ≡ 2 (mod 3)`. Starting from
`D = 4` the orbit only ever visits `D ≡ 1` and `D ≡ 2 (mod 3)`, so `D` grows
without bound and the machine never halts.

Author: Claude Opus 4.8
Tokens used: 99406
-/

namespace Sz23_694_unofficial_27

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d+2, e⟩
  | ⟨a, b, c, d+1, e+1⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a+1, b, c+1, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+1, d, e+1⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | _ => none

/-- Phase 1: rule R4 drains `d` into `a` and `c`. -/
theorem r4_chain : ∀ k a c, (⟨a, 0, c, k, 0⟩ : Q) [fm]⊢* ⟨a+k, 0, c+k, 0, 0⟩ := by
  intro k; induction k with
  | zero => intro a c; exists 0
  | succ k ih =>
    intro a c
    step fm
    apply stepStar_trans (ih (a+1) (c+1))
    rw [show (a+1)+k = a+(k+1) from by ring, show (c+1)+k = c+(k+1) from by ring]; finish

/-- Phase 2: rule R5 drains `a` into `c` and `e`. -/
theorem r5_chain : ∀ k c e, (⟨k, 0, c, 0, e⟩ : Q) [fm]⊢* ⟨0, 0, c+k, 0, e+k⟩ := by
  intro k; induction k with
  | zero => intro c e; exists 0
  | succ k ih =>
    intro c e
    step fm
    apply stepStar_trans (ih (c+1) (e+1))
    rw [show (c+1)+k = c+(k+1) from by ring, show (e+1)+k = e+(k+1) from by ring]; finish

/-- Phase 3: each round R6,R3,R1,R1 moves 3 from `c` and 1 from `e`. -/
theorem r6r3r1r1_chain : ∀ k c e, (⟨0, 0, c+3*k, 0, e+k⟩ : Q) [fm]⊢* ⟨0, 0, c, 0, e⟩ := by
  intro k; induction k with
  | zero => intro c e; exists 0
  | succ k ih =>
    intro c e
    rw [show c+3*(k+1) = (c+3*k)+3 from by ring, show e+(k+1) = (e+k)+1 from by ring]
    step fm; step fm; step fm; step fm
    exact ih c e

/-- Phase 4 (tail): each round R3,R2,R2 moves 1 from `e` and adds 3 to `d`. -/
theorem r3r2r2_chain : ∀ j d, (⟨0, 0, 0, d+1, j⟩ : Q) [fm]⊢* ⟨0, 0, 0, d+1+3*j, 0⟩ := by
  intro j; induction j with
  | zero => intro d; exists 0
  | succ j ih =>
    intro d
    rw [show d+1+3*(j+1) = (d+3)+1+3*j from by ring]
    step fm; step fm; step fm
    exact ih (d+3)

/-- One canonical step from a `D ≡ 1 (mod 3)` state: `D → D+1`. -/
theorem macro_lo (k : ℕ) :
    (⟨0, 0, 0, 3*k+4, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 3*k+5, 0⟩ := by
  have p1 : (⟨0, 0, 0, 3*k+4, 0⟩ : Q) [fm]⊢* ⟨3*k+4, 0, 3*k+4, 0, 0⟩ := by
    have h := r4_chain (3*k+4) 0 0
    rw [Nat.zero_add] at h; exact h
  have p2 : (⟨3*k+4, 0, 3*k+4, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, 6*k+8, 0, 3*k+4⟩ := by
    have h := r5_chain (3*k+4) (3*k+4) 0
    rw [show (3*k+4)+(3*k+4) = 6*k+8 from by ring, Nat.zero_add] at h; exact h
  have p3 : (⟨0, 0, 6*k+8, 0, 3*k+4⟩ : Q) [fm]⊢* ⟨0, 0, 2, 0, k+2⟩ := by
    have h := r6r3r1r1_chain (2*k+2) 2 (k+2)
    rw [show 2+3*(2*k+2) = 6*k+8 from by ring, show (k+2)+(2*k+2) = 3*k+4 from by ring] at h
    exact h
  have p4 : (⟨0, 0, 2, 0, k+2⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 2, k+1⟩ := by
    step fm; step fm; step fm; step fm; finish
  have p5 : (⟨0, 0, 0, 2, k+1⟩ : Q) [fm]⊢* ⟨0, 0, 0, 3*k+5, 0⟩ := by
    have h := r3r2r2_chain (k+1) 1
    rw [show (1:ℕ)+1+3*(k+1) = 3*k+5 from by ring] at h; exact h
  exact stepStar_stepPlus_stepPlus (stepStar_trans p1 (stepStar_trans p2 p3))
    (stepPlus_stepStar_stepPlus p4 p5)

/-- One canonical step from a `D ≡ 2 (mod 3)` state: `D → D+2`. -/
theorem macro_hi (k : ℕ) :
    (⟨0, 0, 0, 3*k+5, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 3*k+7, 0⟩ := by
  have p1 : (⟨0, 0, 0, 3*k+5, 0⟩ : Q) [fm]⊢* ⟨3*k+5, 0, 3*k+5, 0, 0⟩ := by
    have h := r4_chain (3*k+5) 0 0
    rw [Nat.zero_add] at h; exact h
  have p2 : (⟨3*k+5, 0, 3*k+5, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, 6*k+10, 0, 3*k+5⟩ := by
    have h := r5_chain (3*k+5) (3*k+5) 0
    rw [show (3*k+5)+(3*k+5) = 6*k+10 from by ring, Nat.zero_add] at h; exact h
  have p3 : (⟨0, 0, 6*k+10, 0, 3*k+5⟩ : Q) [fm]⊢* ⟨0, 0, 1, 0, k+2⟩ := by
    have h := r6r3r1r1_chain (2*k+3) 1 (k+2)
    rw [show 1+3*(2*k+3) = 6*k+10 from by ring, show (k+2)+(2*k+3) = 3*k+5 from by ring] at h
    exact h
  have p4 : (⟨0, 0, 1, 0, k+2⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 4, k+1⟩ := by
    step fm; step fm; step fm; step fm; finish
  have p5 : (⟨0, 0, 0, 4, k+1⟩ : Q) [fm]⊢* ⟨0, 0, 0, 3*k+7, 0⟩ := by
    have h := r3r2r2_chain (k+1) 3
    rw [show (3:ℕ)+1+3*(k+1) = 3*k+7 from by ring] at h; exact h
  exact stepStar_stepPlus_stepPlus (stepStar_trans p1 (stepStar_trans p2 p3))
    (stepPlus_stepStar_stepPlus p4 p5)

/-- Two canonical steps map the canonical family to itself: `D → D+3`. -/
theorem main_trans (m : ℕ) :
    (⟨0, 0, 0, 3*m+4, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 3*m+7, 0⟩ :=
  stepPlus_trans (macro_lo m) (macro_hi m)

theorem nonhalt : ¬halts fm c₀ := by
  have key : ¬halts fm (⟨0, 0, 0, 4, 0⟩ : Q) := by
    apply progress_nonhalt_simple (fm := fm) (A := ℕ)
      (fun m ↦ ⟨0, 0, 0, 3*m+4, 0⟩) 0
    intro m
    refine ⟨m+1, ?_⟩
    show (⟨0, 0, 0, 3*m+4, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 3*(m+1)+4, 0⟩
    rw [show 3*(m+1)+4 = 3*m+7 from by ring]
    exact main_trans m
  exact stepStar_not_halts_not_halts (c₂ := ⟨0, 0, 0, 4, 0⟩) (by execute fm 5) key

end Sz23_694_unofficial_27
