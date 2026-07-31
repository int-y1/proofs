import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #24: [1/15, 4/3, 9/154, 175/2, 99/5]

Vector representation:
```
 0 -1 -1  0  0
 2 -1  0  0  0
-1  2  0 -1 -1
-1  0  2  1  0
 0  2 -1  0  1
```

This Fractran program doesn't halt.

Author: Claude Opus 4.8
Tokens used: 84225
-/

namespace Sz23_694_unofficial_24

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d+1, e+1⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+2, d+1, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b+2, c, d, e+1⟩
  | _ => none

/-- Phase 1: drain register `a` into `c` (×2) and `d` via rule R4. -/
theorem r4_chain : ∀ k c d, (⟨k, 0, c, d, 0⟩ : Q) [fm]⊢* ⟨0, 0, c+2*k, d+k, 0⟩ := by
  intro k; induction k with
  | zero => intro c d; exists 0
  | succ k ih =>
    intro c d
    step fm
    apply stepStar_trans (ih (c+2) (d+1))
    rw [show c+2+2*k = c+2*(k+1) from by ring, show d+1+k = d+(k+1) from by ring]; finish

/-- Phase 2 rounds: each round R5,R1,R1 moves 3 from `c` into `e`. -/
theorem r5r1r1_chain : ∀ k c d e,
    (⟨0, 0, c+3*k, d, e⟩ : Q) [fm]⊢* ⟨0, 0, c, d, e+k⟩ := by
  intro k; induction k with
  | zero => intro c d e; exists 0
  | succ k ih =>
    intro c d e
    rw [show c+3*(k+1) = (c+3*k)+3 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih c d (e+1))
    rw [show e+1+k = e+(k+1) from by ring]; finish

/-- Phase 4 rounds: each round R3,R2,R2 moves 1 from `d` and 1 from `e`, adding 3 to `a`. -/
theorem r3r2r2_chain : ∀ k a d e,
    (⟨a+1, 0, 0, d+k, e+k⟩ : Q) [fm]⊢* ⟨a+3*k+1, 0, 0, d, e⟩ := by
  intro k; induction k with
  | zero => intro a d e; exists 0
  | succ k ih =>
    intro a d e
    rw [show d+(k+1) = (d+k)+1 from by ring, show e+(k+1) = (e+k)+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (a+3) d e)
    rw [show a+3+3*k+1 = a+3*(k+1)+1 from by ring]; finish

/-- One canonical step from an `a ≡ 2 (mod 3)` state. -/
theorem transA_gen (n d : ℕ) :
    (⟨3*n+2, 0, 0, d, 0⟩ : Q) [fm]⊢⁺ ⟨6*n+10, 0, 0, d+n, 0⟩ := by
  have p1 : (⟨3*n+2, 0, 0, d, 0⟩ : Q) [fm]⊢* ⟨0, 0, 6*n+4, d+3*n+2, 0⟩ := by
    have h := r4_chain (3*n+2) 0 d
    rw [show (0:ℕ)+2*(3*n+2) = 6*n+4 from by ring, show d+(3*n+2) = d+3*n+2 from by ring] at h
    exact h
  have p2 : (⟨0, 0, 6*n+4, d+3*n+2, 0⟩ : Q) [fm]⊢* ⟨0, 0, 1, d+3*n+2, 2*n+1⟩ := by
    have h := r5r1r1_chain (2*n+1) 1 (d+3*n+2) 0
    rw [show (1:ℕ)+3*(2*n+1) = 6*n+4 from by ring, show (0:ℕ)+(2*n+1) = 2*n+1 from by ring] at h
    exact h
  have p3 : (⟨0, 0, 1, d+3*n+2, 2*n+1⟩ : Q) [fm]⊢⁺ ⟨0, 2, 0, d+3*n+2, 2*n+2⟩ := by
    step fm; finish
  have p4 : (⟨0, 2, 0, d+3*n+2, 2*n+2⟩ : Q) [fm]⊢* ⟨4, 0, 0, d+3*n+2, 2*n+2⟩ := by
    step fm; step fm; finish
  have p5 : (⟨4, 0, 0, d+3*n+2, 2*n+2⟩ : Q) [fm]⊢* ⟨6*n+10, 0, 0, d+n, 0⟩ := by
    have h := r3r2r2_chain (2*n+2) 3 (d+n) 0
    rw [show (3:ℕ)+3*(2*n+2)+1 = 6*n+10 from by ring,
        show (d+n)+(2*n+2) = d+3*n+2 from by ring, show (0:ℕ)+(2*n+2) = 2*n+2 from by ring] at h
    exact h
  exact stepStar_stepPlus_stepPlus (stepStar_trans p1 p2)
    (stepPlus_stepStar_stepPlus p3 (stepStar_trans p4 p5))

/-- One canonical step from an `a ≡ 1 (mod 3)` state. -/
theorem transB_gen (n d : ℕ) :
    (⟨3*n+1, 0, 0, d, 0⟩ : Q) [fm]⊢⁺ ⟨6*n+5, 0, 0, d+n, 0⟩ := by
  have p1 : (⟨3*n+1, 0, 0, d, 0⟩ : Q) [fm]⊢* ⟨0, 0, 6*n+2, d+3*n+1, 0⟩ := by
    have h := r4_chain (3*n+1) 0 d
    rw [show (0:ℕ)+2*(3*n+1) = 6*n+2 from by ring, show d+(3*n+1) = d+3*n+1 from by ring] at h
    exact h
  have p2 : (⟨0, 0, 6*n+2, d+3*n+1, 0⟩ : Q) [fm]⊢* ⟨0, 0, 2, d+3*n+1, 2*n⟩ := by
    have h := r5r1r1_chain (2*n) 2 (d+3*n+1) 0
    rw [show (2:ℕ)+3*(2*n) = 6*n+2 from by ring, show (0:ℕ)+2*n = 2*n from by ring] at h
    exact h
  have p3 : (⟨0, 0, 2, d+3*n+1, 2*n⟩ : Q) [fm]⊢⁺ ⟨0, 1, 0, d+3*n+1, 2*n+1⟩ := by
    step fm; step fm; finish
  have p4 : (⟨0, 1, 0, d+3*n+1, 2*n+1⟩ : Q) [fm]⊢* ⟨2, 0, 0, d+3*n+1, 2*n+1⟩ := by
    step fm; finish
  have p5 : (⟨2, 0, 0, d+3*n+1, 2*n+1⟩ : Q) [fm]⊢* ⟨6*n+5, 0, 0, d+n, 0⟩ := by
    have h := r3r2r2_chain (2*n+1) 1 (d+n) 0
    rw [show (1:ℕ)+3*(2*n+1)+1 = 6*n+5 from by ring,
        show (d+n)+(2*n+1) = d+3*n+1 from by ring, show (0:ℕ)+(2*n+1) = 2*n+1 from by ring] at h
    exact h
  exact stepStar_stepPlus_stepPlus (stepStar_trans p1 p2)
    (stepPlus_stepStar_stepPlus p3 (stepStar_trans p4 p5))

/-- Two canonical steps map the canonical family to itself (staying `a ≡ 2 (mod 3)`). -/
theorem main_trans (m d : ℕ) :
    (⟨3*m+2, 0, 0, d, 0⟩ : Q) [fm]⊢⁺ ⟨12*m+23, 0, 0, d+3*m+3, 0⟩ := by
  have hA := transA_gen m d
  have hB := transB_gen (2*m+3) (d+m)
  rw [show 3*(2*m+3)+1 = 6*m+10 from by ring, show 6*(2*m+3)+5 = 12*m+23 from by ring,
      show (d+m)+(2*m+3) = d+3*m+3 from by ring] at hB
  exact stepPlus_trans hA hB

theorem nonhalt : ¬halts fm c₀ := by
  have key : ¬halts fm (⟨5, 0, 0, 0, 0⟩ : Q) := by
    apply progress_nonhalt_simple (fm := fm) (A := ℕ × ℕ)
      (fun ⟨m, d⟩ ↦ (⟨3*m+2, 0, 0, d, 0⟩ : Q)) (1, 0)
    intro ⟨m, d⟩
    refine ⟨⟨4*m+7, d+3*m+3⟩, ?_⟩
    show (⟨3*m+2, 0, 0, d, 0⟩ : Q) [fm]⊢⁺ ⟨3*(4*m+7)+2, 0, 0, d+3*m+3, 0⟩
    rw [show 3*(4*m+7)+2 = 12*m+23 from by ring]
    exact main_trans m d
  exact stepStar_not_halts_not_halts (c₂ := ⟨5, 0, 0, 0, 0⟩) (by execute fm 7) key

end Sz23_694_unofficial_24
