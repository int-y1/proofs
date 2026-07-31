import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #95: [1/6, 35/2, 16/55, 3/5, 44/21]

Vector representation:
```
-1 -1  0  0  0
-1  0  1  1  0
 4  0 -1  0 -1
 0  1 -1  0  0
 2 -1  0 -1  1
```

This Fractran program doesn't halt.

Author: Claude Opus 4.8
Tokens used: 91743
-/

namespace Sz23_694_unofficial_95

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+1, d+1, e⟩
  | ⟨a, b, c+1, d, e+1⟩ => some ⟨a+4, b, c, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a, b+1, c, d+1, e⟩ => some ⟨a+2, b, c, d, e+1⟩
  | _ => none

/-- Phase A rounds: each round R5,R1,R1 moves 3 from `b` and 1 from `d` into `e`. -/
theorem r5r1r1_chain : ∀ n b d e,
    (⟨0, b+3*n, 0, d+n, e⟩ : Q) [fm]⊢* ⟨0, b, 0, d, e+n⟩ := by
  intro n; induction n with
  | zero => intro b d e; exists 0
  | succ n ih =>
    intro b d e
    rw [show b+3*(n+1) = (b+3*n)+3 from by ring,
        show d+(n+1) = (d+n)+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih b d (e+1))
    rw [show e+1+n = e+(n+1) from by ring]; finish

/-- Phase C blocks: each block R3,R2,R2,R2,R2 moves 1 from `e`, adds 3 to `c` and 4 to `d`. -/
theorem block_chain : ∀ m C d,
    (⟨0, 0, C+1, d, m⟩ : Q) [fm]⊢* ⟨0, 0, C+1+3*m, d+4*m, 0⟩ := by
  intro m; induction m with
  | zero => intro C d; exists 0
  | succ m ih =>
    intro C d
    step fm; step fm; step fm; step fm; step fm
    apply stepStar_trans (ih (C+3) (d+4))
    rw [show (C+3)+1+3*m = C+1+3*(m+1) from by ring,
        show (d+4)+4*m = d+4*(m+1) from by ring]; finish

/-- Phase D: drain register `c` into `b` using rule R4. -/
theorem c_to_b : ∀ C b d, (⟨0, b, C, d, 0⟩ : Q) [fm]⊢* ⟨0, b+C, 0, d, 0⟩ := by
  intro C; induction C with
  | zero => intro b d; exists 0
  | succ C ih =>
    intro b d
    step fm
    apply stepStar_trans (ih (b+1) d)
    rw [show b+1+C = b+(C+1) from by ring]; finish

/-- One canonical step from a `b ≡ 5 (mod 6)` state. -/
theorem transX_gen (k d0 : ℕ) :
    (⟨0, 6*k+5, 0, d0+(2*k+2), 0⟩ : Q) [fm]⊢⁺ ⟨0, 6*k+7, 0, d0+(8*k+9), 0⟩ := by
  have p1 : (⟨0, 6*k+5, 0, d0+(2*k+2), 0⟩ : Q) [fm]⊢* ⟨0, 2, 0, d0+1, 2*k+1⟩ := by
    have h := r5r1r1_chain (2*k+1) 2 (d0+1) 0
    rw [show 2+3*(2*k+1) = 6*k+5 from by ring,
        show (d0+1)+(2*k+1) = d0+(2*k+2) from by ring, Nat.zero_add] at h
    exact h
  have p2 : (⟨0, 2, 0, d0+1, 2*k+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 1, d0+1, 2*k+2⟩ := by
    step fm; step fm; step fm; finish
  have p3 : (⟨0, 0, 1, d0+1, 2*k+2⟩ : Q) [fm]⊢* ⟨0, 0, 6*k+7, d0+(8*k+9), 0⟩ := by
    have h := block_chain (2*k+2) 0 (d0+1)
    rw [show 0+1+3*(2*k+2) = 6*k+7 from by ring,
        show (d0+1)+4*(2*k+2) = d0+(8*k+9) from by ring] at h
    exact h
  have p4 : (⟨0, 0, 6*k+7, d0+(8*k+9), 0⟩ : Q) [fm]⊢* ⟨0, 6*k+7, 0, d0+(8*k+9), 0⟩ := by
    have h := c_to_b (6*k+7) 0 (d0+(8*k+9))
    rw [Nat.zero_add] at h; exact h
  exact stepStar_stepPlus_stepPlus p1 (stepPlus_stepStar_stepPlus p2 (stepStar_trans p3 p4))

/-- One canonical step from a `b ≡ 1 (mod 6)` state. -/
theorem transY_gen (k d0 : ℕ) :
    (⟨0, 6*k+7, 0, d0+(2*k+3), 0⟩ : Q) [fm]⊢⁺ ⟨0, 6*k+11, 0, d0+(8*k+14), 0⟩ := by
  have p1 : (⟨0, 6*k+7, 0, d0+(2*k+3), 0⟩ : Q) [fm]⊢* ⟨0, 1, 0, d0+1, 2*k+2⟩ := by
    have h := r5r1r1_chain (2*k+2) 1 (d0+1) 0
    rw [show 1+3*(2*k+2) = 6*k+7 from by ring,
        show (d0+1)+(2*k+2) = d0+(2*k+3) from by ring, Nat.zero_add] at h
    exact h
  have p2 : (⟨0, 1, 0, d0+1, 2*k+2⟩ : Q) [fm]⊢⁺ ⟨0, 0, 2, d0+2, 2*k+3⟩ := by
    step fm; step fm; step fm; finish
  have p3 : (⟨0, 0, 2, d0+2, 2*k+3⟩ : Q) [fm]⊢* ⟨0, 0, 6*k+11, d0+(8*k+14), 0⟩ := by
    have h := block_chain (2*k+3) 1 (d0+2)
    rw [show 1+1+3*(2*k+3) = 6*k+11 from by ring,
        show (d0+2)+4*(2*k+3) = d0+(8*k+14) from by ring] at h
    exact h
  have p4 : (⟨0, 0, 6*k+11, d0+(8*k+14), 0⟩ : Q) [fm]⊢* ⟨0, 6*k+11, 0, d0+(8*k+14), 0⟩ := by
    have h := c_to_b (6*k+11) 0 (d0+(8*k+14))
    rw [Nat.zero_add] at h; exact h
  exact stepStar_stepPlus_stepPlus p1 (stepPlus_stepStar_stepPlus p2 (stepStar_trans p3 p4))

/-- Two canonical steps map the canonical family to itself. -/
theorem main_trans (m : ℕ) :
    (⟨0, 6*m+5, 0, 6*(m+1)*(m+1), 0⟩ : Q) [fm]⊢⁺
    ⟨0, 6*m+11, 0, 6*(m+2)*(m+2), 0⟩ := by
  have hX := transX_gen m (6*m*m+10*m+4)
  have hY := transY_gen m (6*m*m+16*m+10)
  rw [show (6*m*m+10*m+4)+(2*m+2) = 6*(m+1)*(m+1) from by ring,
      show (6*m*m+10*m+4)+(8*m+9) = 6*m*m+18*m+13 from by ring] at hX
  rw [show (6*m*m+16*m+10)+(2*m+3) = 6*m*m+18*m+13 from by ring,
      show (6*m*m+16*m+10)+(8*m+14) = 6*(m+2)*(m+2) from by ring] at hY
  exact stepPlus_trans hX hY

theorem nonhalt : ¬halts fm c₀ := by
  have key : ¬halts fm (⟨0, 5, 0, 6, 0⟩ : Q) := by
    apply progress_nonhalt_simple (fm := fm) (A := ℕ)
      (fun m ↦ ⟨0, 6*m+5, 0, 6*(m+1)*(m+1), 0⟩) 0
    intro m
    refine ⟨m+1, ?_⟩
    show (⟨0, 6*m+5, 0, 6*(m+1)*(m+1), 0⟩ : Q) [fm]⊢⁺
      ⟨0, 6*(m+1)+5, 0, 6*((m+1)+1)*((m+1)+1), 0⟩
    rw [show 6*(m+1)+5 = 6*m+11 from by ring,
        show 6*((m+1)+1)*((m+1)+1) = 6*(m+2)*(m+2) from by ring]
    exact main_trans m
  exact stepStar_not_halts_not_halts (c₂ := ⟨0, 5, 0, 6, 0⟩) (by execute fm 15) key

end Sz23_694_unofficial_95
