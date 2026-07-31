import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #99: [1/6, 35/2, 4/55, 3/5, 73205/21]

Vector representation:
```
-1 -1  0  0  0
-1  0  1  1  0
 2  0 -1  0 -1
 0  1 -1  0  0
 0 -1  1 -1  4
```

This Fractran program doesn't halt.

Author: Claude Opus 4.8
Tokens used: 107377
-/

namespace Sz23_694_unofficial_99

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+1, d+1, e⟩
  | ⟨a, b, c+1, d, e+1⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a, b+1, c, d+1, e⟩ => some ⟨a, b, c+1, d, e+4⟩
  | _ => none

/-- Drain phase: each unit (R5,R3,R1,R1) moves 3 from `b`, 1 from `d`, and adds 3 to `e`. -/
theorem drain_chain : ∀ k b d e,
    (⟨0, b+3*k, 0, d+k, e⟩ : Q) [fm]⊢* ⟨0, b, 0, d, e+3*k⟩ := by
  intro k; induction k with
  | zero => intro b d e; exists 0
  | succ k ih =>
    intro b d e
    rw [show b+3*(k+1) = b+3*k+3 from by ring, show d+(k+1) = d+k+1 from by ring]
    step fm; step fm; step fm; step fm
    apply stepStar_trans (ih b d (e+3))
    rw [show e+3+3*k = e+3*(k+1) from by ring]; finish

/-- Terminal drain from `b = 2`: R5,R3,R1,R2 then a climb-start appears. -/
theorem terminalA (d e : ℕ) : (⟨0, 2, 0, d+1, e⟩ : Q) [fm]⊢⁺ ⟨0, 0, 1, d+1, e+3⟩ := by
  step fm; step fm; step fm; step fm; finish

/-- Terminal drain from `b = 1`: a single R5 releases a climb-start. -/
theorem terminalB (d e : ℕ) : (⟨0, 1, 0, d+1, e⟩ : Q) [fm]⊢⁺ ⟨0, 0, 1, d, e+4⟩ := by
  step fm; finish

/-- Climb phase: each round (R3,R2,R2) moves 1 from `e`, adds 1 to `c` and 2 to `d`. -/
theorem climb_chain : ∀ k c d e,
    (⟨0, 0, c+1, d, e+k⟩ : Q) [fm]⊢* ⟨0, 0, c+1+k, d+2*k, e⟩ := by
  intro k; induction k with
  | zero => intro c d e; exists 0
  | succ k ih =>
    intro c d e
    rw [show e+(k+1) = e+k+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (c+1) (d+2) e)
    rw [show c+1+1+k = c+1+(k+1) from by ring, show d+2+2*k = d+2*(k+1) from by ring]; finish

/-- Buildup phase: R4 converts `c` into `b`. -/
theorem buildup_chain : ∀ k b c d,
    (⟨0, b, c+k, d, 0⟩ : Q) [fm]⊢* ⟨0, b+k, c, d, 0⟩ := by
  intro k; induction k with
  | zero => intro b c d; exists 0
  | succ k ih =>
    intro b c d
    rw [show c+(k+1) = c+k+1 from by ring]
    step fm
    apply stepStar_trans (ih (b+1) c d)
    rw [show b+1+k = b+(k+1) from by ring]; finish

/-- One canonical step from a `b ≡ 2 (mod 3)` top. -/
theorem macroA (m d : ℕ) :
    (⟨0, 3*m+2, 0, d+m+1, 0⟩ : Q) [fm]⊢⁺ ⟨0, 3*m+4, 0, d+6*m+7, 0⟩ := by
  have p1 : (⟨0, 3*m+2, 0, d+m+1, 0⟩ : Q) [fm]⊢* ⟨0, 2, 0, d+1, 3*m⟩ := by
    have h := drain_chain m 2 (d+1) 0
    rw [show 2+3*m = 3*m+2 from by ring, show d+1+m = d+m+1 from by ring, Nat.zero_add] at h
    exact h
  have p2 := terminalA d (3*m)
  have p3 : (⟨0, 0, 1, d+1, 3*m+3⟩ : Q) [fm]⊢* ⟨0, 0, 3*m+4, d+6*m+7, 0⟩ := by
    have h := climb_chain (3*m+3) 0 (d+1) 0
    simp only [Nat.zero_add] at h
    rw [show 1+(3*m+3) = 3*m+4 from by ring, show d+1+2*(3*m+3) = d+6*m+7 from by ring] at h
    exact h
  have p4 : (⟨0, 0, 3*m+4, d+6*m+7, 0⟩ : Q) [fm]⊢* ⟨0, 3*m+4, 0, d+6*m+7, 0⟩ := by
    have h := buildup_chain (3*m+4) 0 0 (d+6*m+7)
    simp only [Nat.zero_add] at h
    exact h
  exact stepStar_stepPlus_stepPlus p1 (stepPlus_stepStar_stepPlus p2 (stepStar_trans p3 p4))

/-- One canonical step from a `b ≡ 1 (mod 3)` top. -/
theorem macroB (m d : ℕ) :
    (⟨0, 3*m+1, 0, d+m+1, 0⟩ : Q) [fm]⊢⁺ ⟨0, 3*m+5, 0, d+6*m+8, 0⟩ := by
  have p1 : (⟨0, 3*m+1, 0, d+m+1, 0⟩ : Q) [fm]⊢* ⟨0, 1, 0, d+1, 3*m⟩ := by
    have h := drain_chain m 1 (d+1) 0
    rw [show 1+3*m = 3*m+1 from by ring, show d+1+m = d+m+1 from by ring, Nat.zero_add] at h
    exact h
  have p2 := terminalB d (3*m)
  have p3 : (⟨0, 0, 1, d, 3*m+4⟩ : Q) [fm]⊢* ⟨0, 0, 3*m+5, d+6*m+8, 0⟩ := by
    have h := climb_chain (3*m+4) 0 d 0
    simp only [Nat.zero_add] at h
    rw [show 1+(3*m+4) = 3*m+5 from by ring, show d+2*(3*m+4) = d+6*m+8 from by ring] at h
    exact h
  have p4 : (⟨0, 0, 3*m+5, d+6*m+8, 0⟩ : Q) [fm]⊢* ⟨0, 3*m+5, 0, d+6*m+8, 0⟩ := by
    have h := buildup_chain (3*m+5) 0 0 (d+6*m+8)
    simp only [Nat.zero_add] at h
    exact h
  exact stepStar_stepPlus_stepPlus p1 (stepPlus_stepStar_stepPlus p2 (stepStar_trans p3 p4))

/-- Two canonical steps map the canonical family to itself. -/
theorem main_trans (k : ℕ) :
    (⟨0, 6*k+5, 0, 10*k*k+18*k+8, 0⟩ : Q) [fm]⊢⁺
    ⟨0, 6*k+11, 0, 10*k*k+38*k+36, 0⟩ := by
  have hA := macroA (2*k+1) (10*k*k+16*k+6)
  have hB := macroB (2*k+2) (10*k*k+26*k+16)
  rw [show 3*(2*k+1)+2 = 6*k+5 from by ring,
      show 10*k*k+16*k+6+(2*k+1)+1 = 10*k*k+18*k+8 from by ring,
      show 3*(2*k+1)+4 = 6*k+7 from by ring,
      show 10*k*k+16*k+6+6*(2*k+1)+7 = 10*k*k+28*k+19 from by ring] at hA
  rw [show 3*(2*k+2)+1 = 6*k+7 from by ring,
      show 10*k*k+26*k+16+(2*k+2)+1 = 10*k*k+28*k+19 from by ring,
      show 3*(2*k+2)+5 = 6*k+11 from by ring,
      show 10*k*k+26*k+16+6*(2*k+2)+8 = 10*k*k+38*k+36 from by ring] at hB
  exact stepPlus_trans hA hB

theorem nonhalt : ¬halts fm c₀ := by
  have key : ¬halts fm (⟨0, 5, 0, 8, 0⟩ : Q) := by
    apply progress_nonhalt_simple (fm := fm) (A := ℕ)
      (fun k ↦ ⟨0, 6*k+5, 0, 10*k*k+18*k+8, 0⟩) 0
    intro k
    refine ⟨k+1, ?_⟩
    show (⟨0, 6*k+5, 0, 10*k*k+18*k+8, 0⟩ : Q) [fm]⊢⁺
      ⟨0, 6*(k+1)+5, 0, 10*(k+1)*(k+1)+18*(k+1)+8, 0⟩
    rw [show 6*(k+1)+5 = 6*k+11 from by ring,
        show 10*(k+1)*(k+1)+18*(k+1)+8 = 10*k*k+38*k+36 from by ring]
    exact main_trans k
  exact stepStar_not_halts_not_halts (c₂ := ⟨0, 5, 0, 8, 0⟩) (by execute fm 20) key

end Sz23_694_unofficial_99
