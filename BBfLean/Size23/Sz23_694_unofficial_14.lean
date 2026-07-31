import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #14: [1/15, 16/3, 3/154, 35/2, 99/5]

Vector representation:
```
 0 -1 -1  0  0
 4 -1  0  0  0
-1  1  0 -1 -1
-1  0  1  1  0
 0  2 -1  0  1
```

This Fractran program doesn't halt.

Author: Claude Opus 4.8
Tokens used: 88922
-/

namespace Sz23_694_unofficial_14

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+4, b, c, d, e⟩
  | ⟨a+1, b, c, d+1, e+1⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+1, d+1, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b+2, c, d, e+1⟩
  | _ => none

/-- Phase 3: drain register `a` via R4, adding to both `c` and `d`. -/
theorem r4_chain : ∀ k c d, (⟨k, 0, c, d, 0⟩ : Q) [fm]⊢* ⟨0, 0, c+k, d+k, 0⟩ := by
  intro k; induction k with
  | zero => intro c d; exists 0
  | succ k ih =>
    intro c d
    step fm
    apply stepStar_trans (ih (c+1) (d+1))
    rw [show c+(k+1) = (c+1)+k from by ring, show d+(k+1) = (d+1)+k from by ring]
    finish

/-- Phase 3 as a strictly-positive transition (used to obtain `⊢⁺`). -/
theorem r4_plus (j c d : ℕ) :
    (⟨j+1, 0, c, d, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, c+(j+1), d+(j+1), 0⟩ := by
  step fm
  apply stepStar_trans (r4_chain j (c+1) (d+1))
  rw [show c+(j+1) = (c+1)+j from by ring, show d+(j+1) = (d+1)+j from by ring]
  finish

/-- Phase 1 rounds: each R5,R1,R1 round moves 3 from `c` into `e`. -/
theorem r5r1r1_chain : ∀ k c d e,
    (⟨0, 0, c+3*k, d, e⟩ : Q) [fm]⊢* ⟨0, 0, c, d, e+k⟩ := by
  intro k; induction k with
  | zero => intro c d e; exists 0
  | succ k ih =>
    intro c d e
    rw [show c+3*(k+1) = (c+3*k)+3 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih c d (e+1))
    rw [show e+(k+1) = (e+1)+k from by ring]
    finish

/-- Phase 1 tail for `c ≡ 1 (mod 3)`: from `c = 1` produce `a = 8`. -/
theorem tail_r1 (d e : ℕ) : (⟨0, 0, 1, d, e⟩ : Q) [fm]⊢* ⟨8, 0, 0, d, e+1⟩ := by
  step fm; step fm; step fm; finish

/-- Phase 1 tail for `c ≡ 2 (mod 3)`: from `c = 2` produce `a = 4`. -/
theorem tail_r2 (d e : ℕ) : (⟨0, 0, 2, d, e⟩ : Q) [fm]⊢* ⟨4, 0, 0, d, e+1⟩ := by
  step fm; step fm; step fm; finish

/-- Phase 2 rounds: each R3,R2 round moves 1 from `e` and `d`, adding 3 to `a`. -/
theorem r3r2_chain : ∀ K a d,
    (⟨a+1, 0, 0, d+K, K⟩ : Q) [fm]⊢* ⟨a+1+3*K, 0, 0, d, 0⟩ := by
  intro K; induction K with
  | zero => intro a d; exists 0
  | succ K ih =>
    intro a d
    rw [show d+(K+1) = (d+K)+1 from by ring]
    step fm; step fm
    apply stepStar_trans (ih (a+3) d)
    rw [show a+1+3*(K+1) = (a+3)+1+3*K from by ring]
    finish

/-- One canonical macro-step from a `c ≡ 1 (mod 3)` state. -/
theorem macroPS (k : ℕ) :
    (⟨0, 0, 15*k+1, 10*k*k+12*k+1, 0⟩ : Q) [fm]⊢⁺
    ⟨0, 0, 15*k+11, 10*k*k+22*k+11, 0⟩ := by
  have h1 : (⟨0, 0, 15*k+1, 10*k*k+12*k+1, 0⟩ : Q) [fm]⊢*
      ⟨0, 0, 1, 10*k*k+12*k+1, 5*k⟩ := by
    have h := r5r1r1_chain (5*k) 1 (10*k*k+12*k+1) 0
    rw [show 1+3*(5*k) = 15*k+1 from by ring, show (0:ℕ)+5*k = 5*k from by ring] at h
    exact h
  have h2 : (⟨0, 0, 1, 10*k*k+12*k+1, 5*k⟩ : Q) [fm]⊢*
      ⟨8, 0, 0, 10*k*k+12*k+1, 5*k+1⟩ := tail_r1 (10*k*k+12*k+1) (5*k)
  have h3 : (⟨8, 0, 0, 10*k*k+12*k+1, 5*k+1⟩ : Q) [fm]⊢*
      ⟨15*k+11, 0, 0, 10*k*k+7*k, 0⟩ := by
    have h := r3r2_chain (5*k+1) 7 (10*k*k+7*k)
    rw [show (10*k*k+7*k)+(5*k+1) = 10*k*k+12*k+1 from by ring,
        show 7+1+3*(5*k+1) = 15*k+11 from by ring] at h
    exact h
  have h4 : (⟨15*k+11, 0, 0, 10*k*k+7*k, 0⟩ : Q) [fm]⊢⁺
      ⟨0, 0, 15*k+11, 10*k*k+22*k+11, 0⟩ := by
    have h := r4_plus (15*k+10) 0 (10*k*k+7*k)
    rw [show (15*k+10)+1 = 15*k+11 from by ring,
        show (0:ℕ)+((15*k+10)+1) = 15*k+11 from by ring,
        show (10*k*k+7*k)+((15*k+10)+1) = 10*k*k+22*k+11 from by ring] at h
    exact h
  exact stepStar_stepPlus_stepPlus (stepStar_trans h1 (stepStar_trans h2 h3)) h4

/-- One canonical macro-step from a `c ≡ 2 (mod 3)` state. -/
theorem macroSP (k : ℕ) :
    (⟨0, 0, 15*k+11, 10*k*k+22*k+11, 0⟩ : Q) [fm]⊢⁺
    ⟨0, 0, 15*k+16, 10*k*k+32*k+23, 0⟩ := by
  have h1 : (⟨0, 0, 15*k+11, 10*k*k+22*k+11, 0⟩ : Q) [fm]⊢*
      ⟨0, 0, 2, 10*k*k+22*k+11, 5*k+3⟩ := by
    have h := r5r1r1_chain (5*k+3) 2 (10*k*k+22*k+11) 0
    rw [show 2+3*(5*k+3) = 15*k+11 from by ring, show (0:ℕ)+(5*k+3) = 5*k+3 from by ring] at h
    exact h
  have h2 : (⟨0, 0, 2, 10*k*k+22*k+11, 5*k+3⟩ : Q) [fm]⊢*
      ⟨4, 0, 0, 10*k*k+22*k+11, 5*k+4⟩ := tail_r2 (10*k*k+22*k+11) (5*k+3)
  have h3 : (⟨4, 0, 0, 10*k*k+22*k+11, 5*k+4⟩ : Q) [fm]⊢*
      ⟨15*k+16, 0, 0, 10*k*k+17*k+7, 0⟩ := by
    have h := r3r2_chain (5*k+4) 3 (10*k*k+17*k+7)
    rw [show (10*k*k+17*k+7)+(5*k+4) = 10*k*k+22*k+11 from by ring,
        show 3+1+3*(5*k+4) = 15*k+16 from by ring] at h
    exact h
  have h4 : (⟨15*k+16, 0, 0, 10*k*k+17*k+7, 0⟩ : Q) [fm]⊢⁺
      ⟨0, 0, 15*k+16, 10*k*k+32*k+23, 0⟩ := by
    have h := r4_plus (15*k+15) 0 (10*k*k+17*k+7)
    rw [show (15*k+15)+1 = 15*k+16 from by ring,
        show (0:ℕ)+((15*k+15)+1) = 15*k+16 from by ring,
        show (10*k*k+17*k+7)+((15*k+15)+1) = 10*k*k+32*k+23 from by ring] at h
    exact h
  exact stepStar_stepPlus_stepPlus (stepStar_trans h1 (stepStar_trans h2 h3)) h4

/-- Two canonical macro-steps map the canonical family to itself. -/
theorem main_trans (k : ℕ) :
    (⟨0, 0, 15*k+1, 10*k*k+12*k+1, 0⟩ : Q) [fm]⊢⁺
    ⟨0, 0, 15*k+16, 10*k*k+32*k+23, 0⟩ :=
  stepPlus_trans (macroPS k) (macroSP k)

theorem nonhalt : ¬halts fm c₀ := by
  have key : ¬halts fm (⟨0, 0, 1, 1, 0⟩ : Q) := by
    apply progress_nonhalt_simple (fm := fm) (A := ℕ)
      (fun k ↦ ⟨0, 0, 15*k+1, 10*k*k+12*k+1, 0⟩) 0
    intro k
    refine ⟨k+1, ?_⟩
    show (⟨0, 0, 15*k+1, 10*k*k+12*k+1, 0⟩ : Q) [fm]⊢⁺
      ⟨0, 0, 15*(k+1)+1, 10*(k+1)*(k+1)+12*(k+1)+1, 0⟩
    rw [show 15*(k+1)+1 = 15*k+16 from by ring,
        show 10*(k+1)*(k+1)+12*(k+1)+1 = 10*k*k+32*k+23 from by ring]
    exact main_trans k
  exact stepStar_not_halts_not_halts (c₂ := ⟨0, 0, 1, 1, 0⟩) (by execute fm 1) key

end Sz23_694_unofficial_14
