import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #91: [1/6, 25/3, 9/35, 44/5, 7/11, 5/2]

Vector representation:
```
-1 -1  0  0  0
 0 -1  2  0  0
 0  2 -1 -1  0
 2  0 -1  0  1
 0  0  0  1 -1
-1  0  1  0  0
```

This Fractran program doesn't halt.

The reachable orbit passes through canonical states `(0,0,c,0,0)` whose `c`
register is never divisible by 3.  A state with `c ≡ 1 (mod 3)` advances to
`c+1`, and a state with `c ≡ 2 (mod 3)` advances to `c+2`; composing these two
canonical steps maps `(0,0,3m+1,0,0)` to `(0,0,3(m+1)+1,0,0)`, so the machine
runs forever.  (States with `c ≡ 0 (mod 3)` do halt, but they are never
reached.)

Author: Claude Opus 4.8
Tokens used: 113891
-/

namespace Sz23_694_unofficial_91

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c+2, d, e⟩
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+2, b, c, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | _ => none

/-- Rule R4 fires even when the `a` register is symbolic. -/
theorem R4_step (a c e : ℕ) : (⟨a, 0, c+1, 0, e⟩ : Q) [fm]⊢ ⟨a+2, 0, c, 0, e+1⟩ := by
  rcases a with _ | a <;> rfl

/-- Rule R5 fires even when the `a` register is symbolic. -/
theorem R5_step (a d e : ℕ) : (⟨a, 0, 0, d, e+1⟩ : Q) [fm]⊢ ⟨a, 0, 0, d+1, e⟩ := by
  rcases a with _ | a <;> rfl

/-- Phase 1: rule R4 empties `c` into `a` (doubled) and `e`. -/
theorem r4_chain : ∀ n a e, (⟨a, 0, n, 0, e⟩ : Q) [fm]⊢* ⟨a+2*n, 0, 0, 0, e+n⟩ := by
  intro n; induction' n with n ih <;> intro a e
  · finish
  · apply stepStar_trans (step_stepStar (R4_step a n e))
    rw [show a+2*(n+1) = a+2+2*n from by ring, show e+(n+1) = e+1+n from by ring]
    exact ih (a+2) (e+1)

/-- Phase 2: rule R5 empties `e` into `d`. -/
theorem r5_chain : ∀ n a d, (⟨a, 0, 0, d, n⟩ : Q) [fm]⊢* ⟨a, 0, 0, d+n, 0⟩ := by
  intro n; induction' n with n ih <;> intro a d
  · finish
  · apply stepStar_trans (step_stepStar (R5_step a d n))
    rw [show d+(n+1) = d+1+n from by ring]
    exact ih a (d+1)

/-- Phase 3 (main drain): each round `R6,R3,R1,R1` removes 3 from `a` and 1 from `d`. -/
theorem r6r3r1r1_chain : ∀ k a d, (⟨a+3*k, 0, 0, d+k, 0⟩ : Q) [fm]⊢* ⟨a, 0, 0, d, 0⟩ := by
  intro k; induction' k with k ih <;> intro a d
  · finish
  · rw [show a+3*(k+1) = a+3*k+3 from by ring, show d+(k+1) = d+k+1 from by ring]
    step fm; step fm; step fm; step fm
    exact ih a d

/-- Tail drain: with `a = b = 0`, each round `R3,R2,R2` adds 3 to `c` and removes 1 from `d`. -/
theorem tail_chain : ∀ D C, (⟨0, 0, C+1, D, 0⟩ : Q) [fm]⊢* ⟨0, 0, C+1+3*D, 0, 0⟩ := by
  intro D; induction' D with D ih <;> intro C
  · finish
  · step fm; step fm; step fm
    rw [show C+1+3*(D+1) = C+3+1+3*D from by ring]
    exact ih (C+3)

/-- End of the main drain when `a` bottoms out at 2. -/
theorem ending_a2 (D : ℕ) : (⟨2, 0, 0, D+1, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 2, D, 0⟩ := by
  step fm; step fm; step fm; step fm; finish

/-- End of the main drain when `a` bottoms out at 1. -/
theorem ending_a1 (D : ℕ) : (⟨1, 0, 0, D, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 1, D, 0⟩ := by
  step fm; finish

/-- One canonical step from `c ≡ 1 (mod 3)`: `(0,0,3m+1,0,0) ⊢⁺ (0,0,3m+2,0,0)`. -/
theorem T1 (m : ℕ) : (⟨0, 0, 3*m+1, 0, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 3*m+2, 0, 0⟩ := by
  have p1 : (⟨0, 0, 3*m+1, 0, 0⟩ : Q) [fm]⊢* ⟨6*m+2, 0, 0, 0, 3*m+1⟩ := by
    have h := r4_chain (3*m+1) 0 0
    rw [show 0+2*(3*m+1) = 6*m+2 from by ring, show 0+(3*m+1) = 3*m+1 from by ring] at h
    exact h
  have p2 : (⟨6*m+2, 0, 0, 0, 3*m+1⟩ : Q) [fm]⊢* ⟨6*m+2, 0, 0, 3*m+1, 0⟩ := by
    have h := r5_chain (3*m+1) (6*m+2) 0
    rw [show 0+(3*m+1) = 3*m+1 from by ring] at h
    exact h
  have p3 : (⟨6*m+2, 0, 0, 3*m+1, 0⟩ : Q) [fm]⊢* ⟨2, 0, 0, m+1, 0⟩ := by
    have h := r6r3r1r1_chain (2*m) 2 (m+1)
    rw [show 2+3*(2*m) = 6*m+2 from by ring, show (m+1)+2*m = 3*m+1 from by ring] at h
    exact h
  have p5 : (⟨0, 0, 2, m, 0⟩ : Q) [fm]⊢* ⟨0, 0, 3*m+2, 0, 0⟩ := by
    have h := tail_chain m 1
    rw [show (1:ℕ)+1+3*m = 3*m+2 from by ring] at h
    exact h
  exact stepStar_stepPlus_stepPlus (stepStar_trans p1 (stepStar_trans p2 p3))
    (stepPlus_stepStar_stepPlus (ending_a2 m) p5)

/-- One canonical step from `c ≡ 2 (mod 3)`: `(0,0,3m+2,0,0) ⊢⁺ (0,0,3m+4,0,0)`. -/
theorem T2 (m : ℕ) : (⟨0, 0, 3*m+2, 0, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 3*m+4, 0, 0⟩ := by
  have p1 : (⟨0, 0, 3*m+2, 0, 0⟩ : Q) [fm]⊢* ⟨6*m+4, 0, 0, 0, 3*m+2⟩ := by
    have h := r4_chain (3*m+2) 0 0
    rw [show 0+2*(3*m+2) = 6*m+4 from by ring, show 0+(3*m+2) = 3*m+2 from by ring] at h
    exact h
  have p2 : (⟨6*m+4, 0, 0, 0, 3*m+2⟩ : Q) [fm]⊢* ⟨6*m+4, 0, 0, 3*m+2, 0⟩ := by
    have h := r5_chain (3*m+2) (6*m+4) 0
    rw [show 0+(3*m+2) = 3*m+2 from by ring] at h
    exact h
  have p3 : (⟨6*m+4, 0, 0, 3*m+2, 0⟩ : Q) [fm]⊢* ⟨1, 0, 0, m+1, 0⟩ := by
    have h := r6r3r1r1_chain (2*m+1) 1 (m+1)
    rw [show 1+3*(2*m+1) = 6*m+4 from by ring, show (m+1)+(2*m+1) = 3*m+2 from by ring] at h
    exact h
  have p5 : (⟨0, 0, 1, m+1, 0⟩ : Q) [fm]⊢* ⟨0, 0, 3*m+4, 0, 0⟩ := by
    have h := tail_chain (m+1) 0
    rw [show (0:ℕ)+1+3*(m+1) = 3*m+4 from by ring] at h
    exact h
  exact stepStar_stepPlus_stepPlus (stepStar_trans p1 (stepStar_trans p2 p3))
    (stepPlus_stepStar_stepPlus (ending_a1 (m+1)) p5)

/-- Two canonical steps map the canonical family `(0,0,3m+1,0,0)` to itself. -/
theorem main_trans (m : ℕ) :
    (⟨0, 0, 3*m+1, 0, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 3*m+4, 0, 0⟩ :=
  stepPlus_trans (T1 m) (T2 m)

theorem nonhalt : ¬halts fm c₀ := by
  have key : ¬halts fm (⟨0, 0, 1, 0, 0⟩ : Q) := by
    apply progress_nonhalt_simple (fm := fm) (A := ℕ)
      (fun m ↦ ⟨0, 0, 3*m+1, 0, 0⟩) 0
    intro m
    refine ⟨m+1, ?_⟩
    show (⟨0, 0, 3*m+1, 0, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 3*(m+1)+1, 0, 0⟩
    rw [show 3*(m+1)+1 = 3*m+4 from by ring]
    exact main_trans m
  exact stepStar_not_halts_not_halts (c₂ := ⟨0, 0, 1, 0, 0⟩) (by execute fm 1) key

end Sz23_694_unofficial_91
