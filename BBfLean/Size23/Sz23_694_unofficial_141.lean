import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #141: [11/105, 4/3, 225/22, 7/2, 33/7]

Vector representation:
```
 0 -1 -1 -1  1
 2 -1  0  0  0
-1  2  2  0 -1
-1  0  0  1  0
 0  1  0 -1  1
```

This Fractran program doesn't halt.

The orbit settles into a two-phase cycle over the canonical family
`(2m+1, 0, m+g, 0, 0)`. From such a state the machine first flushes `a` into `d`
(rule R4, `a` times), then drains `c` and `d` together while pumping `e`
(alternating R5/R1), and finally rebuilds `a` and `c` from `e` (rounds of
R3/R2/R2). The net effect is the clean affine odometer `a ↦ 3a+2`,
`c ↦ c + (3a+1)/2`, which in `(m, g)` coordinates (`c = m+g`) becomes
`m ↦ 3m+2`, `g ↦ m+g`. This family is closed under a single macro-step, so the
machine never halts.

Author: Claude Opus 4.8
Tokens used: 143928
-/

namespace Sz23_694_unofficial_141

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d+1, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d, e+1⟩ => some ⟨a, b+2, c+2, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+1, c, d, e+1⟩
  | _ => none

/-- Canonical family, parameterized by `(m, g)` with `c`-register `= m + g`. -/
def C_fn : ℕ × ℕ → Q := fun p ↦ ⟨2*p.1+1, 0, p.1+p.2, 0, 0⟩
def nextp : ℕ × ℕ → ℕ × ℕ := fun p ↦ (3*p.1+2, p.1+p.2)

/-- Phase 1: flush `a` into `d` via repeated R4. -/
theorem phase1 : ∀ a c d, (⟨a, 0, c, d, 0⟩ : Q) [fm]⊢* ⟨0, 0, c, a+d, 0⟩ := by
  intro a
  induction' a with a ih <;> intro c d
  · rw [Nat.zero_add]; finish
  · refine stepStar_trans
      (step_stepStar (show (⟨a+1, 0, c, d, 0⟩ : Q) [fm]⊢ ⟨a, 0, c, d+1, 0⟩ from rfl)) ?_
    rw [show a+1+d = a+(d+1) from by ring]
    exact ih c (d+1)

/-- Phase 1 as a `⊢⁺` (at least one step since `a ≥ 1`). -/
theorem phase1plus (a c : ℕ) : (⟨a+1, 0, c, 0, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, c, a+1, 0⟩ := by
  exact step_stepStar_stepPlus
    (show (⟨a+1, 0, c, 0, 0⟩ : Q) [fm]⊢ ⟨a, 0, c, 1, 0⟩ from rfl) (phase1 a c 1)

/-- Phase 2: drain `c` and `d` together (R5/R1), `k` rounds. -/
theorem phase2core : ∀ k C D E,
    (⟨0, 0, C+k, D+2*k, E⟩ : Q) [fm]⊢* ⟨0, 0, C, D, E+2*k⟩ := by
  intro k
  induction' k with k ih <;> intro C D E
  · finish
  · rw [show C+(k+1) = (C+k)+1 from by ring,
        show D+2*(k+1) = (D+2*k+1)+1 from by ring,
        show E+2*(k+1) = (E+1+1)+2*k from by ring]
    have s1 : (⟨0, 0, (C+k)+1, (D+2*k+1)+1, E⟩ : Q) [fm]⊢ ⟨0, 1, (C+k)+1, D+2*k+1, E+1⟩ := by
      cases E <;> rfl
    have s2 : (⟨0, 1, (C+k)+1, D+2*k+1, E+1⟩ : Q) [fm]⊢ ⟨0, 0, C+k, D+2*k, E+1+1⟩ := rfl
    exact stepStar_trans (step_stepStar s1)
      (stepStar_trans (step_stepStar s2) (ih C D (E+1+1)))

/-- Phase 3: rebuild `a` and `c` from `e` (rounds of R3/R2/R2). -/
theorem phase3 : ∀ E A C,
    (⟨A+1, 0, C, 0, E⟩ : Q) [fm]⊢* ⟨A+1+3*E, 0, C+2*E, 0, 0⟩ := by
  intro E
  induction' E with E ih <;> intro A C
  · finish
  · rw [show A+1+3*(E+1) = (A+3)+1+3*E from by ring,
        show C+2*(E+1) = (C+2)+2*E from by ring]
    have s1 : (⟨A+1, 0, C, 0, E+1⟩ : Q) [fm]⊢ ⟨A, 2, C+2, 0, E⟩ := rfl
    have s2 : (⟨A, 2, C+2, 0, E⟩ : Q) [fm]⊢ ⟨A+2, 1, C+2, 0, E⟩ := by
      rcases A with _ | A <;> rfl
    have s3 : (⟨A+2, 1, C+2, 0, E⟩ : Q) [fm]⊢ ⟨A+2+2, 0, C+2, 0, E⟩ := rfl
    exact stepStar_trans (step_stepStar s1)
      (stepStar_trans (step_stepStar s2)
        (stepStar_trans (step_stepStar s3) (ih (A+3) (C+2))))

/-- The canonical macro-step: `C_fn (m,g) ⊢⁺ C_fn (nextp (m,g))`. -/
theorem macroStep (m g : ℕ) : (C_fn (m, g)) [fm]⊢⁺ C_fn (nextp (m, g)) := by
  show (⟨2*m+1, 0, m+g, 0, 0⟩ : Q) [fm]⊢⁺ ⟨2*(3*m+2)+1, 0, (3*m+2)+(m+g), 0, 0⟩
  have h1 : (⟨2*m+1, 0, m+g, 0, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, m+g, 2*m+1, 0⟩ := phase1plus (2*m) (m+g)
  have h2 : (⟨0, 0, m+g, 2*m+1, 0⟩ : Q) [fm]⊢* ⟨0, 0, g, 1, 2*m⟩ := by
    have t := phase2core m g 1 0
    rw [Nat.add_comm g m, show 1+2*m = 2*m+1 from by ring, Nat.zero_add] at t
    exact t
  have h3 : (⟨0, 0, g, 1, 2*m⟩ : Q) [fm]⊢* ⟨2, 0, g, 0, 2*m+1⟩ := by
    have s1 : (⟨0, 0, g, 1, 2*m⟩ : Q) [fm]⊢ ⟨0, 1, g, 0, 2*m+1⟩ := by cases (2*m) <;> rfl
    have s2 : (⟨0, 1, g, 0, 2*m+1⟩ : Q) [fm]⊢ ⟨2, 0, g, 0, 2*m+1⟩ := by
      rcases g with _ | g <;> rfl
    exact stepStar_trans (step_stepStar s1) (step_stepStar s2)
  have h4 : (⟨2, 0, g, 0, 2*m+1⟩ : Q) [fm]⊢* ⟨2*(3*m+2)+1, 0, (3*m+2)+(m+g), 0, 0⟩ := by
    have t := phase3 (2*m+1) 1 g
    rw [show (1:ℕ)+1+3*(2*m+1) = 2*(3*m+2)+1 from by ring,
        show g+2*(2*m+1) = (3*m+2)+(m+g) from by ring,
        show (1:ℕ)+1 = 2 from by ring] at t
    exact t
  exact stepPlus_stepStar_stepPlus h1 (stepStar_trans h2 (stepStar_trans h3 h4))

theorem nonhalt : ¬halts fm c₀ := by
  have h : ∀ p : ℕ × ℕ, ∃ p', (C_fn p) [fm]⊢⁺ C_fn p' := by
    rintro ⟨m, g⟩; exact ⟨nextp (m, g), macroStep m g⟩
  exact progress_nonhalt_simple C_fn (0, 0) h

end Sz23_694_unofficial_141
