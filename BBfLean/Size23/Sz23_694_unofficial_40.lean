import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #40: [1/15, 9/77, 49/3, 10/7, 55/2, 7/5]

Vector representation:
```
 0 -1 -1  0  0
 0  2  0 -1 -1
 0 -1  0  2  0
 1  0  1 -1  0
-1  0  1  0  1
 0  0 -1  1  0
```

This Fractran program doesn't halt.

Author: Claude Opus 4.8
Tokens used: 125805
-/

namespace Sz23_694_unofficial_40

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b, c, d+1, e+1⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d+2, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a+1, b, c+1, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+1, d, e+1⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | _ => none

-- Phase 1 (rise): R4 repeated moves d into a and c.
theorem rise : ∀ D, ∀ a c, (⟨a, 0, c, D, 0⟩ : Q) [fm]⊢* ⟨a + D, 0, c + D, 0, 0⟩ := by
  intro D; induction' D with D ih <;> intro a c
  · ring_nf; finish
  · step fm
    apply stepStar_trans (ih (a + 1) (c + 1))
    ring_nf; finish

-- Phase 2 (drain a): R5 repeated moves a into c and e.
theorem drain5 : ∀ a, ∀ c e, (⟨a, 0, c, 0, e⟩ : Q) [fm]⊢* ⟨0, 0, c + a, 0, e + a⟩ := by
  intro a; induction' a with a ih <;> intro c e
  · ring_nf; finish
  · step fm
    apply stepStar_trans (ih (c + 1) (e + 1))
    ring_nf; finish

-- One round of the coupled drain (R6, R2, R1, R1): c -= 3, e -= 1.
theorem round : ∀ C E, (⟨0, 0, C + 3, 0, E + 1⟩ : Q) [fm]⊢* ⟨0, 0, C, 0, E⟩ := by
  intro C E
  step fm; step fm; step fm; step fm; finish

-- k rounds of the coupled drain.
theorem rounds : ∀ k, ∀ C E, (⟨0, 0, C + 3 * k, 0, E + k⟩ : Q) [fm]⊢* ⟨0, 0, C, 0, E⟩ := by
  intro k; induction' k with k ih <;> intro C E
  · ring_nf; finish
  · rw [show C + 3 * (k + 1) = (C + 3 * k) + 3 from by ring,
        show E + (k + 1) = (E + k) + 1 from by ring]
    apply stepStar_trans (round (C + 3 * k) (E + k))
    exact ih C E

-- Pure R3 chain when e = 0: drains b into d.
theorem e_zero : ∀ b, ∀ d, (⟨0, b, 0, d, 0⟩ : Q) [fm]⊢* ⟨0, 0, 0, d + 2 * b, 0⟩ := by
  intro b; induction' b with b ih <;> intro d
  · ring_nf; finish
  · step fm
    apply stepStar_trans (ih (d + 2))
    ring_nf; finish

-- The b/d/e drain: the quantity d + 2b + 3e is invariant and ends up in d.
theorem bde : ∀ e, ∀ b d, (b ≥ 1 ∨ d ≥ 1) →
    (⟨0, b, 0, d, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, d + 2 * b + 3 * e, 0⟩ := by
  intro e
  induction' e with e ih
  · intro b d _
    simpa using e_zero b d
  · intro b d h
    rcases d with _ | d'
    · rcases b with _ | b'
      · exfalso; omega
      · step fm; step fm
        apply stepStar_trans (ih (b' + 2) 1 (Or.inl (by omega)))
        ring_nf; finish
    · step fm
      apply stepStar_trans (ih (b + 2) d' (Or.inl (by omega)))
      ring_nf; finish

-- Macro A: canonical d = 3k+1 advances to d = 3k+2.
theorem macroA (k : ℕ) : (⟨0, 0, 0, 3 * k + 1, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 3 * k + 2, 0⟩ := by
  apply step_stepStar_stepPlus (c₂ := ⟨1, 0, 1, 3 * k, 0⟩)
  · show fm ⟨0, 0, 0, 3 * k + 1, 0⟩ = some ⟨1, 0, 1, 3 * k, 0⟩; simp [fm]
  apply stepStar_trans (c₂ := ⟨3 * k + 1, 0, 3 * k + 1, 0, 0⟩)
  · have h := rise (3 * k) 1 1
    rw [show (1 : ℕ) + 3 * k = 3 * k + 1 from by ring] at h; exact h
  apply stepStar_trans (c₂ := ⟨0, 0, 6 * k + 2, 0, 3 * k + 1⟩)
  · have h := drain5 (3 * k + 1) (3 * k + 1) 0
    rw [show (3 * k + 1) + (3 * k + 1) = 6 * k + 2 from by ring,
        show (0 : ℕ) + (3 * k + 1) = 3 * k + 1 from by ring] at h
    exact h
  apply stepStar_trans (c₂ := ⟨0, 0, 2, 0, k + 1⟩)
  · have h := rounds (2 * k) 2 (k + 1)
    rw [show 2 + 3 * (2 * k) = 6 * k + 2 from by ring,
        show (k + 1) + 2 * k = 3 * k + 1 from by ring] at h
    exact h
  apply stepStar_trans (c₂ := ⟨0, 1, 0, 0, k⟩)
  · step fm; step fm; step fm; finish
  · have h := bde k 1 0 (Or.inl (by omega))
    rw [show 0 + 2 * 1 + 3 * k = 3 * k + 2 from by ring] at h; exact h

-- Macro B: canonical d = 3k+2 advances to d = 3k+4.
theorem macroB (k : ℕ) : (⟨0, 0, 0, 3 * k + 2, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 3 * k + 4, 0⟩ := by
  apply step_stepStar_stepPlus (c₂ := ⟨1, 0, 1, 3 * k + 1, 0⟩)
  · show fm ⟨0, 0, 0, 3 * k + 2, 0⟩ = some ⟨1, 0, 1, 3 * k + 1, 0⟩; simp [fm]
  apply stepStar_trans (c₂ := ⟨3 * k + 2, 0, 3 * k + 2, 0, 0⟩)
  · have h := rise (3 * k + 1) 1 1
    rw [show (1 : ℕ) + (3 * k + 1) = 3 * k + 2 from by ring] at h; exact h
  apply stepStar_trans (c₂ := ⟨0, 0, 6 * k + 4, 0, 3 * k + 2⟩)
  · have h := drain5 (3 * k + 2) (3 * k + 2) 0
    rw [show (3 * k + 2) + (3 * k + 2) = 6 * k + 4 from by ring,
        show (0 : ℕ) + (3 * k + 2) = 3 * k + 2 from by ring] at h
    exact h
  apply stepStar_trans (c₂ := ⟨0, 0, 1, 0, k + 1⟩)
  · have h := rounds (2 * k + 1) 1 (k + 1)
    rw [show 1 + 3 * (2 * k + 1) = 6 * k + 4 from by ring,
        show (k + 1) + (2 * k + 1) = 3 * k + 2 from by ring] at h
    exact h
  apply stepStar_trans (c₂ := ⟨0, 0, 0, 1, k + 1⟩)
  · step fm; finish
  · have h := bde (k + 1) 0 1 (Or.inr (by omega))
    rw [show 1 + 2 * 0 + 3 * (k + 1) = 3 * k + 4 from by ring] at h; exact h

-- Composite macro: canonical d = 3n+4 advances to d = 3n+7 = 3(n+1)+4.
theorem macro_step (n : ℕ) : (⟨0, 0, 0, 3 * n + 4, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 3 * n + 7, 0⟩ := by
  have hA := macroA (n + 1)
  have hB := macroB (n + 1)
  rw [show 3 * (n + 1) + 1 = 3 * n + 4 from by ring,
      show 3 * (n + 1) + 2 = 3 * n + 5 from by ring] at hA
  rw [show 3 * (n + 1) + 2 = 3 * n + 5 from by ring,
      show 3 * (n + 1) + 4 = 3 * n + 7 from by ring] at hB
  exact stepPlus_trans hA hB

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨0, 0, 0, 4, 0⟩) (by execute fm 5)
  apply progress_nonhalt_simple (fm := fm) (A := ℕ) (fun n ↦ ⟨0, 0, 0, 3 * n + 4, 0⟩) 0
  intro n
  refine ⟨n + 1, ?_⟩
  rw [show 3 * (n + 1) + 4 = 3 * n + 7 from by ring]
  exact macro_step n
