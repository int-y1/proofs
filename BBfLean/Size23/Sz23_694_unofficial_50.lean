import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #50: [1/18, 9/35, 25/3, 22/5, 7/11, 3/2]

Vector representation:
```
-1 -2  0  0  0
 0  2 -1 -1  0
 0 -1  2  0  0
 1  0 -1  0  1
 0  0  0  1 -1
-1  1  0  0  0
```

This Fractran program doesn't halt.

Author: Claude Opus 4.8
Tokens used: 105644
-/

namespace Sz23_694_unofficial_50

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+2, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c+2, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+1, b, c, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d, e⟩
  | _ => none

-- Phase 1 (rise): R4 repeated moves c into a and e.
theorem rise : ∀ K, ∀ a e, (⟨a, 0, K, 0, e⟩ : Q) [fm]⊢* ⟨a + K, 0, 0, 0, e + K⟩ := by
  intro K; induction' K with K ih <;> intro a e
  · ring_nf; finish
  · step fm
    apply stepStar_trans (ih (a + 1) (e + 1))
    ring_nf; finish

-- Phase 2 (transfer): R5 repeated moves e into d.
theorem transfer : ∀ K, ∀ a d, (⟨a, 0, 0, d, K⟩ : Q) [fm]⊢* ⟨a, 0, 0, d + K, 0⟩ := by
  intro K; induction' K with K ih <;> intro a d
  · ring_nf; finish
  · step fm
    apply stepStar_trans (ih a (d + 1))
    ring_nf; finish

-- One drain block (R6, R3, R2, R1, R2, R1): a -= 3, d -= 2.
theorem block : ∀ A D, (⟨A + 3, 0, 0, D + 2, 0⟩ : Q) [fm]⊢* ⟨A, 0, 0, D, 0⟩ := by
  intro A D
  step fm; step fm; step fm; step fm; step fm; step fm; finish

-- n drain blocks chained.
theorem blockchain : ∀ n, ∀ A D, (⟨A + 3 * n, 0, 0, D + 2 * n, 0⟩ : Q) [fm]⊢* ⟨A, 0, 0, D, 0⟩ := by
  intro n; induction' n with n ih <;> intro A D
  · ring_nf; finish
  · rw [show A + 3 * (n + 1) = (A + 3 * n) + 3 from by ring,
        show D + 2 * (n + 1) = (D + 2 * n) + 2 from by ring]
    apply stepStar_trans (block (A + 3 * n) (D + 2 * n))
    exact ih A D

-- When a = e = d = 0: R3 drains b into c.
theorem bdrain : ∀ b, ∀ c, (⟨0, b, c, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, 2 * b + c, 0, 0⟩ := by
  intro b; induction' b with b ih <;> intro c
  · ring_nf; finish
  · step fm
    apply stepStar_trans (ih (c + 2))
    ring_nf; finish

-- The a = 0 sub-drain: the quantity 2b + c + 3d is invariant and ends up in c.
theorem subdrain : ∀ D, ∀ b c, (D = 0 ∨ 1 ≤ b + c) →
    (⟨0, b, c, D, 0⟩ : Q) [fm]⊢* ⟨0, 0, 2 * b + c + 3 * D, 0, 0⟩ := by
  intro D; induction' D with D ih <;> intro b c h
  · have hb := bdrain b c
    simpa using hb
  · rcases c with _ | c'
    · rcases b with _ | b'
      · exfalso; omega
      · step fm; step fm
        apply stepStar_trans (ih (b' + 2) 1 (Or.inr (by omega)))
        ring_nf; finish
    · step fm
      apply stepStar_trans (ih (b + 2) c' (Or.inr (by omega)))
      ring_nf; finish

-- Tail for c ≡ 2 (mod 6): from (2,0,0,D+1,0) reach (0,0,1,D,0).
theorem tailA : ∀ D, (⟨2, 0, 0, D + 1, 0⟩ : Q) [fm]⊢* ⟨0, 0, 1, D, 0⟩ := by
  intro D
  step fm; step fm; step fm; step fm; finish

-- Tail for c ≡ 4 (mod 6): from (1,0,0,D,0) reach (0,1,0,D,0).
theorem tailB : ∀ D, (⟨1, 0, 0, D, 0⟩ : Q) [fm]⊢* ⟨0, 1, 0, D, 0⟩ := by
  intro D
  step fm; finish

-- Macro A: canonical c = 6k+2 advances to c = 6k+4.
theorem macroA (k : ℕ) : (⟨0, 0, 6 * k + 2, 0, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 6 * k + 4, 0, 0⟩ := by
  apply step_stepStar_stepPlus (c₂ := ⟨1, 0, 6 * k + 1, 0, 1⟩)
  · show fm ⟨0, 0, 6 * k + 2, 0, 0⟩ = some ⟨1, 0, 6 * k + 1, 0, 1⟩; simp [fm]
  apply stepStar_trans (c₂ := ⟨6 * k + 2, 0, 0, 0, 6 * k + 2⟩)
  · have h := rise (6 * k + 1) 1 1
    rw [show 1 + (6 * k + 1) = 6 * k + 2 from by ring] at h
    exact h
  apply stepStar_trans (c₂ := ⟨6 * k + 2, 0, 0, 6 * k + 2, 0⟩)
  · have h := transfer (6 * k + 2) (6 * k + 2) 0
    rw [show 0 + (6 * k + 2) = 6 * k + 2 from by ring] at h
    exact h
  apply stepStar_trans (c₂ := ⟨2, 0, 0, 2 * k + 2, 0⟩)
  · have h := blockchain (2 * k) 2 (2 * k + 2)
    rw [show 2 + 3 * (2 * k) = 6 * k + 2 from by ring,
        show 2 * k + 2 + 2 * (2 * k) = 6 * k + 2 from by ring] at h
    exact h
  apply stepStar_trans (c₂ := ⟨0, 0, 1, 2 * k + 1, 0⟩)
  · have h := tailA (2 * k + 1)
    rw [show 2 * k + 1 + 1 = 2 * k + 2 from by ring] at h
    exact h
  · have h := subdrain (2 * k + 1) 0 1 (Or.inr (by omega))
    rw [show 2 * 0 + 1 + 3 * (2 * k + 1) = 6 * k + 4 from by ring] at h
    exact h

-- Macro B: canonical c = 6k+4 advances to c = 6k+8.
theorem macroB (k : ℕ) : (⟨0, 0, 6 * k + 4, 0, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 6 * k + 8, 0, 0⟩ := by
  apply step_stepStar_stepPlus (c₂ := ⟨1, 0, 6 * k + 3, 0, 1⟩)
  · show fm ⟨0, 0, 6 * k + 4, 0, 0⟩ = some ⟨1, 0, 6 * k + 3, 0, 1⟩; simp [fm]
  apply stepStar_trans (c₂ := ⟨6 * k + 4, 0, 0, 0, 6 * k + 4⟩)
  · have h := rise (6 * k + 3) 1 1
    rw [show 1 + (6 * k + 3) = 6 * k + 4 from by ring] at h
    exact h
  apply stepStar_trans (c₂ := ⟨6 * k + 4, 0, 0, 6 * k + 4, 0⟩)
  · have h := transfer (6 * k + 4) (6 * k + 4) 0
    rw [show 0 + (6 * k + 4) = 6 * k + 4 from by ring] at h
    exact h
  apply stepStar_trans (c₂ := ⟨1, 0, 0, 2 * k + 2, 0⟩)
  · have h := blockchain (2 * k + 1) 1 (2 * k + 2)
    rw [show 1 + 3 * (2 * k + 1) = 6 * k + 4 from by ring,
        show 2 * k + 2 + 2 * (2 * k + 1) = 6 * k + 4 from by ring] at h
    exact h
  apply stepStar_trans (c₂ := ⟨0, 1, 0, 2 * k + 2, 0⟩)
  · exact tailB (2 * k + 2)
  · have h := subdrain (2 * k + 2) 1 0 (Or.inr (by omega))
    rw [show 2 * 1 + 0 + 3 * (2 * k + 2) = 6 * k + 8 from by ring] at h
    exact h

-- Composite macro: canonical c = 6k+2 advances to c = 6(k+1)+2.
theorem macro_step (k : ℕ) : (⟨0, 0, 6 * k + 2, 0, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 6 * (k + 1) + 2, 0, 0⟩ := by
  rw [show 6 * (k + 1) + 2 = 6 * k + 8 from by ring]
  exact stepPlus_trans (macroA k) (macroB k)

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨0, 0, 2, 0, 0⟩) (by execute fm 2)
  apply progress_nonhalt_simple (fm := fm) (A := ℕ) (fun k ↦ ⟨0, 0, 6 * k + 2, 0, 0⟩) 0
  intro k
  exact ⟨k + 1, macro_step k⟩

end Sz23_694_unofficial_50
