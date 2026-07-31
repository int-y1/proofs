import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #62: [1/30, 49/15, 9/7, 22/3, 5/11, 7/2]

Vector representation:
```
-1 -1 -1  0  0
 0 -1 -1  2  0
 0  2  0 -1  0
 1 -1  0  0  1
 0  0  1  0 -1
-1  0  0  1  0
```

This Fractran program doesn't halt.

The reachable orbit visits canonical states `(0,0,0,D,0)` where `D` ranges over the
non-multiples of 3 (`D = 1,2,4,5,7,8,...`). Each canonical iteration rises via R3/R4/R5
to a peak `(2D,0,2D,0,0)`, then drains back down to the next canonical state, mapping
`D ↦ D+1` when `D ≡ 1 (mod 3)` and `D ↦ D+2` when `D ≡ 2 (mod 3)`. `D` therefore grows
without bound, so the machine never halts.

Author: Claude Opus 4.8
Tokens used: 100688
-/

namespace Sz23_694_unofficial_62

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c+1, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a, b, c, d+2, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+1, b, c, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | _ => none

-- Phase 1 (b-fill): R3 repeated moves d into b.
theorem bfill : ∀ D b, (⟨0, b, 0, D, 0⟩ : Q) [fm]⊢* ⟨0, b + 2 * D, 0, 0, 0⟩ := by
  intro D; induction' D with D ih <;> intro b
  · ring_nf; finish
  · step fm
    apply stepStar_trans (ih (b + 2))
    ring_nf; finish

-- Phase 2 (a/e-fill): R4 repeated moves b into a and e.
theorem afill : ∀ B a e, (⟨a, B, 0, 0, e⟩ : Q) [fm]⊢* ⟨a + B, 0, 0, 0, e + B⟩ := by
  intro B; induction' B with B ih <;> intro a e
  · ring_nf; finish
  · step fm
    apply stepStar_trans (ih (a + 1) (e + 1))
    ring_nf; finish

-- Phase 3 (c-fill): R5 repeated moves e into c.
theorem cfill : ∀ E a c, (⟨a, 0, c, 0, E⟩ : Q) [fm]⊢* ⟨a, 0, c + E, 0, 0⟩ := by
  intro E; induction' E with E ih <;> intro a c
  · ring_nf; finish
  · step fm
    apply stepStar_trans (ih a (c + 1))
    ring_nf; finish

-- One drain round (R6, R3, R1, R1): a -= 3, c -= 2.
theorem aunit : ∀ a c, (⟨a + 3, 0, c + 2, 0, 0⟩ : Q) [fm]⊢* ⟨a, 0, c, 0, 0⟩ := by
  intro a c
  step fm; step fm; step fm; step fm; finish

-- k drain rounds.
theorem aunits : ∀ k a c, (⟨a + 3 * k, 0, c + 2 * k, 0, 0⟩ : Q) [fm]⊢* ⟨a, 0, c, 0, 0⟩ := by
  intro k; induction' k with k ih <;> intro a c
  · ring_nf; finish
  · rw [show a + 3 * (k + 1) = (a + 3 * k) + 3 from by ring,
        show c + 2 * (k + 1) = (c + 2 * k) + 2 from by ring]
    apply stepStar_trans (aunit (a + 3 * k) (c + 2 * k))
    exact ih a c

-- One final-drain round (R3, R2, R2): c -= 2, d += 3.
theorem frnd : ∀ c d, (⟨0, 0, c + 2, d + 1, 0⟩ : Q) [fm]⊢* ⟨0, 0, c, d + 4, 0⟩ := by
  intro c d
  step fm; step fm; step fm; finish

-- j final-drain rounds move all of c into d.
theorem frounds : ∀ j d, (⟨0, 0, 2 * j, d + 1, 0⟩ : Q) [fm]⊢* ⟨0, 0, 0, 3 * j + (d + 1), 0⟩ := by
  intro j; induction' j with j ih <;> intro d
  · ring_nf; finish
  · rw [show 2 * (j + 1) = 2 * j + 2 from by ring]
    apply stepStar_trans (frnd (2 * j) d)
    have h := ih (d + 3)
    rw [show d + 3 + 1 = d + 4 from by ring,
        show 3 * j + (d + 3 + 1) = 3 * (j + 1) + (d + 1) from by ring] at h
    exact h

-- Tail of the drain for the `D ≡ 1 (mod 3)` macro.
theorem tailA : ∀ k, (⟨2, 0, 2 * k + 2, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, 2 * k, 2, 0⟩ := by
  intro k
  step fm; step fm; step fm; step fm; finish

-- Tail of the drain for the `D ≡ 2 (mod 3)` macro.
theorem tailB : ∀ k, (⟨1, 0, 2 * k + 2, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, 2 * k, 4, 0⟩ := by
  intro k
  step fm; step fm; step fm; step fm; finish

-- Macro A: canonical D = 3k+1 advances to D = 3k+2.
theorem macroA (k : ℕ) : (⟨0, 0, 0, 3 * k + 1, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 3 * k + 2, 0⟩ := by
  apply step_stepStar_stepPlus (c₂ := ⟨0, 2, 0, 3 * k, 0⟩)
  · show fm ⟨0, 0, 0, 3 * k + 1, 0⟩ = some ⟨0, 2, 0, 3 * k, 0⟩; simp [fm]
  apply stepStar_trans (c₂ := ⟨0, 6 * k + 2, 0, 0, 0⟩)
  · have h := bfill (3 * k) 2
    rw [show 2 + 2 * (3 * k) = 6 * k + 2 from by ring] at h; exact h
  apply stepStar_trans (c₂ := ⟨6 * k + 2, 0, 0, 0, 6 * k + 2⟩)
  · have h := afill (6 * k + 2) 0 0
    rw [show 0 + (6 * k + 2) = 6 * k + 2 from by ring] at h; exact h
  apply stepStar_trans (c₂ := ⟨6 * k + 2, 0, 6 * k + 2, 0, 0⟩)
  · have h := cfill (6 * k + 2) (6 * k + 2) 0
    rw [show 0 + (6 * k + 2) = 6 * k + 2 from by ring] at h; exact h
  apply stepStar_trans (c₂ := ⟨2, 0, 2 * k + 2, 0, 0⟩)
  · have h := aunits (2 * k) 2 (2 * k + 2)
    rw [show 2 + 3 * (2 * k) = 6 * k + 2 from by ring,
        show (2 * k + 2) + 2 * (2 * k) = 6 * k + 2 from by ring] at h
    exact h
  apply stepStar_trans (tailA k)
  have h := frounds k 1
  rw [show 3 * k + (1 + 1) = 3 * k + 2 from by ring] at h; exact h

-- Macro B: canonical D = 3k+2 advances to D = 3k+4.
theorem macroB (k : ℕ) : (⟨0, 0, 0, 3 * k + 2, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 3 * k + 4, 0⟩ := by
  apply step_stepStar_stepPlus (c₂ := ⟨0, 2, 0, 3 * k + 1, 0⟩)
  · show fm ⟨0, 0, 0, 3 * k + 2, 0⟩ = some ⟨0, 2, 0, 3 * k + 1, 0⟩; simp [fm]
  apply stepStar_trans (c₂ := ⟨0, 6 * k + 4, 0, 0, 0⟩)
  · have h := bfill (3 * k + 1) 2
    rw [show 2 + 2 * (3 * k + 1) = 6 * k + 4 from by ring] at h; exact h
  apply stepStar_trans (c₂ := ⟨6 * k + 4, 0, 0, 0, 6 * k + 4⟩)
  · have h := afill (6 * k + 4) 0 0
    rw [show 0 + (6 * k + 4) = 6 * k + 4 from by ring] at h; exact h
  apply stepStar_trans (c₂ := ⟨6 * k + 4, 0, 6 * k + 4, 0, 0⟩)
  · have h := cfill (6 * k + 4) (6 * k + 4) 0
    rw [show 0 + (6 * k + 4) = 6 * k + 4 from by ring] at h; exact h
  apply stepStar_trans (c₂ := ⟨1, 0, 2 * k + 2, 0, 0⟩)
  · have h := aunits (2 * k + 1) 1 (2 * k + 2)
    rw [show 1 + 3 * (2 * k + 1) = 6 * k + 4 from by ring,
        show (2 * k + 2) + 2 * (2 * k + 1) = 6 * k + 4 from by ring] at h
    exact h
  apply stepStar_trans (tailB k)
  have h := frounds k 3
  rw [show 3 * k + (3 + 1) = 3 * k + 4 from by ring] at h; exact h

-- Composite macro: canonical D = 3n+1 advances to D = 3(n+1)+1.
theorem macro_step (n : ℕ) :
    (⟨0, 0, 0, 3 * n + 1, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 3 * (n + 1) + 1, 0⟩ := by
  have hA := macroA n
  have hB := macroB n
  rw [show 3 * (n + 1) + 1 = 3 * n + 4 from by ring]
  exact stepPlus_trans hA hB

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨0, 0, 0, 1, 0⟩) (by execute fm 1)
  apply progress_nonhalt_simple (fm := fm) (A := ℕ) (fun n ↦ ⟨0, 0, 0, 3 * n + 1, 0⟩) 0
  intro n
  exact ⟨n + 1, macro_step n⟩

end Sz23_694_unofficial_62
