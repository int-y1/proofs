import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #16: [1/15, 2/3, 81/154, 35/2, 99/5]

Vector representation:
```
 0 -1 -1  0  0
 1 -1  0  0  0
-1  4  0 -1 -1
-1  0  1  1  0
 0  2 -1  0  1
```

This Fractran program doesn't halt.

The orbit visits canonical states `⟨0, 0, c, d, 0⟩` where `c` alternates between
the residues `1` and `5` modulo `6`. Each canonical step decomposes into three
phases: R5/R1 triples drain `c` while building `e`, then R3 followed by four R2
steps drains `e` while growing `a`, and finally R4 drains `a` back into `c` and
`d`. Composing the two residue classes gives a clean quadratic recurrence
`⟨0, 0, 6m+1, 4m²+5m+1, 0⟩ ⊢⁺ ⟨0, 0, 6m+7, 4m²+13m+10, 0⟩`, so the machine never
halts.

Author: Claude Opus 4.8
Tokens used: 96459
-/

namespace Sz23_694_unofficial_16

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+1, b, c, d, e⟩
  | ⟨a+1, b, c, d+1, e+1⟩ => some ⟨a, b+4, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+1, d+1, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b+2, c, d, e+1⟩
  | _ => none

/-- Phase 1 chain: each R5,R1,R1 triple moves 3 out of `c` into `e`. -/
theorem p1 : ∀ k c d e, (⟨0, 0, c+3*k, d, e⟩ : Q) [fm]⊢* ⟨0, 0, c, d, e+k⟩ := by
  intro k; induction k with
  | zero => intro c d e; exists 0
  | succ k ih =>
    intro c d e
    rw [show c+3*(k+1) = (c+3*k)+3 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih c d (e+1))
    rw [show e+1+k = e+(k+1) from by ring]; finish

/-- Phase 2 chain: each R3 followed by four R2 steps drains one from `d` and `e`,
adding 3 to `a`. -/
theorem p2 : ∀ k a d e, (⟨a+1, 0, 0, d+k, e+k⟩ : Q) [fm]⊢* ⟨a+3*k+1, 0, 0, d, e⟩ := by
  intro k; induction k with
  | zero => intro a d e; exists 0
  | succ k ih =>
    intro a d e
    rw [show d+(k+1) = (d+k)+1 from by ring, show e+(k+1) = (e+k)+1 from by ring]
    step fm; step fm; step fm; step fm; step fm
    apply stepStar_trans (ih (a+3) d e)
    rw [show a+3+3*k+1 = a+3*(k+1)+1 from by ring]; finish

/-- Phase 3 chain: R4 drains `a` into `c` and `d`. -/
theorem p3 : ∀ k c d, (⟨k, 0, c, d, 0⟩ : Q) [fm]⊢* ⟨0, 0, c+k, d+k, 0⟩ := by
  intro k; induction k with
  | zero => intro c d; exists 0
  | succ k ih =>
    intro c d
    step fm
    apply stepStar_trans (ih (c+1) (d+1))
    rw [show c+1+k = c+(k+1) from by ring, show d+1+k = d+(k+1) from by ring]; finish

/-- Phase 1 finisher for the `c ≡ 1 (mod 6)` residue (ends at `c = 1`). -/
theorem ft1 : ∀ D E, (⟨0, 0, 1, D, E⟩ : Q) [fm]⊢⁺ ⟨2, 0, 0, D, E+1⟩ := by
  intro D E; step fm; step fm; step fm; finish

/-- Phase 1 finisher for the `c ≡ 5 (mod 6)` residue (ends at `c = 2`). -/
theorem ft5 : ∀ D E, (⟨0, 0, 2, D, E⟩ : Q) [fm]⊢⁺ ⟨1, 0, 0, D, E+1⟩ := by
  intro D E; step fm; step fm; step fm; finish

/-- Canonical step from a `c ≡ 1 (mod 6)` state (`c = 6m+1`, `dc = 4`). -/
theorem trans1 (m d : ℕ) :
    (⟨0, 0, 6*m+1, (2*m+1)+d, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 6*m+5, (6*m+5)+d, 0⟩ := by
  have h1 : (⟨0, 0, 6*m+1, (2*m+1)+d, 0⟩ : Q) [fm]⊢* ⟨0, 0, 1, (2*m+1)+d, 2*m⟩ := by
    have h := p1 (2*m) 1 ((2*m+1)+d) 0
    rw [show (1:ℕ)+3*(2*m) = 6*m+1 from by ring, Nat.zero_add] at h
    exact h
  have h2 : (⟨0, 0, 1, (2*m+1)+d, 2*m⟩ : Q) [fm]⊢⁺ ⟨2, 0, 0, (2*m+1)+d, 2*m+1⟩ := ft1 _ _
  have h3 : (⟨2, 0, 0, (2*m+1)+d, 2*m+1⟩ : Q) [fm]⊢* ⟨6*m+5, 0, 0, d, 0⟩ := by
    have h := p2 (2*m+1) 1 d 0
    rw [show (1:ℕ)+3*(2*m+1)+1 = 6*m+5 from by ring,
        show d+(2*m+1) = (2*m+1)+d from by ring, Nat.zero_add] at h
    exact h
  have h4 : (⟨6*m+5, 0, 0, d, 0⟩ : Q) [fm]⊢* ⟨0, 0, 6*m+5, (6*m+5)+d, 0⟩ := by
    have h := p3 (6*m+5) 0 d
    rw [Nat.zero_add, show d+(6*m+5) = (6*m+5)+d from by ring] at h
    exact h
  exact stepPlus_stepStar_stepPlus
    (stepPlus_stepStar_stepPlus (stepStar_stepPlus_stepPlus h1 h2) h3) h4

/-- Canonical step from a `c ≡ 5 (mod 6)` state (`c = 6m+5`, `dc = 2`). -/
theorem trans5 (m d : ℕ) :
    (⟨0, 0, 6*m+5, (2*m+2)+d, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 6*m+7, (6*m+7)+d, 0⟩ := by
  have h1 : (⟨0, 0, 6*m+5, (2*m+2)+d, 0⟩ : Q) [fm]⊢* ⟨0, 0, 2, (2*m+2)+d, 2*m+1⟩ := by
    have h := p1 (2*m+1) 2 ((2*m+2)+d) 0
    rw [show (2:ℕ)+3*(2*m+1) = 6*m+5 from by ring, Nat.zero_add] at h
    exact h
  have h2 : (⟨0, 0, 2, (2*m+2)+d, 2*m+1⟩ : Q) [fm]⊢⁺ ⟨1, 0, 0, (2*m+2)+d, 2*m+2⟩ := ft5 _ _
  have h3 : (⟨1, 0, 0, (2*m+2)+d, 2*m+2⟩ : Q) [fm]⊢* ⟨6*m+7, 0, 0, d, 0⟩ := by
    have h := p2 (2*m+2) 0 d 0
    rw [show (0:ℕ)+3*(2*m+2)+1 = 6*m+7 from by ring,
        show d+(2*m+2) = (2*m+2)+d from by ring] at h
    simp only [Nat.zero_add] at h
    exact h
  have h4 : (⟨6*m+7, 0, 0, d, 0⟩ : Q) [fm]⊢* ⟨0, 0, 6*m+7, (6*m+7)+d, 0⟩ := by
    have h := p3 (6*m+7) 0 d
    rw [Nat.zero_add, show d+(6*m+7) = (6*m+7)+d from by ring] at h
    exact h
  exact stepPlus_stepStar_stepPlus
    (stepPlus_stepStar_stepPlus (stepStar_stepPlus_stepPlus h1 h2) h3) h4

/-- Two canonical steps map the canonical family to itself. -/
theorem main_trans (m : ℕ) :
    (⟨0, 0, 6*m+1, 4*m*m+5*m+1, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 6*m+7, 4*m*m+13*m+10, 0⟩ := by
  have hA := trans1 m (4*m*m+3*m)
  have hB := trans5 m (4*m*m+7*m+3)
  rw [show (2*m+1)+(4*m*m+3*m) = 4*m*m+5*m+1 from by ring,
      show (6*m+5)+(4*m*m+3*m) = 4*m*m+9*m+5 from by ring] at hA
  rw [show (2*m+2)+(4*m*m+7*m+3) = 4*m*m+9*m+5 from by ring,
      show (6*m+7)+(4*m*m+7*m+3) = 4*m*m+13*m+10 from by ring] at hB
  exact stepPlus_trans hA hB

theorem nonhalt : ¬halts fm c₀ := by
  have key : ¬halts fm (⟨0, 0, 1, 1, 0⟩ : Q) := by
    apply progress_nonhalt_simple (fm := fm) (A := ℕ)
      (fun m ↦ (⟨0, 0, 6*m+1, 4*m*m+5*m+1, 0⟩ : Q)) 0
    intro m
    refine ⟨m+1, ?_⟩
    show (⟨0, 0, 6*m+1, 4*m*m+5*m+1, 0⟩ : Q) [fm]⊢⁺
      ⟨0, 0, 6*(m+1)+1, 4*(m+1)*(m+1)+5*(m+1)+1, 0⟩
    rw [show 6*(m+1)+1 = 6*m+7 from by ring,
        show 4*(m+1)*(m+1)+5*(m+1)+1 = 4*m*m+13*m+10 from by ring]
    exact main_trans m
  exact stepStar_not_halts_not_halts (c₂ := (⟨0, 0, 1, 1, 0⟩ : Q)) (by execute fm 1) key

end Sz23_694_unofficial_16
