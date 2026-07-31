import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #489: [7/15, 3/154, 16/3, 55/2, 6/5]

Vector representation:
```
 0 -1 -1  1  0
-1  1  0 -1 -1
 4 -1  0  0  0
-1  0  1  0  1
 1  1 -1  0  0
```

This Fractran program doesn't halt. Starting from `⟨1,0,0,0,0⟩` the orbit settles
into the canonical family `⟨0,0,c,0,e⟩` with `c ≢ 0,2,3,4 (mod 6)`, i.e. `c ≡ 1` or
`c ≡ 5 (mod 6)`, and each canonical state maps to the next by a clean two-residue
"odometer". Register `c` alternates `+4` (from `c ≡ 1`) and `+2` (from `c ≡ 5`),
while `e` grows quadratically. The macro from a canonical state grinds `c` down in
super-rounds `R5,R1,R2,R1` (each peeling `3` off `c`, adding `1` to `d`, `-1` to `e`),
then runs an interdependent `R2/R3` drain that empties `b` and `d` back into `a` while
preserving the invariant `a + 4b + 3d`, and finishes with an `R4` chain that pours the
resulting `a` register into `c` and `e` for the next canonical state. Because the drain
preserves `a + 4b + 3d ≡ 2 (mod 3)`, the state `(0,0,0,d,e)` (the only halting shape
with `c=0`) is never reached, so the family is closed under `⊢⁺` and the machine loops
forever.

Author: Claude
Tokens used: 162274
-/

namespace Sz23_694_unofficial_489

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a+1, b, c, d+1, e+1⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+4, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+1, d, e+1⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+1, b+1, c, d, e⟩
  | _ => none

/-!
## Explicit step lemmas for arms with a symbolic leading register
-/

/-- `R2` in the drain region (`c = 0`). -/
theorem stepR2c0 : ∀ a b d e, (⟨a+1, b, 0, d+1, e+1⟩ : Q) [fm]⊢ ⟨a, b+1, 0, d, e⟩ := by
  intro a b d e; rcases b with _ | b <;> rfl

/-- `R3` when `a = 0` (`c = 0`). -/
theorem stepR3a0 : ∀ b d e, (⟨0, b+1, 0, d, e⟩ : Q) [fm]⊢ ⟨4, b, 0, d, e⟩ := by
  intro b d e; rcases d with _ | d <;> rcases e with _ | e <;> rfl

/-- `R5` (fires only with `a = 0` and `b = 0`). -/
theorem stepR5 : ∀ c d e, (⟨0, 0, c+1, d, e⟩ : Q) [fm]⊢ ⟨1, 1, c, d, e⟩ := by
  intro c d e; rcases d with _ | d <;> rcases e with _ | e <;> rfl

/-- `R3` when `d = 0` (`c = 0`), with a symbolic `a`. -/
theorem stepR3d0 : ∀ a b e, (⟨a, b+1, 0, 0, e⟩ : Q) [fm]⊢ ⟨a+4, b, 0, 0, e⟩ := by
  intro a b e; rcases a with _ | a <;> rfl

/-- `R4` with a symbolic leading `a`. -/
theorem stepR4 : ∀ a c e, (⟨a+1, 0, c, 0, e⟩ : Q) [fm]⊢ ⟨a, 0, c+1, 0, e+1⟩ := by
  intro a c e; rfl

/-!
## Phase primitives
-/

/-- One super-round `R5,R1,R2,R1`: peels `3` off `c`, adds `1` to `d`, `-1` to `e`. -/
theorem sr : ∀ c d e, (⟨0, 0, c+3, d, e+1⟩ : Q) [fm]⊢* ⟨0, 0, c, d+1, e⟩ := by
  intro c d e
  step fm; step fm; step fm; step fm
  finish

/-- Chain of super-rounds draining `c` in steps of three. -/
theorem srchain : ∀ k c d e, (⟨0, 0, c+3*k, d, e+k⟩ : Q) [fm]⊢* ⟨0, 0, c, d+k, e⟩ := by
  intro k; induction' k with k ih <;> intro c d e
  · rw [show c+3*0 = c from by ring, show e+0 = e from by ring, show d+0 = d from by ring]
    finish
  · rw [show c+3*(k+1) = (c+3*k)+3 from by ring, show e+(k+1) = (e+k)+1 from by ring]
    apply stepStar_trans (sr (c+3*k) d (e+k))
    have h := ih c (d+1) e
    rw [show (d+1)+k = d+(k+1) from by ring] at h
    exact h

/-- Entry from `c = 2` canonical residue: `R5,R1,R2,R3`. -/
theorem entry5 : ∀ D F, (⟨0, 0, 2, D, F+1⟩ : Q) [fm]⊢* ⟨4, 0, 0, D, F⟩ := by
  intro D F
  step fm; step fm; step fm; step fm
  finish

/-- `R4` chain: pour `a` into `c` and `e`. -/
theorem r4chain : ∀ k c e, (⟨k, 0, c, 0, e⟩ : Q) [fm]⊢* ⟨0, 0, c+k, 0, e+k⟩ := by
  intro k; induction' k with k ih <;> intro c e
  · rw [show c+0 = c from by ring, show e+0 = e from by ring]; finish
  · apply stepStar_trans (step_stepStar (stepR4 k c e))
    have h := ih (c+1) (e+1)
    rw [show (c+1)+k = c+(k+1) from by ring, show (e+1)+k = e+(k+1) from by ring] at h
    exact h

/-- Interdependent `R2/R3` drain (region `c = 0`), preserving `a + 4b + 3d`.
Strong induction on the measure `3d + b`. -/
theorem drain : ∀ M a b d g, 3*d + b = M → 1 ≤ a + b →
    (⟨a, b, 0, d, d+g⟩ : Q) [fm]⊢* ⟨a + 4*b + 3*d, 0, 0, 0, g⟩ := by
  intro M
  induction' M using Nat.strongRecOn with M ih
  intro a b d g hM hab
  rcases d with _ | d
  · rcases b with _ | b
    · show (⟨a, 0, 0, 0, 0+g⟩ : Q) [fm]⊢* ⟨a + 4*0 + 3*0, 0, 0, 0, g⟩
      rw [show a + 4*0 + 3*0 = a from by ring, show (0:ℕ)+g = g from by ring]
      finish
    · show (⟨a, b+1, 0, 0, 0+g⟩ : Q) [fm]⊢* ⟨a + 4*(b+1) + 3*0, 0, 0, 0, g⟩
      apply stepStar_trans (step_stepStar (stepR3d0 a b (0+g)))
      have hh := ih b (by omega) (a+4) b 0 g (by omega) (by omega)
      rw [show (a+4) + 4*b + 3*0 = a + 4*(b+1) + 3*0 from by ring] at hh
      exact hh
  · rcases a with _ | a
    · rcases b with _ | b
      · exact absurd hab (by omega)
      · show (⟨0, b+1, 0, d+1, (d+1)+g⟩ : Q) [fm]⊢* ⟨0 + 4*(b+1) + 3*(d+1), 0, 0, 0, g⟩
        apply stepStar_trans (step_stepStar (stepR3a0 b (d+1) ((d+1)+g)))
        have hh := ih (3*(d+1)+b) (by omega) 4 b (d+1) g (by omega) (by omega)
        rw [show (4:ℕ) + 4*b + 3*(d+1) = 0 + 4*(b+1) + 3*(d+1) from by ring] at hh
        exact hh
    · show (⟨a+1, b, 0, d+1, (d+1)+g⟩ : Q) [fm]⊢* ⟨(a+1) + 4*b + 3*(d+1), 0, 0, 0, g⟩
      rw [show (d+1)+g = (d+g)+1 from by ring]
      apply stepStar_trans (step_stepStar (stepR2c0 a b d (d+g)))
      have hh := ih (3*d + (b+1)) (by omega) a (b+1) d g (by omega) (by omega)
      rw [show a + 4*(b+1) + 3*d = (a+1) + 4*b + 3*(d+1) from by ring] at hh
      exact hh

/-!
## Macro transitions between canonical states
-/

/-- `c ≡ 1 (mod 6)`: `⟨0,0,6m+1,0,4m+f⟩ ⊢⁺ ⟨0,0,6m+5,0,6m+5+f⟩`. -/
theorem macro1 : ∀ m f, (⟨0, 0, 6*m+1, 0, 4*m+f⟩ : Q) [fm]⊢⁺ ⟨0, 0, 6*m+5, 0, 6*m+5+f⟩ := by
  intro m f
  have h1 : (⟨0, 0, 6*m+1, 0, 4*m+f⟩ : Q) [fm]⊢* ⟨0, 0, 1, 2*m, 2*m+f⟩ := by
    have := srchain (2*m) 1 0 (2*m+f)
    rwa [show 1+3*(2*m) = 6*m+1 from by ring, show (2*m+f)+(2*m) = 4*m+f from by ring,
      show (0:ℕ)+(2*m) = 2*m from by ring] at this
  have h2 : (⟨0, 0, 1, 2*m, 2*m+f⟩ : Q) [fm]⊢ ⟨1, 1, 0, 2*m, 2*m+f⟩ := stepR5 0 (2*m) (2*m+f)
  have h3 : (⟨1, 1, 0, 2*m, 2*m+f⟩ : Q) [fm]⊢* ⟨6*m+5, 0, 0, 0, f⟩ := by
    have := drain (3*(2*m)+1) 1 1 (2*m) f (by ring) (by omega)
    rwa [show 1 + 4*1 + 3*(2*m) = 6*m+5 from by ring] at this
  have h4 : (⟨6*m+5, 0, 0, 0, f⟩ : Q) [fm]⊢* ⟨0, 0, 6*m+5, 0, 6*m+5+f⟩ := by
    have := r4chain (6*m+5) 0 f
    rwa [show (0:ℕ)+(6*m+5) = 6*m+5 from by ring, show f+(6*m+5) = 6*m+5+f from by ring] at this
  exact stepStar_stepPlus_stepPlus h1 (step_stepStar_stepPlus h2 (stepStar_trans h3 h4))

/-- `c ≡ 5 (mod 6)`: `⟨0,0,6m+5,0,4m+3+f⟩ ⊢⁺ ⟨0,0,6m+7,0,6m+7+f⟩`. -/
theorem macro5 : ∀ m f, (⟨0, 0, 6*m+5, 0, 4*m+3+f⟩ : Q) [fm]⊢⁺ ⟨0, 0, 6*m+7, 0, 6*m+7+f⟩ := by
  intro m f
  have h1 : (⟨0, 0, 6*m+5, 0, 4*m+3+f⟩ : Q) [fm]⊢* ⟨0, 0, 2, 2*m+1, 2*m+2+f⟩ := by
    have := srchain (2*m+1) 2 0 (2*m+2+f)
    rwa [show 2+3*(2*m+1) = 6*m+5 from by ring, show (2*m+2+f)+(2*m+1) = 4*m+3+f from by ring,
      show (0:ℕ)+(2*m+1) = 2*m+1 from by ring] at this
  have h2 : (⟨0, 0, 2, 2*m+1, 2*m+2+f⟩ : Q) [fm]⊢* ⟨4, 0, 0, 2*m+1, 2*m+1+f⟩ := by
    have := entry5 (2*m+1) (2*m+1+f)
    rwa [show (2*m+1+f)+1 = 2*m+2+f from by ring] at this
  have h3 : (⟨4, 0, 0, 2*m+1, 2*m+1+f⟩ : Q) [fm]⊢* ⟨6*m+7, 0, 0, 0, f⟩ := by
    have := drain (3*(2*m+1)+0) 4 0 (2*m+1) f (by ring) (by omega)
    rwa [show 4 + 4*0 + 3*(2*m+1) = 6*m+7 from by ring] at this
  have h4 : (⟨6*m+7, 0, 0, 0, f⟩ : Q) [fm]⊢* ⟨0, 0, 6*m+7, 0, 6*m+7+f⟩ := by
    have := r4chain (6*m+7) 0 f
    rwa [show (0:ℕ)+(6*m+7) = 6*m+7 from by ring, show f+(6*m+7) = 6*m+7+f from by ring] at this
  have hall := stepStar_trans h1 (stepStar_trans h2 (stepStar_trans h3 h4))
  exact stepStar_stepPlus hall (by intro h; simp only [Q, Prod.mk.injEq] at h; omega)

/-!
## Non-halting
-/

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨0, 0, 1, 0, 1⟩ : Q)) (by unfold c₀; execute fm 1)
  apply progress_nonhalt
    (fun q => (∃ m f, q = (⟨0, 0, 6*m+1, 0, 4*m+f⟩ : Q)) ∨
      (∃ m f, q = (⟨0, 0, 6*m+5, 0, 4*m+3+f⟩ : Q)))
  · rintro q (⟨m, f, rfl⟩ | ⟨m, f, rfl⟩)
    · refine ⟨⟨0, 0, 6*m+5, 0, 6*m+5+f⟩, Or.inr ⟨m, 2*m+f+2, ?_⟩, macro1 m f⟩
      rw [show 4*m+3+(2*m+f+2) = 6*m+5+f from by ring]
    · refine ⟨⟨0, 0, 6*m+7, 0, 6*m+7+f⟩, Or.inl ⟨m+1, 2*m+f+3, ?_⟩, macro5 m f⟩
      rw [show 6*(m+1)+1 = 6*m+7 from by ring, show 4*(m+1)+(2*m+f+3) = 6*m+7+f from by ring]
  · exact Or.inl ⟨0, 1, rfl⟩

end Sz23_694_unofficial_489
