import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #375: [5/6, 2/385, 2401/2, 33/7, 14/3]

Vector representation:
```
-1 -1  1  0  0
 1  0 -1 -1 -1
-1  0  0  4  0
 0  1  0 -1  1
 1 -1  0  1  0
```

This Fractran program doesn't halt. Starting from `⟨1,0,0,0,0⟩` the orbit settles
into the canonical family `⟨0,0,0,d,e⟩` with `d ≢ 0 (mod 6)`, and each visit maps
to the next one by a clean two-residue "odometer". Register `d` alternates `+4`
(when `d ≡ 4 mod 6`) and `+2` (when `d ≡ 2 mod 6`), while `e` grows quadratically
with per-step increment `(d+2)/3` resp. `(d+1)/3`. The macro from a canonical state
pours `d` into `b` via `R4`, grinds `b` down in super-rounds `R1,R5,R1,R2` that build
`c`, and finishes with a base-4 `R2/R3` drain that empties `c` back into `d`. The
key fact making the proof unconditional is that the minimum of `e` over each grind
equals its starting value, so `e` never blocks `R2`; hence the two macros hold for
all parameters and the canonical family (two forms, `d = 6m+4` and `d = 6m+8`) is
closed under `⊢⁺`.

Author: Claude
Tokens used: 132256
-/

namespace Sz23_694_unofficial_375

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c+1, d+1, e+1⟩ => some ⟨a+1, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+4, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+1, c, d, e+1⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+1, b, c, d+1, e⟩
  | _ => none

/-!
## Explicit step lemmas for arms with a symbolic leading register
-/

/-- `R2` with a symbolic `a` (leading register cannot be reduced by `step`). -/
theorem stepR2gen : ∀ a c D e, (⟨a, 0, c+1, D+1, e+1⟩ : Q) [fm]⊢ ⟨a+1, 0, c, D, e⟩ := by
  intro a c D e; rcases a with _ | a <;> rfl

/-- `R3` with a symbolic `a`/`c`. -/
theorem stepR3gen : ∀ a c e, (⟨a+1, 0, c, 0, e⟩ : Q) [fm]⊢ ⟨a, 0, c, 4, e⟩ := by
  intro a c e; rcases c with _ | c <;> rfl

/-!
## Phase primitives
-/

/-- Pour `d` into `b` via `R4`. -/
theorem phase1 : ∀ d b e, (⟨0, b, 0, d, e⟩ : Q) [fm]⊢* ⟨0, b+d, 0, 0, e+d⟩ := by
  intro d; induction' d with d ih <;> intro b e
  · rw [show b+0 = b from by ring, show e+0 = e from by ring]; exists 0
  · step fm
    rw [show b+(d+1) = (b+1)+d from by ring, show e+(d+1) = (e+1)+d from by ring]
    exact ih (b+1) (e+1)

/-- Entry into the grind: `R5,R1,R2`. -/
theorem entry : ∀ d E, (⟨0, d+2, 0, 0, E+1⟩ : Q) [fm]⊢* ⟨1, d, 0, 0, E⟩ := by
  intro d E
  step fm; step fm; step fm
  finish

/-- One super-round `R1,R5,R1,R2`: peels three off `b`, adds one to `c`. -/
theorem sr : ∀ b c e, (⟨1, b+3, c, 0, e+1⟩ : Q) [fm]⊢* ⟨1, b, c+1, 0, e⟩ := by
  intro b c e
  step fm; step fm; step fm; step fm
  finish

/-- Chain of super-rounds draining `b` in steps of three. -/
theorem srchain : ∀ k b c e, (⟨1, b+3*k, c, 0, e+k⟩ : Q) [fm]⊢* ⟨1, b, c+k, 0, e⟩ := by
  intro k; induction' k with k ih <;> intro b c e
  · rw [show b+3*0 = b from by ring, show c+0 = c from by ring, show e+0 = e from by ring]
    exists 0
  · rw [show b+3*(k+1) = (b+3*k)+3 from by ring, show e+(k+1) = (e+k)+1 from by ring]
    apply stepStar_trans (sr (b+3*k) c (e+k))
    rw [show c+(k+1) = (c+1)+k from by ring]
    exact ih b (c+1) e

/-- Remainder tail when `b = 2`: `R1,R5,R2`. -/
theorem tail : ∀ c e, (⟨1, 2, c, 0, e+1⟩ : Q) [fm]⊢* ⟨2, 0, c, 0, e⟩ := by
  intro c e
  step fm; step fm; step fm
  finish

/-- Drain a pure `a` register into `d` via repeated `R3`. -/
theorem r3chain : ∀ a D f, (⟨a, 0, 0, D, f⟩ : Q) [fm]⊢* ⟨0, 0, 0, D+4*a, f⟩ := by
  intro a; induction' a with a ih <;> intro D f
  · rw [show D+4*0 = D from by ring]; exists 0
  · step fm
    rw [show D+4*(a+1) = (D+4)+4*a from by ring]
    exact ih (D+4) f

/-- Base-4 cleanup drain: empties `c` back into `d` (with `d = D+1 ≥ 1`). -/
theorem cl : ∀ c a D f, (⟨a, 0, c, D+1, c+f⟩ : Q) [fm]⊢* ⟨0, 0, 0, (D+1)+4*a+3*c, f⟩ := by
  intro c; induction' c with c ih <;> intro a D f
  · rw [show (0:ℕ)+f = f from by ring, show (D+1)+4*a+3*0 = (D+1)+4*a from by ring]
    exact r3chain a (D+1) f
  · rw [show (c+1)+f = (c+f)+1 from by ring]
    apply stepStar_trans (step_stepStar (stepR2gen a c D (c+f)))
    rcases D with _ | D
    · apply stepStar_trans (step_stepStar (stepR3gen a c (c+f)))
      have h := ih a 3 f
      rw [show ((3:ℕ)+1)+4*a+3*c = (0+1)+4*a+3*(c+1) from by ring] at h
      exact h
    · have h := ih (a+1) D f
      rw [show (D+1)+4*(a+1)+3*c = ((D+1)+1)+4*a+3*(c+1) from by ring] at h
      exact h

/-- Cleanup drain from a `d = 0`, `a ≥ 1` state (one `R3` then `cl`). -/
theorem cl2 : ∀ c a f, (⟨a+1, 0, c, 0, c+f⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 4*(a+1)+3*c, f⟩ := by
  intro c a f
  apply step_stepStar_stepPlus (stepR3gen a c (c+f))
  have h := cl c a 3 f
  rw [show ((3:ℕ)+1)+4*a+3*c = 4*(a+1)+3*c from by ring] at h
  exact h

/-!
## Macro transitions between canonical states
-/

/-- `d ≡ 4 (mod 6)`: `⟨0,0,0,6m+4,e⟩ ⊢⁺ ⟨0,0,0,6m+8,e+2m+2⟩`. -/
theorem macroA : ∀ m e, (⟨0, 0, 0, 6*m+4, e⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 6*m+8, e+2*m+2⟩ := by
  intro m e
  have h1 : (⟨0, 0, 0, 6*m+4, e⟩ : Q) [fm]⊢* ⟨0, 6*m+4, 0, 0, e+6*m+4⟩ := by
    have := phase1 (6*m+4) 0 e
    rwa [show (0:ℕ)+(6*m+4) = 6*m+4 from by ring, show e+(6*m+4) = e+6*m+4 from by ring] at this
  have h2 : (⟨0, 6*m+4, 0, 0, e+6*m+4⟩ : Q) [fm]⊢* ⟨1, 6*m+2, 0, 0, e+6*m+3⟩ := by
    have := entry (6*m+2) (e+6*m+3)
    rwa [show (6*m+2)+2 = 6*m+4 from by ring, show (e+6*m+3)+1 = e+6*m+4 from by ring] at this
  have h3 : (⟨1, 6*m+2, 0, 0, e+6*m+3⟩ : Q) [fm]⊢* ⟨1, 2, 2*m, 0, e+4*m+3⟩ := by
    have := srchain (2*m) 2 0 (e+4*m+3)
    rwa [show 2+3*(2*m) = 6*m+2 from by ring, show (e+4*m+3)+2*m = e+6*m+3 from by ring,
      show (0:ℕ)+2*m = 2*m from by ring] at this
  have h4 : (⟨1, 2, 2*m, 0, e+4*m+3⟩ : Q) [fm]⊢* ⟨2, 0, 2*m, 0, e+4*m+2⟩ := by
    have := tail (2*m) (e+4*m+2)
    rwa [show (e+4*m+2)+1 = e+4*m+3 from by ring] at this
  have h5 : (⟨2, 0, 2*m, 0, e+4*m+2⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 6*m+8, e+2*m+2⟩ := by
    have := cl2 (2*m) 1 (e+2*m+2)
    rwa [show 2*m+(e+2*m+2) = e+4*m+2 from by ring, show 4*(1+1)+3*(2*m) = 6*m+8 from by ring] at this
  exact stepStar_stepPlus_stepPlus (stepStar_trans (stepStar_trans (stepStar_trans h1 h2) h3) h4) h5

/-- `d ≡ 2 (mod 6)`: `⟨0,0,0,6m+8,e⟩ ⊢⁺ ⟨0,0,0,6m+10,e+2m+3⟩`. -/
theorem macroB : ∀ m e, (⟨0, 0, 0, 6*m+8, e⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 6*m+10, e+2*m+3⟩ := by
  intro m e
  have h1 : (⟨0, 0, 0, 6*m+8, e⟩ : Q) [fm]⊢* ⟨0, 6*m+8, 0, 0, e+6*m+8⟩ := by
    have := phase1 (6*m+8) 0 e
    rwa [show (0:ℕ)+(6*m+8) = 6*m+8 from by ring, show e+(6*m+8) = e+6*m+8 from by ring] at this
  have h2 : (⟨0, 6*m+8, 0, 0, e+6*m+8⟩ : Q) [fm]⊢* ⟨1, 6*m+6, 0, 0, e+6*m+7⟩ := by
    have := entry (6*m+6) (e+6*m+7)
    rwa [show (6*m+6)+2 = 6*m+8 from by ring, show (e+6*m+7)+1 = e+6*m+8 from by ring] at this
  have h3 : (⟨1, 6*m+6, 0, 0, e+6*m+7⟩ : Q) [fm]⊢* ⟨1, 0, 2*m+2, 0, e+4*m+5⟩ := by
    have := srchain (2*m+2) 0 0 (e+4*m+5)
    rwa [show (0:ℕ)+3*(2*m+2) = 6*m+6 from by ring, show (e+4*m+5)+(2*m+2) = e+6*m+7 from by ring,
      show (0:ℕ)+(2*m+2) = 2*m+2 from by ring] at this
  have h4 : (⟨1, 0, 2*m+2, 0, e+4*m+5⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 6*m+10, e+2*m+3⟩ := by
    have := cl2 (2*m+2) 0 (e+2*m+3)
    rwa [show (2*m+2)+(e+2*m+3) = e+4*m+5 from by ring,
      show 4*(0+1)+3*(2*m+2) = 6*m+10 from by ring] at this
  exact stepStar_stepPlus_stepPlus (stepStar_trans (stepStar_trans h1 h2) h3) h4

/-!
## Non-halting
-/

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨0, 0, 0, 4, 0⟩ : Q)) (by unfold c₀; execute fm 1)
  apply progress_nonhalt
    (fun q => (∃ m e, q = (⟨0, 0, 0, 6*m+4, e⟩ : Q)) ∨ (∃ m e, q = (⟨0, 0, 0, 6*m+8, e⟩ : Q)))
  · rintro q (⟨m, e, rfl⟩ | ⟨m, e, rfl⟩)
    · exact ⟨_, Or.inr ⟨m, e+2*m+2, rfl⟩, macroA m e⟩
    · refine ⟨⟨0, 0, 0, 6*m+10, e+2*m+3⟩, Or.inl ⟨m+1, e+2*m+3, ?_⟩, macroB m e⟩
      rw [show 6*(m+1)+4 = 6*m+10 from by ring]
  · exact Or.inl ⟨0, 0, rfl⟩

end Sz23_694_unofficial_375
