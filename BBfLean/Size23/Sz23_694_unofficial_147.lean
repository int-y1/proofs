import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #147: [11/315, 9/22, 20/3, 7/2, 33/7]

Vector representation:
```
 0 -2 -1 -1  1
-1  2  0  0 -1
 2 -1  1  0  0
-1  0  0  1  0
 0  1  0 -1  1
```

This Fractran program doesn't halt.

The orbit is recurrent on the canonical family `C(g,k) = (0, 0, 2k+1+g, 6k+5, 0)`.
Each canonical state runs through five phases — a descending `R5R3R2R1R2R1` block that
converts `d` into `e` while shaving `c`, a short turn, an `R3R2R2` up-diagonal that
regrows `b`, an `R3` drain of `b` into `a` and `c`, and finally an `R4` drain of `a`
into `d` — and in two such single macros returns to the family via
`C(g,k) ⊢⁺ C(g+4k+6, k+1)`. Register `d` follows a clean odometer on the numbers
coprime to 6 (alternating `+2`, `+4`) while `c` grows quadratically, so the machine
never halts.

Author: Claude Code (Opus 4.8)
Tokens used: 147208
-/

namespace Sz23_694_unofficial_147

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+2, c+1, d+1, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a+1, b, c, d, e+1⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+2, b, c+1, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+1, c, d, e+1⟩
  | _ => none

/-- `R3` step with `a = 0` (so `R2` cannot pre-empt it). -/
theorem sR3a0 (b c e : ℕ) : (⟨0, b+1, c, 0, e⟩ : Q) [fm]⊢ ⟨2, b, c+1, 0, e⟩ := by simp only [fm]

/-- `R3` step with `e = 0` (so `R2` cannot pre-empt it). -/
theorem sR3e0 (a b c : ℕ) : (⟨a, b+1, c, 0, 0⟩ : Q) [fm]⊢ ⟨a+2, b, c+1, 0, 0⟩ := by simp only [fm]

/-- `R2` step with `d = 0` (so `R1` cannot pre-empt it). -/
theorem sR2 (a b c e : ℕ) : (⟨a+1, b, c, 0, e+1⟩ : Q) [fm]⊢ ⟨a, b+2, c, 0, e⟩ := by simp only [fm]

/-- `R4` step: moves one unit of `a` into `d`. -/
theorem sR4 (a c d : ℕ) : (⟨a+1, 0, c, d, 0⟩ : Q) [fm]⊢ ⟨a, 0, c, d+1, 0⟩ := by rfl

/-- Descent unit (`R5R3R2R1R2R1`): removes 3 from `d` and 1 from `c`, adds 1 to `e`. -/
theorem block (c d e : ℕ) : (⟨0, 0, c+1, d+3, e⟩ : Q) [fm]⊢* ⟨0, 0, c, d, e+1⟩ := by
  step fm; step fm; step fm; step fm; step fm; step fm; finish

/-- Full descent phase: `m` descent units. -/
theorem descent : ∀ m c d e, (⟨0, 0, c+m, d+3*m, e⟩ : Q) [fm]⊢* ⟨0, 0, c, d, e+m⟩ := by
  intro m; induction m with
  | zero => intro c d e; rw [show c+0=c from by ring, show d+3*0=d from by ring,
      show e+0=e from by ring]; exists 0
  | succ m ih =>
    intro c d e
    rw [show c+(m+1)=(c+m)+1 from by ring, show d+3*(m+1)=(d+3*m)+3 from by ring]
    apply stepStar_trans (block (c+m) (d+3*m) e)
    apply stepStar_trans (ih c d (e+1))
    rw [show (e+1)+m = e+(m+1) from by ring]; finish

/-- Turn when the descent lands on `d = 2`. -/
theorem turnE (c e : ℕ) : (⟨0, 0, c, 2, e⟩ : Q) [fm]⊢⁺ ⟨0, 2, c, 0, e⟩ := by
  step fm; step fm; step fm; step fm; step fm; finish

/-- Turn when the descent lands on `d = 1`. -/
theorem turnO (c e : ℕ) : (⟨0, 0, c, 1, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 4, c+1, 0, e⟩ := by
  step fm; step fm; step fm; step fm; finish

/-- Up-diagonal unit (`R3R2R2`): grows `b` by 3 and `c` by 1, consuming 2 of `e`. -/
theorem block2 (b c m : ℕ) : (⟨0, b+1, c, 0, m+2⟩ : Q) [fm]⊢* ⟨0, b+4, c+1, 0, m⟩ := by
  apply stepStar_trans (step_stepStar (sR3a0 b c (m+2)))
  apply stepStar_trans (step_stepStar (sR2 1 b (c+1) (m+1)))
  apply stepStar_trans (step_stepStar (sR2 0 (b+2) (c+1) m))
  rw [show b+2+2 = b+4 from by ring]; finish

/-- Full up-diagonal phase: `j` units, leaving remainder `r` of `e`. -/
theorem growB : ∀ j b c r, (⟨0, b+1, c, 0, 2*j+r⟩ : Q) [fm]⊢* ⟨0, b+1+3*j, c+j, 0, r⟩ := by
  intro j; induction j with
  | zero => intro b c r; rw [show 2*0+r=r from by ring, show b+1+3*0=b+1 from by ring,
      show c+0=c from by ring]; exists 0
  | succ j ih =>
    intro b c r
    rw [show 2*(j+1)+r = (2*j+r)+2 from by ring]
    apply stepStar_trans (block2 b c (2*j+r))
    apply stepStar_trans (ih (b+3) (c+1) r)
    rw [show (b+3)+1+3*j = b+1+3*(j+1) from by ring, show (c+1)+j = c+(j+1) from by ring]; finish

/-- Up-diagonal tail (`R3R2`) consuming the final unit of `e`. -/
theorem tailE (b c : ℕ) : (⟨0, b+1, c, 0, 1⟩ : Q) [fm]⊢* ⟨1, b+2, c+1, 0, 0⟩ := by
  apply stepStar_trans (step_stepStar (sR3a0 b c 1))
  apply stepStar_trans (step_stepStar (sR2 1 b (c+1) 0))
  finish

/-- `R3` drain of `b` into `a` and `c`. -/
theorem bdrain : ∀ b a c, (⟨a, b, c, 0, 0⟩ : Q) [fm]⊢* ⟨a+2*b, 0, c+b, 0, 0⟩ := by
  intro b; induction b with
  | zero => intro a c; rw [show a+2*0=a from by ring, show c+0=c from by ring]; exists 0
  | succ b ih =>
    intro a c
    apply stepStar_trans (step_stepStar (sR3e0 a b c))
    apply stepStar_trans (ih (a+2) (c+1))
    rw [show (a+2)+2*b = a+2*(b+1) from by ring, show (c+1)+b = c+(b+1) from by ring]; finish

/-- `R4` drain of `a` into `d`. -/
theorem adrain : ∀ a c d, (⟨a, 0, c, d, 0⟩ : Q) [fm]⊢* ⟨0, 0, c, d+a, 0⟩ := by
  intro a; induction a with
  | zero => intro c d; rw [show d+0=d from by ring]; exists 0
  | succ a ih =>
    intro c d
    apply stepStar_trans (step_stepStar (sR4 a c d))
    apply stepStar_trans (ih c (d+1))
    rw [show (d+1)+a = d+(a+1) from by ring]; finish

/-- First single macro: `C(g,k) = (0,0,2k+1+g,6k+5,0) ⊢⁺ (0,0,g+4k+4,6k+7,0)`. -/
theorem macroE (k g : ℕ) :
    (⟨0, 0, 2*k+1+g, 6*k+5, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, g+4*k+4, 6*k+7, 0⟩ := by
  have h1 : (⟨0,0,2*k+1+g,6*k+5,0⟩:Q) [fm]⊢* ⟨0,0,g,2,2*k+1⟩ := by
    have h := descent (2*k+1) g 2 0
    rw [show g+(2*k+1)=2*k+1+g from by ring, show 2+3*(2*k+1)=6*k+5 from by ring,
        show 0+(2*k+1)=2*k+1 from by ring] at h
    exact h
  have h2 := turnE g (2*k+1)
  have h3 : (⟨0,2,g,0,2*k+1⟩:Q) [fm]⊢* ⟨0,2+3*k,g+k,0,1⟩ := by
    have h := growB k 1 g 1
    rw [show (1:ℕ)+1=2 from by ring, show (1:ℕ)+1+3*k=2+3*k from by ring] at h
    exact h
  have h4 : (⟨0,2+3*k,g+k,0,1⟩:Q) [fm]⊢* ⟨1,3+3*k,g+k+1,0,0⟩ := by
    have h := tailE (1+3*k) (g+k)
    rw [show (1+3*k)+1=2+3*k from by ring, show (1+3*k)+2=3+3*k from by ring,
        show (g+k)+1=g+k+1 from by ring] at h
    exact h
  have h5 : (⟨1,3+3*k,g+k+1,0,0⟩:Q) [fm]⊢* ⟨7+6*k,0,g+4*k+4,0,0⟩ := by
    have h := bdrain (3+3*k) 1 (g+k+1)
    rw [show (1:ℕ)+2*(3+3*k)=7+6*k from by ring, show (g+k+1)+(3+3*k)=g+4*k+4 from by ring] at h
    exact h
  have h6 : (⟨7+6*k,0,g+4*k+4,0,0⟩:Q) [fm]⊢* ⟨0,0,g+4*k+4,6*k+7,0⟩ := by
    have h := adrain (7+6*k) (g+4*k+4) 0
    rw [show (0:ℕ)+(7+6*k)=6*k+7 from by ring] at h
    exact h
  exact stepStar_stepPlus_stepPlus h1 (stepPlus_stepStar_stepPlus h2
    (stepStar_trans h3 (stepStar_trans h4 (stepStar_trans h5 h6))))

/-- Second single macro: `(0,0,g+4k+4,6k+7,0) ⊢⁺ (0,0,g+6k+9,6k+11,0)`. -/
theorem macroO (k g : ℕ) :
    (⟨0, 0, g+4*k+4, 6*k+7, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, g+6*k+9, 6*k+11, 0⟩ := by
  have h1 : (⟨0,0,g+4*k+4,6*k+7,0⟩:Q) [fm]⊢* ⟨0,0,g+2*k+2,1,2*k+2⟩ := by
    have h := descent (2*k+2) (g+2*k+2) 1 0
    rw [show (g+2*k+2)+(2*k+2)=g+4*k+4 from by ring, show 1+3*(2*k+2)=6*k+7 from by ring,
        show 0+(2*k+2)=2*k+2 from by ring] at h
    exact h
  have h2 : (⟨0,0,g+2*k+2,1,2*k+2⟩:Q) [fm]⊢⁺ ⟨0,4,g+2*k+3,0,2*k+1⟩ := by
    have h := turnO (g+2*k+2) (2*k+1)
    rw [show 2*k+1+1=2*k+2 from by ring, show (g+2*k+2)+1=g+2*k+3 from by ring] at h
    exact h
  have h3 : (⟨0,4,g+2*k+3,0,2*k+1⟩:Q) [fm]⊢* ⟨0,4+3*k,g+3*k+3,0,1⟩ := by
    have h := growB k 3 (g+2*k+3) 1
    rw [show (3:ℕ)+1=4 from by ring, show (3:ℕ)+1+3*k=4+3*k from by ring,
        show (g+2*k+3)+k=g+3*k+3 from by ring] at h
    exact h
  have h4 : (⟨0,4+3*k,g+3*k+3,0,1⟩:Q) [fm]⊢* ⟨1,5+3*k,g+3*k+4,0,0⟩ := by
    have h := tailE (3+3*k) (g+3*k+3)
    rw [show (3+3*k)+1=4+3*k from by ring, show (3+3*k)+2=5+3*k from by ring,
        show (g+3*k+3)+1=g+3*k+4 from by ring] at h
    exact h
  have h5 : (⟨1,5+3*k,g+3*k+4,0,0⟩:Q) [fm]⊢* ⟨11+6*k,0,g+6*k+9,0,0⟩ := by
    have h := bdrain (5+3*k) 1 (g+3*k+4)
    rw [show (1:ℕ)+2*(5+3*k)=11+6*k from by ring, show (g+3*k+4)+(5+3*k)=g+6*k+9 from by ring] at h
    exact h
  have h6 : (⟨11+6*k,0,g+6*k+9,0,0⟩:Q) [fm]⊢* ⟨0,0,g+6*k+9,6*k+11,0⟩ := by
    have h := adrain (11+6*k) (g+6*k+9) 0
    rw [show (0:ℕ)+(11+6*k)=6*k+11 from by ring] at h
    exact h
  exact stepStar_stepPlus_stepPlus h1 (stepPlus_stepStar_stepPlus h2
    (stepStar_trans h3 (stepStar_trans h4 (stepStar_trans h5 h6))))

/-- Full canonical macro: `C(g,k) ⊢⁺ C(g+4k+6, k+1)`. -/
theorem macro2 (k g : ℕ) :
    (⟨0, 0, 2*k+1+g, 6*k+5, 0⟩ : Q) [fm]⊢⁺
      ⟨0, 0, 2*(k+1)+1+(g+4*k+6), 6*(k+1)+5, 0⟩ := by
  have h := stepPlus_trans (macroE k g) (macroO k g)
  rw [show 2*(k+1)+1+(g+4*k+6) = g+6*k+9 from by ring,
      show 6*(k+1)+5 = 6*k+11 from by ring]
  exact h

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨0, 0, 3, 5, 0⟩) (by execute fm 11)
  apply progress_nonhalt_simple (fm := fm) (A := ℕ × ℕ)
    (fun p ↦ (⟨0, 0, 2*p.2+1+p.1, 6*p.2+5, 0⟩ : Q)) (2, 0)
  intro p
  exact ⟨(p.1+4*p.2+6, p.2+1), macro2 p.2 p.1⟩

end Sz23_694_unofficial_147
