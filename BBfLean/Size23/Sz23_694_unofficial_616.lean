import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #616: [9/10, 4/21, 77/2, 5/7, 18/55]

Vector representation:
```
-1  2 -1  0  0
 2 -1  0 -1  0
-1  0  0  1  1
 0  0  1 -1  0
 1  2 -1  0 -1
```

This Fractran program doesn't halt. The orbit settles into the canonical family
`C(m,g) = (0,0,0, 2m+1, m+1+g)` and each macro-step deterministically maps
`C(m,g) ⊢⁺ C(2m+1, 6m+3+g)`, i.e. `(0,0,0,2m+1,m+1+g) ⊢⁺ (0,0,0,4m+3,8m+5+g)`.
The macro decomposes into four phases: an `R4` run that pours `d` into `c`
(reaching `(0,0,2m+1,0,m+1+g)`), an alternating `R5,R1` drain that empties `c`
into `b` while spending `e` (reaching `(1,4m+2,0,0,g)`), an `R3,R2` pump that moves
`b` into `a` while growing `e` (reaching `(4m+3,0,0,0,g+4m+2)`), and an `R3` run that
pours `a` back into `d` and `e`. Since `d` roughly doubles (`d ↦ 2d+1`) and `e` keeps
growing every macro-step, no register ever drains to a dead state, so the machine
runs forever. (This is the same canonical family and macro map as the matrix-similar
#338, but the fraction order flips rule priority so the phase lemmas are re-derived.)

Author: Claude
Tokens used: 81113
-/

namespace Sz23_694_unofficial_616

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b, c+1, d, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b+1, c, d+1, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+1, e+1⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c+1, d, e+1⟩ => some ⟨a+1, b+2, c, d, e⟩
  | _ => none

/-! Explicit single-step lemmas. The match compiler stalls `step fm`'s `rfl` on a
symbolic register (pitfall #1), so each rule is proved generically here. -/

theorem sR1 : ∀ a b c d e, (⟨a + 1, b, c + 1, d, e⟩ : Q) [fm]⊢ ⟨a, b + 2, c, d, e⟩ := by
  intro a b c d e; rfl

theorem sR2 : ∀ a b d e, (⟨a, b + 1, 0, d + 1, e⟩ : Q) [fm]⊢ ⟨a + 2, b, 0, d, e⟩ := by
  intro a b d e; rcases a with _ | a <;> rfl

theorem sR3c : ∀ a b e, (⟨a + 1, b, 0, 0, e⟩ : Q) [fm]⊢ ⟨a, b, 0, 1, e + 1⟩ := by
  intro a b e; rcases b with _ | b <;> rfl

theorem sR3d : ∀ a d e, (⟨a + 1, 0, 0, d, e⟩ : Q) [fm]⊢ ⟨a, 0, 0, d + 1, e + 1⟩ := by
  intro a d e; rcases d with _ | d <;> rfl

theorem sR4 : ∀ c d e, (⟨0, 0, c, d + 1, e⟩ : Q) [fm]⊢ ⟨0, 0, c + 1, d, e⟩ := by
  intro c d e; simp [fm]

theorem sR5 : ∀ b c e, (⟨0, b, c + 1, 0, e + 1⟩ : Q) [fm]⊢ ⟨1, b + 2, c, 0, e⟩ := by
  intro b c e; rcases b with _ | b <;> rfl

/-- Phase A: `R4` pours all of `d` into `c`. -/
theorem phaseA : ∀ k c e, (⟨0, 0, c, k, e⟩ : Q) [fm]⊢* ⟨0, 0, c + k, 0, e⟩ := by
  intro k; induction k with
  | zero => intro c e; simp only [Nat.add_zero]; exists 0
  | succ k ih =>
    intro c e
    rw [show c + (k + 1) = (c + 1) + k from by ring]
    exact stepStar_trans (step_stepStar (sR4 c k e)) (ih (c + 1) e)

/-- Phase B drain: one `R5,R1` pair moves 2 out of `c`, 4 into `b`, spending 1 `e`. -/
theorem pairB : ∀ j b c E, (⟨0, b, c + 2 * j, 0, E + j⟩ : Q) [fm]⊢* ⟨0, b + 4 * j, c, 0, E⟩ := by
  intro j; induction j with
  | zero => intro b c E; simp only [Nat.mul_zero, Nat.add_zero]; exists 0
  | succ j ih =>
    intro b c E
    rw [show c + 2 * (j + 1) = (c + 2 * j) + 1 + 1 from by ring,
        show E + (j + 1) = (E + j) + 1 from by ring,
        show b + 4 * (j + 1) = (b + 4) + 4 * j from by ring]
    exact stepStar_trans (step_stepStar (sR5 b ((c + 2 * j) + 1) (E + j)))
      (stepStar_trans (step_stepStar (sR1 0 (b + 2) (c + 2 * j) 0 (E + j))) (ih (b + 4) c E))

/-- Phase C pump: one `R3,R2` pair moves 1 out of `b`, 1 into `a`, growing `e`. -/
theorem pairsC : ∀ k A e, (⟨A + 1, k, 0, 0, e⟩ : Q) [fm]⊢* ⟨A + 1 + k, 0, 0, 0, e + k⟩ := by
  intro k; induction k with
  | zero => intro A e; simp only [Nat.add_zero]; exists 0
  | succ k ih =>
    intro A e
    rw [show A + 1 + (k + 1) = (A + 1) + 1 + k from by ring,
        show e + (k + 1) = (e + 1) + k from by ring]
    exact stepStar_trans (step_stepStar (sR3c A (k + 1) e))
      (stepStar_trans (step_stepStar (sR2 A k 0 (e + 1))) (ih (A + 1) (e + 1)))

/-- Phase D run: `R3` pours all of `a` into `d` and `e`. -/
theorem phaseD : ∀ k d e, (⟨k, 0, 0, d, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, d + k, e + k⟩ := by
  intro k; induction k with
  | zero => intro d e; simp only [Nat.add_zero]; exists 0
  | succ k ih =>
    intro d e
    rw [show d + (k + 1) = (d + 1) + k from by ring,
        show e + (k + 1) = (e + 1) + k from by ring]
    exact stepStar_trans (step_stepStar (sR3d k d e)) (ih (d + 1) (e + 1))

/-- The canonical macro-step: `C(m,g) ⊢⁺ C(2m+1, 6m+3+g)`. -/
theorem macroStep (m g : ℕ) :
    (⟨0, 0, 0, 2 * m + 1, m + 1 + g⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 4 * m + 3, 8 * m + 5 + g⟩ := by
  have hA : (⟨0, 0, 0, 2 * m + 1, m + 1 + g⟩ : Q) [fm]⊢* ⟨0, 4 * m, 1, 0, g + 1⟩ := by
    have h1 := phaseA (2 * m + 1) 0 (m + 1 + g)
    have h2 := pairB m 0 1 (g + 1)
    rw [show (0 : ℕ) + (2 * m + 1) = 2 * m + 1 from by ring] at h1
    rw [show (1 : ℕ) + 2 * m = 2 * m + 1 from by ring,
        show (g + 1) + m = m + 1 + g from by ring,
        show (0 : ℕ) + 4 * m = 4 * m from by ring] at h2
    exact stepStar_trans h1 h2
  have hR5 : (⟨0, 4 * m, 1, 0, g + 1⟩ : Q) [fm]⊢⁺ ⟨1, 4 * m + 2, 0, 0, g⟩ :=
    step_stepPlus (sR5 (4 * m) 0 g)
  have hB : (⟨1, 4 * m + 2, 0, 0, g⟩ : Q) [fm]⊢* ⟨4 * m + 3, 0, 0, 0, g + 4 * m + 2⟩ := by
    have h := pairsC (4 * m + 2) 0 g
    rw [show (0 : ℕ) + 1 + (4 * m + 2) = 4 * m + 3 from by ring,
        show g + (4 * m + 2) = g + 4 * m + 2 from by ring] at h
    exact h
  have hD : (⟨4 * m + 3, 0, 0, 0, g + 4 * m + 2⟩ : Q) [fm]⊢* ⟨0, 0, 0, 4 * m + 3, 8 * m + 5 + g⟩ := by
    have h := phaseD (4 * m + 3) 0 (g + 4 * m + 2)
    rw [show (0 : ℕ) + (4 * m + 3) = 4 * m + 3 from by ring,
        show (g + 4 * m + 2) + (4 * m + 3) = 8 * m + 5 + g from by ring] at h
    exact h
  exact stepStar_stepPlus_stepPlus hA
    (stepPlus_stepStar_stepPlus hR5 (stepStar_trans hB hD))

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨0, 0, 0, 3, 5⟩ : Q)) (by execute fm 10)
  apply progress_nonhalt_simple (fm := fm) (A := ℕ × ℕ)
    (fun ⟨m, g⟩ ↦ (⟨0, 0, 0, 2 * m + 1, m + 1 + g⟩ : Q)) (1, 3)
  intro ⟨m, g⟩
  refine ⟨(2 * m + 1, 6 * m + 3 + g), ?_⟩
  show (⟨0, 0, 0, 2 * m + 1, m + 1 + g⟩ : Q) [fm]⊢⁺
    ⟨0, 0, 0, 2 * (2 * m + 1) + 1, (2 * m + 1) + 1 + (6 * m + 3 + g)⟩
  rw [show 2 * (2 * m + 1) + 1 = 4 * m + 3 from by ring,
      show (2 * m + 1) + 1 + (6 * m + 3 + g) = 8 * m + 5 + g from by ring]
  exact macroStep m g
