import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #338: [4/15, 9/14, 55/2, 7/5, 18/77]

Vector representation:
```
 2 -1 -1  0  0
-1  2  0 -1  0
-1  0  1  0  1
 0  0 -1  1  0
 1  2  0 -1 -1
```

This Fractran program doesn't halt. The orbit settles into the canonical family
`C(m,g) = (0,0,0, 2m+1, m+1+g)` and each macro-step deterministically maps
`C(m,g) ⊢⁺ C(2m+1, 6m+3+g)`, i.e. `(0,0,0,2m+1,m+1+g) ⊢⁺ (0,0,0,4m+3,8m+5+g)`.
The macro decomposes into four phases: an alternating `R5,R2` drain that empties `d`
into `b` (leaving `(1,4m+2,0,0,g)`), an `R3,R1` pump that moves `b` into `a` while
growing `e` (reaching `(4m+3,0,0,0,g+4m+2)`), an `R3` run that moves `a` into `c`
growing `e` again, and an `R4` run that pours `c` back into `d`. Since `d` roughly
doubles (`d ↦ 2d+1`) and `e` keeps growing every macro-step, no register ever drains
to a dead state, so the machine runs forever.

Author: Claude
Tokens used: 106339
-/

namespace Sz23_694_unofficial_338

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d+1, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+1, d, e+1⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b, c, d+1, e+1⟩ => some ⟨a+1, b+2, c, d, e⟩
  | _ => none

/-! Explicit single-step lemmas. The match compiler stalls `step fm`'s `rfl` on a
symbolic `b`/`c` register (pitfall #1), so each rule is proved generically here. -/

theorem sR1 : ∀ a B C d e, (⟨a, B + 1, C + 1, d, e⟩ : Q) [fm]⊢ ⟨a + 2, B, C, d, e⟩ := by
  intro a B C d e; rfl

theorem sR2 : ∀ A b D e, (⟨A + 1, b, 0, D + 1, e⟩ : Q) [fm]⊢ ⟨A, b + 2, 0, D, e⟩ := by
  intro A b D e; rcases b with _ | b <;> rfl

theorem sR3b : ∀ A b e, (⟨A + 1, b, 0, 0, e⟩ : Q) [fm]⊢ ⟨A, b, 1, 0, e + 1⟩ := by
  intro A b e; rcases b with _ | b <;> rfl

theorem sR3c : ∀ A C e, (⟨A + 1, 0, C, 0, e⟩ : Q) [fm]⊢ ⟨A, 0, C + 1, 0, e + 1⟩ := by
  intro A C e; rcases C with _ | C <;> rfl

theorem sR4 : ∀ C d e, (⟨0, 0, C + 1, d, e⟩ : Q) [fm]⊢ ⟨0, 0, C, d + 1, e⟩ := by
  intro C d e; simp [fm]

theorem sR5 : ∀ b D E, (⟨0, b, 0, D + 1, E + 1⟩ : Q) [fm]⊢ ⟨1, b + 2, 0, D, E⟩ := by
  intro b D E; rcases b with _ | b <;> rfl

/-- Phase A drain: one `R5,R2` pair moves 2 out of `d` and 4 into `b`, spending 1 `e`. -/
theorem pairA : ∀ k b d E, (⟨0, b, 0, d + 2 * k, E + k⟩ : Q) [fm]⊢* ⟨0, b + 4 * k, 0, d, E⟩ := by
  intro k; induction k with
  | zero => intro b d E; simp only [Nat.mul_zero, Nat.add_zero]; exists 0
  | succ k ih =>
    intro b d E
    rw [show d + 2 * (k + 1) = (d + 2 * k) + 1 + 1 from by ring,
        show E + (k + 1) = (E + k) + 1 from by ring,
        show b + 4 * (k + 1) = (b + 4) + 4 * k from by ring]
    exact stepStar_trans (step_stepStar (sR5 b (d + 2 * k + 1) (E + k)))
      (stepStar_trans (step_stepStar (sR2 0 (b + 2) (d + 2 * k) (E + k))) (ih (b + 4) d E))

/-- Phase B pump: one `R3,R1` pair moves 1 out of `b` and 1 into `a`, growing `e`. -/
theorem pairB : ∀ k a b e, (⟨a + 1, b + k, 0, 0, e⟩ : Q) [fm]⊢* ⟨a + 1 + k, b, 0, 0, e + k⟩ := by
  intro k; induction k with
  | zero => intro a b e; simp only [Nat.add_zero]; exists 0
  | succ k ih =>
    intro a b e
    rw [show b + (k + 1) = (b + k) + 1 from by ring,
        show a + 1 + (k + 1) = (a + 1) + 1 + k from by ring,
        show e + (k + 1) = (e + 1) + k from by ring]
    exact stepStar_trans (step_stepStar (sR3b a ((b + k) + 1) e))
      (stepStar_trans (step_stepStar (sR1 a (b + k) 0 0 (e + 1))) (ih (a + 1) b (e + 1)))

/-- Phase C run: `R3` moves all of `a` into `c`, growing `e` in lockstep. -/
theorem phaseC : ∀ k c e, (⟨k, 0, c, 0, e⟩ : Q) [fm]⊢* ⟨0, 0, c + k, 0, e + k⟩ := by
  intro k; induction k with
  | zero => intro c e; simp only [Nat.add_zero]; exists 0
  | succ k ih =>
    intro c e
    rw [show c + (k + 1) = (c + 1) + k from by ring,
        show e + (k + 1) = (e + 1) + k from by ring]
    exact stepStar_trans (step_stepStar (sR3c k c e)) (ih (c + 1) (e + 1))

/-- Phase D run: `R4` pours all of `c` into `d`. -/
theorem phaseD : ∀ k d e, (⟨0, 0, k, d, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, d + k, e⟩ := by
  intro k; induction k with
  | zero => intro d e; simp only [Nat.add_zero]; exists 0
  | succ k ih =>
    intro d e
    rw [show d + (k + 1) = (d + 1) + k from by ring]
    exact stepStar_trans (step_stepStar (sR4 k d e)) (ih (d + 1) e)

/-- The canonical macro-step: `C(m,g) ⊢⁺ C(2m+1, 6m+3+g)`. -/
theorem macroStep (m g : ℕ) :
    (⟨0, 0, 0, 2 * m + 1, m + 1 + g⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 4 * m + 3, 8 * m + 5 + g⟩ := by
  have hA : (⟨0, 0, 0, 2 * m + 1, m + 1 + g⟩ : Q) [fm]⊢* ⟨0, 4 * m, 0, 1, 1 + g⟩ := by
    have h := pairA m 0 1 (1 + g)
    rw [show (1 : ℕ) + 2 * m = 2 * m + 1 from by ring,
        show (1 + g) + m = m + 1 + g from by ring,
        show (0 : ℕ) + 4 * m = 4 * m from by ring] at h
    exact h
  have hR5 : (⟨0, 4 * m, 0, 1, 1 + g⟩ : Q) [fm]⊢⁺ ⟨1, 4 * m + 2, 0, 0, g⟩ := by
    rw [show (1 : ℕ) + g = g + 1 from by ring]
    exact step_stepPlus (sR5 (4 * m) 0 g)
  have hB : (⟨1, 4 * m + 2, 0, 0, g⟩ : Q) [fm]⊢* ⟨4 * m + 3, 0, 0, 0, g + 4 * m + 2⟩ := by
    have h := pairB (4 * m + 2) 0 0 g
    rw [show (0 : ℕ) + (4 * m + 2) = 4 * m + 2 from by ring,
        show (0 : ℕ) + 1 + (4 * m + 2) = 4 * m + 3 from by ring,
        show g + (4 * m + 2) = g + 4 * m + 2 from by ring] at h
    exact h
  have hC : (⟨4 * m + 3, 0, 0, 0, g + 4 * m + 2⟩ : Q) [fm]⊢* ⟨0, 0, 4 * m + 3, 0, g + 8 * m + 5⟩ := by
    have h := phaseC (4 * m + 3) 0 (g + 4 * m + 2)
    rw [show (0 : ℕ) + (4 * m + 3) = 4 * m + 3 from by ring,
        show (g + 4 * m + 2) + (4 * m + 3) = g + 8 * m + 5 from by ring] at h
    exact h
  have hD : (⟨0, 0, 4 * m + 3, 0, g + 8 * m + 5⟩ : Q) [fm]⊢* ⟨0, 0, 0, 4 * m + 3, g + 8 * m + 5⟩ := by
    have h := phaseD (4 * m + 3) 0 (g + 8 * m + 5)
    rw [show (0 : ℕ) + (4 * m + 3) = 4 * m + 3 from by ring] at h
    exact h
  rw [show 8 * m + 5 + g = g + 8 * m + 5 from by ring]
  exact stepStar_stepPlus_stepPlus hA
    (stepPlus_stepStar_stepPlus hR5 (stepStar_trans hB (stepStar_trans hC hD)))

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨0, 0, 0, 3, 5⟩ : Q)) (by execute fm 13)
  apply progress_nonhalt_simple (fm := fm) (A := ℕ × ℕ)
    (fun ⟨m, g⟩ ↦ (⟨0, 0, 0, 2 * m + 1, m + 1 + g⟩ : Q)) (1, 3)
  intro ⟨m, g⟩
  refine ⟨(2 * m + 1, 6 * m + 3 + g), ?_⟩
  show (⟨0, 0, 0, 2 * m + 1, m + 1 + g⟩ : Q) [fm]⊢⁺
    ⟨0, 0, 0, 2 * (2 * m + 1) + 1, (2 * m + 1) + 1 + (6 * m + 3 + g)⟩
  rw [show 2 * (2 * m + 1) + 1 = 4 * m + 3 from by ring,
      show (2 * m + 1) + 1 + (6 * m + 3 + g) = 8 * m + 5 + g from by ring]
  exact macroStep m g

end Sz23_694_unofficial_338
