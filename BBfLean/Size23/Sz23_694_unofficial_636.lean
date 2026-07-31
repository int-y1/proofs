import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #636: [9/10, 77/2, 4/21, 5/7, 18/55]

Vector representation:
```
-1  2 -1  0  0
-1  0  0  1  1
 2 -1  0 -1  0
 0  0  1 -1  0
 1  2 -1  0 -1
```

This Fractran program doesn't halt. The orbit settles into the canonical family
`C(m,g) = (0,0,0, 2m+1, m+1+g)` and each macro-step maps
`C(m,g) ⊢⁺ C(2m+1, 6m+3+g)`, i.e. `(0,0,0,2m+1,m+1+g) ⊢⁺ (0,0,0,4m+3,8m+5+g)`.
This is the same canonical family and macro map as the matrix-similar #616/#338, but
here fractions 77/2 and 4/21 are swapped, so rule `X : a↦(d+1,e+1)` has priority over
rule `Y : (b,d)↦a+2`. The macro decomposes into: an `R4` run pouring `d` into `c`
(reaching `(0,0,2m+1,0,m+1+g)`), an `R5,R1` drain emptying `c` into `b` while spending
`e` (reaching `(1,4m+2,0,0,g)`), and finally an interdependent `X/Y` drain that empties
`b` into `d`/`e`. In that last phase `a+b+d` and `a+2b+e` are conserved, so `b` drains to
`0` while `d` grows to `4m+3` and `e` to `8m+5+g`. Since `d` roughly doubles and `e`
grows every macro-step, no register ever drains to a dead state, so the machine runs
forever.

Author: Claude
Tokens used: 59667
-/

namespace Sz23_694_unofficial_636

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b, c+1, d, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+1, e+1⟩
  | ⟨a, b+1, c, d+1, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c+1, d, e+1⟩ => some ⟨a+1, b+2, c, d, e⟩
  | _ => none

/-! Explicit single-step lemmas. The match compiler stalls `step fm`'s `rfl` on a
symbolic register (pitfall #1), so each rule is proved generically here. -/

theorem sR1 : ∀ a b c d e, (⟨a + 1, b, c + 1, d, e⟩ : Q) [fm]⊢ ⟨a, b + 2, c, d, e⟩ := by
  intro a b c d e; rfl

/-- Rule `X` (fraction 77/2): consumes `a`, produces `d` and `e`; needs `c = 0`. -/
theorem sX : ∀ a b d e, (⟨a + 1, b, 0, d, e⟩ : Q) [fm]⊢ ⟨a, b, 0, d + 1, e + 1⟩ := by
  intro a b d e; rcases d with _ | d <;> rfl

/-- Rule `Y` (fraction 4/21): consumes `b` and `d`, produces `a + 2`; needs `a = 0`. -/
theorem sY : ∀ b d e, (⟨0, b + 1, 0, d + 1, e⟩ : Q) [fm]⊢ ⟨2, b, 0, d, e⟩ := by
  intro b d e; rcases b with _ | b <;> rfl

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

/-- One super-round of the final drain: `Y` then two `X` steps, netting
`(0,b+1,0,d+1,e) ⊢* (0,b,0,d+2,e+2)`. `b` drops by 1 while `d,e` grow. -/
theorem superRound : ∀ b d e, (⟨0, b + 1, 0, d + 1, e⟩ : Q) [fm]⊢* ⟨0, b, 0, d + 2, e + 2⟩ := by
  intro b d e
  exact stepStar_trans (step_stepStar (sY b d e))
    (stepStar_trans (step_stepStar (sX 1 b d e))
      (step_stepStar (sX 0 b (d + 1) (e + 1))))

/-- Phase D drain: repeat `superRound` until `b` empties. Conserves `a+b+d` and
`a+2b+e`, so `(0,B,0,d+1,e) ⊢* (0,0,0,d+1+B,e+2B)`. -/
theorem drainChain : ∀ B d e, (⟨0, B, 0, d + 1, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, d + 1 + B, e + 2 * B⟩ := by
  intro B; induction B with
  | zero => intro d e; simp only [Nat.add_zero, Nat.mul_zero]; exists 0
  | succ B ih =>
    intro d e
    rw [show d + 1 + (B + 1) = (d + 1) + 1 + B from by ring,
        show e + 2 * (B + 1) = (e + 2) + 2 * B from by ring]
    exact stepStar_trans (superRound B d e) (ih (d + 1) (e + 2))

/-- The canonical macro-step: `C(m,g) ⊢⁺ C(2m+1, 6m+3+g)`. -/
theorem macroStep (m g : ℕ) :
    (⟨0, 0, 0, 2 * m + 1, m + 1 + g⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 4 * m + 3, 8 * m + 5 + g⟩ := by
  have hA : (⟨0, 0, 0, 2 * m + 1, m + 1 + g⟩ : Q) [fm]⊢* ⟨0, 0, 2 * m + 1, 0, m + 1 + g⟩ := by
    have h := phaseA (2 * m + 1) 0 (m + 1 + g)
    rw [show (0 : ℕ) + (2 * m + 1) = 2 * m + 1 from by ring] at h
    exact h
  have hB : (⟨0, 0, 2 * m + 1, 0, m + 1 + g⟩ : Q) [fm]⊢* ⟨0, 4 * m, 1, 0, g + 1⟩ := by
    have h := pairB m 0 1 (g + 1)
    rw [show (1 : ℕ) + 2 * m = 2 * m + 1 from by ring,
        show (g + 1) + m = m + 1 + g from by ring,
        show (0 : ℕ) + 4 * m = 4 * m from by ring] at h
    exact h
  have hR5 : (⟨0, 4 * m, 1, 0, g + 1⟩ : Q) [fm]⊢⁺ ⟨1, 4 * m + 2, 0, 0, g⟩ :=
    step_stepPlus (sR5 (4 * m) 0 g)
  have hX : (⟨1, 4 * m + 2, 0, 0, g⟩ : Q) [fm]⊢ ⟨0, 4 * m + 2, 0, 1, g + 1⟩ :=
    sX 0 (4 * m + 2) 0 g
  have hD : (⟨0, 4 * m + 2, 0, 1, g + 1⟩ : Q) [fm]⊢* ⟨0, 0, 0, 4 * m + 3, 8 * m + 5 + g⟩ := by
    have h := drainChain (4 * m + 2) 0 (g + 1)
    rw [show (0 : ℕ) + 1 + (4 * m + 2) = 4 * m + 3 from by ring,
        show (g + 1) + 2 * (4 * m + 2) = 8 * m + 5 + g from by ring] at h
    exact h
  exact stepStar_stepPlus_stepPlus (stepStar_trans hA hB)
    (stepPlus_stepStar_stepPlus hR5 (stepStar_trans (step_stepStar hX) hD))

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
