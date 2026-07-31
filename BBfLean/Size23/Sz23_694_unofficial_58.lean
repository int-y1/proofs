import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #58: [1/30, 21/2, 16/77, 5/7, 44/5]

Vector representation:
```
-1 -1 -1  0  0
-1  1  0  1  0
 4  0  0 -1 -1
 0  0  1 -1  0
 2  0 -1  0  1
```

This Fractran program doesn't halt.

The orbit is recurrent on the canonical family `C(m,k) = (0, 4k+1+m, 0, 6k+1, 0)`.
Each canonical state runs through four phases — an `R4` c-fill, an `R5/R1` drain,
and an `R2/R3` up-diagonal — and, in two such single macros, returns to the family
via `C(m,k) ⊢⁺ C(m+8k+8, k+1)`. Register `d` follows a clean odometer on the numbers
coprime to 6 while `b` grows quadratically, so the machine never halts.

Author: Claude Code (Opus 4.8)
Tokens used: 120985
-/

namespace Sz23_694_unofficial_58

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c+1, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d+1, e⟩
  | ⟨a, b, c, d+1, e+1⟩ => some ⟨a+4, b, c, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+2, b, c, d, e+1⟩
  | _ => none

/-- c-fill phase (`R4`): each step moves one unit of `d` into `c`. -/
theorem fill : ∀ d b c, (⟨0, b, c, d, 0⟩ : Q) [fm]⊢* ⟨0, b, c + d, 0, 0⟩ := by
  intro d; induction d with
  | zero => intro b c; rw [show c + 0 = c from by ring]; exists 0
  | succ d ih =>
    intro b c
    step fm
    apply stepStar_trans (ih b (c + 1))
    rw [show (c + 1) + d = c + (d + 1) from by ring]; finish

/-- Pure drain phase: each round (`R5`, `R1`, `R1`) removes 2 from `b`, 3 from `c`,
and adds one unit of `e`. -/
theorem rounds : ∀ q b c e, (⟨0, b + 2 * q, c + 3 * q, 0, e⟩ : Q) [fm]⊢* ⟨0, b, c, 0, e + q⟩ := by
  intro q; induction q with
  | zero =>
    intro b c e
    rw [show b + 2 * 0 = b from by ring, show c + 3 * 0 = c from by ring,
        show e + 0 = e from by ring]; exists 0
  | succ q ih =>
    intro b c e
    rw [show b + 2 * (q + 1) = (b + 2 * q) + 2 from by ring,
        show c + 3 * (q + 1) = (c + 3 * q) + 3 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih b c (e + 1))
    rw [show (e + 1) + q = e + (q + 1) from by ring]; finish

/-- `R2` run: drains `a` into `b` and `d`. -/
theorem r2run : ∀ a b d e, (⟨a, b, 0, d, e⟩ : Q) [fm]⊢* ⟨0, b + a, 0, d + a, e⟩ := by
  intro a; induction a with
  | zero => intro b d e; rw [show b + 0 = b from by ring, show d + 0 = d from by ring]; exists 0
  | succ a ih =>
    intro b d e
    step fm
    apply stepStar_trans (ih (b + 1) (d + 1) e)
    rw [show (b + 1) + a = b + (a + 1) from by ring,
        show (d + 1) + a = d + (a + 1) from by ring]; finish

/-- Up-diagonal phase (`R2`/`R3`): consumes all of `e`, growing `b` and `d`. -/
theorem phase3 : ∀ e0 a b d,
    (⟨a + 1, b, 0, d, e0⟩ : Q) [fm]⊢* ⟨0, b + (a + 1) + 4 * e0, 0, d + (a + 1) + 3 * e0, 0⟩ := by
  intro e0; induction e0 with
  | zero =>
    intro a b d
    have h := r2run (a + 1) b d 0
    rw [show b + (a + 1) + 4 * 0 = b + (a + 1) from by ring,
        show d + (a + 1) + 3 * 0 = d + (a + 1) from by ring]
    exact h
  | succ e0 ih =>
    intro a b d
    have hrun := r2run (a + 1) b d (e0 + 1)
    have hR3 : (⟨0, b + (a + 1), 0, d + (a + 1), e0 + 1⟩ : Q) [fm]⊢* ⟨4, b + (a + 1), 0, d + a, e0⟩ := by
      step fm; finish
    have hih := ih 3 (b + (a + 1)) (d + a)
    have hchain := stepStar_trans hrun (stepStar_trans hR3 hih)
    rwa [show (b + (a + 1)) + (3 + 1) + 4 * e0 = b + (a + 1) + 4 * (e0 + 1) from by ring,
         show (d + a) + (3 + 1) + 3 * e0 = d + (a + 1) + 3 * (e0 + 1) from by ring] at hchain

/-- First single macro: `C(m,k) = (0, 4k+1+m, 0, 6k+1, 0) ⊢⁺ (0, 8k+7+m, 0, 6k+5, 0)`. -/
theorem macroB (m k : ℕ) :
    (⟨0, 4 * k + 1 + m, 0, 6 * k + 1, 0⟩ : Q) [fm]⊢⁺ ⟨0, 8 * k + 7 + m, 0, 6 * k + 5, 0⟩ := by
  have h1 : (⟨0, 4 * k + 1 + m, 0, 6 * k + 1, 0⟩ : Q) [fm]⊢* ⟨0, 4 * k + 1 + m, 6 * k + 1, 0, 0⟩ := by
    have h := fill (6 * k + 1) (4 * k + 1 + m) 0
    rwa [show (0 : ℕ) + (6 * k + 1) = 6 * k + 1 from by ring] at h
  have h2 : (⟨0, 4 * k + 1 + m, 6 * k + 1, 0, 0⟩ : Q) [fm]⊢* ⟨0, m + 1, 1, 0, 2 * k⟩ := by
    have h := rounds (2 * k) (m + 1) 1 0
    rwa [show (m + 1) + 2 * (2 * k) = 4 * k + 1 + m from by ring,
         show (1 : ℕ) + 3 * (2 * k) = 6 * k + 1 from by ring,
         show (0 : ℕ) + 2 * k = 2 * k from by ring] at h
  have h3 : (⟨0, m + 1, 1, 0, 2 * k⟩ : Q) [fm]⊢⁺ ⟨2, m + 1, 0, 0, 2 * k + 1⟩ := by
    step fm; finish
  have h4 : (⟨2, m + 1, 0, 0, 2 * k + 1⟩ : Q) [fm]⊢* ⟨0, 8 * k + 7 + m, 0, 6 * k + 5, 0⟩ := by
    have h := phase3 (2 * k + 1) 1 (m + 1) 0
    rw [show (m + 1) + (1 + 1) + 4 * (2 * k + 1) = 8 * k + 7 + m from by ring,
        show (0 : ℕ) + (1 + 1) + 3 * (2 * k + 1) = 6 * k + 5 from by ring,
        show (1 : ℕ) + 1 = 2 from by ring] at h
    exact h
  exact stepStar_stepPlus_stepPlus h1 (stepStar_stepPlus_stepPlus h2 (stepPlus_stepStar_stepPlus h3 h4))

/-- Second single macro: `(0, 8k+7+m, 0, 6k+5, 0) ⊢⁺ (0, 12k+13+m, 0, 6k+7, 0)`. -/
theorem macroA (m k : ℕ) :
    (⟨0, 8 * k + 7 + m, 0, 6 * k + 5, 0⟩ : Q) [fm]⊢⁺ ⟨0, 12 * k + 13 + m, 0, 6 * k + 7, 0⟩ := by
  have h1 : (⟨0, 8 * k + 7 + m, 0, 6 * k + 5, 0⟩ : Q) [fm]⊢* ⟨0, 8 * k + 7 + m, 6 * k + 5, 0, 0⟩ := by
    have h := fill (6 * k + 5) (8 * k + 7 + m) 0
    rwa [show (0 : ℕ) + (6 * k + 5) = 6 * k + 5 from by ring] at h
  have h2 : (⟨0, 8 * k + 7 + m, 6 * k + 5, 0, 0⟩ : Q) [fm]⊢* ⟨0, 4 * k + 5 + m, 2, 0, 2 * k + 1⟩ := by
    have h := rounds (2 * k + 1) (4 * k + 5 + m) 2 0
    rwa [show (4 * k + 5 + m) + 2 * (2 * k + 1) = 8 * k + 7 + m from by ring,
         show (2 : ℕ) + 3 * (2 * k + 1) = 6 * k + 5 from by ring,
         show (0 : ℕ) + (2 * k + 1) = 2 * k + 1 from by ring] at h
  have h3 : (⟨0, 4 * k + 5 + m, 2, 0, 2 * k + 1⟩ : Q) [fm]⊢⁺ ⟨1, 4 * k + 4 + m, 0, 0, 2 * k + 2⟩ := by
    rw [show 4 * k + 5 + m = (4 * k + 4 + m) + 1 from by ring]
    step fm; step fm; finish
  have h4 : (⟨1, 4 * k + 4 + m, 0, 0, 2 * k + 2⟩ : Q) [fm]⊢* ⟨0, 12 * k + 13 + m, 0, 6 * k + 7, 0⟩ := by
    have h := phase3 (2 * k + 2) 0 (4 * k + 4 + m) 0
    rw [show (4 * k + 4 + m) + (0 + 1) + 4 * (2 * k + 2) = 12 * k + 13 + m from by ring,
        show (0 : ℕ) + (0 + 1) + 3 * (2 * k + 2) = 6 * k + 7 from by ring,
        show (0 : ℕ) + 1 = 1 from by ring] at h
    exact h
  exact stepStar_stepPlus_stepPlus h1 (stepStar_stepPlus_stepPlus h2 (stepPlus_stepStar_stepPlus h3 h4))

/-- Full canonical macro: `C(m,k) ⊢⁺ C(m+8k+8, k+1)`. -/
theorem macro2 (m k : ℕ) :
    (⟨0, 4 * k + 1 + m, 0, 6 * k + 1, 0⟩ : Q) [fm]⊢⁺
      ⟨0, 4 * (k + 1) + 1 + (m + 8 * k + 8), 0, 6 * (k + 1) + 1, 0⟩ := by
  have h := stepPlus_trans (macroB m k) (macroA m k)
  rwa [show 4 * (k + 1) + 1 + (m + 8 * k + 8) = 12 * k + 13 + m from by ring,
       show 6 * (k + 1) + 1 = 6 * k + 7 from by ring]

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨0, 1, 0, 1, 0⟩) (by execute fm 1)
  apply progress_nonhalt_simple (fm := fm) (A := ℕ × ℕ)
    (fun p ↦ (⟨0, 4 * p.2 + 1 + p.1, 0, 6 * p.2 + 1, 0⟩ : Q)) (0, 0)
  intro p
  exact ⟨(p.1 + 8 * p.2 + 8, p.2 + 1), macro2 p.1 p.2⟩

end Sz23_694_unofficial_58
