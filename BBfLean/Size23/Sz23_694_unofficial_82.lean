import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #82: [1/6, 2/35, 715/2, 1/5, 147/11, 2/39]

Vector representation:
```
-1 -1  0  0  0  0
 1  0 -1 -1  0  0
-1  0  1  0  1  1
 0  0 -1  0  0  0
 0  1  0  2 -1  0
 1 -1  0  0  0 -1
```

This Fractran program doesn't halt.

The reachable orbit visits canonical states `C(m,h) = (0,0,0,0,2m+1,m+1+h)`. Each
macro cycle drains `e` into `b`/`d` (R5), drains the odd register `b` back into `a`
using `m+1` units of `f` (R6/R1), then drains `d` into `e`/`f` (R3/R2), yielding
`C(m,h) ⊢⁺ C(2m+1, 2m+1+h)`. This deterministic two-parameter recurrence never halts.

Author: Claude Opus 4.8
Tokens used: 81880
-/

namespace Sz23_694_unofficial_82

def Q := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e, f⟩ => some ⟨a, b, c, d, e, f⟩
  | ⟨a, b, c+1, d+1, e, f⟩ => some ⟨a+1, b, c, d, e, f⟩
  | ⟨a+1, b, c, d, e, f⟩ => some ⟨a, b, c+1, d, e+1, f+1⟩
  | ⟨a, b, c+1, d, e, f⟩ => some ⟨a, b, c, d, e, f⟩
  | ⟨a, b, c, d, e+1, f⟩ => some ⟨a, b+1, c, d+2, e, f⟩
  | ⟨a, b+1, c, d, e, f+1⟩ => some ⟨a+1, b, c, d, e, f⟩
  | _ => none

/-- Phase A: rule R5 drains `e` into `b` and `d`. -/
theorem r5_chain : ∀ e b d f,
    (⟨0, b, 0, d, e, f⟩ : Q) [fm]⊢* ⟨0, b+e, 0, d+2*e, 0, f⟩ := by
  intro e; induction e with
  | zero => intro b d f; finish
  | succ e ih =>
    intro b d f
    step fm
    apply stepStar_trans (ih (b+1) (d+2) f)
    rw [show (b+1)+e = b+(e+1) from by ring, show (d+2)+2*e = d+2*(e+1) from by ring]; finish

/-- Phase B: rules R6/R1 drain the (odd) register `b`, consuming `m+1` from `f`. -/
theorem b_drain : ∀ m d f,
    (⟨0, 2*m+1, 0, d, 0, f+m+1⟩ : Q) [fm]⊢* ⟨1, 0, 0, d, 0, f⟩ := by
  intro m; induction m with
  | zero =>
    intro d f
    rw [show 2*0+1 = 1 from by ring, show f+0+1 = f+1 from by ring]
    step fm; finish
  | succ m ih =>
    intro d f
    rw [show 2*(m+1)+1 = (2*m+2)+1 from by ring, show f+(m+1)+1 = (f+m+1)+1 from by ring]
    step fm
    rw [show 2*m+2 = (2*m+1)+1 from by ring]
    step fm
    exact ih d f

/-- Phase C: rules R3/R2 drain `d` into `e` and `f`, keeping `a = 1`. -/
theorem c_chain : ∀ d e g,
    (⟨1, 0, 0, d, e, g⟩ : Q) [fm]⊢* ⟨1, 0, 0, 0, e+d, g+d⟩ := by
  intro d; induction d with
  | zero => intro e g; finish
  | succ d ih =>
    intro e g
    step fm; step fm
    apply stepStar_trans (ih (e+1) (g+1))
    rw [show (e+1)+d = e+(d+1) from by ring, show (g+1)+d = g+(d+1) from by ring]; finish

/-- The canonical macro step: `C(m,h) ⊢⁺ C(2m+1, 2m+1+h)`. -/
theorem main_trans (m h : ℕ) :
    (⟨0, 0, 0, 0, 2*m+1, m+1+h⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 0, 4*m+3, h+4*m+3⟩ := by
  have pA : (⟨0, 0, 0, 0, 2*m+1, m+1+h⟩ : Q) [fm]⊢* ⟨0, 2*m+1, 0, 4*m+2, 0, m+1+h⟩ := by
    have h1 := r5_chain (2*m+1) 0 0 (m+1+h)
    rw [show 0+(2*m+1) = 2*m+1 from by ring, show 0+2*(2*m+1) = 4*m+2 from by ring] at h1
    exact h1
  have pB : (⟨0, 2*m+1, 0, 4*m+2, 0, m+1+h⟩ : Q) [fm]⊢* ⟨1, 0, 0, 4*m+2, 0, h⟩ := by
    have h1 := b_drain m (4*m+2) h
    rw [show h+m+1 = m+1+h from by ring] at h1
    exact h1
  have pC : (⟨1, 0, 0, 4*m+2, 0, h⟩ : Q) [fm]⊢* ⟨1, 0, 0, 0, 4*m+2, h+4*m+2⟩ := by
    have h1 := c_chain (4*m+2) 0 h
    rw [show 0+(4*m+2) = 4*m+2 from by ring] at h1
    exact h1
  have pFin : (⟨1, 0, 0, 0, 4*m+2, h+4*m+2⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 0, 4*m+3, h+4*m+3⟩ := by
    step fm; step fm
    rw [show 4*m+2+1 = 4*m+3 from by ring, show h+4*m+2+1 = h+4*m+3 from by ring]; finish
  exact stepStar_stepPlus_stepPlus (stepStar_trans pA (stepStar_trans pB pC)) pFin

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨0, 0, 0, 0, 1, 1⟩) (by execute fm 2)
  apply progress_nonhalt_simple (fm := fm) (A := ℕ × ℕ)
    (fun ⟨m, h⟩ ↦ ⟨0, 0, 0, 0, 2*m+1, m+1+h⟩) ⟨0, 0⟩
  intro ⟨m, h⟩
  refine ⟨⟨2*m+1, 2*m+1+h⟩, ?_⟩
  show (⟨0, 0, 0, 0, 2*m+1, m+1+h⟩ : Q) [fm]⊢⁺
    ⟨0, 0, 0, 0, 2*(2*m+1)+1, (2*m+1)+1+(2*m+1+h)⟩
  rw [show 2*(2*m+1)+1 = 4*m+3 from by ring,
      show (2*m+1)+1+(2*m+1+h) = h+4*m+3 from by ring]
  exact main_trans m h
