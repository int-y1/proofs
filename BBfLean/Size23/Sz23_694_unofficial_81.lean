import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #81: [1/6, 2/35, 1/5, 715/2, 147/11, 2/39]

Vector representation:
```
-1 -1  0  0  0  0
 1  0 -1 -1  0  0
 0  0 -1  0  0  0
-1  0  1  0  1  1
 0  1  0  2 -1  0
 1 -1  0  0  0 -1
```

This Fractran program doesn't halt.

The reachable orbit repeatedly returns to canonical states `⟨0,0,0,0,2k+1,k+1+g⟩`,
and one macro-step maps `(k,g)` to `(2k+1, g+2k+1)`, so it never halts.

Author: Claude Opus 4.8
Tokens used: 70332
-/

namespace Sz23_694_unofficial_81

def Q := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e, f⟩ => some ⟨a, b, c, d, e, f⟩
  | ⟨a, b, c+1, d+1, e, f⟩ => some ⟨a+1, b, c, d, e, f⟩
  | ⟨a, b, c+1, d, e, f⟩ => some ⟨a, b, c, d, e, f⟩
  | ⟨a+1, b, c, d, e, f⟩ => some ⟨a, b, c+1, d, e+1, f+1⟩
  | ⟨a, b, c, d, e+1, f⟩ => some ⟨a, b+1, c, d+2, e, f⟩
  | ⟨a, b+1, c, d, e, f+1⟩ => some ⟨a+1, b, c, d, e, f⟩
  | _ => none

/-- Phase 1: rule R5 drains `e` into `b` (+1 each) and `d` (+2 each). -/
theorem phase1 : ∀ n b d f, (⟨0, b, 0, d, n, f⟩ : Q) [fm]⊢* ⟨0, b+n, 0, d+2*n, 0, f⟩ := by
  intro n; induction n with
  | zero => intro b d f; exists 0
  | succ n ih =>
    intro b d f
    step fm
    apply stepStar_trans (ih (b+1) (d+2) f)
    rw [show b+1+n = b+(n+1) from by ring, show d+2+2*n = d+2*(n+1) from by ring]; finish

/-- Phase 2a: rounds of R6,R1 each remove 2 from `b` and 1 from `f`. -/
theorem phase2pair : ∀ j b d f, (⟨0, b+2*j, 0, d, 0, f+j⟩ : Q) [fm]⊢* ⟨0, b, 0, d, 0, f⟩ := by
  intro j; induction j with
  | zero => intro b d f; exists 0
  | succ j ih =>
    intro b d f
    rw [show b+2*(j+1) = (b+2*j+1)+1 from by ring, show f+(j+1) = (f+j)+1 from by ring]
    step fm
    rw [show b+2*j+1 = (b+2*j)+1 from by ring]
    step fm
    apply stepStar_trans (ih b d f); finish

/-- Phase 3: rounds of R2,R4 move `d` into `e` and `f` (+1 each). -/
theorem phase3pair : ∀ D e f, (⟨0, 0, 1, D, e, f⟩ : Q) [fm]⊢* ⟨0, 0, 1, 0, e+D, f+D⟩ := by
  intro D; induction D with
  | zero => intro e f; exists 0
  | succ D ih =>
    intro e f
    step fm; step fm
    apply stepStar_trans (ih (e+1) (f+1))
    rw [show e+1+D = e+(D+1) from by ring, show f+1+D = f+(D+1) from by ring]; finish

/-- The canonical family `⟨0,0,0,0,2k+1,k+1+g⟩` maps to itself under one macro-step. -/
theorem main_trans (k g : ℕ) :
    (⟨0, 0, 0, 0, 2*k+1, k+1+g⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 0, 4*k+3, 4*k+3+g⟩ := by
  have p1 : (⟨0, 0, 0, 0, 2*k+1, k+1+g⟩ : Q) [fm]⊢* ⟨0, 2*k+1, 0, 4*k+2, 0, k+1+g⟩ := by
    have h := phase1 (2*k+1) 0 0 (k+1+g)
    rw [Nat.zero_add, Nat.zero_add, show 2*(2*k+1) = 4*k+2 from by ring] at h
    exact h
  have p2 : (⟨0, 2*k+1, 0, 4*k+2, 0, k+1+g⟩ : Q) [fm]⊢* ⟨0, 1, 0, 4*k+2, 0, g+1⟩ := by
    have h := phase2pair k 1 (4*k+2) (g+1)
    rw [show 1+2*k = 2*k+1 from by ring, show (g+1)+k = k+1+g from by ring] at h
    exact h
  have p3 : (⟨0, 1, 0, 4*k+2, 0, g+1⟩ : Q) [fm]⊢* ⟨0, 0, 1, 4*k+2, 1, g+1⟩ := by
    step fm; step fm; finish
  have p4 : (⟨0, 0, 1, 4*k+2, 1, g+1⟩ : Q) [fm]⊢* ⟨0, 0, 1, 0, 4*k+3, 4*k+3+g⟩ := by
    have h := phase3pair (4*k+2) 1 (g+1)
    rw [show 1+(4*k+2) = 4*k+3 from by ring, show (g+1)+(4*k+2) = 4*k+3+g from by ring] at h
    exact h
  have p5 : (⟨0, 0, 1, 0, 4*k+3, 4*k+3+g⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 0, 4*k+3, 4*k+3+g⟩ := by
    step fm; finish
  exact stepStar_stepPlus_stepPlus
    (stepStar_trans p1 (stepStar_trans p2 (stepStar_trans p3 p4))) p5

theorem nonhalt : ¬halts fm c₀ := by
  have key : ¬halts fm (⟨0, 0, 0, 0, 1, 1⟩ : Q) := by
    apply progress_nonhalt_simple (fm := fm) (A := ℕ × ℕ)
      (fun ⟨k, g⟩ ↦ ⟨0, 0, 0, 0, 2*k+1, k+1+g⟩) (0, 0)
    intro ⟨k, g⟩
    refine ⟨(2*k+1, g+2*k+1), ?_⟩
    show (⟨0, 0, 0, 0, 2*k+1, k+1+g⟩ : Q) [fm]⊢⁺
      ⟨0, 0, 0, 0, 2*(2*k+1)+1, (2*k+1)+1+(g+2*k+1)⟩
    rw [show 2*(2*k+1)+1 = 4*k+3 from by ring,
        show (2*k+1)+1+(g+2*k+1) = 4*k+3+g from by ring]
    exact main_trans k g
  exact stepStar_not_halts_not_halts (c₂ := ⟨0, 0, 0, 0, 1, 1⟩) (by execute fm 2) key
