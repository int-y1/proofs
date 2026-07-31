import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #269: [308/15, 9/26, 35/2, 13/11, 39/7]

Vector representation:
```
 2 -1 -1  1  1  0
-1  2  0  0  0 -1
-1  0  1  1  0  0
 0  0  0  0 -1  1
 0  1  0 -1  0  1
```

This Fractran program doesn't halt.

The orbit is recurrent on the canonical family `C(c,d,e) = (0,0,c,d,e,0)`. Each canonical
state runs one macro: an `R4` drain of `e` into `f` (`(0,0,c,d,e,0) ⊢* (0,0,c,d,0,e)`), a
single `R5` step `(0,0,c,d+1,0,e) ⊢ (0,1,c,d,0,e+1)`, and then a coupled `R1/R2/R3` drain
that empties `b`, `c` and `f` back to a canonical state. That drain obeys one universal law
`(a,b,c,d,e,f) ⊢* (0,0, a+b+c+f, a+d+3b+5f, b+e+2f, 0)` (the composite measure `a+3b+6f`
falls by exactly one per step), giving the clean autonomous recurrence
`c ↦ c+e+2`, `d ↦ d+5e+7`, `e ↦ 2e+3`. The invariant `1 ≤ c ∧ 1 ≤ d ∧ e+2 ≤ 2c` is
preserved under this map, so the machine iterates forever and never halts.

Author: Claude Code (Opus 4.8)
Tokens used: 166407
-/

namespace Sz23_694_unofficial_269

def Q := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e, f⟩ => some ⟨a+2, b, c, d+1, e+1, f⟩
  | ⟨a+1, b, c, d, e, f+1⟩ => some ⟨a, b+2, c, d, e, f⟩
  | ⟨a+1, b, c, d, e, f⟩ => some ⟨a, b, c+1, d+1, e, f⟩
  | ⟨a, b, c, d, e+1, f⟩ => some ⟨a, b, c, d, e, f+1⟩
  | ⟨a, b, c, d+1, e, f⟩ => some ⟨a, b+1, c, d, e, f+1⟩
  | _ => none

/-- Phase 1 (`R4`): drain register `e` into `f`. -/
theorem edrain : ∀ e c d, (⟨0, 0, c, d, e, 0⟩ : Q) [fm]⊢* ⟨0, 0, c, d, 0, e⟩ := by
  have gen : ∀ e c d f, (⟨0, 0, c, d, e, f⟩ : Q) [fm]⊢* ⟨0, 0, c, d, 0, f + e⟩ := by
    intro e; induction e with
    | zero => intro c d f; exists 0
    | succ e ih =>
      intro c d f
      step fm
      apply stepStar_trans (ih c d (f + 1)); ring_nf; finish
  intro e c d
  have h := gen e c d 0
  rwa [Nat.zero_add] at h

/-- The coupled `R1/R2/R3` drain. From any state with `a + 2c ≥ f + 1` and `a + b ≥ 1 ∨ f = 0`
the machine reaches the canonical state `(0,0, a+b+c+f, a+d+3b+5f, b+e+2f, 0)`. The composite
measure `a + 3b + 6f` decreases by exactly one per step. -/
theorem drain : ∀ n a b c d e f, a + 3 * b + 6 * f ≤ n → a + 2 * c ≥ f + 1 →
    (a + b ≥ 1 ∨ f = 0) →
    (⟨a, b, c, d, e, f⟩ : Q) [fm]⊢* ⟨0, 0, a + b + c + f, a + d + 3 * b + 5 * f, b + e + 2 * f, 0⟩ := by
  intro n
  induction n with
  | zero =>
    intro a b c d e f hle hpre hnz
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    have hf : f = 0 := by omega
    subst ha; subst hb; subst hf
    simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add]
    finish
  | succ n ih =>
    intro a b c d e f hle hpre hnz
    rcases b with _ | b
    · rcases a with _ | a
      · -- a = 0, b = 0: terminal (forces f = 0)
        have hf : f = 0 := by omega
        subst hf
        simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add]
        finish
      · rcases f with _ | f
        · -- R3
          step fm
          apply stepStar_trans (ih a 0 (c + 1) (d + 1) e 0 (by omega) (by omega) (by omega))
          ring_nf; finish
        · -- R2
          step fm
          apply stepStar_trans (ih a 2 c d e f (by omega) (by omega) (by omega))
          ring_nf; finish
    · rcases c with _ | c
      · rcases a with _ | a
        · -- a = 0, b ≥ 1, c = 0: contradicts a + 2c ≥ f + 1
          exfalso; omega
        · rcases f with _ | f
          · -- R3
            step fm
            apply stepStar_trans (ih a (b + 1) 1 (d + 1) e 0 (by omega) (by omega) (by omega))
            ring_nf; finish
          · -- R2
            step fm
            apply stepStar_trans (ih a (b + 3) 0 d e f (by omega) (by omega) (by omega))
            ring_nf; finish
      · -- R1
        step fm
        apply stepStar_trans (ih (a + 2) b c (d + 1) (e + 1) f (by omega) (by omega) (by omega))
        ring_nf; finish

/-- The canonical macro: `(0,0,c,d+1,e,0) ⊢⁺ (0,0, c+e+2, (d+5e+7)+1, 2e+3, 0)`. -/
theorem macroStep (c d e : ℕ) (he : e + 2 ≤ 2 * c) :
    (⟨0, 0, c, d + 1, e, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, c + e + 2, d + 5 * e + 7 + 1, 2 * e + 3, 0⟩ := by
  apply stepStar_stepPlus_stepPlus (edrain e c (d + 1))
  step fm
  apply stepStar_trans (drain (6 * e + 9) 0 1 c d 0 (e + 1) (by omega) (by omega) (by omega))
  ring_nf; finish

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨0, 0, 3, 8, 3, 0⟩ : Q)) (by execute fm 11)
  apply progress_nonhalt (fm := fm)
    (P := fun q ↦ ∃ c d e, q = (⟨0, 0, c, d + 1, e, 0⟩ : Q) ∧ 1 ≤ c ∧ e + 2 ≤ 2 * c)
  · rintro q ⟨c, d, e, rfl, hc, he⟩
    exact ⟨_, ⟨c + e + 2, d + 5 * e + 7, 2 * e + 3, rfl, by omega, by omega⟩, macroStep c d e he⟩
  · exact ⟨3, 7, 3, rfl, by omega, by omega⟩

end Sz23_694_unofficial_269
