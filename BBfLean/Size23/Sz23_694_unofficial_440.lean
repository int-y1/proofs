import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #440: [63/10, 143/2, 28/33, 5/7, 21/13]

Vector representation:
```
-1  2 -1  1  0  0
-1  0  0  0  1  1
 2 -1  0  1 -1  0
 0  0  1 -1  0  0
 0  1  0  1  0 -1
```

This Fractran program doesn't halt. The orbit funnels into the canonical family
`C(m,g) = (0,0,0, 2m+2, m+2, g+1)` (states with `a=b=c=0`, satisfying `d = 2e-2`),
starting from `C(0,1) = (0,0,0,2,2,2)`. From each canonical state the machine runs
one clean macro-cycle: rule R4 transfers all of `d` into `c`; a short `R5,R3`
prelude opens the cycle; then `m+1` interleaved `R1,R1,R3` rounds drain `c` and `e`
together (this is why the invariant `d=2e-2` keeps them synchronized to reach zero
simultaneously); then `3m+3` interleaved `R2,R2,R3` rounds drain `b`; and a final
`R2,R2` closes the cycle. The net effect is the total affine map
`C(m,g) ⊢⁺ C(3m+3, g+6m+7)` (registers `d,e` roughly triple each cycle), so the
machine grows without bound and never halts.

Author: Claude
Tokens used: 112806
-/

namespace Sz23_694_unofficial_440

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b, c+1, d, e, f⟩ => some ⟨a, b+2, c, d+1, e, f⟩
  | ⟨a+1, b, c, d, e, f⟩ => some ⟨a, b, c, d, e+1, f+1⟩
  | ⟨a, b+1, c, d, e+1, f⟩ => some ⟨a+2, b, c, d+1, e, f⟩
  | ⟨a, b, c, d+1, e, f⟩ => some ⟨a, b, c+1, d, e, f⟩
  | ⟨a, b, c, d, e, f+1⟩ => some ⟨a, b+1, c, d+1, e, f⟩
  | _ => none

/-- Phase 1: rule R4 transfers all of `d` into `c` (when `a=b=0`). -/
theorem transferDC (k : ℕ) : ∀ c e f : ℕ,
    (⟨0, 0, c, k, e, f⟩ : Q) [fm]⊢* ⟨0, 0, c + k, 0, e, f⟩ := by
  induction' k with k ih <;> intro c e f
  · finish
  · step fm
    have h := ih (c + 1) e f
    rw [show c + (k + 1) = c + 1 + k from by ring]
    exact h

/-- One Phase-2 round: `R1, R1, R3` (needs `c ≥ 2`, `e ≥ 1`). -/
theorem p2round (B c d e f : ℕ) :
    (⟨2, B, c + 1 + 1, d, e + 1, f⟩ : Q) [fm]⊢* ⟨2, B + 3, c, d + 3, e, f⟩ := by
  step fm
  step fm
  step fm
  finish

/-- Phase 2: `n` interleaved `R1,R1,R3` rounds, draining `c` (by `2n`) and `e` (by `n`). -/
theorem phase2 (n : ℕ) : ∀ B d f : ℕ,
    (⟨2, B, 2 * n, d, n, f⟩ : Q) [fm]⊢* ⟨2, B + 3 * n, 0, d + 3 * n, 0, f⟩ := by
  induction' n with n ih <;> intro B d f
  · finish
  · rw [show 2 * (n + 1) = 2 * n + 1 + 1 from by ring]
    apply stepStar_trans (p2round B (2 * n) d n f)
    have h := ih (B + 3) (d + 3) f
    rw [show B + 3 * (n + 1) = B + 3 + 3 * n from by ring,
        show d + 3 * (n + 1) = d + 3 + 3 * n from by ring]
    exact h

/-- One Phase-3 round: `R2, R2, R3` (needs `c = 0`, `b ≥ 1`). -/
theorem p3round (B d e f : ℕ) :
    (⟨2, B + 1, 0, d, e, f⟩ : Q) [fm]⊢* ⟨2, B, 0, d + 1, e + 1, f + 2⟩ := by
  step fm
  step fm
  step fm
  finish

/-- Phase 3: `n` interleaved `R2,R2,R3` rounds, draining `b` (by `n`). -/
theorem phase3 (n : ℕ) : ∀ B d e f : ℕ,
    (⟨2, B + n, 0, d, e, f⟩ : Q) [fm]⊢* ⟨2, B, 0, d + n, e + n, f + 2 * n⟩ := by
  induction' n with n ih <;> intro B d e f
  · finish
  · rw [show B + (n + 1) = B + n + 1 from by ring]
    apply stepStar_trans (p3round (B + n) d e f)
    have h := ih B (d + 1) (e + 1) (f + 2)
    rw [show d + (n + 1) = d + 1 + n from by ring,
        show e + (n + 1) = e + 1 + n from by ring,
        show f + 2 * (n + 1) = f + 2 + 2 * n from by ring]
    exact h

/-- The canonical macro-cycle `C(m,g) ⊢⁺ C(3m+3, g+6m+7)`. -/
theorem macroStep (m g : ℕ) :
    (⟨0, 0, 0, 2 * m + 2, m + 2, g + 1⟩ : Q) [fm]⊢⁺
      ⟨0, 0, 0, 6 * m + 8, 3 * m + 5, g + 6 * m + 8⟩ := by
  refine stepStar_stepPlus_stepPlus (transferDC (2 * m + 2) 0 (m + 2) (g + 1)) ?_
  step fm
  step fm
  rw [show (0 + (2 * m + 2) : ℕ) = 2 * (m + 1) from by ring]
  apply stepStar_trans (phase2 (m + 1) 0 2 g)
  apply stepStar_trans (phase3 (3 * (m + 1)) 0 (2 + 3 * (m + 1)) 0 g)
  rw [show (2 + 3 * (m + 1)) + 3 * (m + 1) = 6 * m + 8 from by ring,
      show (0 + 3 * (m + 1) : ℕ) = 3 * m + 3 from by ring,
      show g + 2 * (3 * (m + 1)) = g + 6 * m + 6 from by ring]
  step fm
  step fm
  finish

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨0, 0, 0, 2, 2, 2⟩) (by execute fm 5)
  apply progress_nonhalt_simple (fm := fm) (A := ℕ × ℕ)
    (fun p ↦ ⟨0, 0, 0, 2 * p.1 + 2, p.1 + 2, p.2 + 1⟩) (0, 1)
  rintro ⟨m, g⟩
  refine ⟨(3 * m + 3, g + 6 * m + 7), ?_⟩
  show (⟨0, 0, 0, 2 * m + 2, m + 2, g + 1⟩ : Q) [fm]⊢⁺
    ⟨0, 0, 0, 2 * (3 * m + 3) + 2, (3 * m + 3) + 2, (g + 6 * m + 7) + 1⟩
  rw [show 2 * (3 * m + 3) + 2 = 6 * m + 8 from by ring,
      show (3 * m + 3) + 2 = 3 * m + 5 from by ring,
      show (g + 6 * m + 7) + 1 = g + 6 * m + 8 from by ring]
  exact macroStep m g

end Sz23_694_unofficial_440
