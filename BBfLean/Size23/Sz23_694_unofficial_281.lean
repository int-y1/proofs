import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #281: [35/6, 121/2, 2/385, 15/11, 28/3]

Vector representation:
```
-1 -1  1  1  0
-1  0  0  0  2
 1  0 -1 -1 -1
 0  1  1  0 -1
 2 -1  0  1  0
```

This Fractran program doesn't halt.

The orbit is recurrent on the canonical family `C(g,k) = (1, 0, 6k+2+g, 6k+2, 0)`.
Each macro runs through six phases — a `d`-drain (`R2`/`R3`), an `e`-drain into
`b,c` (`R4`), and a `b`-conversion (`R5`/`R1` rounds with an `R5`/`R2` or `R5`/`R1`
tail selected by `b mod 3`) — done twice, returning to the family via
`C(g,k) ⊢⁺ C(g+8k+7, k+1)`. Register `d` follows a clean period-6 odometer while
`c` grows quadratically and `e` funnels between the phases, so the machine never
halts.

Author: Claude Code (Opus 4.8)
Tokens used: 103081
-/

namespace Sz23_694_unofficial_281

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c+1, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d, e+2⟩
  | ⟨a, b, c+1, d+1, e+1⟩ => some ⟨a+1, b, c, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b+1, c+1, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+2, b, c, d+1, e⟩
  | _ => none

/-- `d`-drain (`R3`/`R2` alternation): each pair moves one unit of `d` into `e`
(net `+1`) and consumes one unit of `c`. -/
theorem drain : ∀ D c e, (⟨0, 0, c + D, D, e + 1⟩ : Q) [fm]⊢* ⟨0, 0, c, 0, e + 1 + D⟩ := by
  intro D; induction D with
  | zero =>
    intro c e
    rw [show c + 0 = c from by ring, show e + 1 + 0 = e + 1 from by ring]; exists 0
  | succ D ih =>
    intro c e
    rw [show c + (D + 1) = (c + D) + 1 from by ring]
    step fm
    step fm
    apply stepStar_trans (ih c (e + 1))
    rw [show e + 1 + (D + 1) = e + 1 + 1 + D from by ring]; finish

/-- `e`-drain (`R4`): each step moves one unit of `e` into `b` and `c`. -/
theorem draineE : ∀ E b c, (⟨0, b, c, 0, E⟩ : Q) [fm]⊢* ⟨0, b + E, c + E, 0, 0⟩ := by
  intro E; induction E with
  | zero =>
    intro b c
    rw [show b + 0 = b from by ring, show c + 0 = c from by ring]; exists 0
  | succ E ih =>
    intro b c
    step fm
    apply stepStar_trans (ih (b + 1) (c + 1))
    rw [show b + 1 + E = b + (E + 1) from by ring,
        show c + 1 + E = c + (E + 1) from by ring]; finish

/-- `b`-conversion rounds (`R5`,`R1`,`R1`): each round removes 3 from `b`, adds 2 to
`c` and 3 to `d`. -/
theorem rounds : ∀ m b c d, (⟨0, b + 3 * m, c, d, 0⟩ : Q) [fm]⊢* ⟨0, b, c + 2 * m, d + 3 * m, 0⟩ := by
  intro m; induction m with
  | zero =>
    intro b c d
    rw [show b + 3 * 0 = b from by ring, show c + 2 * 0 = c from by ring,
        show d + 3 * 0 = d from by ring]; exists 0
  | succ m ih =>
    intro b c d
    rw [show b + 3 * (m + 1) = (b + 3 * m) + 3 from by ring]
    step fm
    step fm
    step fm
    apply stepStar_trans (ih b (c + 2) (d + 3))
    rw [show c + 2 + 2 * m = c + 2 * (m + 1) from by ring,
        show d + 3 + 3 * m = d + 3 * (m + 1) from by ring]; finish

/-- `b ≡ 1 (mod 3)` tail: final `R5`/`R2`/`R2`, landing in a `d`-drain start state. -/
theorem tail1 : ∀ c d, (⟨0, 1, c, d, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, c, d + 1, 4⟩ := by
  intro c d
  step fm
  step fm
  step fm
  finish

/-- `b ≡ 2 (mod 3)` tail: final `R5`/`R1`, landing on the next canonical state. -/
theorem tail2 : ∀ c d, (⟨0, 2, c, d, 0⟩ : Q) [fm]⊢⁺ ⟨1, 0, c + 1, d + 2, 0⟩ := by
  intro c d
  step fm
  step fm
  finish

/-- Full canonical macro: `C(g,k) ⊢⁺ C(g+8k+7, k+1)`. -/
theorem macroStep (k g : ℕ) :
    (⟨1, 0, 6 * k + 2 + g, 6 * k + 2, 0⟩ : Q) [fm]⊢⁺ ⟨1, 0, 14 * k + 15 + g, 6 * k + 8, 0⟩ := by
  -- Phase 1: R2, then d-drain to (0,0,g,0,6k+4)
  have p1 : (⟨0, 0, 6 * k + 2 + g, 6 * k + 2, 2⟩ : Q) [fm]⊢* ⟨0, 0, g, 0, 6 * k + 4⟩ := by
    have h := drain (6 * k + 2) g 1
    rwa [show 1 + 1 + (6 * k + 2) = 6 * k + 4 from by ring,
         show g + (6 * k + 2) = 6 * k + 2 + g from by ring,
         show (1 : ℕ) + 1 = 2 from by ring] at h
  -- Phase 2: e-drain to (0,6k+4,g+6k+4,0,0)
  have p2 : (⟨0, 0, g, 0, 6 * k + 4⟩ : Q) [fm]⊢* ⟨0, 6 * k + 4, g + (6 * k + 4), 0, 0⟩ := by
    have h := draineE (6 * k + 4) 0 g
    rwa [show 0 + (6 * k + 4) = 6 * k + 4 from by ring] at h
  -- Phase 3: rounds (2k+1) to (0,1,g+10k+6,6k+3,0)
  have p3 : (⟨0, 6 * k + 4, g + (6 * k + 4), 0, 0⟩ : Q) [fm]⊢*
      ⟨0, 1, g + 10 * k + 6, 6 * k + 3, 0⟩ := by
    have h := rounds (2 * k + 1) 1 (g + (6 * k + 4)) 0
    rwa [show 1 + 3 * (2 * k + 1) = 6 * k + 4 from by ring,
         show g + (6 * k + 4) + 2 * (2 * k + 1) = g + 10 * k + 6 from by ring,
         show 0 + 3 * (2 * k + 1) = 6 * k + 3 from by ring] at h
  -- Phase 4: tail1 to (0,0,g+10k+6,6k+4,4)
  have p4 : (⟨0, 1, g + 10 * k + 6, 6 * k + 3, 0⟩ : Q) [fm]⊢⁺
      ⟨0, 0, g + 10 * k + 6, 6 * k + 4, 4⟩ := by
    have h := tail1 (g + 10 * k + 6) (6 * k + 3)
    rwa [show 6 * k + 3 + 1 = 6 * k + 4 from by ring] at h
  -- Phase 5: d-drain to (0,0,g+4k+2,0,6k+8)
  have p5 : (⟨0, 0, g + 10 * k + 6, 6 * k + 4, 4⟩ : Q) [fm]⊢*
      ⟨0, 0, g + 4 * k + 2, 0, 6 * k + 8⟩ := by
    have h := drain (6 * k + 4) (g + 4 * k + 2) 3
    rwa [show g + 4 * k + 2 + (6 * k + 4) = g + 10 * k + 6 from by ring,
         show (3 : ℕ) + 1 = 4 from by ring,
         show 3 + 1 + (6 * k + 4) = 6 * k + 8 from by ring] at h
  -- Phase 6: e-drain to (0,6k+8,g+10k+10,0,0)
  have p6 : (⟨0, 0, g + 4 * k + 2, 0, 6 * k + 8⟩ : Q) [fm]⊢*
      ⟨0, 6 * k + 8, g + 10 * k + 10, 0, 0⟩ := by
    have h := draineE (6 * k + 8) 0 (g + 4 * k + 2)
    rwa [show 0 + (6 * k + 8) = 6 * k + 8 from by ring,
         show g + 4 * k + 2 + (6 * k + 8) = g + 10 * k + 10 from by ring] at h
  -- Phase 7: rounds (2k+2) to (0,2,g+14k+14,6k+6,0)
  have p7 : (⟨0, 6 * k + 8, g + 10 * k + 10, 0, 0⟩ : Q) [fm]⊢*
      ⟨0, 2, g + 14 * k + 14, 6 * k + 6, 0⟩ := by
    have h := rounds (2 * k + 2) 2 (g + 10 * k + 10) 0
    rwa [show 2 + 3 * (2 * k + 2) = 6 * k + 8 from by ring,
         show g + 10 * k + 10 + 2 * (2 * k + 2) = g + 14 * k + 14 from by ring,
         show 0 + 3 * (2 * k + 2) = 6 * k + 6 from by ring] at h
  -- Phase 8: tail2 to (1,0,g+14k+15,6k+8,0)
  have p8 : (⟨0, 2, g + 14 * k + 14, 6 * k + 6, 0⟩ : Q) [fm]⊢⁺
      ⟨1, 0, 14 * k + 15 + g, 6 * k + 8, 0⟩ := by
    have h := tail2 (g + 14 * k + 14) (6 * k + 6)
    rwa [show g + 14 * k + 14 + 1 = 14 * k + 15 + g from by ring,
         show 6 * k + 6 + 2 = 6 * k + 8 from by ring] at h
  -- Compose: R2 opener + all phases
  refine stepStar_stepPlus_stepPlus ?_ p8
  refine stepStar_trans ?_ p7
  refine stepStar_trans ?_ p6
  refine stepStar_trans ?_ p5
  refine (stepPlus_stepStar (stepStar_stepPlus_stepPlus ?_ p4))
  refine stepStar_trans ?_ p3
  refine stepStar_trans ?_ p2
  -- opener R2 from C(g,k), then p1
  have opener : (⟨1, 0, 6 * k + 2 + g, 6 * k + 2, 0⟩ : Q) [fm]⊢* ⟨0, 0, 6 * k + 2 + g, 6 * k + 2, 2⟩ := by
    step fm; finish
  exact stepStar_trans opener p1

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨1, 0, 3, 2, 0⟩) (by execute fm 5)
  apply progress_nonhalt_simple (fm := fm) (A := ℕ × ℕ)
    (fun p ↦ (⟨1, 0, 6 * p.2 + 2 + p.1, 6 * p.2 + 2, 0⟩ : Q)) (1, 0)
  intro p
  obtain ⟨g, k⟩ := p
  refine ⟨(g + 8 * k + 7, k + 1), ?_⟩
  show (⟨1, 0, 6 * k + 2 + g, 6 * k + 2, 0⟩ : Q) [fm]⊢⁺
      ⟨1, 0, 6 * (k + 1) + 2 + (g + 8 * k + 7), 6 * (k + 1) + 2, 0⟩
  rw [show 6 * (k + 1) + 2 + (g + 8 * k + 7) = 14 * k + 15 + g from by ring,
      show 6 * (k + 1) + 2 = 6 * k + 8 from by ring]
  exact macroStep k g

end Sz23_694_unofficial_281
