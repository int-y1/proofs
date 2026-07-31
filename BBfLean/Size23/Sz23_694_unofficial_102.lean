import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #102: [1/6, 4/15, 539/2, 3/11, 25/7, 11/5]

Vector representation:
```
-1 -1  0  0  0
 2 -1 -1  0  0
-1  0  0  2  1
 0  1  0  0 -1
 0  0  2 -1  0
 0  0 -1  0  1
```

This Fractran program doesn't halt.

The reachable canonical states have the form `⟨0, 0, 0, D, E⟩` with `E` odd and
`E < D`.  Each such state runs the same macro: pour `e` into `b` (`R4`), drain
`b` in rounds of six against `d` (`R5,R2,R1,R1,R2,R1,R1`), then finish with a
short tail whose shape depends on `E mod 6`.  Writing `E = 6t+r`, the successor
is `E = 6t+1 ↦ (D+7-t, 3)`, `E = 6t+5 ↦ (D+1-t, 1)`, and the growing branch
`E = 6t+3 ↦ (8D-8-8t, 2D-1-2t)`.  Every successor keeps `E` odd and `E < D`, so
the family is closed and `D` grows without bound.

Author: Claude
Tokens used: 135884
-/

namespace Sz23_694_unofficial_102

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+2, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+2, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b, c, d, e+1⟩
  | _ => none

/-!
## Phase primitives
-/

/-- Pour `e` into `b` using `R4`. -/
theorem phaseE2B : ∀ e b d, (⟨0, b, 0, d, e⟩ : Q) [fm]⊢* ⟨0, b+e, 0, d, 0⟩ := by
  intro e; induction' e with e ih <;> intro b d
  · rw [show b+0 = b from by ring]; exists 0
  · step fm
    rw [show b+(e+1) = (b+1)+e from by ring]
    exact ih (b+1) d

/-- Drain `b` in rounds of six against `d` via `R5,R2,R1,R1,R2,R1,R1`. -/
theorem roundB6 : ∀ m b d, (⟨0, b+6*m, 0, d+m, 0⟩ : Q) [fm]⊢* ⟨0, b, 0, d, 0⟩ := by
  intro m; induction' m with m ih <;> intro b d
  · rw [show b+6*0 = b from by ring, show d+0 = d from by ring]; exists 0
  · rw [show b+6*(m+1) = (b+6*m)+6 from by ring, show d+(m+1) = (d+m)+1 from by ring]
    step fm; step fm; step fm; step fm; step fm; step fm; step fm
    exact ih b d

/-- Transfer `d` into `c` via `R5`. -/
theorem d2c : ∀ d c, (⟨0, 0, c, d, 0⟩ : Q) [fm]⊢* ⟨0, 0, c+2*d, 0, 0⟩ := by
  intro d; induction' d with d ih <;> intro c
  · rw [show c+2*0 = c from by ring]; exists 0
  · step fm
    rw [show c+2*(d+1) = (c+2)+2*d from by ring]
    exact ih (c+2)

/-- Tail for `E ≡ 1 (mod 6)` (remainder `b = 1`). -/
theorem tail1 : ∀ d, (⟨0, 1, 0, d+1, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, d+8, 3⟩ := by
  intro d
  step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm
  finish

/-- Tail for `E ≡ 5 (mod 6)` (remainder `b = 5`). -/
theorem tail5 : ∀ d, (⟨0, 5, 0, d+1, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, d+2, 1⟩ := by
  intro d
  step fm; step fm; step fm; step fm; step fm; step fm; step fm
  finish

/-- Opening of the tail for `E ≡ 3 (mod 6)` (remainder `b = 3`). -/
theorem tail3open : ∀ d, (⟨0, 3, 0, d+1, 0⟩ : Q) [fm]⊢* ⟨0, 0, 1, d, 0⟩ := by
  intro d
  step fm; step fm; step fm; step fm
  finish

/-- Opening of the growing phase from a pure `c` state. -/
theorem phase1open : ∀ c, (⟨0, 0, c+2, 0, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, c, 4, 2⟩ := by
  intro c
  step fm; step fm; step fm; step fm; step fm
  finish

/-- Growing rounds `R4,R2,R3,R3` carry `c` into `d` (quadrupled) and `e`. -/
theorem phase1round : ∀ k c d e, (⟨0, 0, c+k, d, e+1⟩ : Q) [fm]⊢* ⟨0, 0, c, d+4*k, e+1+k⟩ := by
  intro k; induction' k with k ih <;> intro c d e
  · rw [show c+0 = c from by ring, show d+4*0 = d from by ring, show e+1+0 = e+1 from by ring]
    exists 0
  · rw [show c+(k+1) = (c+k)+1 from by ring]
    step fm; step fm; step fm; step fm
    rw [show d+4*(k+1) = (d+4)+4*k from by ring, show e+1+(k+1) = (e+1)+1+k from by ring]
    exact ih c (d+4) (e+1)

/-- The growing phase: `⟨0,0,c+2,0,0⟩ ↦ ⟨0,0,0,4c+4,c+2⟩`. -/
theorem phase1 : ∀ c, (⟨0, 0, c+2, 0, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 4*c+4, c+2⟩ := by
  intro c
  apply stepPlus_stepStar_stepPlus (phase1open c)
  have h := phase1round c 0 4 1
  rw [show (0:ℕ)+c = c from by ring, show (1:ℕ)+1 = 2 from by ring,
      show (4:ℕ)+4*c = 4*c+4 from by ring, show (1:ℕ)+1+c = c+2 from by ring] at h
  exact h

/-- Full tail for `E ≡ 3 (mod 6)`. -/
theorem tail3full : ∀ d, (⟨0, 3, 0, d+2, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 8*d+8, 2*d+3⟩ := by
  intro d
  have h1 : (⟨0, 3, 0, d+2, 0⟩ : Q) [fm]⊢* ⟨0, 0, 1, d+1, 0⟩ := by
    have := tail3open (d+1); rwa [show (d+1)+1 = d+2 from by ring] at this
  have h2 : (⟨0, 0, 1, d+1, 0⟩ : Q) [fm]⊢* ⟨0, 0, 2*d+3, 0, 0⟩ := by
    have := d2c (d+1) 1; rwa [show 1+2*(d+1) = 2*d+3 from by ring] at this
  have h3 : (⟨0, 0, 2*d+3, 0, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 8*d+8, 2*d+3⟩ := by
    have := phase1 (2*d+1)
    rwa [show (2*d+1)+2 = 2*d+3 from by ring, show 4*(2*d+1)+4 = 8*d+8 from by ring] at this
  exact stepStar_stepPlus_stepPlus (stepStar_trans h1 h2) h3

/-!
## Macro transitions between canonical states
-/

/-- `E = 6t+1 ↦ (D+7-t, 3)`, with `D = t+g+1`. -/
theorem macroR1 : ∀ t g, (⟨0, 0, 0, t+g+1, 6*t+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, g+8, 3⟩ := by
  intro t g
  have h1 : (⟨0, 0, 0, t+g+1, 6*t+1⟩ : Q) [fm]⊢* ⟨0, 6*t+1, 0, t+g+1, 0⟩ := by
    have := phaseE2B (6*t+1) 0 (t+g+1); rwa [show 0+(6*t+1) = 6*t+1 from by ring] at this
  have h2 : (⟨0, 6*t+1, 0, t+g+1, 0⟩ : Q) [fm]⊢* ⟨0, 1, 0, g+1, 0⟩ := by
    have := roundB6 t 1 (g+1)
    rwa [show 1+6*t = 6*t+1 from by ring, show (g+1)+t = t+g+1 from by ring] at this
  exact stepStar_stepPlus_stepPlus (stepStar_trans h1 h2) (tail1 g)

/-- `E = 6t+5 ↦ (D+1-t, 1)`, with `D = t+g+1`. -/
theorem macroR5 : ∀ t g, (⟨0, 0, 0, t+g+1, 6*t+5⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, g+2, 1⟩ := by
  intro t g
  have h1 : (⟨0, 0, 0, t+g+1, 6*t+5⟩ : Q) [fm]⊢* ⟨0, 6*t+5, 0, t+g+1, 0⟩ := by
    have := phaseE2B (6*t+5) 0 (t+g+1); rwa [show 0+(6*t+5) = 6*t+5 from by ring] at this
  have h2 : (⟨0, 6*t+5, 0, t+g+1, 0⟩ : Q) [fm]⊢* ⟨0, 5, 0, g+1, 0⟩ := by
    have := roundB6 t 5 (g+1)
    rwa [show 5+6*t = 6*t+5 from by ring, show (g+1)+t = t+g+1 from by ring] at this
  exact stepStar_stepPlus_stepPlus (stepStar_trans h1 h2) (tail5 g)

/-- `E = 6t+3 ↦ (8D-8-8t, 2D-1-2t)`, with `D = t+g+2`. -/
theorem macroR3 : ∀ t g, (⟨0, 0, 0, t+g+2, 6*t+3⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 8*g+8, 2*g+3⟩ := by
  intro t g
  have h1 : (⟨0, 0, 0, t+g+2, 6*t+3⟩ : Q) [fm]⊢* ⟨0, 6*t+3, 0, t+g+2, 0⟩ := by
    have := phaseE2B (6*t+3) 0 (t+g+2); rwa [show 0+(6*t+3) = 6*t+3 from by ring] at this
  have h2 : (⟨0, 6*t+3, 0, t+g+2, 0⟩ : Q) [fm]⊢* ⟨0, 3, 0, g+2, 0⟩ := by
    have := roundB6 t 3 (g+2)
    rwa [show 3+6*t = 6*t+3 from by ring, show (g+2)+t = t+g+2 from by ring] at this
  exact stepStar_stepPlus_stepPlus (stepStar_trans h1 h2) (tail3full g)

/-!
## Non-halting
-/

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨0, 0, 0, 2, 1⟩ : Q)) (by unfold c₀; execute fm 1)
  apply progress_nonhalt (fun q => ∃ D E, q = (⟨0, 0, 0, D, E⟩ : Q) ∧ Odd E ∧ E < D)
  · rintro q ⟨D, E, rfl, ⟨k, rfl⟩, hlt⟩
    rcases (by omega : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2) with hk | hk | hk
    · obtain ⟨t, rfl⟩ : ∃ t, k = 3*t := ⟨k/3, by omega⟩
      obtain ⟨g, rfl⟩ : ∃ g, D = t+g+1 := ⟨D-t-1, by omega⟩
      refine ⟨⟨0, 0, 0, g+8, 3⟩, ⟨g+8, 3, rfl, ⟨1, by ring⟩, by omega⟩, ?_⟩
      have h := macroR1 t g
      rwa [show 6*t+1 = 2*(3*t)+1 from by ring] at h
    · obtain ⟨t, rfl⟩ : ∃ t, k = 3*t+1 := ⟨k/3, by omega⟩
      obtain ⟨g, rfl⟩ : ∃ g, D = t+g+2 := ⟨D-t-2, by omega⟩
      refine ⟨⟨0, 0, 0, 8*g+8, 2*g+3⟩, ⟨8*g+8, 2*g+3, rfl, ⟨g+1, by ring⟩, by omega⟩, ?_⟩
      have h := macroR3 t g
      rwa [show 6*t+3 = 2*(3*t+1)+1 from by ring] at h
    · obtain ⟨t, rfl⟩ : ∃ t, k = 3*t+2 := ⟨k/3, by omega⟩
      obtain ⟨g, rfl⟩ : ∃ g, D = t+g+1 := ⟨D-t-1, by omega⟩
      refine ⟨⟨0, 0, 0, g+2, 1⟩, ⟨g+2, 1, rfl, ⟨0, by ring⟩, by omega⟩, ?_⟩
      have h := macroR5 t g
      rwa [show 6*t+5 = 2*(3*t+2)+1 from by ring] at h
  · exact ⟨2, 1, rfl, ⟨0, by ring⟩, by omega⟩

end Sz23_694_unofficial_102
