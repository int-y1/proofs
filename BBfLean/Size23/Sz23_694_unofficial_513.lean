import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #513: [7/30, 11/2, 12/77, 25/11, 154/5]

Vector representation:
```
-1 -1 -1  1  0
-1  0  0  0  1
 2  1  0 -1 -1
 0  0  2  0 -1
 1  0 -1  1  1
```

This Fractran program doesn't halt.

The orbit visits canonical states `(0, D, 0, 0, A)` with `A = D + 1 + s` for some
slack `s ≥ 0`, and the "size" register `D` evolves by the deterministic, strictly
increasing recurrence `D ↦ ⌊3D/2⌋ + 1`. Each macro step first drains `e` into `c`
(via `R4`, giving `c = 2A`), fires `R5`, then repeatedly runs the super-round
`R1,R3,R1,R1,R5`, which turns `(1,b+2,c+4,d,1)` into `(1,b,c,d+3,1)`, draining `D`
by 2 and `c` by 4 while growing `d` by 3 per round. A short parity-specific tail
(`b` ends at 0 for even `D`, at 1 for odd `D`) drains the remaining `c` and then
transfers `d` back into `b` (the size register) and `e`, landing on the next
canonical state: even `D = 2k ↦ (3k+1, 3k+3)`, odd `D = 2k+1 ↦ (3k+2, 3k+3)`. This
machine is matrix-similar to #452 but with a different rule priority (the two are
not functionally conjugate), so the phases were re-derived directly. Since every
canonical state maps totally to a strictly larger canonical state, the machine
never halts.

Author: Claude (Opus 4.8)
Tokens used: 98823
-/

namespace Sz23_694_unofficial_513

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c+1, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b, c, d+1, e+1⟩ => some ⟨a+2, b+1, c, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+2, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+1, b, c, d+1, e+1⟩
  | _ => none

/-- Phase A: R4 loop drains `e` into `c` (each unit of `e` adds 2 to `c`). -/
theorem phaseA : ∀ A c b, (⟨0, b, c, 0, A⟩ : Q) [fm]⊢* ⟨0, b, c + 2*A, 0, 0⟩ := by
  intro A
  induction' A with A ih <;> intro c b
  · finish
  · step fm
    apply stepStar_trans (ih (c+2) b)
    rw [show c + 2*(A+1) = (c+2) + 2*A from by ring]
    finish

/-- `R5` opening: `(0,b,c+1,0,0) ⊢ (1,b,c,1,1)`. -/
theorem openR5 : ∀ b c, (⟨0, b, c+1, 0, 0⟩ : Q) [fm]⊢ ⟨1, b, c, 1, 1⟩ := by
  intro b c; rfl

/-- One super-round `R1,R3,R1,R1,R5`: `(1,b+2,c+4,d,1) ⊢* (1,b,c,d+3,1)`. -/
theorem round : ∀ b c d, (⟨1, b+2, c+4, d, 1⟩ : Q) [fm]⊢* ⟨1, b, c, d+3, 1⟩ := by
  intro b c d
  execute fm 5

/-- Bulk phase: `j` super-rounds. -/
theorem bulk : ∀ j b c d, (⟨1, b + 2*j, c + 4*j, d, 1⟩ : Q) [fm]⊢* ⟨1, b, c, d + 3*j, 1⟩ := by
  intro j
  induction' j with j ih <;> intro b c d
  · finish
  · rw [show b + 2*(j+1) = (b + 2*j) + 2 from by ring,
        show c + 4*(j+1) = (c + 4*j) + 4 from by ring,
        show d + 3*(j+1) = (d + 3) + 3*j from by ring]
    exact stepStar_trans (round (b + 2*j) (c + 4*j) d) (ih b c (d+3))

/-- Even-`D` tail step: `(1,0,c,d,1) ⊢ (0,0,c,d,2)` (R2, since `b = 0`). -/
theorem stepR2b : ∀ c d, (⟨1, 0, c, d, 1⟩ : Q) [fm]⊢ ⟨0, 0, c, d, 2⟩ := by
  intro c d; rfl

/-- Even-`D` tail c-drain (`R3,R1,R2`), holding `e = 2` and `d` fixed. -/
theorem cdrainA : ∀ c d, (⟨0, 0, c, d+1, 2⟩ : Q) [fm]⊢* ⟨0, 0, 0, d+1, 2⟩ := by
  intro c
  induction' c with c ih <;> intro d
  · finish
  · step fm; step fm; step fm
    exact ih d

/-- Odd-`D` tail step: `(1,1,c+1,d,1) ⊢ (0,0,c,d+1,1)` (R1). -/
theorem stepR1c : ∀ c d, (⟨1, 1, c+1, d, 1⟩ : Q) [fm]⊢ ⟨0, 0, c, d+1, 1⟩ := by
  intro c d; rfl

/-- Odd-`D` tail c-drain (`R3,R1,R2`), holding `e = 1` and `d` fixed. -/
theorem cdrainB : ∀ c d, (⟨0, 0, c, d+1, 1⟩ : Q) [fm]⊢* ⟨0, 0, 0, d+1, 1⟩ := by
  intro c
  induction' c with c ih <;> intro d
  · finish
  · step fm; step fm; step fm
    exact ih d

/-- Final drain: transfer `d` into `b` (the size register) and `e` (`R3,R2,R2`). -/
theorem ddrain : ∀ d b e, (⟨0, b, 0, d, e+1⟩ : Q) [fm]⊢* ⟨0, b+d, 0, 0, e+1+d⟩ := by
  intro d
  induction' d with d ih <;> intro b e
  · finish
  · step fm; step fm; step fm
    rw [show b + (d+1) = (b+1) + d from by ring,
        show e+1 + (d+1) = (e+1)+1 + d from by ring]
    exact ih (b+1) (e+1)

/-- Even-`D` macro: `(0,2k,0,0,2k+1+s) ⊢* (0,3k+1,0,0,3k+3)`. -/
theorem evenMacro : ∀ k s, (⟨0, 2*k, 0, 0, 2*k+1+s⟩ : Q) [fm]⊢* ⟨0, 3*k+1, 0, 0, 3*k+3⟩ := by
  intro k s
  have h1 := phaseA (2*k+1+s) 0 (2*k)
  rw [show (0:ℕ) + 2*(2*k+1+s) = (4*k+2*s+1) + 1 from by ring] at h1
  have h2 := openR5 (2*k) (4*k+2*s+1)
  have h3 := bulk k 0 (2*s+1) 1
  rw [show (0:ℕ) + 2*k = 2*k from by ring,
      show (2*s+1) + 4*k = 4*k+2*s+1 from by ring,
      show 1 + 3*k = 3*k+1 from by ring] at h3
  have h4 := stepR2b (2*s+1) (3*k+1)
  have h5 := cdrainA (2*s+1) (3*k)
  have h6 := ddrain (3*k+1) 0 1
  rw [show (0:ℕ) + (3*k+1) = 3*k+1 from by ring,
      show 1+1 + (3*k+1) = 3*k+3 from by ring] at h6
  exact stepStar_trans h1 (stepStar_trans (step_stepStar h2)
    (stepStar_trans h3 (stepStar_trans (step_stepStar h4) (stepStar_trans h5 h6))))

/-- Odd-`D` macro: `(0,2k+1,0,0,2k+2+s) ⊢* (0,3k+2,0,0,3k+3)`. -/
theorem oddMacro : ∀ k s, (⟨0, 2*k+1, 0, 0, 2*k+2+s⟩ : Q) [fm]⊢* ⟨0, 3*k+2, 0, 0, 3*k+3⟩ := by
  intro k s
  have h1 := phaseA (2*k+2+s) 0 (2*k+1)
  rw [show (0:ℕ) + 2*(2*k+2+s) = (4*k+2*s+3) + 1 from by ring] at h1
  have h2 := openR5 (2*k+1) (4*k+2*s+3)
  have h3 := bulk k 1 (2*s+3) 1
  rw [show 1 + 2*k = 2*k+1 from by ring,
      show (2*s+3) + 4*k = 4*k+2*s+3 from by ring,
      show 1 + 3*k = 3*k+1 from by ring] at h3
  have h4 := stepR1c (2*s+2) (3*k+1)
  rw [show (2*s+2) + 1 = 2*s+3 from by ring,
      show (3*k+1) + 1 = 3*k+2 from by ring] at h4
  have h5 := cdrainB (2*s+2) (3*k+1)
  have h6 := ddrain (3*k+2) 0 0
  rw [show (0:ℕ) + (3*k+2) = 3*k+2 from by ring,
      show 0+1 + (3*k+2) = 3*k+3 from by ring] at h6
  exact stepStar_trans h1 (stepStar_trans (step_stepStar h2)
    (stepStar_trans h3 (stepStar_trans (step_stepStar h4) (stepStar_trans h5 h6))))

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨0, 1, 0, 0, 3⟩) (by execute fm 10)
  apply progress_nonhalt (fun q => ∃ D s, 1 ≤ D ∧ q = (⟨0, D, 0, 0, D+1+s⟩ : Q))
  · rintro q ⟨D, s, hD, rfl⟩
    obtain ⟨k, hk | hk⟩ : ∃ k, D = 2*k ∨ D = 2*k + 1 := ⟨D/2, by omega⟩
    · subst hk
      refine ⟨⟨0, 3*k+1, 0, 0, 3*k+3⟩, ⟨3*k+1, 1, by omega, rfl⟩, ?_⟩
      exact stepStar_stepPlus (evenMacro k s) (by intro h; simp only [Prod.mk.injEq] at h; omega)
    · subst hk
      refine ⟨⟨0, 3*k+2, 0, 0, 3*k+3⟩, ⟨3*k+2, 0, by omega, rfl⟩, ?_⟩
      exact stepStar_stepPlus (oddMacro k s) (by intro h; simp only [Prod.mk.injEq] at h; omega)
  · exact ⟨1, 1, by omega, rfl⟩

end Sz23_694_unofficial_513
