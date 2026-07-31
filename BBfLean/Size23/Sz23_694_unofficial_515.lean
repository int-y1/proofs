import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #515: [7/30, 11979/2, 4/35, 5/11, 2/3]

Vector representation:
```
-1 -1 -1  1  0
-1  2  0  0  3
 2  0 -1 -1  0
 0  0  1  0 -1
 1 -1  0  0  0
```

This Fractran program doesn't halt.

## Orbit structure

Writing states as `(a,b,c,d,e)`, after a 92-step bootstrap the orbit enters the
canonical family `(0, B, 0, 0, E)` (only `b` and `e` nonzero), which is closed
under a fully understood macro that multiplies the size registers by `5/3`. One
macro round runs four phases: (1) `R4` moves all of `e` into `c`, giving
`(0,B,E,0,0)`; (2) `R5` then `R1` open the drain; (3) an `R3,R1,R1` super-round
repeated `⌊(E-1)/3⌋` times drains `(b,c)` into `d`, followed by a short
residue-dependent tail selected by `E mod 3`; (4) an `R4,R3,R2,R2` growth block
repeated `d` times converts `d` back into `b` (`×4`) and `e` (`×5`), landing on
the next canonical `(0,B',0,0,E')`. The reachable region `E ≥ B ∧ 3B ≥ 2E+8` is
closed under this macro (both `B` and `E` grow like `(5/3)ⁿ`), so the machine
never reaches a dead state and runs forever.

Author: Claude
Tokens used: 173001
-/

namespace Sz23_694_unofficial_515

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c+1, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+2, c, d, e+3⟩
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+1, b, c, d, e⟩
  | _ => none

/-- Phase 1 (`R4` repeated): with `a = d = 0`, all of `e` moves into `c`. -/
theorem echain : ∀ e b c, (⟨0, b, c, 0, e⟩ : Q) [fm]⊢* ⟨0, b, c + e, 0, 0⟩ := by
  intro e
  induction e with
  | zero => intro b c; simp only [Nat.add_zero]; finish
  | succ e ih =>
    intro b c
    step fm
    apply stepStar_trans (ih b (c + 1))
    rw [show (c + 1) + e = c + (e + 1) from by ring]
    finish

/-- One drain super-round (`R3,R1,R1`): removes `(2,3)` from `(b,c)`, adds `1` to `d`. -/
theorem oneround : ∀ b c d, (⟨0, b + 2, c + 3, d + 1, 0⟩ : Q) [fm]⊢* ⟨0, b, c, d + 2, 0⟩ := by
  intro b c d
  step fm; step fm; step fm; finish

/-- Iterated drain super-rounds. -/
theorem srchain : ∀ k b c d, (⟨0, 2 * k + b, 3 * k + c, d + 1, 0⟩ : Q) [fm]⊢*
    ⟨0, b, c, d + 1 + k, 0⟩ := by
  intro k
  induction k with
  | zero => intro b c d; simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero]; finish
  | succ k ih =>
    intro b c d
    rw [show 2 * (k + 1) + b = (2 * k + b) + 2 from by ring,
      show 3 * (k + 1) + c = (3 * k + c) + 3 from by ring]
    apply stepStar_trans (oneround (2 * k + b) (3 * k + c) d)
    rw [show d + 2 = (d + 1) + 1 from by ring]
    apply stepStar_trans (ih b c (d + 1))
    rw [show (d + 1) + 1 + k = d + 1 + (k + 1) from by ring]
    finish

/-- One growth block (`R4,R3,R2,R2`): spends one unit of `d` to add `4` to `b` and `5` to `e`. -/
theorem gblock : ∀ b d e, (⟨0, b, 0, d + 1, e + 1⟩ : Q) [fm]⊢* ⟨0, b + 4, 0, d, e + 6⟩ := by
  intro b d e
  step fm; step fm; step fm; step fm; finish

/-- Iterated growth blocks: drains all of `d` into `b` (`×4`) and `e` (`×5`). -/
theorem gchain : ∀ D b e, (⟨0, b, 0, D, e + 1⟩ : Q) [fm]⊢* ⟨0, b + 4 * D, 0, 0, e + 1 + 5 * D⟩ := by
  intro D
  induction D with
  | zero => intro b e; simp only [Nat.mul_zero, Nat.add_zero]; finish
  | succ D ih =>
    intro b e
    apply stepStar_trans (gblock b D e)
    rw [show e + 6 = (e + 5) + 1 from by ring]
    apply stepStar_trans (ih (b + 4) (e + 5))
    rw [show (b + 4) + 4 * D = b + 4 * (D + 1) from by ring,
      show (e + 5) + 1 + 5 * D = e + 1 + 5 * (D + 1) from by ring]
    finish

/-- Macro for `E ≡ 1 (mod 3)`: `E = 3m+1`, drain tail is a single `R5`. -/
theorem macroR0 : ∀ m g, (⟨0, 2 * m + 4 + g, 0, 0, 3 * m + 1⟩ : Q) [fm]⊢⁺
    ⟨0, 4 * m + g + 7, 0, 0, 5 * m + 8⟩ := by
  intro m g
  apply stepStar_stepPlus_stepPlus (echain (3 * m + 1) (2 * m + 4 + g) 0)
  simp only [Nat.zero_add]
  rw [show 2 * m + 4 + g = (2 * m + 3 + g) + 1 from by ring]
  step fm
  rw [show 2 * m + 3 + g = (2 * m + 2 + g) + 1 from by ring]
  step fm
  rw [show 2 * m + 2 + g = 2 * m + (g + 2) from by ring, show 3 * m = 3 * m + 0 from by ring]
  apply stepStar_trans (srchain m (g + 2) 0 0)
  rw [show 0 + 1 + m = m + 1 from by ring]
  step fm
  step fm
  apply stepStar_trans (gchain (m + 1) (g + 3) 2)
  rw [show (g + 3) + 4 * (m + 1) = 4 * m + g + 7 from by ring,
    show 2 + 1 + 5 * (m + 1) = 5 * m + 8 from by ring]
  finish

/-- Macro for `E ≡ 2 (mod 3)`: `E = 3m+2`, drain tail is a single `R3`, growth from `a = 2`. -/
theorem macroR1 : ∀ m g, (⟨0, 2 * m + 4 + g, 0, 0, 3 * m + 2⟩ : Q) [fm]⊢⁺
    ⟨0, 4 * m + g + 6, 0, 0, 5 * m + 6⟩ := by
  intro m g
  apply stepStar_stepPlus_stepPlus (echain (3 * m + 2) (2 * m + 4 + g) 0)
  simp only [Nat.zero_add]
  rw [show 2 * m + 4 + g = (2 * m + 3 + g) + 1 from by ring]
  step fm
  rw [show 2 * m + 3 + g = (2 * m + 2 + g) + 1 from by ring,
    show 3 * m + 2 = (3 * m + 1) + 1 from by ring]
  step fm
  rw [show 2 * m + 2 + g = 2 * m + (g + 2) from by ring]
  apply stepStar_trans (srchain m (g + 2) 1 0)
  rw [show 0 + 1 + m = m + 1 from by ring]
  step fm
  step fm
  step fm
  apply stepStar_trans (gchain m (g + 6) 5)
  rw [show (g + 6) + 4 * m = 4 * m + g + 6 from by ring,
    show 5 + 1 + 5 * m = 5 * m + 6 from by ring]
  finish

/-- Macro for `E ≡ 0 (mod 3)`: `E = 3m+3`, drain tail is `R3` then `R1`. -/
theorem macroR2 : ∀ m g, (⟨0, 2 * m + 4 + g, 0, 0, 3 * m + 3⟩ : Q) [fm]⊢⁺
    ⟨0, 4 * m + g + 7, 0, 0, 5 * m + 8⟩ := by
  intro m g
  apply stepStar_stepPlus_stepPlus (echain (3 * m + 3) (2 * m + 4 + g) 0)
  simp only [Nat.zero_add]
  rw [show 2 * m + 4 + g = (2 * m + 3 + g) + 1 from by ring]
  step fm
  rw [show 2 * m + 3 + g = (2 * m + 2 + g) + 1 from by ring,
    show 3 * m + 3 = (3 * m + 2) + 1 from by ring]
  step fm
  rw [show 2 * m + 2 + g = 2 * m + (g + 2) from by ring]
  apply stepStar_trans (srchain m (g + 2) 2 0)
  rw [show 0 + 1 + m = m + 1 from by ring]
  step fm
  step fm
  step fm
  apply stepStar_trans (gchain (m + 1) (g + 3) 2)
  rw [show (g + 3) + 4 * (m + 1) = 4 * m + g + 7 from by ring,
    show 2 + 1 + 5 * (m + 1) = 5 * m + 8 from by ring]
  finish

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨0, 22, 0, 0, 29⟩) (by execute fm 92)
  apply progress_nonhalt (fm := fm)
    (P := fun c => ∃ B E, c = (⟨0, B, 0, 0, E⟩ : Q) ∧ E ≥ B ∧ 3 * B ≥ 2 * E + 8)
  · intro c hc
    obtain ⟨B, E, rfl, hEB, hbd⟩ := hc
    have hmod : E % 3 = 0 ∨ E % 3 = 1 ∨ E % 3 = 2 := by omega
    rcases hmod with h | h | h
    · obtain ⟨m, rfl⟩ : ∃ m, E = 3 * m + 3 := ⟨E / 3 - 1, by omega⟩
      obtain ⟨g, rfl⟩ : ∃ g, B = 2 * m + 4 + g := ⟨B - (2 * m + 4), by omega⟩
      exact ⟨⟨0, 4 * m + g + 7, 0, 0, 5 * m + 8⟩, ⟨_, _, rfl, by omega, by omega⟩, macroR2 m g⟩
    · obtain ⟨m, rfl⟩ : ∃ m, E = 3 * m + 1 := ⟨E / 3, by omega⟩
      obtain ⟨g, rfl⟩ : ∃ g, B = 2 * m + 4 + g := ⟨B - (2 * m + 4), by omega⟩
      exact ⟨⟨0, 4 * m + g + 7, 0, 0, 5 * m + 8⟩, ⟨_, _, rfl, by omega, by omega⟩, macroR0 m g⟩
    · obtain ⟨m, rfl⟩ : ∃ m, E = 3 * m + 2 := ⟨E / 3, by omega⟩
      obtain ⟨g, rfl⟩ : ∃ g, B = 2 * m + 4 + g := ⟨B - (2 * m + 4), by omega⟩
      exact ⟨⟨0, 4 * m + g + 6, 0, 0, 5 * m + 6⟩, ⟨_, _, rfl, by omega, by omega⟩, macroR1 m g⟩
  · exact ⟨22, 29, rfl, by omega, by omega⟩

end Sz23_694_unofficial_515
