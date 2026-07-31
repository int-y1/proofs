import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #530: [7/30, 4/21, 33275/2, 3/11, 2/5]

Vector representation:
```
-1 -1 -1  1  0
 2 -1  0 -1  0
-1  0  2  0  3
 0  1  0  0 -1
 1  0 -1  0  0
```

This Fractran program doesn't halt.

## Orbit structure

Writing states as `(a,b,c,d,e)`, after an 82-step bootstrap the orbit enters the
canonical family `(0, 0, C, 0, E)` (only `c` and `e` nonzero), which is closed
under a fully understood macro that multiplies the size registers by `5/3`. One
macro round runs four phases: (1) an `R4` chain moves all of `e` into `b`, giving
`(0,E,C,0,0)`; (2) `R5,R1` open the drain; (3) an `R2,R1,R1` super-round repeated
`⌊(E-1)/3⌋` times drains `(b,c)` into `d`, followed by a short residue-dependent
tail selected by `E mod 3`; (4) an `R4,R2,R3,R3` growth block repeated `d` times
converts `d` back into `c` (`+4`) and `e` (`+5`), landing on the next canonical
`(0,0,C',0,E')`. The reachable region `3C ≥ 2E+6 ∧ E ≥ 9` keeps `b` (drain rate 3)
exhausting before `c` (drain rate 2) and is closed under this macro (both `C` and
`E` grow like `(5/3)ⁿ`), so the machine never reaches a dead state and runs forever.

Author: Claude
Tokens used: 109299
-/

namespace Sz23_694_unofficial_530

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c+1, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b+1, c, d+1, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+2, d, e+3⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+1, b, c, d, e⟩
  | _ => none

/-- Phase 1 (`R4` repeated): with `a = d = 0`, all of `e` moves into `b`. -/
theorem bchain : ∀ e b c, (⟨0, b, c, 0, e⟩ : Q) [fm]⊢* ⟨0, b + e, c, 0, 0⟩ := by
  intro e
  induction e with
  | zero => intro b c; simp only [Nat.add_zero]; finish
  | succ e ih =>
    intro b c
    step fm
    apply stepStar_trans (ih (b + 1) c)
    rw [show (b + 1) + e = b + (e + 1) from by ring]
    finish

/-- One drain super-round (`R2,R1,R1`): removes `(3,2)` from `(b,c)`, adds `1` to `d`. -/
theorem oneround : ∀ b c d, (⟨0, b + 3, c + 2, d + 1, 0⟩ : Q) [fm]⊢* ⟨0, b, c, d + 2, 0⟩ := by
  intro b c d
  step fm; step fm; step fm; finish

/-- Iterated drain super-rounds. -/
theorem srchain : ∀ k b c d, (⟨0, 3 * k + b, 2 * k + c, d + 1, 0⟩ : Q) [fm]⊢*
    ⟨0, b, c, d + 1 + k, 0⟩ := by
  intro k
  induction k with
  | zero => intro b c d; simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero]; finish
  | succ k ih =>
    intro b c d
    rw [show 3 * (k + 1) + b = (3 * k + b) + 3 from by ring,
      show 2 * (k + 1) + c = (2 * k + c) + 2 from by ring]
    apply stepStar_trans (oneround (3 * k + b) (2 * k + c) d)
    rw [show d + 2 = (d + 1) + 1 from by ring]
    apply stepStar_trans (ih b c (d + 1))
    rw [show (d + 1) + 1 + k = d + 1 + (k + 1) from by ring]
    finish

/-- One growth block (`R4,R2,R3,R3`): spends one unit of `d` to add `4` to `c` and `5` to `e`. -/
theorem gblock : ∀ c d e, (⟨0, 0, c, d + 1, e + 1⟩ : Q) [fm]⊢* ⟨0, 0, c + 4, d, e + 6⟩ := by
  intro c d e
  step fm; step fm; step fm; step fm; finish

/-- Iterated growth blocks: drains all of `d` into `c` (`+4`) and `e` (`+5`). -/
theorem gchain : ∀ D c e, (⟨0, 0, c, D, e + 1⟩ : Q) [fm]⊢* ⟨0, 0, c + 4 * D, 0, e + 1 + 5 * D⟩ := by
  intro D
  induction D with
  | zero => intro c e; simp only [Nat.mul_zero, Nat.add_zero]; finish
  | succ D ih =>
    intro c e
    apply stepStar_trans (gblock c D e)
    rw [show e + 6 = (e + 5) + 1 from by ring]
    apply stepStar_trans (ih (c + 4) (e + 5))
    rw [show (c + 4) + 4 * D = c + 4 * (D + 1) from by ring,
      show (e + 5) + 1 + 5 * D = e + 1 + 5 * (D + 1) from by ring]
    finish

/-- Macro for `E ≡ 0 (mod 3)`: `E = 3m+3`, drain tail is `R2,R1,R3`. -/
theorem macroR0 : ∀ m g, (⟨0, 0, 2 * m + 4 + g, 0, 3 * m + 3⟩ : Q) [fm]⊢⁺
    ⟨0, 0, 4 * m + g + 7, 0, 5 * m + 8⟩ := by
  intro m g
  apply stepStar_stepPlus_stepPlus (bchain (3 * m + 3) 0 (2 * m + 4 + g))
  simp only [Nat.zero_add]
  rw [show 2 * m + 4 + g = (2 * m + 3 + g) + 1 from by ring]
  step fm
  rw [show 3 * m + 3 = (3 * m + 2) + 1 from by ring,
    show 2 * m + 3 + g = (2 * m + 2 + g) + 1 from by ring]
  step fm
  rw [show 2 * m + 2 + g = 2 * m + (2 + g) from by ring]
  apply stepStar_trans (srchain m 2 (2 + g) 0)
  rw [show 0 + 1 + m = m + 1 from by ring]
  step fm
  rw [show 2 + g = (1 + g) + 1 from by ring]
  step fm
  step fm
  rw [show 1 + g + 2 = 3 + g from by ring]
  apply stepStar_trans (gchain (m + 1) (3 + g) 2)
  rw [show (3 + g) + 4 * (m + 1) = 4 * m + g + 7 from by ring,
    show 2 + 1 + 5 * (m + 1) = 5 * m + 8 from by ring]
  finish

/-- Macro for `E ≡ 2 (mod 3)`: `E = 3m+2`, drain tail is `R2,R3,R3`. -/
theorem macroR1 : ∀ m g, (⟨0, 0, 2 * m + 4 + g, 0, 3 * m + 2⟩ : Q) [fm]⊢⁺
    ⟨0, 0, 4 * m + g + 6, 0, 5 * m + 6⟩ := by
  intro m g
  apply stepStar_stepPlus_stepPlus (bchain (3 * m + 2) 0 (2 * m + 4 + g))
  simp only [Nat.zero_add]
  rw [show 2 * m + 4 + g = (2 * m + 3 + g) + 1 from by ring]
  step fm
  rw [show 3 * m + 2 = (3 * m + 1) + 1 from by ring,
    show 2 * m + 3 + g = (2 * m + 2 + g) + 1 from by ring]
  step fm
  rw [show 2 * m + 2 + g = 2 * m + (2 + g) from by ring]
  apply stepStar_trans (srchain m 1 (2 + g) 0)
  rw [show 0 + 1 + m = m + 1 from by ring]
  step fm
  step fm
  step fm
  rw [show 2 + g + 2 + 2 = 6 + g from by ring]
  apply stepStar_trans (gchain m (6 + g) 5)
  rw [show (6 + g) + 4 * m = 4 * m + g + 6 from by ring,
    show 5 + 1 + 5 * m = 5 * m + 6 from by ring]
  finish

/-- Macro for `E ≡ 1 (mod 3)`: `E = 3m+1`, drain tail is `R5,R3`. -/
theorem macroR2 : ∀ m g, (⟨0, 0, 2 * m + 3 + g, 0, 3 * m + 1⟩ : Q) [fm]⊢⁺
    ⟨0, 0, 4 * m + g + 6, 0, 5 * m + 8⟩ := by
  intro m g
  apply stepStar_stepPlus_stepPlus (bchain (3 * m + 1) 0 (2 * m + 3 + g))
  simp only [Nat.zero_add]
  rw [show 2 * m + 3 + g = (2 * m + 2 + g) + 1 from by ring]
  step fm
  rw [show 3 * m + 1 = (3 * m) + 1 from by ring,
    show 2 * m + 2 + g = (2 * m + 1 + g) + 1 from by ring]
  step fm
  rw [show 3 * m = 3 * m + 0 from by ring,
    show 2 * m + 1 + g = 2 * m + (1 + g) from by ring]
  apply stepStar_trans (srchain m 0 (1 + g) 0)
  rw [show 0 + 1 + m = m + 1 from by ring]
  rw [show 1 + g = g + 1 from by ring]
  step fm
  step fm
  apply stepStar_trans (gchain (m + 1) (g + 2) 2)
  rw [show (g + 2) + 4 * (m + 1) = 4 * m + g + 6 from by ring,
    show 2 + 1 + 5 * (m + 1) = 5 * m + 8 from by ring]
  finish

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨0, 0, 20, 0, 27⟩) (by execute fm 82)
  apply progress_nonhalt (fm := fm)
    (P := fun c => ∃ C E, c = (⟨0, 0, C, 0, E⟩ : Q) ∧ 3 * C ≥ 2 * E + 6 ∧ E ≥ 9)
  · intro c hc
    obtain ⟨C, E, rfl, hCE, hE⟩ := hc
    have hmod : E % 3 = 0 ∨ E % 3 = 1 ∨ E % 3 = 2 := by omega
    rcases hmod with h | h | h
    · obtain ⟨m, rfl⟩ : ∃ m, E = 3 * m + 3 := ⟨E / 3 - 1, by omega⟩
      obtain ⟨g, rfl⟩ : ∃ g, C = 2 * m + 4 + g := ⟨C - (2 * m + 4), by omega⟩
      exact ⟨⟨0, 0, 4 * m + g + 7, 0, 5 * m + 8⟩, ⟨_, _, rfl, by omega, by omega⟩, macroR0 m g⟩
    · obtain ⟨m, rfl⟩ : ∃ m, E = 3 * m + 1 := ⟨E / 3, by omega⟩
      obtain ⟨g, rfl⟩ : ∃ g, C = 2 * m + 3 + g := ⟨C - (2 * m + 3), by omega⟩
      exact ⟨⟨0, 0, 4 * m + g + 6, 0, 5 * m + 8⟩, ⟨_, _, rfl, by omega, by omega⟩, macroR2 m g⟩
    · obtain ⟨m, rfl⟩ : ∃ m, E = 3 * m + 2 := ⟨E / 3, by omega⟩
      obtain ⟨g, rfl⟩ : ∃ g, C = 2 * m + 4 + g := ⟨C - (2 * m + 4), by omega⟩
      exact ⟨⟨0, 0, 4 * m + g + 6, 0, 5 * m + 6⟩, ⟨_, _, rfl, by omega, by omega⟩, macroR1 m g⟩
  · exact ⟨20, 27, rfl, by omega, by omega⟩

end Sz23_694_unofficial_530
