import BBfLean.FM
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# sz23_694_unofficial #104: [1/6, 4/15, 77/2, 3/7, 25/11, 9/5]

Vector representation:
```
-1 -1  0  0  0
 2 -1 -1  0  0
-1  0  0  1  1
 0  1  0 -1  0
 0  0  2  0 -1
 0  2 -1  0  0
```

This Fractran program doesn't halt.

## Orbit structure

Writing states as `(a,b,c,d,e)`, the orbit visits the canonical family of "peaks"
`(0,0,C,0,0)` (only register `c` nonzero). From a peak, a fully understood cascade
runs: an opening `R6,R2,R1,R3` and a middle loop turn `(0,0,C,0,0)` into
`(0,0,0,C-1,2C-3)`; an `R4`-drain moves `d` into `b`, giving `(0,C-1,0,0,2C-3)`; a
phase-`D` odometer repeatedly removes `(6,1)` from `(b,e)` (rule block
`R5,R2,R1,R1,R2,R1,R1`); and a short residue-specific tail selected by `(C-1) mod 6`
lands on the next peak.  The induced peak map is affine per residue mod 6, roughly
`C ↦ 11C/3`: the peaks reached are `7, 20, 73, 262, 955, 3496, 12813, …`.

When `C ≡ 3` or `5 (mod 6)` the tail instead lands on the trap state `(0,2,0,0,e)`
with `e ≥ 1`, where the clean 10-step loop `(0,2,0,0,e) ⊢⁺ (0,2,0,0,e+2)` runs
forever.  The reachable orbit hits `C = 12813 ≡ 3 (mod 6)` and escapes into this
trap.  Non-halting is proved with the predicate `P = {peaks C ≥ 2} ∪ {trap e ≥ 1}`,
closed under `⊢⁺` for every residue class (six macros), with `c₀` bootstrapping to
the peak `C = 7`.

Author: Claude Opus 4.8
Tokens used: 172962
-/

namespace Sz23_694_unofficial_104

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+1, e+1⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+2, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b+2, c, d, e⟩
  | _ => none

/-- Opening `R6,R2,R1,R3`: `(0,0,C,0,0) ⊢⁺ (0,0,C-2,1,1)`. -/
theorem open4 (c : ℕ) : (⟨0, 0, c + 2, 0, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, c, 1, 1⟩ := by
  execute fm 4

/-- Middle loop (`R4,R2,R3,R3` per round): moves `c` into `d` and `2c` into `e`. -/
theorem midLoop : ∀ k d e, (⟨0, 0, k, d + 1, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, d + 1 + k, e + 2 * k⟩ := by
  intro k
  induction k with
  | zero =>
    intro d e
    rw [show d + 1 + 0 = d + 1 from by ring, show e + 2 * 0 = e from by ring]
    finish
  | succ k ih =>
    intro d e
    step fm; step fm; step fm; step fm
    apply stepStar_trans (ih (d + 1) (e + 2))
    rw [show (d + 1) + 1 + k = d + 1 + (k + 1) from by ring,
      show (e + 2) + 2 * k = e + 2 * (k + 1) from by ring]
    finish

/-- `d`-drain (`R4` repeated): with `a = c = e = 0`, all of `d` moves into `b`. -/
theorem dToB : ∀ D b e, (⟨0, b, 0, D, e⟩ : Q) [fm]⊢* ⟨0, b + D, 0, 0, e⟩ := by
  intro D
  induction D with
  | zero =>
    intro b e
    rw [show b + 0 = b from by ring]
    finish
  | succ D ih =>
    intro b e
    have h1 : (⟨0, b, 0, D + 1, e⟩ : Q) [fm]⊢ ⟨0, b + 1, 0, D, e⟩ := by cases b <;> rfl
    apply stepStar_trans (step_stepStar h1)
    apply stepStar_trans (ih (b + 1) e)
    rw [show (b + 1) + D = b + (D + 1) from by ring]
    finish

/-- Peak to the start of phase `D`: `(0,0,C,0,0) ⊢⁺ (0,C-1,0,0,2C-3)`. -/
theorem peakToB (m : ℕ) : (⟨0, 0, m + 2, 0, 0⟩ : Q) [fm]⊢⁺ ⟨0, m + 1, 0, 0, 2 * m + 1⟩ := by
  refine stepPlus_stepStar_stepPlus (open4 m) ?_
  refine stepStar_trans (midLoop m 0 1) ?_
  rw [show 0 + 1 + m = m + 1 from by ring, show 1 + 2 * m = 2 * m + 1 from by ring]
  have h := dToB (m + 1) 0 (2 * m + 1)
  rw [show 0 + (m + 1) = m + 1 from by ring] at h
  exact h

/-- Phase `D` unit (`R5,R2,R1,R1,R2,R1,R1`): removes `(6,1)` from `(b,e)`. -/
theorem phaseDstep (b e : ℕ) : (⟨0, b + 6, 0, 0, e + 1⟩ : Q) [fm]⊢⁺ ⟨0, b, 0, 0, e⟩ := by
  execute fm 7

/-- Iterated phase `D`: removes `(6k,k)` from `(b,e)`. -/
theorem phaseDrun : ∀ k b e, (⟨0, b + 6 * k, 0, 0, e + k⟩ : Q) [fm]⊢* ⟨0, b, 0, 0, e⟩ := by
  intro k
  induction k with
  | zero =>
    intro b e
    rw [show b + 6 * 0 = b from by ring, show e + 0 = e from by ring]
    finish
  | succ k ih =>
    intro b e
    have h1 := phaseDstep (b + 6 * k) (e + k)
    rw [show b + 6 * (k + 1) = (b + 6 * k) + 6 from by ring,
      show e + (k + 1) = (e + k) + 1 from by ring]
    exact stepStar_trans (stepPlus_stepStar h1) (ih b e)

/-- `e`-drain (`R5` repeated): with `a = b = d = 0`, all of `e` moves into `c` (doubled). -/
theorem eDrain : ∀ e c, (⟨0, 0, c, 0, e⟩ : Q) [fm]⊢* ⟨0, 0, c + 2 * e, 0, 0⟩ := by
  intro e
  induction e with
  | zero =>
    intro c
    rw [show c + 2 * 0 = c from by ring]
    finish
  | succ e ih =>
    intro c
    step fm
    apply stepStar_trans (ih (c + 2))
    rw [show (c + 2) + 2 * e = c + 2 * (e + 1) from by ring]
    finish

/-- Leftover tail `b = 1` (`(C-1) mod 6 = 0`): reaches a fresh `(0,0,1,0,·)`. -/
theorem tail_r1 (e : ℕ) : (⟨0, 1, 0, 0, e + 1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 1, 0, e + 3⟩ := by
  execute fm 15

/-- Leftover tail `b = 3` (`(C-1) mod 6 = 2`): reaches a fresh `(0,0,1,0,·)`. -/
theorem tail_r3 (e : ℕ) : (⟨0, 3, 0, 0, e + 1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 1, 0, e⟩ := by
  execute fm 4

/-- Leftover tail `b = 4` (`(C-1) mod 6 = 3`): lands on the trap `(0,2,0,0,·)`. -/
theorem tail_r4 (e : ℕ) : (⟨0, 4, 0, 0, e + 1⟩ : Q) [fm]⊢⁺ ⟨0, 2, 0, 0, e + 2⟩ := by
  execute fm 9

/-- Leftover tail `b = 5` (`(C-1) mod 6 = 4`): reaches a fresh `(0,0,1,0,·)`. -/
theorem tail_r5 (e : ℕ) : (⟨0, 5, 0, 0, e + 1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 1, 0, e + 3⟩ := by
  execute fm 23

/-- The trap loop: `(0,2,0,0,e) ⊢⁺ (0,2,0,0,e+2)`, register `e` grows forever. -/
theorem trapLoop (e : ℕ) : (⟨0, 2, 0, 0, e + 1⟩ : Q) [fm]⊢⁺ ⟨0, 2, 0, 0, e + 3⟩ := by
  execute fm 10

/-- Peak macro for `C ≡ 2 (mod 6)` (`m ≡ 0`): next peak `22j+7`. -/
theorem macroPeak0 (j : ℕ) : (⟨0, 0, 6 * j + 2, 0, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 22 * j + 7, 0, 0⟩ := by
  refine stepPlus_stepStar_stepPlus (peakToB (6 * j)) ?_
  rw [show 6 * j + 1 = 1 + 6 * j from by ring, show 2 * (6 * j) + 1 = (11 * j + 1) + j from by ring]
  refine stepStar_trans (phaseDrun j 1 (11 * j + 1)) ?_
  refine stepStar_trans (stepPlus_stepStar (tail_r1 (11 * j))) ?_
  rw [show 22 * j + 7 = 1 + 2 * (11 * j + 3) from by ring]
  exact eDrain (11 * j + 3) 1

/-- Escape macro for `C ≡ 3 (mod 6)` (`m ≡ 1`): lands on the trap. -/
theorem macroTrap1 (j : ℕ) : (⟨0, 0, 6 * j + 3, 0, 0⟩ : Q) [fm]⊢⁺ ⟨0, 2, 0, 0, 11 * j + 3⟩ := by
  refine stepPlus_stepStar_stepPlus (peakToB (6 * j + 1)) ?_
  rw [show (6 * j + 1) + 1 = 2 + 6 * j from by ring,
    show 2 * (6 * j + 1) + 1 = (11 * j + 3) + j from by ring]
  exact phaseDrun j 2 (11 * j + 3)

/-- Peak macro for `C ≡ 4 (mod 6)` (`m ≡ 2`): next peak `22j+9`. -/
theorem macroPeak2 (j : ℕ) : (⟨0, 0, 6 * j + 4, 0, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 22 * j + 9, 0, 0⟩ := by
  refine stepPlus_stepStar_stepPlus (peakToB (6 * j + 2)) ?_
  rw [show (6 * j + 2) + 1 = 3 + 6 * j from by ring,
    show 2 * (6 * j + 2) + 1 = (11 * j + 5) + j from by ring]
  refine stepStar_trans (phaseDrun j 3 (11 * j + 5)) ?_
  refine stepStar_trans (stepPlus_stepStar (tail_r3 (11 * j + 4))) ?_
  rw [show 22 * j + 9 = 1 + 2 * (11 * j + 4) from by ring]
  exact eDrain (11 * j + 4) 1

/-- Escape macro for `C ≡ 5 (mod 6)` (`m ≡ 3`): lands on the trap. -/
theorem macroTrap3 (j : ℕ) : (⟨0, 0, 6 * j + 5, 0, 0⟩ : Q) [fm]⊢⁺ ⟨0, 2, 0, 0, 11 * j + 8⟩ := by
  refine stepPlus_stepStar_stepPlus (peakToB (6 * j + 3)) ?_
  rw [show (6 * j + 3) + 1 = 4 + 6 * j from by ring,
    show 2 * (6 * j + 3) + 1 = (11 * j + 7) + j from by ring]
  refine stepStar_trans (phaseDrun j 4 (11 * j + 7)) ?_
  exact stepPlus_stepStar (tail_r4 (11 * j + 6))

/-- Peak macro for `C ≡ 0 (mod 6)` (`m ≡ 4`): next peak `22j+23`. -/
theorem macroPeak4 (j : ℕ) : (⟨0, 0, 6 * j + 6, 0, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 22 * j + 23, 0, 0⟩ := by
  refine stepPlus_stepStar_stepPlus (peakToB (6 * j + 4)) ?_
  rw [show (6 * j + 4) + 1 = 5 + 6 * j from by ring,
    show 2 * (6 * j + 4) + 1 = (11 * j + 9) + j from by ring]
  refine stepStar_trans (phaseDrun j 5 (11 * j + 9)) ?_
  refine stepStar_trans (stepPlus_stepStar (tail_r5 (11 * j + 8))) ?_
  rw [show 22 * j + 23 = 1 + 2 * (11 * j + 11) from by ring]
  exact eDrain (11 * j + 11) 1

/-- Peak macro for `C ≡ 1 (mod 6)` (`m ≡ 5`): next peak `22j+20`. -/
theorem macroPeak5 (j : ℕ) : (⟨0, 0, 6 * j + 7, 0, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 22 * j + 20, 0, 0⟩ := by
  refine stepPlus_stepStar_stepPlus (peakToB (6 * j + 5)) ?_
  rw [show (6 * j + 5) + 1 = 0 + 6 * (j + 1) from by ring,
    show 2 * (6 * j + 5) + 1 = (11 * j + 10) + (j + 1) from by ring]
  refine stepStar_trans (phaseDrun (j + 1) 0 (11 * j + 10)) ?_
  rw [show 22 * j + 20 = 0 + 2 * (11 * j + 10) from by ring]
  exact eDrain (11 * j + 10) 0

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨0, 0, 7, 0, 0⟩) (by execute fm 20)
  apply progress_nonhalt
    (P := fun q => (∃ m, q = (⟨0, 0, m + 2, 0, 0⟩ : Q)) ∨ (∃ e, q = (⟨0, 2, 0, 0, e + 1⟩ : Q)))
  · rintro q (⟨m, rfl⟩ | ⟨e, rfl⟩)
    · obtain ⟨j, s, hs, rfl⟩ : ∃ j s, s < 6 ∧ m = 6 * j + s :=
        ⟨m / 6, m % 6, Nat.mod_lt m (by omega), by omega⟩
      interval_cases s
      · exact ⟨_, Or.inl ⟨22 * j + 5, rfl⟩, macroPeak0 j⟩
      · exact ⟨_, Or.inr ⟨11 * j + 2, rfl⟩, macroTrap1 j⟩
      · exact ⟨_, Or.inl ⟨22 * j + 7, rfl⟩, macroPeak2 j⟩
      · exact ⟨_, Or.inr ⟨11 * j + 7, rfl⟩, macroTrap3 j⟩
      · exact ⟨_, Or.inl ⟨22 * j + 21, rfl⟩, macroPeak4 j⟩
      · exact ⟨_, Or.inl ⟨22 * j + 18, rfl⟩, macroPeak5 j⟩
    · exact ⟨_, Or.inr ⟨e + 2, rfl⟩, trapLoop e⟩
  · exact Or.inl ⟨5, rfl⟩

end Sz23_694_unofficial_104
