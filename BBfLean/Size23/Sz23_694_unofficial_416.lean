import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #416: [5/6, 77/2, 16/35, 3/7, 14/33]

Vector representation:
```
-1 -1  1  0  0
-1  0  0  1  1
 4  0 -1 -1  0
 0  1  0 -1  0
 1 -1  0  1 -1
```

This Fractran program doesn't halt.

The reachable orbit funnels into the canonical family `(0, 0, 0, d, e)` where the size
register `d` doubles on every macro step. Each macro drains `d` into `b` (`R4`), consumes
`b` in base-6 blocks that grow `c` while spending `e` (an `R5,R1,R3,R1,R1,R1,R1` round),
finishes the block with a residue-specific tail, and finally drains `c` back into `d` and
`e` (rounds of `R3,R2,R2,R2,R2`, each adding `3` to `d` and `4` to `e`). Because `d` is
always a power of two, its residue mod 6 stays in `{2,4}` and never reaches the halting
residue `0`. Widening with a base-6 carry `d = 6q+r`, `r ∈ {2,4}`, and absorbing the
counter slack as `e = q+1+f`, the map is a clean piecewise-affine odometer:
`(0,0,0,6q+2,q+1+f) ⊢⁺ (0,0,0,12q+4,16q+f+4)` and
`(0,0,0,6q+4,q+1+f) ⊢⁺ (0,0,0,12q+8,16q+f+10)`. Since `12q+4 = 6·(2q)+4` and
`12q+8 = 6·(2q+1)+2`, the residue alternates between `2` and `4`, so the family is closed
under `⊢⁺` and never reaches a dead state. Hence the machine never halts.

Author: Claude (Opus 4.8)
Tokens used: 82077
-/

namespace Sz23_694_unofficial_416

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+1, e+1⟩
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a+4, b, c, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a, b+1, c, d, e+1⟩ => some ⟨a+1, b, c, d+1, e⟩
  | _ => none

/-- Phase D: `R4` drains register `d` into `b`. -/
theorem phaseD : ∀ d B e, (⟨0, B, 0, d, e⟩ : Q) [fm]⊢* ⟨0, B + d, 0, 0, e⟩ := by
  intro d
  induction' d with d ih <;> intro B e
  · simp only [Nat.add_zero]; finish
  · step fm
    apply stepStar_trans (ih (B + 1) e)
    rw [show B + (d + 1) = (B + 1) + d from by omega]
    finish

/-- One base-6 block: peel 6 from `b`, add 4 to `c`, spend 1 from `e`. -/
theorem block (B C E : ℕ) : (⟨0, B + 6, C, 0, E + 1⟩ : Q) [fm]⊢⁺ ⟨0, B, C + 4, 0, E⟩ := by
  execute fm 7

/-- Chain of `m` base-6 blocks. -/
theorem chainRound : ∀ m base C E, (⟨0, 6 * m + base, C, 0, E + m⟩ : Q) [fm]⊢* ⟨0, base, C + 4 * m, 0, E⟩ := by
  intro m
  induction' m with m ih <;> intro base C E
  · simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero]; finish
  · rw [show 6 * (m + 1) + base = (6 * m + base) + 6 from by ring,
        show E + (m + 1) = (E + m) + 1 from by omega]
    apply stepStar_trans (stepPlus_stepStar (block (6 * m + base) C (E + m)))
    apply stepStar_trans (ih base (C + 4) E)
    rw [show C + 4 * (m + 1) = (C + 4) + 4 * m from by ring]
    finish

/-- Base tail for residue `r = 2`: `R5,R1,R3,R2,R2,R2,R2`. -/
theorem baseR2 (C E : ℕ) : (⟨0, 2, C, 0, E + 1⟩ : Q) [fm]⊢⁺ ⟨0, 0, C, 4, E + 4⟩ := by
  execute fm 7

/-- Base tail for residue `r = 4`: `R5,R1,R3,R1,R1,R2,R2`. -/
theorem baseR4 (C E : ℕ) : (⟨0, 4, C, 0, E + 1⟩ : Q) [fm]⊢⁺ ⟨0, 0, C + 2, 2, E + 2⟩ := by
  execute fm 7

/-- Phase 3: drain `c` back into `d` and `e` via rounds of `R3,R2,R2,R2,R2`. -/
theorem phase3 : ∀ C d e, (⟨0, 0, C, d + 1, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, d + 1 + 3 * C, e + 4 * C⟩ := by
  intro C
  induction' C with C ih <;> intro d e
  · simp only [Nat.mul_zero, Nat.add_zero]; finish
  · step fm; step fm; step fm; step fm; step fm
    apply stepStar_trans (ih (d + 3) (e + 4))
    rw [show d + 1 + 3 * (C + 1) = (d + 3) + 1 + 3 * C from by ring,
        show e + 4 * (C + 1) = (e + 4) + 4 * C from by ring]
    finish

/-- Macro for residue `r = 2`. -/
theorem macro2 (q f : ℕ) :
    (⟨0, 0, 0, 6 * q + 2, q + 1 + f⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 12 * q + 4, 16 * q + f + 4⟩ := by
  apply stepStar_stepPlus_stepPlus (phaseD (6 * q + 2) 0 (q + 1 + f))
  rw [show (0 : ℕ) + (6 * q + 2) = 6 * q + 2 from by omega,
      show q + 1 + f = (f + 1) + q from by omega]
  apply stepStar_stepPlus_stepPlus (chainRound q 2 0 (f + 1))
  rw [show (0 : ℕ) + 4 * q = 4 * q from by omega,
      show 12 * q + 4 = 3 + 1 + 3 * (4 * q) from by ring,
      show 16 * q + f + 4 = (f + 4) + 4 * (4 * q) from by ring]
  exact stepPlus_stepStar_stepPlus (baseR2 (4 * q) f) (phase3 (4 * q) 3 (f + 4))

/-- Macro for residue `r = 4`. -/
theorem macro4 (q f : ℕ) :
    (⟨0, 0, 0, 6 * q + 4, q + 1 + f⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 12 * q + 8, 16 * q + f + 10⟩ := by
  apply stepStar_stepPlus_stepPlus (phaseD (6 * q + 4) 0 (q + 1 + f))
  rw [show (0 : ℕ) + (6 * q + 4) = 6 * q + 4 from by omega,
      show q + 1 + f = (f + 1) + q from by omega]
  apply stepStar_stepPlus_stepPlus (chainRound q 4 0 (f + 1))
  rw [show (0 : ℕ) + 4 * q = 4 * q from by omega,
      show 12 * q + 8 = 1 + 1 + 3 * (4 * q + 2) from by ring,
      show 16 * q + f + 10 = (f + 2) + 4 * (4 * q + 2) from by ring]
  exact stepPlus_stepStar_stepPlus (baseR4 (4 * q) f) (phase3 (4 * q + 2) 1 (f + 2))

/-- The widened canonical family. -/
def P : Q → Prop := fun s ↦ ∃ q f, s = ⟨0, 0, 0, 6 * q + 2, q + 1 + f⟩ ∨ s = ⟨0, 0, 0, 6 * q + 4, q + 1 + f⟩

theorem progress : ∀ s, P s → ∃ s', P s' ∧ s [fm]⊢⁺ s' := by
  rintro s ⟨q, f, h | h⟩ <;> subst h
  · refine ⟨⟨0, 0, 0, 12 * q + 4, 16 * q + f + 4⟩, ⟨2 * q, 14 * q + f + 3, Or.inr ?_⟩, macro2 q f⟩
    simp only [Prod.mk.injEq, true_and]; exact ⟨by ring, by ring⟩
  · refine ⟨⟨0, 0, 0, 12 * q + 8, 16 * q + f + 10⟩, ⟨2 * q + 1, 14 * q + f + 8, Or.inl ?_⟩, macro4 q f⟩
    simp only [Prod.mk.injEq, true_and]; exact ⟨by ring, by ring⟩

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨0, 0, 0, 4, 4⟩) (by execute fm 13)
  exact progress_nonhalt P progress ⟨0, 3, Or.inr rfl⟩

end Sz23_694_unofficial_416
