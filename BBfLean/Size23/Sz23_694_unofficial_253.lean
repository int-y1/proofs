import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #253: [28/15, 3/154, 5/2, 121/5, 30/11]

Vector representation:
```
 2 -1 -1  1  0
-1  1  0 -1 -1
-1  0  1  0  0
 0  0 -1  0  2
 1  1  1  0 -1
```

This Fractran program doesn't halt.

The orbit visits "peak" canonical states `(a, 0, 0, d, 0)` with `a = d + 1 + s`
for some slack `s ≥ 0`. The size register `d` evolves by the deterministic,
strictly increasing recurrence `d ↦ ⌊3d/2⌋ + 1`, while the leading register is
reset to `a' = 3·(⌊d/2⌋ + 1)` each macro-step (so `a' = d' + 1` or `a' = d' + 2`).
Each macro decomposes into: draining `a` into `c` (R3), draining `c` into `e`
(R4, giving `e = 2a`), a main odometer draining `(d, e)` while building `b`
(R5,R1,R2,R2,R2 rounds removing `2` from `d` and `4` from `e`), an `e`-drain at
`d ∈ {0,1}`, and a final `b`-drain (R3,R1) that rebuilds the next peak. Since
`a ≥ d + 1` is preserved by every macro, the machine never halts.

Author: Claude (Opus 4.8)
Tokens used: 120709
-/

namespace Sz23_694_unofficial_253

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+2, b, c, d+1, e⟩
  | ⟨a+1, b, c, d+1, e+1⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b, c, d, e+2⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a+1, b+1, c+1, d, e⟩
  | _ => none

/-- Phase A: drain register `a` into `c` (each unit of `a` adds 1 to `c`). -/
theorem phaseA : ∀ a c d, (⟨a, 0, c, d, 0⟩ : Q) [fm]⊢* ⟨0, 0, c + a, d, 0⟩ := by
  intro a
  induction' a with a ih <;> intro c d
  · finish
  · step fm
    rw [show c + (a+1) = (c+1) + a from by ring]
    exact ih (c+1) d

/-- Phase B: drain register `c` into `e` (each unit of `c` adds 2 to `e`). -/
theorem phaseB : ∀ c d e, (⟨0, 0, c, d, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, d, e + 2*c⟩ := by
  intro c
  induction' c with c ih <;> intro d e
  · finish
  · step fm
    rw [show e + 2*(c+1) = (e+2) + 2*c from by ring]
    exact ih d (e+2)

/-- One main odometer round: `R5,R1,R2,R2,R2` removes 2 from `d`, 4 from `e`, adds 3 to `b`. -/
theorem round : ∀ B d e, (⟨0, B, 0, d+2, e+4⟩ : Q) [fm]⊢* ⟨0, B+3, 0, d, e⟩ := by
  intro B d e
  execute fm 5

/-- `k` main odometer rounds. -/
theorem rounds : ∀ k B d e, (⟨0, B, 0, d+2*k, e+4*k⟩ : Q) [fm]⊢* ⟨0, B+3*k, 0, d, e⟩ := by
  intro k
  induction' k with k ih <;> intro B d e
  · finish
  · have h1 : (⟨0, B, 0, d+2*(k+1), e+4*(k+1)⟩ : Q) [fm]⊢* ⟨0, B+3, 0, d+2*k, e+4*k⟩ := by
      rw [show d+2*(k+1) = (d+2*k)+2 from by ring, show e+4*(k+1) = (e+4*k)+4 from by ring]
      exact round B (d+2*k) (e+4*k)
    refine stepStar_trans h1 ?_
    rw [show B+3*(k+1) = (B+3)+3*k from by ring]
    exact ih (B+3) d e

/-- `e`-drain opener at `d = 0` (even branch): `R5,R1,R2`. -/
theorem openE : ∀ B x, (⟨0, B, 0, 0, x+2⟩ : Q) [fm]⊢* ⟨2, B+1, 0, 0, x⟩ := by
  intro B x
  execute fm 3

/-- `e`-drain cycle at `d = 0` (even branch): `R3,R1,R2` removes 1 from `e`. -/
theorem cycE : ∀ x B, (⟨2, B+1, 0, 0, x⟩ : Q) [fm]⊢* ⟨2, B+1, 0, 0, 0⟩ := by
  intro x
  induction' x with x ih <;> intro B
  · finish
  · step fm; step fm; step fm
    exact ih B

/-- Transition round at `d = 1` (odd branch): `R5,R1,R2,R2` removes 3 from `e`. -/
theorem oddD1 : ∀ B E, (⟨0, B, 0, 1, E+3⟩ : Q) [fm]⊢* ⟨1, B+2, 0, 0, E⟩ := by
  intro B E
  execute fm 4

/-- `e`-drain cycle at `d = 0` (odd branch): `R3,R1,R2` removes 1 from `e`. -/
theorem cycO : ∀ x B, (⟨1, B+2, 0, 0, x⟩ : Q) [fm]⊢* ⟨1, B+2, 0, 0, 0⟩ := by
  intro x
  induction' x with x ih <;> intro B
  · finish
  · step fm; step fm; step fm
    exact ih B

/-- Final `b`-drain: `R3,R1` converts each unit of `b` into 1 for `a` and 1 for `d`. -/
theorem drainB : ∀ k a d, (⟨a+1, k, 0, d, 0⟩ : Q) [fm]⊢* ⟨a+1+k, 0, 0, d+k, 0⟩ := by
  intro k
  induction' k with k ih <;> intro a d
  · finish
  · step fm; step fm
    rw [show a+1+(k+1) = (a+1)+1+k from by ring, show d+(k+1) = (d+1)+k from by ring]
    exact ih (a+1) (d+1)

/-- Even macro: `(2m+1+s, 0, 0, 2m, 0) ⊢* (3m+3, 0, 0, 3m+1, 0)`. -/
theorem evenMacro : ∀ m s, (⟨2*m+1+s, 0, 0, 2*m, 0⟩ : Q) [fm]⊢* ⟨3*m+3, 0, 0, 3*m+1, 0⟩ := by
  intro m s
  refine stepStar_trans (phaseA (2*m+1+s) 0 (2*m)) ?_
  rw [show (0:ℕ) + (2*m+1+s) = 2*m+1+s from by ring]
  refine stepStar_trans (phaseB (2*m+1+s) (2*m) 0) ?_
  rw [show (0:ℕ) + 2*(2*m+1+s) = (2*s+2) + 4*m from by ring, show (2*m:ℕ) = 0 + 2*m from by ring]
  refine stepStar_trans (rounds m 0 0 (2*s+2)) ?_
  rw [show (0:ℕ) + 3*m = 3*m from by ring]
  refine stepStar_trans (openE (3*m) (2*s)) ?_
  refine stepStar_trans (cycE (2*s) (3*m)) ?_
  have hd := drainB (3*m+1) 1 0
  rw [show (1:ℕ)+1+(3*m+1) = 3*m+3 from by ring, show (0:ℕ)+(3*m+1) = 3*m+1 from by ring] at hd
  exact hd

/-- Odd macro: `(2m+2+s, 0, 0, 2m+1, 0) ⊢* (3m+3, 0, 0, 3m+2, 0)`. -/
theorem oddMacro : ∀ m s, (⟨2*m+2+s, 0, 0, 2*m+1, 0⟩ : Q) [fm]⊢* ⟨3*m+3, 0, 0, 3*m+2, 0⟩ := by
  intro m s
  refine stepStar_trans (phaseA (2*m+2+s) 0 (2*m+1)) ?_
  rw [show (0:ℕ) + (2*m+2+s) = 2*m+2+s from by ring]
  refine stepStar_trans (phaseB (2*m+2+s) (2*m+1) 0) ?_
  rw [show (0:ℕ) + 2*(2*m+2+s) = (1+2*s+3) + 4*m from by ring, show (2*m+1:ℕ) = 1 + 2*m from by ring]
  refine stepStar_trans (rounds m 0 1 (1+2*s+3)) ?_
  rw [show (0:ℕ) + 3*m = 3*m from by ring]
  refine stepStar_trans (oddD1 (3*m) (1+2*s)) ?_
  refine stepStar_trans (cycO (1+2*s) (3*m)) ?_
  have hd := drainB (3*m+2) 0 0
  rw [show (0:ℕ)+1+(3*m+2) = 3*m+3 from by ring, show (0:ℕ)+(3*m+2) = 3*m+2 from by ring] at hd
  exact hd

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨3, 0, 0, 1, 0⟩) (by execute fm 7)
  apply progress_nonhalt (fun q => ∃ D s, 1 ≤ D ∧ q = (⟨D+1+s, 0, 0, D, 0⟩ : Q))
  · rintro q ⟨D, s, hD, rfl⟩
    obtain ⟨m, hm | hm⟩ : ∃ m, D = 2*m ∨ D = 2*m+1 := ⟨D/2, by omega⟩
    · subst hm
      exact ⟨⟨3*m+3, 0, 0, 3*m+1, 0⟩, ⟨3*m+1, 1, by omega, rfl⟩,
        stepStar_stepPlus (evenMacro m s) (by intro h; simp only [Prod.mk.injEq] at h; omega)⟩
    · subst hm
      exact ⟨⟨3*m+3, 0, 0, 3*m+2, 0⟩, ⟨3*m+2, 0, by omega, rfl⟩,
        stepStar_stepPlus (oddMacro m s) (by intro h; simp only [Prod.mk.injEq] at h; omega)⟩
  · exact ⟨1, 1, by omega, rfl⟩

end Sz23_694_unofficial_253
