import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #134: [11/105, 20/3, 3/22, 7/2, 495/7]

Vector representation:
```
 0 -1 -1 -1  1
 2 -1  1  0  0
-1  1  0  0 -1
-1  0  0  1  0
 0  2  1 -1  1
```

This Fractran program doesn't halt.

The orbit settles into a canonical family of states `(a, 0, c, 0, 0)` where `a`
runs through the non-multiples of three (`5, 7, 11, 13, 17, ...`) and `c` grows
quadratically. One macro-cycle maps `(a, 0, c, 0, 0)` to `(a', 0, c', 0, 0)` with
`a' = a + 2` when `a ≡ 2 (mod 3)` and `a' = a + 4` when `a ≡ 1 (mod 3)`; `c`
increases by roughly `2a/3` each cycle. Writing the canonical state as
`(3q+r, 0, C+q, 0, 0)` with `r ∈ {1, 2}` makes each macro a clean affine odometer
step, so the family is closed and the machine never halts.

Author: Claude (Opus 4.8)
Tokens used: 116913
-/

namespace Sz23_694_unofficial_134

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d+1, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+2, b, c+1, d, e⟩
  | ⟨a+1, b, c, d, e+1⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+2, c+1, d, e+1⟩
  | _ => none

/-- Phase A: move the whole `a` register into `d` via repeated R4. -/
theorem phaseA : ∀ a d c, (⟨a, 0, c, d, 0⟩ : Q) [fm]⊢* ⟨0, 0, c, d + a, 0⟩ := by
  intro a
  induction' a with a ih <;> intro d c
  · finish
  · step fm
    apply stepStar_trans (ih (d + 1) c)
    ring_nf
    finish

/-- One drain cycle: R5, R1, R1. -/
theorem cycleStep (c d e : ℕ) :
    (⟨0, 0, c + 1, d + 3, e⟩ : Q) [fm]⊢* ⟨0, 0, c, d, e + 3⟩ := by
  step fm; step fm; step fm; finish

/-- Phase B: `q` drain cycles, leaving `D` in the `d` register. -/
theorem bulk : ∀ q D c e,
    (⟨0, 0, c + q, D + 3 * q, e⟩ : Q) [fm]⊢* ⟨0, 0, c, D, e + 3 * q⟩ := by
  intro q
  induction' q with q ih <;> intro D c e
  · finish
  · apply stepStar_trans (cycleStep (c + q) (D + 3 * q) e)
    apply stepStar_trans (ih D c (e + 3))
    ring_nf
    finish

/-- Phase C: R3, R2 pairs draining `e` into `a` and `c`. -/
theorem phaseC : ∀ E A c,
    (⟨A + 1, 0, c, 0, E⟩ : Q) [fm]⊢* ⟨A + 1 + E, 0, c + E, 0, 0⟩ := by
  intro E
  induction' E with E ih <;> intro A c
  · finish
  · step fm; step fm
    apply stepStar_trans (ih (A + 1) (c + 1))
    ring_nf
    finish

/-- Macro for canonical states with `a ≡ 2 (mod 3)`. -/
theorem macro_r2 (q C : ℕ) :
    (⟨3 * q + 2, 0, C + q, 0, 0⟩ : Q) [fm]⊢⁺ ⟨3 * q + 4, 0, C + 3 * q + 3, 0, 0⟩ := by
  apply stepStar_stepPlus_stepPlus (phaseA (3 * q + 2) 0 (C + q))
  rw [show (0 + (3 * q + 2) : ℕ) = 2 + 3 * q from by ring]
  apply stepStar_stepPlus_stepPlus (bulk q 2 C 0)
  rw [show (0 + 3 * q : ℕ) = 3 * q from by ring]
  step fm; step fm; step fm
  rw [show (3 * q + 4 : ℕ) = 1 + 1 + (3 * q + 2) from by ring,
      show (C + 3 * q + 3 : ℕ) = (C + 1) + (3 * q + 2) from by ring]
  exact phaseC (3 * q + 2) 1 (C + 1)

/-- Macro for canonical states with `a ≡ 1 (mod 3)`. -/
theorem macro_r1 (q C : ℕ) :
    (⟨3 * q + 1, 0, C + q, 0, 0⟩ : Q) [fm]⊢⁺ ⟨3 * q + 5, 0, C + 3 * q + 4, 0, 0⟩ := by
  apply stepStar_stepPlus_stepPlus (phaseA (3 * q + 1) 0 (C + q))
  rw [show (0 + (3 * q + 1) : ℕ) = 1 + 3 * q from by ring]
  apply stepStar_stepPlus_stepPlus (bulk q 1 C 0)
  rw [show (0 + 3 * q : ℕ) = 3 * q from by ring]
  step fm; step fm; step fm
  rw [show (3 * q + 5 : ℕ) = 3 + 1 + (3 * q + 1) from by ring,
      show (C + 3 * q + 4 : ℕ) = (C + 3) + (3 * q + 1) from by ring]
  exact phaseC (3 * q + 1) 3 (C + 3)

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨5, 0, 4, 0, 0⟩) (by unfold c₀; execute fm 6)
  apply progress_nonhalt (fm := fm)
    (P := fun s ↦ ∃ q C : ℕ,
      s = ⟨3 * q + 2, 0, C + q, 0, 0⟩ ∨ s = ⟨3 * q + 1, 0, C + q, 0, 0⟩)
  · intro s hs
    obtain ⟨q, C, h⟩ := hs
    rcases h with h | h
    · subst h
      refine ⟨⟨3 * (q + 1) + 1, 0, (C + 2 * q + 2) + (q + 1), 0, 0⟩,
        ⟨q + 1, C + 2 * q + 2, Or.inr rfl⟩, ?_⟩
      rw [show (3 * (q + 1) + 1 : ℕ) = 3 * q + 4 from by ring,
          show ((C + 2 * q + 2) + (q + 1) : ℕ) = C + 3 * q + 3 from by ring]
      exact macro_r2 q C
    · subst h
      refine ⟨⟨3 * (q + 1) + 2, 0, (C + 2 * q + 3) + (q + 1), 0, 0⟩,
        ⟨q + 1, C + 2 * q + 3, Or.inl rfl⟩, ?_⟩
      rw [show (3 * (q + 1) + 2 : ℕ) = 3 * q + 5 from by ring,
          show ((C + 2 * q + 3) + (q + 1) : ℕ) = C + 3 * q + 4 from by ring]
      exact macro_r1 q C
  · exact ⟨1, 3, Or.inl rfl⟩

end Sz23_694_unofficial_134
