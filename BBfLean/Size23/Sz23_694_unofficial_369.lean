import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #369: [5/6, 16/35, 77/2, 3/7, 14/33]

Vector representation:
```
-1 -1  1  0  0
 4  0 -1 -1  0
-1  0  0  1  1
 0  1  0 -1  0
 1 -1  0  1 -1
```

This Fractran program doesn't halt.

The reachable orbit funnels into the canonical family `(a, 0, 0, 0, e)` where `a`
doubles on every macro step. A macro `(a,0,0,0,e) ⊢⁺ (2a,0,0,0,e')` is total *unless*
`a ≡ 0 (mod 6)`, in which case the machine halts; but the orbit's `a` is always a power
of two (`4,8,16,32,…`), so `a ≡ 2` or `4 (mod 6)` forever and it never halts. Widening
the family with a base-6 carry `a = 6q+r`, `r ∈ {2,4}`, makes the map a clean
piecewise-affine odometer: `(6q+2,0,0,0,e) ⊢⁺ (12q+4,0,0,0,e+9q+1)` and
`(6q+4,0,0,0,e) ⊢⁺ (12q+8,0,0,0,e+9q+5)`. Since `2·(6q+2)=6·(2q)+4` and
`2·(6q+4)=6·(2q+1)+2`, the residue alternates between `2` and `4`, so the family is
closed under `⊢⁺` and never reaches a dead state (which needs `a ≡ 0 (mod 6)`). Each
macro drains `a` into `d` then `b` (`R3`,`R4`), consumes `b` in base-6 blocks via an
`R5,R1,R2,R1,R1,R1,R1` round that grows `c`, and finally refills `a` from `c` with an
`R3,R2` escalator. Hence the machine never halts.

Author: Claude (Opus 4.8)
Tokens used: 103048
-/

namespace Sz23_694_unofficial_369

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a+4, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+1, e+1⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a, b+1, c, d, e+1⟩ => some ⟨a+1, b, c, d+1, e⟩
  | _ => none

/-- Phase A: `R3` drains register `a` into `d` and `e`. -/
theorem phaseA : ∀ a d e, (⟨a, 0, 0, d, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, d + a, e + a⟩ := by
  intro a
  induction' a with a ih <;> intro d e
  · finish
  · step fm
    apply stepStar_trans (ih (d + 1) (e + 1))
    rw [show d + (a + 1) = (d + 1) + a from by omega, show e + (a + 1) = (e + 1) + a from by omega]
    finish

theorem phaseA0 (a e : ℕ) : (⟨a, 0, 0, 0, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, a, e + a⟩ := by
  have h := phaseA a 0 e
  rwa [Nat.zero_add] at h

/-- Phase B: `R4` drains register `d` into `b`. -/
theorem phaseB : ∀ d B e, (⟨0, B, 0, d, e⟩ : Q) [fm]⊢* ⟨0, B + d, 0, 0, e⟩ := by
  intro d
  induction' d with d ih <;> intro B e
  · finish
  · step fm
    apply stepStar_trans (ih (B + 1) e)
    rw [show B + (d + 1) = (B + 1) + d from by omega]
    finish

/-- One base-6 round of phase 3a: peel 6 from `b`, add 4 to `c`, use 1 from `e`. -/
theorem round3a (B C E : ℕ) : (⟨0, B + 6, C, 0, E + 1⟩ : Q) [fm]⊢⁺ ⟨0, B, C + 4, 0, E⟩ := by
  rcases C with _ | C <;> execute fm 7

/-- Chain of `m` base-6 rounds. -/
theorem chainRound : ∀ m base C E, (⟨0, 6 * m + base, C, 0, E + m⟩ : Q) [fm]⊢* ⟨0, base, C + 4 * m, 0, E⟩ := by
  intro m
  induction' m with m ih <;> intro base C E
  · simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero]; finish
  · rw [show 6 * (m + 1) + base = (6 * m + base) + 6 from by ring,
        show E + (m + 1) = (E + m) + 1 from by omega]
    apply stepStar_trans (stepPlus_stepStar (round3a (6 * m + base) C (E + m)))
    apply stepStar_trans (ih base (C + 4) E)
    rw [show C + 4 * (m + 1) = (C + 4) + 4 * m from by ring]
    finish

/-- Base tail of phase 3a for `r = 2`: `R5,R1,R2`. -/
theorem baseR2 (C E : ℕ) : (⟨0, 2, C, 0, E + 1⟩ : Q) [fm]⊢⁺ ⟨4, 0, C, 0, E⟩ := by
  rcases C with _ | C <;> execute fm 3

/-- Base tail of phase 3a for `r = 4`: `R5,R1,R2,R1,R1`. -/
theorem baseR4 (C E : ℕ) : (⟨0, 4, C, 0, E + 1⟩ : Q) [fm]⊢⁺ ⟨2, 0, C + 2, 0, E⟩ := by
  rcases C with _ | C <;> execute fm 5

/-- Phase 3b: `R3,R2` escalator refills `a` from `c`. -/
theorem phase3b : ∀ C A e, (⟨A + 1, 0, C, 0, e⟩ : Q) [fm]⊢* ⟨A + 1 + 3 * C, 0, 0, 0, e + C⟩ := by
  intro C
  induction' C with C ih <;> intro A e
  · simp only [Nat.mul_zero, Nat.add_zero]; finish
  · step fm; step fm
    apply stepStar_trans (ih (A + 3) (e + 1))
    rw [show A + 1 + 3 * (C + 1) = (A + 3) + 1 + 3 * C from by ring,
        show e + (C + 1) = (e + 1) + C from by omega]
    finish

/-- Macro for residue `r = 2`. -/
theorem macro2 (q e : ℕ) :
    (⟨6 * q + 2, 0, 0, 0, e⟩ : Q) [fm]⊢⁺ ⟨12 * q + 4, 0, 0, 0, e + 9 * q + 1⟩ := by
  apply stepStar_stepPlus_stepPlus (phaseA0 (6 * q + 2) e)
  apply stepStar_stepPlus_stepPlus (phaseB (6 * q + 2) 0 (e + (6 * q + 2)))
  rw [show 0 + (6 * q + 2) = 6 * q + 2 from by omega,
      show e + (6 * q + 2) = (e + 5 * q + 2) + q from by ring]
  apply stepStar_stepPlus_stepPlus (chainRound q 2 0 (e + 5 * q + 2))
  rw [show 0 + 4 * q = 4 * q from by omega,
      show e + 5 * q + 2 = (e + 5 * q + 1) + 1 from by omega,
      show 12 * q + 4 = 3 + 1 + 3 * (4 * q) from by ring,
      show e + 9 * q + 1 = (e + 5 * q + 1) + 4 * q from by ring]
  exact stepPlus_stepStar_stepPlus (baseR2 (4 * q) (e + 5 * q + 1)) (phase3b (4 * q) 3 (e + 5 * q + 1))

/-- Macro for residue `r = 4`. -/
theorem macro4 (q e : ℕ) :
    (⟨6 * q + 4, 0, 0, 0, e⟩ : Q) [fm]⊢⁺ ⟨12 * q + 8, 0, 0, 0, e + 9 * q + 5⟩ := by
  apply stepStar_stepPlus_stepPlus (phaseA0 (6 * q + 4) e)
  apply stepStar_stepPlus_stepPlus (phaseB (6 * q + 4) 0 (e + (6 * q + 4)))
  rw [show 0 + (6 * q + 4) = 6 * q + 4 from by omega,
      show e + (6 * q + 4) = (e + 5 * q + 4) + q from by ring]
  apply stepStar_stepPlus_stepPlus (chainRound q 4 0 (e + 5 * q + 4))
  rw [show 0 + 4 * q = 4 * q from by omega,
      show e + 5 * q + 4 = (e + 5 * q + 3) + 1 from by omega,
      show 12 * q + 8 = 1 + 1 + 3 * (4 * q + 2) from by ring,
      show e + 9 * q + 5 = (e + 5 * q + 3) + (4 * q + 2) from by ring]
  exact stepPlus_stepStar_stepPlus (baseR4 (4 * q) (e + 5 * q + 3)) (phase3b (4 * q + 2) 1 (e + 5 * q + 3))

/-- The widened canonical family. -/
def P : Q → Prop := fun s ↦ ∃ q e, s = ⟨6 * q + 2, 0, 0, 0, e⟩ ∨ s = ⟨6 * q + 4, 0, 0, 0, e⟩

theorem progress : ∀ s, P s → ∃ s', P s' ∧ s [fm]⊢⁺ s' := by
  rintro s ⟨q, e, h | h⟩ <;> subst h
  · refine ⟨⟨12 * q + 4, 0, 0, 0, e + 9 * q + 1⟩, ⟨2 * q, e + 9 * q + 1, ?_⟩, macro2 q e⟩
    right
    rw [show 12 * q + 4 = 6 * (2 * q) + 4 from by ring]
  · refine ⟨⟨12 * q + 8, 0, 0, 0, e + 9 * q + 5⟩, ⟨2 * q + 1, e + 9 * q + 5, ?_⟩, macro4 q e⟩
    left
    rw [show 12 * q + 8 = 6 * (2 * q + 1) + 2 from by ring]

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨4, 0, 0, 0, 0⟩) (by execute fm 9)
  exact progress_nonhalt P progress ⟨0, 0, Or.inr rfl⟩

end Sz23_694_unofficial_369
