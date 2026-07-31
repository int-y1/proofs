import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #417: [5/6, 77/2, 16/35, 3/7, 4/33]

Vector representation:
```
-1 -1  1  0  0
-1  0  0  1  1
 4  0 -1 -1  0
 0  1  0 -1  0
 2 -1  0  0 -1
```

This Fractran program doesn't halt.

The reachable orbit funnels into the canonical family `(0, 0, 0, d, e)` where `d`
doubles on every macro step. Each macro first drains `d` into `b` (rule `R4`), then
runs base-3 super-rounds `R5,R1,R1` that turn `b` into `c` (two `c` per three `b`,
one `e` consumed), a short residue tail, and finally a `R3,R2,R2,R2,R2` drain that
pumps `c` back into `d` at `+3` per unit while growing `e`. Tracked in the single
family the `e`-increment looks Collatz-like, so we widen by the residue `d mod 3`
into a clean piecewise-affine odometer: `(0,0,0,3q+1,e) ⊢⁺ (0,0,0,6q+2,e+7q+1)` and
`(0,0,0,3q+2,e) ⊢⁺ (0,0,0,6q+4,e+7q+4)`. Since `2·(3q+1)=3·(2q)+2` and
`2·(3q+2)=3·(2q+1)+1`, the residue alternates between `1` and `2`, so the orbit is
closed under `⊢⁺` and never reaches the dead states that occur only when
`d ≡ 0 (mod 3)` — impossible for the powers of two the orbit visits (the tracked
`e ≥ q+1` slack, absorbed as a fresh parameter, guarantees each super-round can
fire). Hence the machine never halts.

Author: Claude (Opus 4.8)
Tokens used: 70942
-/

namespace Sz23_694_unofficial_417

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+1, e+1⟩
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a+4, b, c, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a, b+1, c, d, e+1⟩ => some ⟨a+2, b, c, d, e⟩
  | _ => none

/-- Phase 1: `R4` drains register `d` into `b`. -/
theorem phase1 : ∀ D B E, (⟨0, B, 0, D, E⟩ : Q) [fm]⊢* ⟨0, B + D, 0, 0, E⟩ := by
  intro D
  induction' D with D ih <;> intro B E
  · finish
  · step fm
    apply stepStar_trans (ih (B + 1) E)
    rw [show B + (D + 1) = (B + 1) + D from by omega]
    finish

/-- One base-3 super-round `R5,R1,R1`: consume 3 from `b`, add 2 to `c`, decrement `e`. -/
theorem round (b C E : ℕ) : (⟨0, b + 3, C, 0, E + 1⟩ : Q) [fm]⊢⁺ ⟨0, b, C + 2, 0, E⟩ := by
  execute fm 3

/-- Chain of `k` super-rounds draining `b` down to its residue. -/
theorem chainC : ∀ k b C E, (⟨0, 3 * k + b, C, 0, E + k⟩ : Q) [fm]⊢* ⟨0, b, C + 2 * k, 0, E⟩ := by
  intro k
  induction' k with k ih <;> intro b C E
  · simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero]; finish
  · rw [show 3 * (k + 1) + b = (3 * k + b) + 3 from by ring,
        show E + (k + 1) = (E + k) + 1 from by omega]
    apply stepStar_trans (stepPlus_stepStar (round (3 * k + b) C (E + k)))
    apply stepStar_trans (ih b (C + 2) E)
    rw [show C + 2 + 2 * k = C + 2 * (k + 1) from by ring]
    finish

/-- Tail for residue `r = 1`: `R5,R2,R2` empties `b`, leaving `d = 2`. -/
theorem tail1 (C E : ℕ) : (⟨0, 1, C, 0, E + 1⟩ : Q) [fm]⊢⁺ ⟨0, 0, C, 2, E + 2⟩ := by
  execute fm 3

/-- Tail for residue `r = 2`: `R5,R1,R2` empties `b`, leaving `d = 1`. -/
theorem tail2 (C E : ℕ) : (⟨0, 2, C, 0, E + 1⟩ : Q) [fm]⊢⁺ ⟨0, 0, C + 1, 1, E + 1⟩ := by
  execute fm 3

/-- Phase 3: `R3,R2,R2,R2,R2` drain pumps `c` into `d` at `+3` per unit, `e` at `+4`. -/
theorem phase3 : ∀ C D E, (⟨0, 0, C, D + 1, E⟩ : Q) [fm]⊢* ⟨0, 0, 0, D + 1 + 3 * C, E + 4 * C⟩ := by
  intro C
  induction' C with C ih <;> intro D E
  · simp only [Nat.mul_zero, Nat.add_zero]; finish
  · step fm; step fm; step fm; step fm; step fm
    apply stepStar_trans (ih (D + 3) (E + 4))
    rw [show D + 3 + 1 + 3 * C = D + 1 + 3 * (C + 1) from by ring,
        show E + 4 + 4 * C = E + 4 * (C + 1) from by ring]
    finish

/-- Macro for residue `r = 1`. -/
theorem macro1 (q f : ℕ) :
    (⟨0, 0, 0, 3 * q + 1, q + 1 + f⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 6 * q + 2, 8 * q + 2 + f⟩ := by
  apply stepStar_stepPlus_stepPlus (phase1 (3 * q + 1) 0 (q + 1 + f))
  rw [show (0 : ℕ) + (3 * q + 1) = 3 * q + 1 from by omega,
      show q + 1 + f = (f + 1) + q from by omega]
  apply stepStar_stepPlus_stepPlus (chainC q 1 0 (f + 1))
  rw [Nat.zero_add]
  apply stepPlus_stepStar_stepPlus (tail1 (2 * q) f)
  have h := phase3 (2 * q) 1 (f + 2)
  rw [show 1 + 1 + 3 * (2 * q) = 6 * q + 2 from by ring,
      show f + 2 + 4 * (2 * q) = 8 * q + 2 + f from by ring] at h
  exact h

/-- Macro for residue `r = 2`. -/
theorem macro2 (q f : ℕ) :
    (⟨0, 0, 0, 3 * q + 2, q + 1 + f⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 6 * q + 4, 8 * q + 5 + f⟩ := by
  apply stepStar_stepPlus_stepPlus (phase1 (3 * q + 2) 0 (q + 1 + f))
  rw [show (0 : ℕ) + (3 * q + 2) = 3 * q + 2 from by omega,
      show q + 1 + f = (f + 1) + q from by omega]
  apply stepStar_stepPlus_stepPlus (chainC q 2 0 (f + 1))
  rw [Nat.zero_add]
  apply stepPlus_stepStar_stepPlus (tail2 (2 * q) f)
  have h := phase3 (2 * q + 1) 0 (f + 1)
  rw [show 0 + 1 + 3 * (2 * q + 1) = 6 * q + 4 from by ring,
      show f + 1 + 4 * (2 * q + 1) = 8 * q + 5 + f from by ring] at h
  exact h

/-- The widened canonical family, dispatched on `d mod 3 ∈ {1, 2}`. -/
def P : Q → Prop := fun s ↦ ∃ q f, s = ⟨0, 0, 0, 3 * q + 1, q + 1 + f⟩ ∨ s = ⟨0, 0, 0, 3 * q + 2, q + 1 + f⟩

theorem progress : ∀ s, P s → ∃ s', P s' ∧ s [fm]⊢⁺ s' := by
  rintro s ⟨q, f, h | h⟩ <;> subst h
  · refine ⟨⟨0, 0, 0, 6 * q + 2, 8 * q + 2 + f⟩, ⟨2 * q, 6 * q + 1 + f, ?_⟩, macro1 q f⟩
    right
    rw [show 6 * q + 2 = 3 * (2 * q) + 2 from by ring,
        show 8 * q + 2 + f = 2 * q + 1 + (6 * q + 1 + f) from by ring]
  · refine ⟨⟨0, 0, 0, 6 * q + 4, 8 * q + 5 + f⟩, ⟨2 * q + 1, 6 * q + 3 + f, ?_⟩, macro2 q f⟩
    left
    rw [show 6 * q + 4 = 3 * (2 * q + 1) + 1 from by ring,
        show 8 * q + 5 + f = 2 * q + 1 + 1 + (6 * q + 3 + f) from by ring]

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨0, 0, 0, 1, 1⟩) (by execute fm 1)
  exact progress_nonhalt P progress ⟨0, 0, Or.inl rfl⟩

end Sz23_694_unofficial_417
