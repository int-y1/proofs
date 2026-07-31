import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #370: [5/6, 16/35, 77/2, 3/7, 4/33]

Vector representation:
```
-1 -1  1  0  0
 4  0 -1 -1  0
-1  0  0  1  1
 0  1  0 -1  0
 2 -1  0  0 -1
```

This Fractran program doesn't halt.

The reachable orbit funnels into the canonical family `(a, 0, 0, 0, e)` where `a`
doubles on every macro step. Each macro first drains `a` into `d` (rule `R3`), then
`d` into `b` (rule `R4`), then runs base-3 super-rounds `R5,R1,R1` that turn `b` into
`c` (two `c` per three `b`), and finally an `R3,R2` alternation that pumps `c` back
into `a` at `+3` per unit. Tracked in the single family the `e`-increment looks
Collatz-like, so we widen by the residue `a mod 3` into a clean piecewise-affine
odometer: `(3q+1,0,0,0,e) ⊢⁺ (6q+2,0,0,0,e+4q)` and
`(3q+2,0,0,0,e) ⊢⁺ (6q+4,0,0,0,e+4q+2)`. Since `2·(3q+1)=3·(2q)+2` and
`2·(3q+2)=3·(2q+1)+1`, the residue alternates between `1` and `2`, so the orbit is
closed under `⊢⁺` and never reaches the dead states that occur only when
`a ≡ 0 (mod 3)` — impossible for the powers of two the orbit visits. Hence the
machine never halts.

Author: Claude (Opus 4.8)
Tokens used: 71590
-/

namespace Sz23_694_unofficial_370

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a+4, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+1, e+1⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a, b+1, c, d, e+1⟩ => some ⟨a+2, b, c, d, e⟩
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

/-- Tail for residue `r = 1`: `R5` empties `b`. -/
theorem tail1 (C E : ℕ) : (⟨0, 1, C, 0, E + 1⟩ : Q) [fm]⊢⁺ ⟨2, 0, C, 0, E⟩ := by
  execute fm 1

/-- Tail for residue `r = 2`: `R5,R1` empties `b`. -/
theorem tail2 (C E : ℕ) : (⟨0, 2, C, 0, E + 1⟩ : Q) [fm]⊢⁺ ⟨1, 0, C + 1, 0, E⟩ := by
  execute fm 2

/-- Drain phase C2: `R3,R2` alternation pumps `c` into `a` at `+3` per unit. -/
theorem drain2 : ∀ C a X, (⟨a + 1, 0, C, 0, X⟩ : Q) [fm]⊢* ⟨a + 1 + 3 * C, 0, 0, 0, X + C⟩ := by
  intro C
  induction' C with C ih <;> intro a X
  · simp only [Nat.mul_zero, Nat.add_zero]; finish
  · step fm; step fm
    apply stepStar_trans (ih (a + 3) (X + 1))
    rw [show a + 3 + 1 + 3 * C = a + 1 + 3 * (C + 1) from by ring,
        show X + 1 + C = X + (C + 1) from by omega]
    finish

/-- Macro for residue `r = 1`. -/
theorem macro1 (q e : ℕ) :
    (⟨3 * q + 1, 0, 0, 0, e⟩ : Q) [fm]⊢⁺ ⟨6 * q + 2, 0, 0, 0, e + 4 * q⟩ := by
  apply stepStar_stepPlus_stepPlus (phaseA0 (3 * q + 1) e)
  apply stepStar_stepPlus_stepPlus (phaseB (3 * q + 1) 0 (e + (3 * q + 1)))
  rw [show 0 + (3 * q + 1) = 3 * q + 1 from by omega,
      show e + (3 * q + 1) = (e + 2 * q + 1) + q from by ring]
  apply stepStar_stepPlus_stepPlus (chainC q 1 0 (e + 2 * q + 1))
  rw [show e + 2 * q + 1 = (e + 2 * q) + 1 from by omega]
  apply stepPlus_stepStar_stepPlus (tail1 (0 + 2 * q) (e + 2 * q))
  have h := drain2 (0 + 2 * q) 1 (e + 2 * q)
  rw [show 1 + 1 + 3 * (0 + 2 * q) = 6 * q + 2 from by ring,
      show e + 2 * q + (0 + 2 * q) = e + 4 * q from by ring] at h
  exact h

/-- Macro for residue `r = 2`. -/
theorem macro2 (q e : ℕ) :
    (⟨3 * q + 2, 0, 0, 0, e⟩ : Q) [fm]⊢⁺ ⟨6 * q + 4, 0, 0, 0, e + 4 * q + 2⟩ := by
  apply stepStar_stepPlus_stepPlus (phaseA0 (3 * q + 2) e)
  apply stepStar_stepPlus_stepPlus (phaseB (3 * q + 2) 0 (e + (3 * q + 2)))
  rw [show 0 + (3 * q + 2) = 3 * q + 2 from by omega,
      show e + (3 * q + 2) = (e + 2 * q + 2) + q from by ring]
  apply stepStar_stepPlus_stepPlus (chainC q 2 0 (e + 2 * q + 2))
  rw [show e + 2 * q + 2 = (e + 2 * q + 1) + 1 from by omega]
  apply stepPlus_stepStar_stepPlus (tail2 (0 + 2 * q) (e + 2 * q + 1))
  have h := drain2 (0 + 2 * q + 1) 0 (e + 2 * q + 1)
  rw [show 0 + 1 + 3 * (0 + 2 * q + 1) = 6 * q + 4 from by ring,
      show e + 2 * q + 1 + (0 + 2 * q + 1) = e + 4 * q + 2 from by ring] at h
  exact h

/-- The widened canonical family, dispatched on `a mod 3 ∈ {1, 2}`. -/
def P : Q → Prop := fun s ↦ ∃ q e, s = ⟨3 * q + 1, 0, 0, 0, e⟩ ∨ s = ⟨3 * q + 2, 0, 0, 0, e⟩

theorem progress : ∀ s, P s → ∃ s', P s' ∧ s [fm]⊢⁺ s' := by
  rintro s ⟨q, e, h | h⟩ <;> subst h
  · refine ⟨⟨6 * q + 2, 0, 0, 0, e + 4 * q⟩, ⟨2 * q, e + 4 * q, ?_⟩, macro1 q e⟩
    right
    rw [show 6 * q + 2 = 3 * (2 * q) + 2 from by ring]
  · refine ⟨⟨6 * q + 4, 0, 0, 0, e + 4 * q + 2⟩, ⟨2 * q + 1, e + 4 * q + 2, ?_⟩, macro2 q e⟩
    left
    rw [show 6 * q + 4 = 3 * (2 * q + 1) + 1 from by ring]

theorem nonhalt : ¬halts fm c₀ := by
  exact progress_nonhalt P progress ⟨0, 0, Or.inl rfl⟩

end Sz23_694_unofficial_370
