import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #196: [16/15, 3/14, 55/2, 7/5, 4/77]

Vector representation:
```
 4 -1 -1  0  0
-1  1  0 -1  0
-1  0  1  0  1
 0  0 -1  1  0
 2  0  0 -1 -1
```

This Fractran program doesn't halt.

The reachable orbit funnels into the canonical family `(a, 0, 0, 0, e)` where `a`
doubles on every macro step. Tracked in that single family the `e`-increment looks
Collatz-like (`2,2,4,4,6,6,…`), because the macro drains the register `d = a` in
blocks of three (the super-round `R5,R2,R2`). Widening the family by the residue
`a mod 3` makes the map a clean piecewise-affine odometer:
`(3q+1,0,0,0,e) ⊢⁺ (6q+2,0,0,0,e+4q)` and `(3q+2,0,0,0,e) ⊢⁺ (6q+4,0,0,0,e+4q+2)`.
Since `2·(3q+1)=3·(2q)+2` and `2·(3q+2)=3·(2q+1)+1`, the residue alternates between
`1` and `2`, so the orbit is closed under `⊢⁺` and never reaches the dead states that
occur only when `a ≡ 0 (mod 3)` — impossible for the powers of two the orbit visits.
Hence the machine never halts.

Author: Claude (Opus 4.8)
Tokens used: 94040
-/

namespace Sz23_694_unofficial_196

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+4, b, c, d, e⟩
  | ⟨a+1, b, c, d+1, e⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+1, d, e+1⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b, c, d+1, e+1⟩ => some ⟨a+2, b, c, d, e⟩
  | _ => none

/-- Phase A: `R3` drains register `a` into `c` and `e`. -/
theorem phaseA : ∀ a c e, (⟨a, 0, c, 0, e⟩ : Q) [fm]⊢* ⟨0, 0, c + a, 0, e + a⟩ := by
  intro a
  induction' a with a ih <;> intro c e
  · finish
  · step fm
    apply stepStar_trans (ih (c + 1) (e + 1))
    rw [show c + (a + 1) = (c + 1) + a from by omega, show e + (a + 1) = (e + 1) + a from by omega]
    finish

theorem phaseA0 (a e : ℕ) : (⟨a, 0, 0, 0, e⟩ : Q) [fm]⊢* ⟨0, 0, a, 0, e + a⟩ := by
  have h := phaseA a 0 e
  rwa [Nat.zero_add] at h

/-- Phase B: `R4` drains register `c` into `d`. -/
theorem phaseB : ∀ c d e, (⟨0, 0, c, d, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, d + c, e⟩ := by
  intro c
  induction' c with c ih <;> intro d e
  · finish
  · step fm
    apply stepStar_trans (ih (d + 1) e)
    rw [show d + (c + 1) = (d + 1) + c from by omega]
    finish

/-- One base-3 super-round `R5,R2,R2`: consume 3 from `d`, add 2 to `b`, decrement `e`. -/
theorem round (B d E : ℕ) : (⟨0, B, 0, d + 3, E + 1⟩ : Q) [fm]⊢⁺ ⟨0, B + 2, 0, d, E⟩ := by
  execute fm 3

/-- Chain of `k` super-rounds. -/
theorem chainC : ∀ k B d E, (⟨0, B, 0, 3 * k + d, E + k⟩ : Q) [fm]⊢* ⟨0, B + 2 * k, 0, d, E⟩ := by
  intro k
  induction' k with k ih <;> intro B d E
  · simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero]; finish
  · rw [show 3 * (k + 1) + d = (3 * k + d) + 3 from by ring,
        show E + (k + 1) = (E + k) + 1 from by omega]
    apply stepStar_trans (stepPlus_stepStar (round B (3 * k + d) (E + k)))
    apply stepStar_trans (ih (B + 2) d E)
    rw [show B + 2 * (k + 1) = (B + 2) + 2 * k from by ring]
    finish

/-- Drain phase: `R3`,`R1` alternation empties `b` into `a`. -/
theorem drain : ∀ B a e, (⟨a + 1, B, 0, 0, e⟩ : Q) [fm]⊢* ⟨a + 1 + 3 * B, 0, 0, 0, e + B⟩ := by
  intro B
  induction' B with B ih <;> intro a e
  · simp only [Nat.mul_zero, Nat.add_zero]; finish
  · step fm; step fm
    apply stepStar_trans (ih (a + 3) (e + 1))
    rw [show a + 1 + 3 * (B + 1) = (a + 3) + 1 + 3 * B from by ring,
        show e + (B + 1) = (e + 1) + B from by omega]
    finish

/-- Tail for residue `r = 1`: after `R5` the register `d` is empty. -/
theorem tail1 (B E : ℕ) : (⟨0, B, 0, 1, E + 1⟩ : Q) [fm]⊢* ⟨2 + 3 * B, 0, 0, 0, E + B⟩ := by
  step fm
  have h := drain B 1 E
  rw [show (1 : ℕ) + 1 + 3 * B = 2 + 3 * B from by ring] at h
  exact h

/-- Tail for residue `r = 2`: after `R5,R2` the register `d` is empty. -/
theorem tail2 (B E : ℕ) : (⟨0, B, 0, 2, E + 1⟩ : Q) [fm]⊢* ⟨4 + 3 * B, 0, 0, 0, E + B + 1⟩ := by
  step fm; step fm
  have h := drain (B + 1) 0 E
  rw [show (0 : ℕ) + 1 + 3 * (B + 1) = 4 + 3 * B from by ring,
      show E + (B + 1) = E + B + 1 from by omega] at h
  exact h

/-- Macro for residue `r = 1`. -/
theorem macro1 (q e : ℕ) :
    (⟨3 * q + 1, 0, 0, 0, e⟩ : Q) [fm]⊢⁺ ⟨6 * q + 2, 0, 0, 0, e + 4 * q⟩ := by
  apply stepStar_stepPlus (h₂ := by simp only [ne_eq, Prod.mk.injEq, not_and]; omega)
  apply stepStar_trans (phaseA0 (3 * q + 1) e)
  apply stepStar_trans (phaseB (3 * q + 1) 0 (e + (3 * q + 1)))
  rw [show 0 + (3 * q + 1) = 3 * q + 1 from by omega,
      show e + (3 * q + 1) = (e + 2 * q + 1) + q from by ring]
  apply stepStar_trans (chainC q 0 1 (e + 2 * q + 1))
  rw [show 0 + 2 * q = 2 * q from by omega,
      show e + 2 * q + 1 = (e + 2 * q) + 1 from by omega]
  apply stepStar_trans (tail1 (2 * q) (e + 2 * q))
  rw [show 2 + 3 * (2 * q) = 6 * q + 2 from by ring,
      show e + 2 * q + 2 * q = e + 4 * q from by ring]
  finish

/-- Macro for residue `r = 2`. -/
theorem macro2 (q e : ℕ) :
    (⟨3 * q + 2, 0, 0, 0, e⟩ : Q) [fm]⊢⁺ ⟨6 * q + 4, 0, 0, 0, e + 4 * q + 2⟩ := by
  apply stepStar_stepPlus (h₂ := by simp only [ne_eq, Prod.mk.injEq, not_and]; omega)
  apply stepStar_trans (phaseA0 (3 * q + 2) e)
  apply stepStar_trans (phaseB (3 * q + 2) 0 (e + (3 * q + 2)))
  rw [show 0 + (3 * q + 2) = 3 * q + 2 from by omega,
      show e + (3 * q + 2) = (e + 2 * q + 2) + q from by ring]
  apply stepStar_trans (chainC q 0 2 (e + 2 * q + 2))
  rw [show 0 + 2 * q = 2 * q from by omega,
      show e + 2 * q + 2 = (e + 2 * q + 1) + 1 from by omega]
  apply stepStar_trans (tail2 (2 * q) (e + 2 * q + 1))
  rw [show 4 + 3 * (2 * q) = 6 * q + 4 from by ring,
      show e + 2 * q + 1 + 2 * q + 1 = e + 4 * q + 2 from by ring]
  finish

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

end Sz23_694_unofficial_196
