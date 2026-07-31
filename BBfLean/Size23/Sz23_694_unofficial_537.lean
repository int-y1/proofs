import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #537: [7/30, 605/3, 3/77, 2/11, 63/2]

Vector representation:
```
-1 -1 -1  1  0
 0 -1  1  0  2
 0  1  0 -1 -1
 1  0  0  0 -1
-1  2  0  1  0
```

This Fractran program doesn't halt.

The orbit settles into a canonical family of states `(a, 0, c, 0, 0)` where `a`
runs through the non-multiples of three (`5, 7, 11, 13, 17, ...`) and `c` grows
quadratically. From `(a, 0, c, 0, 0)` the machine first drains `a` into `d` via
repeated `R5, R1, R1` rounds (each removing `3` from `a` and `2` from `c` while
adding `3` to `d`; the R5 rule here does *not* refill `c`, unlike the sibling
machine #536), then runs an `R3, R2` alternation that empties `d` back into `c`
and `e`, and finally an `R4` chain that pours `e` into `a`. One macro-cycle maps
`(3q+2, 0, 2q+1+k, 0, 0)` to `(3q+4, 0, 3q+3+k, 0, 0)` and
`(3q+1, 0, 2q+k, 0, 0)` to `(3q+5, 0, 3q+3+k, 0, 0)`, i.e. `a' = a+2` when
`a ≡ 2 (mod 3)` and `a' = a+4` when `a ≡ 1 (mod 3)`. Writing the canonical state
with a slack parameter `k` makes each macro a clean affine odometer step, so the
family is closed and the machine never halts.

Author: Claude (Opus 4.8)
Tokens used: 60507
-/

namespace Sz23_694_unofficial_537

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c+1, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e+2⟩
  | ⟨a, b, c, d+1, e+1⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a+1, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+2, c, d+1, e⟩
  | _ => none

/-- One `R5, R1, R1` round of the `a`-drain: removes `3` from `a`, `2` from `c`,
adds `3` to `d`. The first `R5` step needs a `rcases` on `d` because rule `R3`
inspects the `d` slot before it can rule itself out via the (zero) `e` slot. -/
theorem roundA : ∀ a c d, (⟨a+3, 0, c+2, d, 0⟩ : Q) [fm]⊢* ⟨a, 0, c, d+3, 0⟩ := by
  intro a c d
  apply stepStar_trans (step_stepStar
    (show (⟨a+3, 0, c+2, d, 0⟩ : Q) [fm]⊢ ⟨a+2, 2, c+2, d+1, 0⟩ from by
      rcases d with _ | d <;> rfl))
  step fm
  step fm
  finish

/-- Phase A: `q` drain rounds, moving `3q` from `a` into `d` and `2q` from `c`. -/
theorem drainA : ∀ q a c d, (⟨3*q + a, 0, c + 2*q, d, 0⟩ : Q) [fm]⊢* ⟨a, 0, c, 3*q + d, 0⟩ := by
  intro q
  induction' q with q ih <;> intro a c d
  · rw [show 3*0+a = a from by ring, show c+2*0 = c from by ring, show 3*0+d = d from by ring]
    finish
  · rw [show 3*(q+1)+a = (3*q+a)+3 from by ring, show c+2*(q+1) = (c+2*q)+2 from by ring]
    apply stepStar_trans (roundA (3*q+a) (c+2*q) d)
    apply stepStar_trans (ih a c (d+3))
    rw [show 3*q+(d+3) = 3*(q+1)+d from by ring]
    finish

/-- Tail for `a ≡ 2 (mod 3)`: from `(2, 0, C+1, D, 0)` reach `(0, 0, C+1, D+2, 2)`. -/
theorem tail2 : ∀ C D, (⟨2, 0, C+1, D, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, C+1, D+2, 2⟩ := by
  intro C D
  apply step_stepStar_stepPlus
    (show (⟨2, 0, C+1, D, 0⟩ : Q) [fm]⊢ ⟨1, 2, C+1, D+1, 0⟩ from by
      rcases D with _ | D <;> rfl)
  step fm
  step fm
  finish

/-- Tail for `a ≡ 1 (mod 3)`: from `(1, 0, C, D, 0)` reach `(0, 0, C+2, D+1, 4)`. -/
theorem tail1 : ∀ C D, (⟨1, 0, C, D, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, C+2, D+1, 4⟩ := by
  intro C D
  apply step_stepStar_stepPlus
    (show (⟨1, 0, C, D, 0⟩ : Q) [fm]⊢ ⟨0, 2, C, D+1, 0⟩ from by
      rcases D with _ | D <;> rfl)
  step fm
  step fm
  finish

/-- Phase C: `R3, R2` alternation draining `D` into `c` and `e`. -/
theorem r3r2 : ∀ D c e, (⟨0, 0, c, D, e+1⟩ : Q) [fm]⊢* ⟨0, 0, c+D, 0, e+1+D⟩ := by
  intro D
  induction' D with D ih <;> intro c e
  · rw [show c+0 = c from by ring, show e+1+0 = e+1 from by ring]; finish
  · step fm; step fm
    apply stepStar_trans (ih (c+1) (e+1))
    rw [show (c+1)+D = c+(D+1) from by ring, show (e+1)+1+D = e+1+(D+1) from by ring]
    finish

/-- Phase D: `R4` chain pouring `e` into `a`. -/
theorem r4chain : ∀ e a c, (⟨a, 0, c, 0, e⟩ : Q) [fm]⊢* ⟨a+e, 0, c, 0, 0⟩ := by
  intro e
  induction' e with e ih <;> intro a c
  · rw [show a+0 = a from by ring]; finish
  · apply stepStar_trans (step_stepStar
      (show (⟨a, 0, c, 0, e+1⟩ : Q) [fm]⊢ ⟨a+1, 0, c, 0, e⟩ from by
        rcases a with _ | a <;> rfl))
    apply stepStar_trans (ih (a+1) c)
    rw [show (a+1)+e = a+(e+1) from by ring]
    finish

/-- Macro for canonical states with `a ≡ 2 (mod 3)`. -/
theorem macro_r2 (q k : ℕ) :
    (⟨3*q+2, 0, 2*q+1+k, 0, 0⟩ : Q) [fm]⊢⁺ ⟨3*q+4, 0, 3*q+3+k, 0, 0⟩ := by
  apply stepStar_stepPlus_stepPlus
    (show (⟨3*q+2, 0, 2*q+1+k, 0, 0⟩ : Q) [fm]⊢* ⟨2, 0, k+1, 3*q, 0⟩ from by
      have h := drainA q 2 (k+1) 0
      rw [show 3*q+2 = 3*q+2 from by ring, show (k+1)+2*q = 2*q+1+k from by ring,
          show 3*q+0 = 3*q from by ring] at h
      exact h)
  apply stepPlus_stepStar_stepPlus (tail2 k (3*q))
  apply stepStar_trans (r3r2 (3*q+2) (k+1) 1)
  rw [show (k+1)+(3*q+2) = 3*q+3+k from by ring, show 1+1+(3*q+2) = 3*q+4 from by ring]
  have h := r4chain (3*q+4) 0 (3*q+3+k)
  rw [show (0:ℕ)+(3*q+4) = 3*q+4 from by ring] at h
  exact h

/-- Macro for canonical states with `a ≡ 1 (mod 3)`. -/
theorem macro_r1 (q k : ℕ) :
    (⟨3*q+1, 0, 2*q+k, 0, 0⟩ : Q) [fm]⊢⁺ ⟨3*q+5, 0, 3*q+3+k, 0, 0⟩ := by
  apply stepStar_stepPlus_stepPlus
    (show (⟨3*q+1, 0, 2*q+k, 0, 0⟩ : Q) [fm]⊢* ⟨1, 0, k, 3*q, 0⟩ from by
      have h := drainA q 1 k 0
      rw [show 3*q+1 = 3*q+1 from by ring, show k+2*q = 2*q+k from by ring,
          show 3*q+0 = 3*q from by ring] at h
      exact h)
  apply stepPlus_stepStar_stepPlus (tail1 k (3*q))
  apply stepStar_trans (r3r2 (3*q+1) (k+2) 3)
  rw [show (k+2)+(3*q+1) = 3*q+3+k from by ring, show 3+1+(3*q+1) = 3*q+5 from by ring]
  have h := r4chain (3*q+5) 0 (3*q+3+k)
  rw [show (0:ℕ)+(3*q+5) = 3*q+5 from by ring] at h
  exact h

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨5, 0, 3, 0, 0⟩) (by unfold c₀; execute fm 10)
  apply progress_nonhalt (fm := fm)
    (P := fun s ↦ ∃ q k : ℕ,
      s = ⟨3*q+2, 0, 2*q+1+k, 0, 0⟩ ∨ s = ⟨3*q+1, 0, 2*q+k, 0, 0⟩)
  · intro s hs
    obtain ⟨q, k, h⟩ := hs
    rcases h with h | h
    · subst h
      refine ⟨⟨3*q+4, 0, 3*q+3+k, 0, 0⟩,
        ⟨q+1, q+1+k, Or.inr ?_⟩, macro_r2 q k⟩
      rw [show 3*(q+1)+1 = 3*q+4 from by ring,
          show 2*(q+1)+(q+1+k) = 3*q+3+k from by ring]
    · subst h
      refine ⟨⟨3*q+5, 0, 3*q+3+k, 0, 0⟩,
        ⟨q+1, q+k, Or.inl ?_⟩, macro_r1 q k⟩
      rw [show 3*(q+1)+2 = 3*q+5 from by ring,
          show 2*(q+1)+1+(q+k) = 3*q+3+k from by ring]
  · exact ⟨1, 0, Or.inl rfl⟩

end Sz23_694_unofficial_537
