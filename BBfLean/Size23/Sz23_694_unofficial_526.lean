import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #526: [7/30, 33/2, 16/77, 5/11, 77/3]

Vector representation:
```
-1 -1 -1  1  0
-1  1  0  0  1
 4  0  0 -1 -1
 0  0  1  0 -1
 0 -1  0  1  1
```

This Fractran program doesn't halt.

After a 211-step bootstrap the orbit enters the canonical family
`C(F,g) = (0, 5F+g+11, 0, 0, 4F+8)`, a state with only `b` and `e` nonzero where the
`e` register is always a multiple of `4` (write `e = 4(F+2)` and the `b` register as
`5F+g+11 = (g+1) + 5(F+2)`, so the "slack" `g ≥ 0` measures how far `b` exceeds the
threshold `5·(e/4)+1` needed for the drain to close). Each macro runs four phases: an
`R4` chain that moves all of `e` into `c` (giving `(0, b, 4f, 0, 0)` with `f = e/4`), a
super-round drain (`R5,R3,R1×4`) that removes `5` from `b` and `4` from `c` per round,
running `f` rounds until `c` is exhausted and leaving `(0, g+1, 0, 4f, 0)`, a kickoff
(`R5,R3,R2×4`) priming `e`, and a final `R3/R2×4` growth chain that empties `d` back
into `b` and `e` (adding `4` to `b` and `3` to `e` per unit of `d`). The net effect is
the clean affine map `C(F,g) ⊢⁺ C(3F+5, g+F)`, i.e. `e` triples (`e' = 3e+4`) while the
slack accumulates (`g' = g+F ≥ 0`). The residual `g ≥ 0` is preserved, so every drain
always has enough of `b` to fire; the family is closed under the macro and the machine
never halts. (Naively tracking `(b,e)` alone gives a Collatz-like map because `b` grows
like `(11/8)e`; carrying the slack `g = b − (5·e/4 + 1)` makes it affine.)

Author: Claude
Tokens used: 125612
-/

namespace Sz23_694_unofficial_526

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c+1, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d, e+1⟩
  | ⟨a, b, c, d+1, e+1⟩ => some ⟨a+4, b, c, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d+1, e+1⟩
  | _ => none

/-- Phase A (`R4` chain): drains `e` into `c`. -/
theorem phaseA : ∀ e b c, (⟨0, b, c, 0, e⟩ : Q) [fm]⊢* ⟨0, b, c + e, 0, 0⟩ := by
  intro e; induction e with
  | zero =>
    intro b c
    rw [show c + 0 = c from by ring]; exists 0
  | succ e ih =>
    intro b c
    step fm
    apply stepStar_trans (ih b (c + 1))
    rw [show (c + 1) + e = c + (e + 1) from by ring]; finish

/-- Phase B (super-round drain `R5,R3,R1×4`): each round removes `5` from `b`, `4` from
`c` and moves `4` into `d`; runs `k` rounds until `c` is exhausted. -/
theorem phaseB : ∀ k B0 D0,
    (⟨0, B0 + 5 * k, 4 * k, D0, 0⟩ : Q) [fm]⊢* ⟨0, B0, 0, D0 + 4 * k, 0⟩ := by
  intro k; induction k with
  | zero =>
    intro B0 D0
    rw [show B0 + 5 * 0 = B0 from by ring, show 4 * 0 = 0 from by ring,
        show D0 + 4 * 0 = D0 from by ring]; exists 0
  | succ k ih =>
    intro B0 D0
    rw [show B0 + 5 * (k + 1) = (B0 + 5 * k) + 5 from by ring,
        show 4 * (k + 1) = 4 * k + 4 from by ring]
    step fm; step fm; step fm; step fm; step fm; step fm
    apply stepStar_trans (ih B0 (D0 + 4))
    rw [show (D0 + 4) + 4 * k = D0 + 4 * (k + 1) from by ring]; finish

/-- Kickoff (`R5,R3,R2×4`): after the drain, primes `e` back to `4` and grows `b`. -/
theorem phaseKick : ∀ g D,
    (⟨0, g + 1, 0, D + 1, 0⟩ : Q) [fm]⊢⁺ ⟨0, g + 4, 0, D + 1, 4⟩ := by
  intro g D
  step fm; step fm; step fm; step fm; step fm; step fm
  rw [show g + 2 + 1 + 1 = g + 4 from by ring]; finish

/-- Phase C (`R3/R2×4` growth chain): drains `d` into `b` (and grows `e`). -/
theorem phaseC : ∀ D B E,
    (⟨0, B, 0, D, E + 1⟩ : Q) [fm]⊢* ⟨0, B + 4 * D, 0, 0, E + 1 + 3 * D⟩ := by
  intro D; induction D with
  | zero =>
    intro B E
    rw [show B + 4 * 0 = B from by ring, show E + 1 + 3 * 0 = E + 1 from by ring]
    exists 0
  | succ D ih =>
    intro B E
    step fm; step fm; step fm; step fm; step fm
    apply stepStar_trans (ih (B + 4) (E + 3))
    rw [show (B + 4) + 4 * D = B + 4 * (D + 1) from by ring,
        show (E + 3) + 1 + 3 * D = E + 1 + 3 * (D + 1) from by ring]; finish

/-- Canonical macro: `C(F,g) ⊢⁺ C(3F+5, g+F)`. -/
theorem macroStep (F g : ℕ) :
    (⟨0, 5 * F + g + 11, 0, 0, 4 * F + 8⟩ : Q) [fm]⊢⁺
      ⟨0, 5 * (3 * F + 5) + (g + F) + 11, 0, 0, 4 * (3 * F + 5) + 8⟩ := by
  have h1 : (⟨0, 5 * F + g + 11, 0, 0, 4 * F + 8⟩ : Q) [fm]⊢*
      ⟨0, 5 * F + g + 11, 4 * F + 8, 0, 0⟩ := by
    have h := phaseA (4 * F + 8) (5 * F + g + 11) 0
    rwa [show 0 + (4 * F + 8) = 4 * F + 8 from by ring] at h
  have h2 : (⟨0, 5 * F + g + 11, 4 * F + 8, 0, 0⟩ : Q) [fm]⊢*
      ⟨0, g + 1, 0, 4 * F + 8, 0⟩ := by
    have h := phaseB (F + 2) (g + 1) 0
    rwa [show (g + 1) + 5 * (F + 2) = 5 * F + g + 11 from by ring,
         show 4 * (F + 2) = 4 * F + 8 from by ring,
         show 0 + (4 * F + 8) = 4 * F + 8 from by ring] at h
  have h3 : (⟨0, g + 1, 0, 4 * F + 8, 0⟩ : Q) [fm]⊢⁺ ⟨0, g + 4, 0, 4 * F + 8, 4⟩ := by
    have h := phaseKick g (4 * F + 7)
    rwa [show (4 * F + 7) + 1 = 4 * F + 8 from by ring] at h
  have h4 : (⟨0, g + 4, 0, 4 * F + 8, 4⟩ : Q) [fm]⊢*
      ⟨0, 16 * F + g + 36, 0, 0, 12 * F + 28⟩ := by
    have h := phaseC (4 * F + 8) (g + 4) 3
    rwa [show (3 : ℕ) + 1 = 4 from by ring,
         show (g + 4) + 4 * (4 * F + 8) = 16 * F + g + 36 from by ring,
         show (3 : ℕ) + 1 + 3 * (4 * F + 8) = 12 * F + 28 from by ring] at h
  have hall := stepStar_stepPlus_stepPlus h1
    (stepStar_stepPlus_stepPlus h2
      (stepPlus_stepStar_stepPlus h3 h4))
  rwa [show 5 * (3 * F + 5) + (g + F) + 11 = 16 * F + g + 36 from by ring,
       show 4 * (3 * F + 5) + 8 = 12 * F + 28 from by ring]

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨0, 79, 0, 0, 60⟩) (by execute fm 211)
  apply progress_nonhalt_simple (fm := fm) (A := ℕ × ℕ)
    (fun p ↦ (⟨0, 5 * p.1 + p.2 + 11, 0, 0, 4 * p.1 + 8⟩ : Q)) (13, 3)
  intro p
  exact ⟨(3 * p.1 + 5, p.2 + p.1), macroStep p.1 p.2⟩

end Sz23_694_unofficial_526
