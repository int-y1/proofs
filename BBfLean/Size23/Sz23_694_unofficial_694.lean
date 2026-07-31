import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #694: [99/35, 78/5, 125/143, 7/3, 5/2]

Vector representation:
```
 0  2 -1 -1  1  0
 1  1 -1  0  0  1
 0  0  3  0 -1 -1
 0 -1  0  1  0  0
-1  0  1  0  0  0
```

This Fractran program doesn't halt.

The orbit is recurrent on the canonical family `C(A,f) = (A+1, A+f, 0, 0, 0, f)` (with
`1 ≤ f` and `A ≤ 2f`), on which one macro round multiplies the "size" by 4 via the clean
affine map `(A, f) ↦ (3A+2f, A+2f+1)`. Each round runs: an `R4` chain draining `b` into
`d`; an `R5`/`R1` bootstrap; and a mod-3 interleaved drain of `d` (rounds `R3·R1·R1·R1`
each removing 3 from `d`, 1 from `f` while pushing 2 into `e`, plus a residue tail) that,
independent of `d mod 3`, sends `(a,b,0,d,e,f) ⊢* (a+3e+2d, b+3e+4d, 0,0,0, f+2e+d)`,
followed by an `R3·R2·R2·R2` phase draining `e`. The linear quantity `3A-2f` drops by 2
each round while `A ≤ 2f` is preserved (it excludes the halting configurations, which need
`A > 2f+1`), so the guard never fails and the machine runs forever.

Author: Claude (Opus 4.8)
Tokens used: 146945
-/

namespace Sz23_694_unofficial_694

def Q := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b, c+1, d+1, e, f⟩ => some ⟨a, b+2, c, d, e+1, f⟩
  | ⟨a, b, c+1, d, e, f⟩ => some ⟨a+1, b+1, c, d, e, f+1⟩
  | ⟨a, b, c, d, e+1, f+1⟩ => some ⟨a, b, c+3, d, e, f⟩
  | ⟨a, b+1, c, d, e, f⟩ => some ⟨a, b, c, d+1, e, f⟩
  | ⟨a+1, b, c, d, e, f⟩ => some ⟨a, b, c+1, d, e, f⟩
  | _ => none

/-- Phase A (`R4` chain): drain register `b` entirely into `d`. -/
theorem phaseA : ∀ b a d f, (⟨a, b, 0, d, 0, f⟩ : Q) [fm]⊢* ⟨a, 0, 0, d + b, 0, f⟩ := by
  intro b; induction b with
  | zero => intro a d f; rw [show d + 0 = d from by ring]; exists 0
  | succ b ih =>
    intro a d f
    step fm
    apply stepStar_trans (ih a (d + 1) f)
    rw [show (d + 1) + b = d + (b + 1) from by ring]; finish

/-- Phase D (`R3·R2·R2·R2` per unit of `e`): drain `e`, each unit giving `+3` to `a` and
`b` and `+2` to `f`. -/
theorem phaseD : ∀ e a b f, (⟨a, b, 0, 0, e, f + 1⟩ : Q) [fm]⊢* ⟨a + 3 * e, b + 3 * e, 0, 0, 0, f + 1 + 2 * e⟩ := by
  intro e; induction e with
  | zero =>
    intro a b f
    rw [show a + 3 * 0 = a from by ring, show b + 3 * 0 = b from by ring,
        show f + 1 + 2 * 0 = f + 1 from by ring]; exists 0
  | succ e ih =>
    intro a b f
    step fm; step fm; step fm; step fm
    apply stepStar_trans (ih (a + 3) (b + 3) (f + 2))
    rw [show a + 3 * (e + 1) = (a + 3) + 3 * e from by ring,
        show b + 3 * (e + 1) = (b + 3) + 3 * e from by ring,
        show f + 1 + 2 * (e + 1) = (f + 2) + 1 + 2 * e from by ring]; finish

/-- Combined `d`-drain: a mod-3 interleaved drain whose net effect is independent of
`d mod 3`, provided `d ≤ 3f+2` (the fuel bound keeping `f` positive throughout). -/
theorem masterDrain : ∀ d a b e f, d ≤ 3 * f + 2 →
    (⟨a, b, 0, d, e + 1, f + 1⟩ : Q) [fm]⊢*
      ⟨a + 3 * (e + 1) + 2 * d, b + 3 * (e + 1) + 4 * d, 0, 0, 0, (f + 1) + 2 * (e + 1) + d⟩ := by
  intro d
  induction' d using Nat.strongRecOn with d ih
  intro a b e f hf
  rcases d with _ | _ | _ | d
  · -- d = 0
    have h := phaseD (e + 1) a b f
    rw [show a + 3 * (e + 1) + 2 * 0 = a + 3 * (e + 1) from by ring,
        show b + 3 * (e + 1) + 4 * 0 = b + 3 * (e + 1) from by ring,
        show (f + 1) + 2 * (e + 1) + 0 = f + 1 + 2 * (e + 1) from by ring]
    exact h
  · -- d = 1
    step fm; step fm; step fm; step fm
    apply stepStar_trans (phaseD (e + 1) (a + 2) (b + 4) (f + 1))
    rw [show a + 3 * (e + 1) + 2 * 1 = (a + 2) + 3 * (e + 1) from by ring,
        show b + 3 * (e + 1) + 4 * 1 = (b + 4) + 3 * (e + 1) from by ring,
        show (f + 1) + 2 * (e + 1) + 1 = (f + 1) + 1 + 2 * (e + 1) from by ring]; finish
  · -- d = 2
    step fm; step fm; step fm; step fm
    apply stepStar_trans (phaseD (e + 2) (a + 1) (b + 5) f)
    rw [show a + 3 * (e + 1) + 2 * 2 = (a + 1) + 3 * (e + 2) from by ring,
        show b + 3 * (e + 1) + 4 * 2 = (b + 5) + 3 * (e + 2) from by ring,
        show (f + 1) + 2 * (e + 1) + 2 = f + 1 + 2 * (e + 2) from by ring]; finish
  · -- d + 3 (one drain round, then recurse)
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    step fm; step fm; step fm; step fm
    apply stepStar_trans (ih d (by omega) a (b + 6) (e + 2) g (by omega))
    rw [show a + 3 * (e + 1) + 2 * (d + 3) = a + 3 * ((e + 2) + 1) + 2 * d from by ring,
        show b + 3 * (e + 1) + 4 * (d + 3) = (b + 6) + 3 * ((e + 2) + 1) + 4 * d from by ring,
        show (g + 1 + 1) + 2 * (e + 1) + (d + 3) = (g + 1) + 2 * ((e + 2) + 1) + d from by ring]
    finish

/-- Canonical macro round: `(A+1, A+f, 0,0,0, f) ⊢⁺ (3A+2f+1, 4A+4f+1, 0,0,0, A+2f+1)`. -/
theorem cycle : ∀ A f, 1 ≤ f → A ≤ 2 * f →
    (⟨A + 1, A + f, 0, 0, 0, f⟩ : Q) [fm]⊢⁺ ⟨3 * A + 2 * f + 1, 4 * A + 4 * f + 1, 0, 0, 0, A + 2 * f + 1⟩ := by
  intro A f hf1 hA
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  have hPA := phaseA (A + (g + 1)) (A + 1) 0 (g + 1)
  rw [show (0 : ℕ) + (A + (g + 1)) = A + (g + 1) from by ring] at hPA
  apply stepStar_stepPlus_stepPlus hPA
  step fm
  step fm
  have h := masterDrain (A + g) A 2 0 g (by omega)
  rw [show 3 * A + 2 * (g + 1) + 1 = A + 3 * (0 + 1) + 2 * (A + g) from by ring,
      show 4 * A + 4 * (g + 1) + 1 = 2 + 3 * (0 + 1) + 4 * (A + g) from by ring,
      show A + 2 * (g + 1) + 1 = (g + 1) + 2 * (0 + 1) + (A + g) from by ring]
  exact h

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨1, 1, 0, 0, 0, 1⟩ : Q)) (by execute fm 2)
  apply progress_nonhalt (fm := fm)
    (P := fun q ↦ ∃ A f, q = (⟨A + 1, A + f, 0, 0, 0, f⟩ : Q) ∧ 1 ≤ f ∧ A ≤ 2 * f)
  · intro q hq
    obtain ⟨A, f, rfl, hf1, hA⟩ := hq
    refine ⟨⟨(3 * A + 2 * f) + 1, (3 * A + 2 * f) + (A + 2 * f + 1), 0, 0, 0, A + 2 * f + 1⟩,
           ⟨3 * A + 2 * f, A + 2 * f + 1, rfl, by omega, by omega⟩, ?_⟩
    have h := cycle A f hf1 hA
    rw [show (3 * A + 2 * f) + (A + 2 * f + 1) = 4 * A + 4 * f + 1 from by ring]
    exact h
  · exact ⟨0, 1, rfl, by omega, by omega⟩

end Sz23_694_unofficial_694
