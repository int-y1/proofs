import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #109: [1/6, 4/35, 25/2, 99/5, 28/33]

Vector representation:
```
-1 -1  0  0  0
 2  0 -1 -1  0
-1  0  2  0  0
 0  2 -1  0  1
 2 -1  0  1 -1
```

This Fractran program doesn't halt.

The reachable orbit funnels into canonical states of the form `(0,0,C,0,E)`, and
the induced map on `(C,E)` is a clean base-3 odometer: writing `C = 3m+r`, one full
sub-cycle multiplies `C` by roughly `2` and adds `m` to `E`, while flipping the
residue `r` between `1` and `2`.  Concretely `(0,0,3m+1,0,E) ⊢⁺ (0,0,6m+5,0,E+m)`
and `(0,0,3m+2,0,E) ⊢⁺ (0,0,6m+10,0,E+m)`, and `6m+5 ≡ 2`, `6m+10 ≡ 1 (mod 3)`, so
the two forms alternate forever.  Both `C` and `E` grow without bound, so the machine
never halts.  Each sub-cycle decomposes into: an R4 chain draining `c` into `b,e`;
an R5,R1,R1 drain of `b` accumulating `d`; an R2,R2,R3 chain converting `d` back into
`a`; and an R3 chain refilling `c` for the next canonical state.

Author: Claude Code (Opus 4.8)
Tokens used: 157112
-/

namespace Sz23_694_unofficial_109

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+2, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b+2, c, d, e+1⟩
  | ⟨a, b+1, c, d, e+1⟩ => some ⟨a+2, b, c, d+1, e⟩
  | _ => none

/-- R2 as an explicit single step, robust to a symbolic first register. -/
theorem sR2 : ∀ a c d e, ((a, 0, c + 1, d + 1, e) : Q) [fm]⊢ (a + 2, 0, c, d, e) := by
  intro a c d e; cases a <;> rfl

/-- Phase A: R4 drains `c` into `b` (×2) and `e`. -/
theorem phaseA : ∀ c b e, ((0, b, c, 0, e) : Q) [fm]⊢* (0, b + 2 * c, 0, 0, e + c) := by
  intro c
  induction c with
  | zero => intro b e; finish
  | succ c ih =>
    intro b e
    step fm
    rw [show b + 2 * (c + 1) = (b + 2) + 2 * c from by ring,
        show e + (c + 1) = (e + 1) + c from by ring]
    exact ih (b + 2) (e + 1)

/-- Phase D: R3 drains `a` into `c` (×2). -/
theorem phaseD : ∀ a c e, ((a, 0, c, 0, e) : Q) [fm]⊢* (0, 0, c + 2 * a, 0, e) := by
  intro a
  induction a with
  | zero => intro c e; finish
  | succ a ih =>
    intro c e
    step fm
    rw [show c + 2 * (a + 1) = (c + 2) + 2 * a from by ring]
    exact ih (c + 2) e

/-- The R5,R1,R1 drain: each round removes 3 from `b`, adds 1 to `d`, removes 1 from `e`. -/
theorem bchain : ∀ k b d e, ((0, b + 3 * k, 0, d, e + k) : Q) [fm]⊢* (0, b, 0, d + k, e) := by
  intro k
  induction k with
  | zero => intro b d e; finish
  | succ k ih =>
    intro b d e
    rw [show b + 3 * (k + 1) = ((b + 3 * k) + 2) + 1 from by ring,
        show e + (k + 1) = (e + k) + 1 from by ring]
    step fm
    step fm
    step fm
    rw [show d + (k + 1) = (d + 1) + k from by ring]
    exact ih b (d + 1) e

/-- The R2,R2,R3 chain: each round removes 2 from `d`, adds 3 to `a`, keeps `c = 2`. -/
theorem cchain : ∀ k a r e, ((a, 0, 2, 2 * k + r, e) : Q) [fm]⊢* (a + 3 * k, 0, 2, r, e) := by
  intro k
  induction k with
  | zero => intro a r e; simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero]; finish
  | succ k ih =>
    intro a r e
    rw [show 2 * (k + 1) + r = ((2 * k + r + 1) + 1) from by ring]
    apply stepStar_trans (step_stepStar (sR2 a 1 (2 * k + r + 1) e))
    step fm
    step fm
    rw [show a + 3 * (k + 1) = (a + 3) + 3 * k from by ring]
    exact ih (a + 3) r e

/-- Sub-cycle macro for canonical states with `C ≡ 1 (mod 3)`. -/
theorem macro1 (m E : ℕ) : ((0, 0, 3 * m + 1, 0, E) : Q) [fm]⊢⁺ (0, 0, 6 * m + 5, 0, E + m) := by
  have h : ((0, 0, 3 * m + 1, 0, E) : Q) [fm]⊢* (0, 0, 6 * m + 5, 0, E + m) := by
    apply stepStar_trans (phaseA (3 * m + 1) 0 E)
    rw [show 0 + 2 * (3 * m + 1) = 2 + 3 * (2 * m) from by ring,
        show E + (3 * m + 1) = (E + m + 1) + 2 * m from by ring]
    apply stepStar_trans (bchain (2 * m) 2 0 (E + m + 1))
    rw [show (0 : ℕ) + 2 * m = 2 * m from by ring]
    step fm
    step fm
    step fm
    apply stepStar_trans (cchain m 0 1 (E + m))
    rw [show (0 : ℕ) + 3 * m = 3 * m from by ring]
    apply stepStar_trans (step_stepStar (sR2 (3 * m) 1 0 (E + m)))
    step fm
    apply stepStar_trans (phaseD (3 * m + 1) 3 (E + m))
    rw [show 3 + 2 * (3 * m + 1) = 6 * m + 5 from by ring]
    finish
  exact stepStar_stepPlus h (by intro he; simp only [Prod.mk.injEq] at he; omega)

/-- Sub-cycle macro for canonical states with `C ≡ 2 (mod 3)`. -/
theorem macro2 (m E : ℕ) : ((0, 0, 3 * m + 2, 0, E) : Q) [fm]⊢⁺ (0, 0, 6 * m + 10, 0, E + m) := by
  have h : ((0, 0, 3 * m + 2, 0, E) : Q) [fm]⊢* (0, 0, 6 * m + 10, 0, E + m) := by
    apply stepStar_trans (phaseA (3 * m + 2) 0 E)
    rw [show 0 + 2 * (3 * m + 2) = 1 + 3 * (2 * m + 1) from by ring,
        show E + (3 * m + 2) = (E + m + 1) + (2 * m + 1) from by ring]
    apply stepStar_trans (bchain (2 * m + 1) 1 0 (E + m + 1))
    rw [show (0 : ℕ) + (2 * m + 1) = 2 * m + 1 from by ring]
    step fm
    step fm
    apply stepStar_trans (cchain (m + 1) 1 0 (E + m))
    rw [show 1 + 3 * (m + 1) = 3 * m + 4 from by ring]
    apply stepStar_trans (phaseD (3 * m + 4) 2 (E + m))
    rw [show 2 + 2 * (3 * m + 4) = 6 * m + 10 from by ring]
    finish
  exact stepStar_stepPlus h (by intro he; simp only [Prod.mk.injEq] at he; omega)

/-- The reachable canonical family: `(0,0,C,0,E)` with `C ≡ 1` or `C ≡ 2 (mod 3)`. -/
def P (q : Q) : Prop :=
  ∃ m E, q = (0, 0, 3 * m + 1, 0, E) ∨ q = (0, 0, 3 * m + 2, 0, E)

theorem progress : ∀ q, P q → ∃ q', P q' ∧ q [fm]⊢⁺ q' := by
  intro q ⟨m, E, hq⟩
  rcases hq with h | h
  · subst h
    refine ⟨(0, 0, 6 * m + 5, 0, E + m), ⟨2 * m + 1, E + m, Or.inr ?_⟩, macro1 m E⟩
    simp [Prod.mk.injEq]; ring
  · subst h
    refine ⟨(0, 0, 6 * m + 10, 0, E + m), ⟨2 * m + 3, E + m, Or.inl ?_⟩, macro2 m E⟩
    simp [Prod.mk.injEq]; ring

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (0, 0, 2, 0, 0)) (by execute fm 1)
  exact progress_nonhalt (fm := fm) P progress ⟨0, 0, Or.inr rfl⟩

end Sz23_694_unofficial_109
