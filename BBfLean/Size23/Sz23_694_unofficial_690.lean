import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #690: [99/35, 484/5, 25/6, 7/11, 5/2]

Vector representation:
```
 0  2 -1 -1  1
 2  0 -1  0  2
-1 -1  2  0  0
 0  0  0  1 -1
-1  0  1  0  0
```

This Fractran program doesn't halt. It is a register-relabelling of the proven cluster
member #612 under the transposition `σ(a,b,c,d,e) = (a,c,b,d,e)` (swap registers `2`
and `3`), but the five fractions are listed in a **different priority order**, so the
conjugacy `fm₆₉₀ ∘ σ = σ ∘ fm₆₁₂` fails as total functions and the phase lemmas had to
be re-derived. From `c₀` two steps reach the canonical family `(a, 0, 0, 0, e)` (only
registers `1` and `5` nonzero) subject to the invariant `e + 2 ≤ 2*a`. One macro-step is
a clean affine map `(a, e) ↦ (a + 4*e + 1, 7*e + 2)`, realised by draining `e` into `d`
(rule `R4`), an interleaved `R3,R1,R1` "block" sweep that converts `d` into `b` (parity
of `e` decides the short tail), and a final `R3,R2,R2` drain of `b` back into `a` and
`e`. The invariant `e + 2 ≤ 2*a` is preserved (`2*a' - e' - 2 = 2*a + e - 2 ≥ 0`) and it
exactly excludes the region from which the machine would otherwise halt, so the orbit
grows forever and never halts.

Author: Claude
Tokens used: 128230
-/

namespace Sz23_694_unofficial_690

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a, b+2, c, d, e+1⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+2, b, c, d, e+2⟩
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c+2, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | _ => none

/-- Phase A (`R4` drain): while `b = c = 0`, register `5` empties into `d`. -/
theorem phaseA : ∀ e a d, (⟨a, 0, 0, d, e⟩ : Q) [fm]⊢* ⟨a, 0, 0, d + e, 0⟩ := by
  intro e; induction e with
  | zero => intro a d; rw [show d + 0 = d from by ring]; exists 0
  | succ e ih =>
    intro a d
    apply stepStar_trans (step_stepStar
      (show (⟨a, 0, 0, d, e + 1⟩ : Q) [fm]⊢ ⟨a, 0, 0, d + 1, e⟩ from by simp [fm]))
    apply stepStar_trans (ih a (d + 1))
    rw [show (d + 1) + e = d + (e + 1) from by ring]; finish

/-- Phase B block (`R3,R1,R1`): each round is
`(A+1, B+1, 0, d+2, e) ↦ (A, B+4, 0, d, e+2)`, converting `d` into `b`. -/
theorem bBlock : ∀ k A B d e,
    (⟨A + k, B + 1, 0, d + 2 * k, e⟩ : Q) [fm]⊢* ⟨A, B + 1 + 3 * k, 0, d, e + 2 * k⟩ := by
  intro k; induction k with
  | zero =>
    intro A B d e
    rw [show A + 0 = A from by ring, show d + 2 * 0 = d from by ring,
        show B + 1 + 3 * 0 = B + 1 from by ring, show e + 2 * 0 = e from by ring]; exists 0
  | succ k ih =>
    intro A B d e
    rw [show A + (k + 1) = (A + k) + 1 from by ring,
        show d + 2 * (k + 1) = (d + 2 * k) + 2 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih A (B + 3) d (e + 2))
    rw [show (B + 3) + 1 + 3 * k = B + 1 + 3 * (k + 1) from by ring,
        show (e + 2) + 2 * k = e + 2 * (k + 1) from by ring]; finish

/-- Phase C (`R3,R2,R2` drain): register `2` empties back into `a` (+3 each) and
`e` (+4 each). -/
theorem bdrain : ∀ b a e,
    (⟨a + 1, b, 0, 0, e⟩ : Q) [fm]⊢* ⟨a + 1 + 3 * b, 0, 0, 0, e + 4 * b⟩ := by
  intro b; induction b with
  | zero =>
    intro a e
    rw [show a + 1 + 3 * 0 = a + 1 from by ring, show e + 4 * 0 = e from by ring]; exists 0
  | succ b ih =>
    intro a e
    step fm; step fm; step fm
    apply stepStar_trans (ih (a + 3) (e + 4))
    rw [show (a + 3) + 1 + 3 * b = a + 1 + 3 * (b + 1) from by ring,
        show (e + 4) + 4 * b = e + 4 * (b + 1) from by ring]; finish

/-- The canonical macro-step: `(a, 0, 0, 0, e) ⊢⁺ (a+4e+1, 0, 0, 0, 7e+2)`,
valid whenever `e + 2 ≤ 2*a`. -/
theorem macroStep (a e : ℕ) (h : e + 2 ≤ 2 * a) :
    (⟨a, 0, 0, 0, e⟩ : Q) [fm]⊢⁺ ⟨a + 4 * e + 1, 0, 0, 0, 7 * e + 2⟩ := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' e
  · -- e = 2*m
    rcases m with _ | n
    · -- m = 0, e = 0
      obtain ⟨s, rfl⟩ : ∃ s, a = s + 1 := ⟨a - 1, by omega⟩
      rw [show s + 1 + 4 * (2 * 0) + 1 = s + 2 from by ring,
          show 7 * (2 * 0) + 2 = 2 from by ring]
      refine stepStar_stepPlus ?_ (by intro heq; simp only [Prod.mk.injEq] at heq; omega)
      step fm; step fm; finish
    · -- m = n+1, e = 2*(n+1)
      obtain ⟨s, rfl⟩ : ∃ s, a = s + n + 2 := ⟨a - n - 2, by omega⟩
      rw [show s + n + 2 + 4 * (2 * (n + 1)) + 1 = s + 9 * n + 11 from by ring,
          show 7 * (2 * (n + 1)) + 2 = 14 * n + 16 from by ring]
      have hA := phaseA (2 * (n + 1)) (s + n + 2) 0
      rw [show (0 : ℕ) + 2 * (n + 1) = 2 * n + 2 from by ring] at hA
      have hB := bBlock n (s + 1) 1 1 1
      rw [show (s + 1) + n = s + n + 1 from by ring, show (1 : ℕ) + 1 = 2 from by ring,
          show (1 : ℕ) + 2 * n = 2 * n + 1 from by ring,
          show (2 : ℕ) + 3 * n = 3 * n + 2 from by ring] at hB
      have hD := bdrain (3 * n + 3) (s + 1) (2 * n + 4)
      rw [show (s + 1) + 1 + 3 * (3 * n + 3) = s + 9 * n + 11 from by ring,
          show (2 * n + 4) + 4 * (3 * n + 3) = 14 * n + 16 from by ring] at hD
      refine stepStar_stepPlus ?_ (by intro heq; simp only [Prod.mk.injEq] at heq; omega)
      apply stepStar_trans hA
      step fm; step fm
      apply stepStar_trans hB
      step fm; step fm; step fm
      exact hD
  · -- e = 2*m+1
    obtain ⟨s, rfl⟩ : ∃ s, a = s + m + 2 := ⟨a - m - 2, by omega⟩
    rw [show s + m + 2 + 4 * (2 * m + 1) + 1 = s + 9 * m + 7 from by ring,
        show 7 * (2 * m + 1) + 2 = 14 * m + 9 from by ring]
    have hA := phaseA (2 * m + 1) (s + m + 2) 0
    rw [show (0 : ℕ) + (2 * m + 1) = 2 * m + 1 from by ring] at hA
    have hB := bBlock m (s + 1) 1 0 1
    rw [show (s + 1) + m = s + m + 1 from by ring, show (0 : ℕ) + 2 * m = 2 * m from by ring,
        show (1 : ℕ) + 1 + 3 * m = 3 * m + 2 from by ring,
        show (1 : ℕ) + 2 * m = 2 * m + 1 from by ring, show (1 : ℕ) + 1 = 2 from by ring] at hB
    have hD := bdrain (3 * m + 2) s (2 * m + 1)
    rw [show s + 1 + 3 * (3 * m + 2) = s + 9 * m + 7 from by ring,
        show (2 * m + 1) + 4 * (3 * m + 2) = 14 * m + 9 from by ring] at hD
    refine stepStar_stepPlus ?_ (by intro heq; simp only [Prod.mk.injEq] at heq; omega)
    apply stepStar_trans hA
    step fm; step fm
    apply stepStar_trans hB
    exact hD

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨2, 0, 0, 0, 2⟩ : Q)) (by unfold c₀; execute fm 2)
  apply progress_nonhalt (fm := fm) (P := fun q ↦ ∃ a e, e + 2 ≤ 2 * a ∧ q = (⟨a, 0, 0, 0, e⟩ : Q))
  · rintro q ⟨a, e, h, rfl⟩
    exact ⟨_, ⟨a + 4 * e + 1, 7 * e + 2, by omega, rfl⟩, macroStep a e h⟩
  · exact ⟨2, 2, by omega, rfl⟩

end Sz23_694_unofficial_690
