import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #347: [4/15, 99/14, 3025/2, 7/11, 2/5]

Vector representation:
```
 2 -1 -1  0  0
-1  2  0 -1  1
-1  0  2  0  2
 0  0  0  1 -1
 1  0 -1  0  0
```

This Fractran program doesn't halt. From `c₀` the orbit visits the canonical family
`(a, 0, 0, 0, e)` (only registers `1` and `5` nonzero) subject to the invariant
`e + 2 ≤ 2*a`. One macro-step is a long thirteen-phase orbit made of two "sweeps":
register `1` is repeatedly drained into `c`/`e` (rule `R3`), `e` is poured into `d`
(rule `R4`), and interleaved `R2,R1,R1` / `R3,R1,R1` super-rounds shuttle the mass
back, so that `(a,e)` is mapped by the clean affine map
`(a, e) ↦ (33*a + 16*e + 5, 32*a + 17*e + 6)`. The invariant `e + 2 ≤ 2*a` is
preserved (`2*a' - e' - 2 = 34*a + 15*e + 2 ≥ 0`) and it exactly excludes the
region `e ≥ 2*a - 1` from which the machine would otherwise halt, so the orbit
grows forever and never halts.

Author: Claude
Tokens used: 163155
-/

namespace Sz23_694_unofficial_347

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d+1, e⟩ => some ⟨a, b+2, c, d, e+1⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+2, d, e+2⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+1, b, c, d, e⟩
  | _ => none

/-- `R3` drain: while `b = d = 0`, register `1` empties into `c` (+2 each) and
`e` (+2 each). -/
theorem r3drain : ∀ n c E, (⟨n, 0, c, 0, E⟩ : Q) [fm]⊢* ⟨0, 0, c + 2 * n, 0, E + 2 * n⟩ := by
  intro n; induction n with
  | zero => intro c E; rw [show c + 2 * 0 = c from by ring, show E + 2 * 0 = E from by ring]; exists 0
  | succ n ih =>
    intro c E
    step fm
    apply stepStar_trans (ih (c + 2) (E + 2))
    rw [show (c + 2) + 2 * n = c + 2 * (n + 1) from by ring,
        show (E + 2) + 2 * n = E + 2 * (n + 1) from by ring]; finish

/-- `R4` drain: while `a = b = 0`, register `5` empties into `d` (+1 each). -/
theorem r4drain : ∀ E c d, (⟨0, 0, c, d, E⟩ : Q) [fm]⊢* ⟨0, 0, c, d + E, 0⟩ := by
  intro E; induction E with
  | zero => intro c d; rw [show d + 0 = d from by ring]; exists 0
  | succ E ih =>
    intro c d
    step fm
    apply stepStar_trans (ih c (d + 1))
    rw [show (d + 1) + E = d + (E + 1) from by ring]; finish

/-- `R2,R1,R1` super-round (used when `c ≥ 2`, `d ≥ 1`): each round is
`(A+1, 0, C+2, D+1, E) ↦ (A+4, 0, C, D, E+1)`. -/
theorem r211 : ∀ k A C D E,
    (⟨A + 1, 0, C + 2 * k, D + k, E⟩ : Q) [fm]⊢* ⟨A + 1 + 3 * k, 0, C, D, E + k⟩ := by
  intro k; induction k with
  | zero =>
    intro A C D E
    rw [show C + 2 * 0 = C from by ring, show D + 0 = D from by ring,
        show A + 1 + 3 * 0 = A + 1 from by ring, show E + 0 = E from by ring]; exists 0
  | succ k ih =>
    intro A C D E
    rw [show C + 2 * (k + 1) = (C + 2 * k) + 2 from by ring,
        show D + (k + 1) = (D + k) + 1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (A + 3) C D (E + 1))
    rw [show (A + 3) + 1 + 3 * k = A + 1 + 3 * (k + 1) from by ring,
        show (E + 1) + k = E + (k + 1) from by ring]; finish

/-- `R2` drain (used when `c = 0`): register `1` and `d` empty together, feeding
`b` (+2 each) and `e` (+1 each). -/
theorem r2drain : ∀ D a₀ B E,
    (⟨a₀ + D, B, 0, D, E⟩ : Q) [fm]⊢* ⟨a₀, B + 2 * D, 0, 0, E + D⟩ := by
  intro D; induction D with
  | zero =>
    intro a₀ B E
    rw [show a₀ + 0 = a₀ from by ring, show B + 2 * 0 = B from by ring,
        show E + 0 = E from by ring]; exists 0
  | succ D ih =>
    intro a₀ B E
    rw [show a₀ + (D + 1) = (a₀ + D) + 1 from by ring]
    step fm
    apply stepStar_trans (ih a₀ (B + 2) (E + 1))
    rw [show (B + 2) + 2 * D = B + 2 * (D + 1) from by ring,
        show (E + 1) + D = E + (D + 1) from by ring]; finish

/-- `R3,R1,R1` super-round (used when `c = d = 0`): each round is
`(A+1, B+2, 0, 0, E) ↦ (A+4, B, 0, 0, E+2)`. -/
theorem r311 : ∀ k A B E,
    (⟨A + 1, B + 2 * k, 0, 0, E⟩ : Q) [fm]⊢* ⟨A + 1 + 3 * k, B, 0, 0, E + 2 * k⟩ := by
  intro k; induction k with
  | zero =>
    intro A B E
    rw [show B + 2 * 0 = B from by ring, show A + 1 + 3 * 0 = A + 1 from by ring,
        show E + 2 * 0 = E from by ring]; exists 0
  | succ k ih =>
    intro A B E
    rw [show B + 2 * (k + 1) = (B + 2 * k) + 2 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (A + 3) B (E + 2))
    rw [show (A + 3) + 1 + 3 * k = A + 1 + 3 * (k + 1) from by ring,
        show (E + 2) + 2 * k = E + 2 * (k + 1) from by ring]; finish

/-- The canonical macro-step: `(a, 0,0,0, e) ⊢⁺ (33a+16e+5, 0,0,0, 32a+17e+6)`,
valid whenever `e + 2 ≤ 2*a`. -/
theorem macroStep (a e : ℕ) (h : e + 2 ≤ 2 * a) :
    (⟨a, 0, 0, 0, e⟩ : Q) [fm]⊢⁺ ⟨33 * a + 16 * e + 5, 0, 0, 0, 32 * a + 17 * e + 6⟩ := by
  obtain ⟨A, rfl⟩ : ∃ A, a = A + 1 := ⟨a - 1, by omega⟩
  obtain ⟨f, hf⟩ : ∃ f, e + f = 2 * A := ⟨2 * A - e, by omega⟩
  rw [show 33 * (A + 1) + 16 * e + 5 = 33 * A + 16 * e + 38 from by ring,
      show 32 * (A + 1) + 17 * e + 6 = 32 * A + 17 * e + 38 from by ring]
  -- Phase 1: R3 drain.
  have hP1 : (⟨A + 1, 0, 0, 0, e⟩ : Q) [fm]⊢* ⟨0, 0, 2 * A + 2, 0, e + 2 * A + 2⟩ := by
    have := r3drain (A + 1) 0 e
    rw [show (0 : ℕ) + 2 * (A + 1) = 2 * A + 2 from by ring,
        show e + 2 * (A + 1) = e + 2 * A + 2 from by ring] at this
    exact this
  -- Phase 2: R4 drain.
  have hP2 : (⟨0, 0, 2 * A + 2, 0, e + 2 * A + 2⟩ : Q) [fm]⊢* ⟨0, 0, 2 * A + 2, e + 2 * A + 2, 0⟩ := by
    have := r4drain (e + 2 * A + 2) (2 * A + 2) 0
    rw [show (0 : ℕ) + (e + 2 * A + 2) = e + 2 * A + 2 from by ring] at this
    exact this
  -- Phase 3: R5 single step.
  have hP3 : (⟨0, 0, 2 * A + 2, e + 2 * A + 2, 0⟩ : Q) [fm]⊢* ⟨1, 0, 2 * A + 1, e + 2 * A + 2, 0⟩ := by
    step fm; finish
  -- Phase 4: R2,R1,R1 super-rounds down to c = 1.
  have hP4 : (⟨1, 0, 2 * A + 1, e + 2 * A + 2, 0⟩ : Q) [fm]⊢* ⟨3 * A + 1, 0, 1, e + A + 2, A⟩ := by
    have := r211 A 0 1 (e + A + 2) 0
    rw [show (0 : ℕ) + 1 = 1 from by ring, show 1 + 2 * A = 2 * A + 1 from by ring,
        show (e + A + 2) + A = e + 2 * A + 2 from by ring,
        show (0 : ℕ) + 1 + 3 * A = 3 * A + 1 from by ring,
        show (0 : ℕ) + A = A from by ring] at this
    exact this
  -- Phase 5a: R2 single step.
  have hP5a : (⟨3 * A + 1, 0, 1, e + A + 2, A⟩ : Q) [fm]⊢* ⟨3 * A, 2, 1, e + A + 1, A + 1⟩ := by
    rw [show e + A + 2 = (e + A + 1) + 1 from by ring]
    step fm; finish
  -- Phase 5b: R1 single step.
  have hP5b : (⟨3 * A, 2, 1, e + A + 1, A + 1⟩ : Q) [fm]⊢* ⟨3 * A + 2, 1, 0, e + A + 1, A + 1⟩ := by
    step fm; finish
  -- Phase 5c: R2 drain (c = 0).
  have hP5c : (⟨3 * A + 2, 1, 0, e + A + 1, A + 1⟩ : Q) [fm]⊢*
      ⟨f + 1, 2 * e + 2 * A + 3, 0, 0, e + 2 * A + 2⟩ := by
    have := r2drain (e + A + 1) (f + 1) 1 (A + 1)
    rw [show (f + 1) + (e + A + 1) = 3 * A + 2 from by omega,
        show 1 + 2 * (e + A + 1) = 2 * e + 2 * A + 3 from by ring,
        show (A + 1) + (e + A + 1) = e + 2 * A + 2 from by ring] at this
    exact this
  -- Phase 6: R3,R1,R1 super-rounds down to b = 1.
  have hP6 : (⟨f + 1, 2 * e + 2 * A + 3, 0, 0, e + 2 * A + 2⟩ : Q) [fm]⊢*
      ⟨5 * A + 2 * e + 4, 1, 0, 0, 3 * e + 4 * A + 4⟩ := by
    have := r311 (e + A + 1) f 1 (e + 2 * A + 2)
    rw [show 1 + 2 * (e + A + 1) = 2 * e + 2 * A + 3 from by ring,
        show f + 1 + 3 * (e + A + 1) = 5 * A + 2 * e + 4 from by omega,
        show (e + 2 * A + 2) + 2 * (e + A + 1) = 3 * e + 4 * A + 4 from by ring] at this
    exact this
  -- Phase 7a: R3 single step.
  have hP7a : (⟨5 * A + 2 * e + 4, 1, 0, 0, 3 * e + 4 * A + 4⟩ : Q) [fm]⊢*
      ⟨5 * A + 2 * e + 3, 1, 2, 0, 3 * e + 4 * A + 6⟩ := by
    rw [show 5 * A + 2 * e + 4 = (5 * A + 2 * e + 3) + 1 from by ring,
        show 3 * e + 4 * A + 6 = (3 * e + 4 * A + 4) + 2 from by ring]
    step fm; finish
  -- Phase 7b: R1 single step.
  have hP7b : (⟨5 * A + 2 * e + 3, 1, 2, 0, 3 * e + 4 * A + 6⟩ : Q) [fm]⊢*
      ⟨5 * A + 2 * e + 5, 0, 1, 0, 3 * e + 4 * A + 6⟩ := by
    step fm; finish
  -- Phase 8: R3 drain (second sweep begins).
  have hP8 : (⟨5 * A + 2 * e + 5, 0, 1, 0, 3 * e + 4 * A + 6⟩ : Q) [fm]⊢*
      ⟨0, 0, 10 * A + 4 * e + 11, 0, 14 * A + 7 * e + 16⟩ := by
    have := r3drain (5 * A + 2 * e + 5) 1 (3 * e + 4 * A + 6)
    rw [show 1 + 2 * (5 * A + 2 * e + 5) = 10 * A + 4 * e + 11 from by ring,
        show (3 * e + 4 * A + 6) + 2 * (5 * A + 2 * e + 5) = 14 * A + 7 * e + 16 from by ring] at this
    exact this
  -- Phase 9: R4 drain.
  have hP9 : (⟨0, 0, 10 * A + 4 * e + 11, 0, 14 * A + 7 * e + 16⟩ : Q) [fm]⊢*
      ⟨0, 0, 10 * A + 4 * e + 11, 14 * A + 7 * e + 16, 0⟩ := by
    have := r4drain (14 * A + 7 * e + 16) (10 * A + 4 * e + 11) 0
    rw [show (0 : ℕ) + (14 * A + 7 * e + 16) = 14 * A + 7 * e + 16 from by ring] at this
    exact this
  -- Phase 10: R5 single step.
  have hP10 : (⟨0, 0, 10 * A + 4 * e + 11, 14 * A + 7 * e + 16, 0⟩ : Q) [fm]⊢*
      ⟨1, 0, 10 * A + 4 * e + 10, 14 * A + 7 * e + 16, 0⟩ := by
    rw [show 10 * A + 4 * e + 11 = (10 * A + 4 * e + 10) + 1 from by ring]
    step fm; finish
  -- Phase 11: R2,R1,R1 super-rounds down to c = 0.
  have hP11 : (⟨1, 0, 10 * A + 4 * e + 10, 14 * A + 7 * e + 16, 0⟩ : Q) [fm]⊢*
      ⟨15 * A + 6 * e + 16, 0, 0, 9 * A + 5 * e + 11, 5 * A + 2 * e + 5⟩ := by
    have := r211 (5 * A + 2 * e + 5) 0 0 (9 * A + 5 * e + 11) 0
    rw [show (0 : ℕ) + 2 * (5 * A + 2 * e + 5) = 10 * A + 4 * e + 10 from by ring,
        show (9 * A + 5 * e + 11) + (5 * A + 2 * e + 5) = 14 * A + 7 * e + 16 from by ring,
        show (0 : ℕ) + 1 + 3 * (5 * A + 2 * e + 5) = 15 * A + 6 * e + 16 from by ring,
        show (0 : ℕ) + (5 * A + 2 * e + 5) = 5 * A + 2 * e + 5 from by ring] at this
    exact this
  -- Phase 12: R2 drain (c = 0).
  have hP12 : (⟨15 * A + 6 * e + 16, 0, 0, 9 * A + 5 * e + 11, 5 * A + 2 * e + 5⟩ : Q) [fm]⊢*
      ⟨6 * A + e + 5, 18 * A + 10 * e + 22, 0, 0, 14 * A + 7 * e + 16⟩ := by
    have := r2drain (9 * A + 5 * e + 11) (6 * A + e + 5) 0 (5 * A + 2 * e + 5)
    rw [show (6 * A + e + 5) + (9 * A + 5 * e + 11) = 15 * A + 6 * e + 16 from by ring,
        show (0 : ℕ) + 2 * (9 * A + 5 * e + 11) = 18 * A + 10 * e + 22 from by ring,
        show (5 * A + 2 * e + 5) + (9 * A + 5 * e + 11) = 14 * A + 7 * e + 16 from by ring] at this
    exact this
  -- Phase 13: R3,R1,R1 super-rounds down to b = 0, landing on the next canonical state.
  have hP13 : (⟨6 * A + e + 5, 18 * A + 10 * e + 22, 0, 0, 14 * A + 7 * e + 16⟩ : Q) [fm]⊢*
      ⟨33 * A + 16 * e + 38, 0, 0, 0, 32 * A + 17 * e + 38⟩ := by
    have := r311 (9 * A + 5 * e + 11) (6 * A + e + 4) 0 (14 * A + 7 * e + 16)
    rw [show (6 * A + e + 4) + 1 = 6 * A + e + 5 from by ring,
        show (0 : ℕ) + 2 * (9 * A + 5 * e + 11) = 18 * A + 10 * e + 22 from by ring,
        show (6 * A + e + 4) + 1 + 3 * (9 * A + 5 * e + 11) = 33 * A + 16 * e + 38 from by ring,
        show (14 * A + 7 * e + 16) + 2 * (9 * A + 5 * e + 11) = 32 * A + 17 * e + 38 from by ring] at this
    exact this
  have hall : (⟨A + 1, 0, 0, 0, e⟩ : Q) [fm]⊢* ⟨33 * A + 16 * e + 38, 0, 0, 0, 32 * A + 17 * e + 38⟩ := by
    apply stepStar_trans hP1; apply stepStar_trans hP2; apply stepStar_trans hP3
    apply stepStar_trans hP4; apply stepStar_trans hP5a; apply stepStar_trans hP5b
    apply stepStar_trans hP5c; apply stepStar_trans hP6; apply stepStar_trans hP7a
    apply stepStar_trans hP7b; apply stepStar_trans hP8; apply stepStar_trans hP9
    apply stepStar_trans hP10; apply stepStar_trans hP11; apply stepStar_trans hP12
    exact hP13
  exact stepStar_stepPlus hall (by intro heq; simp only [Prod.mk.injEq] at heq; omega)

theorem nonhalt : ¬halts fm c₀ := by
  apply progress_nonhalt (fm := fm) (P := fun q ↦ ∃ a e, e + 2 ≤ 2 * a ∧ q = (⟨a, 0, 0, 0, e⟩ : Q))
  · rintro q ⟨a, e, h, rfl⟩
    exact ⟨_, ⟨33 * a + 16 * e + 5, 32 * a + 17 * e + 6, by omega, rfl⟩, macroStep a e h⟩
  · exact ⟨1, 0, by omega, rfl⟩

end Sz23_694_unofficial_347
