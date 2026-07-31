import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #612: [9/10, 275/21, 484/3, 7/11, 3/2]

Vector representation:
```
-1  2 -1  0  0
 0 -1  2 -1  1
 2 -1  0  0  2
 0  0  0  1 -1
-1  1  0  0  0
```

This Fractran program doesn't halt. It is a register-relabelling of #347 under the
cyclic permutation `σ(a,b,c,d,e) = (c,a,b,d,e)` (the five rules of #612 are exactly
the five rules of #347 read through `σ`, in the same priority order, so
`fm₆₁₂ ∘ σ = σ ∘ fm₃₄₇` as total functions). From `c₀` one step reaches the canonical
family `(0, a, 0, 0, e)` (only registers `2` and `5` nonzero) subject to the invariant
`e + 2 ≤ 2*a`. One macro-step is a long thirteen-phase orbit made of two "sweeps"
that map `(a, e)` by the clean affine map
`(a, e) ↦ (33*a + 16*e + 5, 32*a + 17*e + 6)`. The invariant `e + 2 ≤ 2*a` is
preserved (`2*a' - e' - 2 = 34*a + 15*e + 2 ≥ 0`) and it exactly excludes the
region from which the machine would otherwise halt, so the orbit grows forever and
never halts.

Author: Claude
Tokens used: 100236
-/

namespace Sz23_694_unofficial_612

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b, c+1, d, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b+1, c, d+1, e⟩ => some ⟨a, b, c+2, d, e+1⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+2, b, c, d, e+2⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d, e⟩
  | _ => none

/-- `R3'` drain: while `a`'s partner registers are clear, register `2` empties into
`a` (+2 each) and `e` (+2 each). -/
theorem r3drain : ∀ n c E, (⟨c, n, 0, 0, E⟩ : Q) [fm]⊢* ⟨c + 2 * n, 0, 0, 0, E + 2 * n⟩ := by
  intro n; induction n with
  | zero => intro c E; rw [show c + 2 * 0 = c from by ring, show E + 2 * 0 = E from by ring]; exists 0
  | succ n ih =>
    intro c E
    apply stepStar_trans (step_stepStar (show (⟨c, n + 1, 0, 0, E⟩ : Q) [fm]⊢ ⟨c + 2, n, 0, 0, E + 2⟩ from by rcases c with _ | c <;> rfl))
    apply stepStar_trans (ih (c + 2) (E + 2))
    rw [show (c + 2) + 2 * n = c + 2 * (n + 1) from by ring,
        show (E + 2) + 2 * n = E + 2 * (n + 1) from by ring]; finish

/-- `R4'` drain: while `b = 0`, register `5` empties into `d` (+1 each). -/
theorem r4drain : ∀ E c d, (⟨c, 0, 0, d, E⟩ : Q) [fm]⊢* ⟨c, 0, 0, d + E, 0⟩ := by
  intro E; induction E with
  | zero => intro c d; rw [show d + 0 = d from by ring]; exists 0
  | succ E ih =>
    intro c d
    apply stepStar_trans (step_stepStar (show (⟨c, 0, 0, d, E + 1⟩ : Q) [fm]⊢ ⟨c, 0, 0, d + 1, E⟩ from by rcases c with _ | c <;> simp [fm]))
    apply stepStar_trans (ih c (d + 1))
    rw [show (d + 1) + E = d + (E + 1) from by ring]; finish

/-- `R2',R1',R1'` super-round: each round is
`(C+2, A+1, 0, D+1, E) ↦ (C, A+4, 0, D, E+1)`. -/
theorem r211 : ∀ k A C D E,
    (⟨C + 2 * k, A + 1, 0, D + k, E⟩ : Q) [fm]⊢* ⟨C, A + 1 + 3 * k, 0, D, E + k⟩ := by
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

/-- `R2'` drain: register `2` and `d` empty together, feeding `c` (+2 each) and
`e` (+1 each). -/
theorem r2drain : ∀ D a₀ B E,
    (⟨0, a₀ + D, B, D, E⟩ : Q) [fm]⊢* ⟨0, a₀, B + 2 * D, 0, E + D⟩ := by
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

/-- `R3',R1',R1'` super-round: each round is
`(0, A+1, B+2, 0, E) ↦ (0, A+4, B, 0, E+2)`. -/
theorem r311 : ∀ k A B E,
    (⟨0, A + 1, B + 2 * k, 0, E⟩ : Q) [fm]⊢* ⟨0, A + 1 + 3 * k, B, 0, E + 2 * k⟩ := by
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

/-- The canonical macro-step: `(0, a, 0, 0, e) ⊢⁺ (0, 33a+16e+5, 0, 0, 32a+17e+6)`,
valid whenever `e + 2 ≤ 2*a`. -/
theorem macroStep (a e : ℕ) (h : e + 2 ≤ 2 * a) :
    (⟨0, a, 0, 0, e⟩ : Q) [fm]⊢⁺ ⟨0, 33 * a + 16 * e + 5, 0, 0, 32 * a + 17 * e + 6⟩ := by
  obtain ⟨A, rfl⟩ : ∃ A, a = A + 1 := ⟨a - 1, by omega⟩
  obtain ⟨f, hf⟩ : ∃ f, e + f = 2 * A := ⟨2 * A - e, by omega⟩
  rw [show 33 * (A + 1) + 16 * e + 5 = 33 * A + 16 * e + 38 from by ring,
      show 32 * (A + 1) + 17 * e + 6 = 32 * A + 17 * e + 38 from by ring]
  -- Phase 1: R3' drain.
  have hP1 : (⟨0, A + 1, 0, 0, e⟩ : Q) [fm]⊢* ⟨2 * A + 2, 0, 0, 0, e + 2 * A + 2⟩ := by
    have := r3drain (A + 1) 0 e
    rw [show (0 : ℕ) + 2 * (A + 1) = 2 * A + 2 from by ring,
        show e + 2 * (A + 1) = e + 2 * A + 2 from by ring] at this
    exact this
  -- Phase 2: R4' drain.
  have hP2 : (⟨2 * A + 2, 0, 0, 0, e + 2 * A + 2⟩ : Q) [fm]⊢* ⟨2 * A + 2, 0, 0, e + 2 * A + 2, 0⟩ := by
    have := r4drain (e + 2 * A + 2) (2 * A + 2) 0
    rw [show (0 : ℕ) + (e + 2 * A + 2) = e + 2 * A + 2 from by ring] at this
    exact this
  -- Phase 3: R5' single step.
  have hP3 : (⟨2 * A + 2, 0, 0, e + 2 * A + 2, 0⟩ : Q) [fm]⊢* ⟨2 * A + 1, 1, 0, e + 2 * A + 2, 0⟩ := by
    step fm; finish
  -- Phase 4: R2',R1',R1' super-rounds.
  have hP4 : (⟨2 * A + 1, 1, 0, e + 2 * A + 2, 0⟩ : Q) [fm]⊢* ⟨1, 3 * A + 1, 0, e + A + 2, A⟩ := by
    have := r211 A 0 1 (e + A + 2) 0
    rw [show (0 : ℕ) + 1 = 1 from by ring, show 1 + 2 * A = 2 * A + 1 from by ring,
        show (e + A + 2) + A = e + 2 * A + 2 from by ring,
        show (0 : ℕ) + 1 + 3 * A = 3 * A + 1 from by ring,
        show (0 : ℕ) + A = A from by ring] at this
    exact this
  -- Phase 5a: R2' single step.
  have hP5a : (⟨1, 3 * A + 1, 0, e + A + 2, A⟩ : Q) [fm]⊢* ⟨1, 3 * A, 2, e + A + 1, A + 1⟩ := by
    rw [show e + A + 2 = (e + A + 1) + 1 from by ring]
    step fm; finish
  -- Phase 5b: R1' single step.
  have hP5b : (⟨1, 3 * A, 2, e + A + 1, A + 1⟩ : Q) [fm]⊢* ⟨0, 3 * A + 2, 1, e + A + 1, A + 1⟩ := by
    step fm; finish
  -- Phase 5c: R2' drain.
  have hP5c : (⟨0, 3 * A + 2, 1, e + A + 1, A + 1⟩ : Q) [fm]⊢*
      ⟨0, f + 1, 2 * e + 2 * A + 3, 0, e + 2 * A + 2⟩ := by
    have := r2drain (e + A + 1) (f + 1) 1 (A + 1)
    rw [show (f + 1) + (e + A + 1) = 3 * A + 2 from by omega,
        show 1 + 2 * (e + A + 1) = 2 * e + 2 * A + 3 from by ring,
        show (A + 1) + (e + A + 1) = e + 2 * A + 2 from by ring] at this
    exact this
  -- Phase 6: R3',R1',R1' super-rounds.
  have hP6 : (⟨0, f + 1, 2 * e + 2 * A + 3, 0, e + 2 * A + 2⟩ : Q) [fm]⊢*
      ⟨0, 5 * A + 2 * e + 4, 1, 0, 3 * e + 4 * A + 4⟩ := by
    have := r311 (e + A + 1) f 1 (e + 2 * A + 2)
    rw [show 1 + 2 * (e + A + 1) = 2 * e + 2 * A + 3 from by ring,
        show f + 1 + 3 * (e + A + 1) = 5 * A + 2 * e + 4 from by omega,
        show (e + 2 * A + 2) + 2 * (e + A + 1) = 3 * e + 4 * A + 4 from by ring] at this
    exact this
  -- Phase 7a: R3' single step.
  have hP7a : (⟨0, 5 * A + 2 * e + 4, 1, 0, 3 * e + 4 * A + 4⟩ : Q) [fm]⊢*
      ⟨2, 5 * A + 2 * e + 3, 1, 0, 3 * e + 4 * A + 6⟩ := by
    rw [show 5 * A + 2 * e + 4 = (5 * A + 2 * e + 3) + 1 from by ring,
        show 3 * e + 4 * A + 6 = (3 * e + 4 * A + 4) + 2 from by ring]
    step fm; finish
  -- Phase 7b: R1' single step.
  have hP7b : (⟨2, 5 * A + 2 * e + 3, 1, 0, 3 * e + 4 * A + 6⟩ : Q) [fm]⊢*
      ⟨1, 5 * A + 2 * e + 5, 0, 0, 3 * e + 4 * A + 6⟩ := by
    step fm; finish
  -- Phase 8: R3' drain (second sweep begins).
  have hP8 : (⟨1, 5 * A + 2 * e + 5, 0, 0, 3 * e + 4 * A + 6⟩ : Q) [fm]⊢*
      ⟨10 * A + 4 * e + 11, 0, 0, 0, 14 * A + 7 * e + 16⟩ := by
    have := r3drain (5 * A + 2 * e + 5) 1 (3 * e + 4 * A + 6)
    rw [show 1 + 2 * (5 * A + 2 * e + 5) = 10 * A + 4 * e + 11 from by ring,
        show (3 * e + 4 * A + 6) + 2 * (5 * A + 2 * e + 5) = 14 * A + 7 * e + 16 from by ring] at this
    exact this
  -- Phase 9: R4' drain.
  have hP9 : (⟨10 * A + 4 * e + 11, 0, 0, 0, 14 * A + 7 * e + 16⟩ : Q) [fm]⊢*
      ⟨10 * A + 4 * e + 11, 0, 0, 14 * A + 7 * e + 16, 0⟩ := by
    have := r4drain (14 * A + 7 * e + 16) (10 * A + 4 * e + 11) 0
    rw [show (0 : ℕ) + (14 * A + 7 * e + 16) = 14 * A + 7 * e + 16 from by ring] at this
    exact this
  -- Phase 10: R5' single step.
  have hP10 : (⟨10 * A + 4 * e + 11, 0, 0, 14 * A + 7 * e + 16, 0⟩ : Q) [fm]⊢*
      ⟨10 * A + 4 * e + 10, 1, 0, 14 * A + 7 * e + 16, 0⟩ := by
    rw [show 10 * A + 4 * e + 11 = (10 * A + 4 * e + 10) + 1 from by ring]
    step fm; finish
  -- Phase 11: R2',R1',R1' super-rounds.
  have hP11 : (⟨10 * A + 4 * e + 10, 1, 0, 14 * A + 7 * e + 16, 0⟩ : Q) [fm]⊢*
      ⟨0, 15 * A + 6 * e + 16, 0, 9 * A + 5 * e + 11, 5 * A + 2 * e + 5⟩ := by
    have := r211 (5 * A + 2 * e + 5) 0 0 (9 * A + 5 * e + 11) 0
    rw [show (0 : ℕ) + 2 * (5 * A + 2 * e + 5) = 10 * A + 4 * e + 10 from by ring,
        show (9 * A + 5 * e + 11) + (5 * A + 2 * e + 5) = 14 * A + 7 * e + 16 from by ring,
        show (0 : ℕ) + 1 + 3 * (5 * A + 2 * e + 5) = 15 * A + 6 * e + 16 from by ring,
        show (0 : ℕ) + (5 * A + 2 * e + 5) = 5 * A + 2 * e + 5 from by ring] at this
    exact this
  -- Phase 12: R2' drain.
  have hP12 : (⟨0, 15 * A + 6 * e + 16, 0, 9 * A + 5 * e + 11, 5 * A + 2 * e + 5⟩ : Q) [fm]⊢*
      ⟨0, 6 * A + e + 5, 18 * A + 10 * e + 22, 0, 14 * A + 7 * e + 16⟩ := by
    have := r2drain (9 * A + 5 * e + 11) (6 * A + e + 5) 0 (5 * A + 2 * e + 5)
    rw [show (6 * A + e + 5) + (9 * A + 5 * e + 11) = 15 * A + 6 * e + 16 from by ring,
        show (0 : ℕ) + 2 * (9 * A + 5 * e + 11) = 18 * A + 10 * e + 22 from by ring,
        show (5 * A + 2 * e + 5) + (9 * A + 5 * e + 11) = 14 * A + 7 * e + 16 from by ring] at this
    exact this
  -- Phase 13: R3',R1',R1' super-rounds, landing on the next canonical state.
  have hP13 : (⟨0, 6 * A + e + 5, 18 * A + 10 * e + 22, 0, 14 * A + 7 * e + 16⟩ : Q) [fm]⊢*
      ⟨0, 33 * A + 16 * e + 38, 0, 0, 32 * A + 17 * e + 38⟩ := by
    have := r311 (9 * A + 5 * e + 11) (6 * A + e + 4) 0 (14 * A + 7 * e + 16)
    rw [show (6 * A + e + 4) + 1 = 6 * A + e + 5 from by ring,
        show (0 : ℕ) + 2 * (9 * A + 5 * e + 11) = 18 * A + 10 * e + 22 from by ring,
        show (6 * A + e + 4) + 1 + 3 * (9 * A + 5 * e + 11) = 33 * A + 16 * e + 38 from by ring,
        show (14 * A + 7 * e + 16) + 2 * (9 * A + 5 * e + 11) = 32 * A + 17 * e + 38 from by ring] at this
    exact this
  have hall : (⟨0, A + 1, 0, 0, e⟩ : Q) [fm]⊢* ⟨0, 33 * A + 16 * e + 38, 0, 0, 32 * A + 17 * e + 38⟩ := by
    apply stepStar_trans hP1; apply stepStar_trans hP2; apply stepStar_trans hP3
    apply stepStar_trans hP4; apply stepStar_trans hP5a; apply stepStar_trans hP5b
    apply stepStar_trans hP5c; apply stepStar_trans hP6; apply stepStar_trans hP7a
    apply stepStar_trans hP7b; apply stepStar_trans hP8; apply stepStar_trans hP9
    apply stepStar_trans hP10; apply stepStar_trans hP11; apply stepStar_trans hP12
    exact hP13
  exact stepStar_stepPlus hall (by intro heq; simp only [Prod.mk.injEq] at heq; omega)

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨0, 1, 0, 0, 0⟩ : Q)) (by unfold c₀; execute fm 1)
  apply progress_nonhalt (fm := fm) (P := fun q ↦ ∃ a e, e + 2 ≤ 2 * a ∧ q = (⟨0, a, 0, 0, e⟩ : Q))
  · rintro q ⟨a, e, h, rfl⟩
    exact ⟨_, ⟨33 * a + 16 * e + 5, 32 * a + 17 * e + 6, by omega, rfl⟩, macroStep a e h⟩
  · exact ⟨1, 0, by omega, rfl⟩

end Sz23_694_unofficial_612
