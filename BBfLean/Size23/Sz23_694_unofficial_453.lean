import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #453: [63/10, 5929/2, 4/33, 5/7, 2/11]

Vector representation:
```
-1  2 -1  1  0
-1  0  0  2  2
 2 -1  0  0 -1
 0  0  1 -1  0
 1  0  0  0 -1
```

This Fractran program doesn't halt. From `c₀` the orbit reaches, after one step, the
canonical family `(0, 0, 0, 2m, e)` (only registers `4` and `5` nonzero, with `m ≥ 1`)
subject to the invariant `e ≥ m + 1`. One macro-step maps `(d, e) = (2m, e)` by the
clean affine map `d ↦ 7*d + 2`, `e ↦ 4*d + e + 1`: register `4` is drained into `c`
(rule `R4`), then a single `R5` seeds register `1`, and two interleaved sweeps
(`R1,R1,R3` super-rounds followed by an `R3,R2,R2` drain) shuttle the mass back into
`(d, e)`. The invariant `2*e ≥ d + 2` is preserved (`2*e' = 8*d + 2*e + 2 ≥ 7*d + 4 =
d' + 2`) and exactly excludes the region from which the machine would otherwise halt,
so `d` grows without bound (roughly like `7ⁿ`) and the orbit never halts.

Author: Claude
Tokens used: 96320
-/

namespace Sz23_694_unofficial_453

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b, c+1, d, e⟩ => some ⟨a, b+2, c, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+2, e+2⟩
  | ⟨a, b+1, c, d, e+1⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a+1, b, c, d, e⟩
  | _ => none

/-- `R4` drain: while `a = b = 0`, register `4` empties into register `3` (+1 each). -/
theorem r4drain : ∀ D c e, (⟨0, 0, c, D, e⟩ : Q) [fm]⊢* ⟨0, 0, c + D, 0, e⟩ := by
  intro D; induction D with
  | zero => intro c e; rw [show c + 0 = c from by ring]; exists 0
  | succ D ih =>
    intro c e
    step fm
    apply stepStar_trans (ih (c + 1) e)
    rw [show (c + 1) + D = c + (D + 1) from by ring]; finish

/-- `R1,R1,R3` super-round (used when `a = 2`, `c ≥ 2`): each round is
`(2, b, c+2, d, e+1) ↦ (2, b+3, c, d+2, e)`. -/
theorem r113 : ∀ k b c d e,
    (⟨2, b, c + 2 * k, d, e + k⟩ : Q) [fm]⊢* ⟨2, b + 3 * k, c, d + 2 * k, e⟩ := by
  intro k; induction k with
  | zero =>
    intro b c d e
    rw [show c + 2 * 0 = c from by ring, show e + 0 = e from by ring,
        show b + 3 * 0 = b from by ring, show d + 2 * 0 = d from by ring]; exists 0
  | succ k ih =>
    intro b c d e
    rw [show c + 2 * (k + 1) = (c + 2 * k) + 2 from by ring,
        show e + (k + 1) = (e + k) + 1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (b + 3) c (d + 2) e)
    rw [show (b + 3) + 3 * k = b + 3 * (k + 1) from by ring,
        show (d + 2) + 2 * k = d + 2 * (k + 1) from by ring]; finish

/-- `R3,R2,R2` super-round (used when `a = 0`, `c = 0`): each round is
`(0, B+1, 0, d, e+1) ↦ (0, B, 0, d+4, e+4)`, draining register `2`. -/
theorem r322 : ∀ B d E, (⟨0, B, 0, d, E + 1⟩ : Q) [fm]⊢* ⟨0, 0, 0, d + 4 * B, E + 1 + 3 * B⟩ := by
  intro B; induction B with
  | zero =>
    intro d E
    rw [show d + 4 * 0 = d from by ring, show E + 1 + 3 * 0 = E + 1 from by ring]; exists 0
  | succ B ih =>
    intro d E
    step fm; step fm; step fm
    apply stepStar_trans (ih (d + 4) (E + 3))
    rw [show (d + 4) + 4 * B = d + 4 * (B + 1) from by ring,
        show (E + 3) + 1 + 3 * B = E + 1 + 3 * (B + 1) from by ring]; finish

/-- The canonical macro-step: `(0,0,0, 2m, e) ⊢⁺ (0,0,0, 7*(2m)+2, 4*(2m)+e+1)`,
written with `m = M+1` and `e = M+2+G` so it holds for all `M G : ℕ`. -/
theorem macroStep (M G : ℕ) :
    (⟨0, 0, 0, 2 * M + 2, M + 2 + G⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 14 * M + 16, 9 * M + G + 11⟩ := by
  -- Phase 1: R4 drain, register 4 into register 3.
  have hP1 : (⟨0, 0, 0, 2 * M + 2, M + 2 + G⟩ : Q) [fm]⊢* ⟨0, 0, 2 * M + 2, 0, M + 2 + G⟩ := by
    have := r4drain (2 * M + 2) 0 (M + 2 + G)
    rw [show (0 : ℕ) + (2 * M + 2) = 2 * M + 2 from by ring] at this
    exact this
  -- Phase 2: R5 seeds register 1.
  have hP2 : (⟨0, 0, 2 * M + 2, 0, M + 2 + G⟩ : Q) [fm]⊢* ⟨1, 0, 2 * M + 2, 0, M + 1 + G⟩ := by
    rw [show M + 2 + G = (M + 1 + G) + 1 from by ring]
    step fm; finish
  -- Phase 3a: opening R1.
  have hP3a : (⟨1, 0, 2 * M + 2, 0, M + 1 + G⟩ : Q) [fm]⊢* ⟨0, 2, 2 * M + 1, 1, M + 1 + G⟩ := by
    rw [show 2 * M + 2 = (2 * M + 1) + 1 from by ring]
    step fm; finish
  -- Phase 3b: opening R3.
  have hP3b : (⟨0, 2, 2 * M + 1, 1, M + 1 + G⟩ : Q) [fm]⊢* ⟨2, 1, 2 * M + 1, 1, M + G⟩ := by
    rw [show M + 1 + G = (M + G) + 1 from by ring]
    step fm; finish
  -- Phase 3c: R1,R1,R3 super-rounds down to c = 1.
  have hP3c : (⟨2, 1, 2 * M + 1, 1, M + G⟩ : Q) [fm]⊢* ⟨2, 3 * M + 1, 1, 2 * M + 1, G⟩ := by
    have := r113 M 1 1 1 G
    rw [show (1 : ℕ) + 2 * M = 2 * M + 1 from by ring, show G + M = M + G from by ring,
        show (1 : ℕ) + 3 * M = 3 * M + 1 from by ring] at this
    exact this
  -- Phase 3d: R1 clears register 3.
  have hP3d : (⟨2, 3 * M + 1, 1, 2 * M + 1, G⟩ : Q) [fm]⊢* ⟨1, 3 * M + 3, 0, 2 * M + 2, G⟩ := by
    step fm; finish
  -- Phase 3e: R2 transition.
  have hP3e : (⟨1, 3 * M + 3, 0, 2 * M + 2, G⟩ : Q) [fm]⊢* ⟨0, 3 * M + 3, 0, 2 * M + 4, G + 2⟩ := by
    step fm; finish
  -- Phase 4: R3,R2,R2 drain of register 2, landing on the next canonical state.
  have hP4 : (⟨0, 3 * M + 3, 0, 2 * M + 4, G + 2⟩ : Q) [fm]⊢* ⟨0, 0, 0, 14 * M + 16, 9 * M + G + 11⟩ := by
    have := r322 (3 * M + 3) (2 * M + 4) (G + 1)
    rw [show (G + 1) + 1 = G + 2 from by ring,
        show (2 * M + 4) + 4 * (3 * M + 3) = 14 * M + 16 from by ring,
        show (G + 1) + 1 + 3 * (3 * M + 3) = 9 * M + G + 11 from by ring] at this
    exact this
  have hall : (⟨0, 0, 0, 2 * M + 2, M + 2 + G⟩ : Q) [fm]⊢* ⟨0, 0, 0, 14 * M + 16, 9 * M + G + 11⟩ := by
    apply stepStar_trans hP1; apply stepStar_trans hP2; apply stepStar_trans hP3a
    apply stepStar_trans hP3b; apply stepStar_trans hP3c; apply stepStar_trans hP3d
    apply stepStar_trans hP3e; exact hP4
  exact stepStar_stepPlus hall (by intro heq; simp only [Prod.mk.injEq] at heq; omega)

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨0, 0, 0, 2, 2⟩ : Q)) (by execute fm 1)
  apply progress_nonhalt_simple (fm := fm)
    (C := fun p : ℕ × ℕ ↦ (⟨0, 0, 0, 2 * p.1 + 2, p.1 + 2 + p.2⟩ : Q)) (i₀ := (0, 0))
  rintro ⟨M, G⟩
  refine ⟨(7 * M + 7, 2 * M + G + 2), ?_⟩
  show (⟨0, 0, 0, 2 * M + 2, M + 2 + G⟩ : Q) [fm]⊢⁺
    ⟨0, 0, 0, 2 * (7 * M + 7) + 2, (7 * M + 7) + 2 + (2 * M + G + 2)⟩
  rw [show 2 * (7 * M + 7) + 2 = 14 * M + 16 from by ring,
      show (7 * M + 7) + 2 + (2 * M + G + 2) = 9 * M + G + 11 from by ring]
  exact macroStep M G

end Sz23_694_unofficial_453
