import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #448: [63/10, 4/33, 5929/2, 5/7, 2/11]

Vector representation:
```
-1  2 -1  1  0
 2 -1  0  0 -1
-1  0  0  2  2
 0  0  1 -1  0
 1  0  0  0 -1
```

This Fractran program doesn't halt. From `c₀` the orbit reaches the canonical family
`(0, 0, 0, 2K+2, K+2+g)` (only registers `4` and `5` nonzero, with `d` always even),
parameterized by a size counter `K` and a carry `g`. One macro-step first transfers
`d` into `c` (rule `R4`), pours a unit back (`R5`), then runs an interleaved
`R2,R1,R1` super-round that shuttles `c` into `b`/`d`, and finally drains `b` (with
`e`) back into `d` via coupled `R2`/`R3` steps. The composite conserved quantities
`2a+4b+d` and `2a+3b+e` pin the exit state, giving the clean affine odometer
`(K, g) ↦ (7K+7, 2K+2+g)`, i.e. `(d, e) ↦ (7d+2, 4d+e+1)`. The carry-only invariant
`2a+e ≥ 1` is preserved throughout the drain (excluding the sole halting configuration),
so the size register grows forever and the machine never halts.

Author: Claude
Tokens used: 139743
-/

namespace Sz23_694_unofficial_448

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b, c+1, d, e⟩ => some ⟨a, b+2, c, d+1, e⟩
  | ⟨a, b+1, c, d, e+1⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+2, e+2⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a+1, b, c, d, e⟩
  | _ => none

/-- `R4` transfer: while `a = b = 0`, register `4` empties into `c` (+1 each). -/
theorem r4drain : ∀ d c e, (⟨0, 0, c, d, e⟩ : Q) [fm]⊢* ⟨0, 0, c + d, 0, e⟩ := by
  intro d; induction d with
  | zero => intro c e; rw [show c + 0 = c from by ring]; exists 0
  | succ d ih =>
    intro c e
    step fm
    apply stepStar_trans (ih (c + 1) e)
    rw [show (c + 1) + d = c + (d + 1) from by ring]; finish

/-- `R2,R1,R1` super-round (used when `a = 0`): each round is
`(0, B+1, C+2, D, E+1) ↦ (0, B+4, C, D+2, E)`, moving `c` into `b`/`d`. -/
theorem chain211 : ∀ j B C D E,
    (⟨0, B + 1, C + 2 * j, D, E + j⟩ : Q) [fm]⊢* ⟨0, B + 1 + 3 * j, C, D + 2 * j, E⟩ := by
  intro j; induction j with
  | zero =>
    intro B C D E
    rw [show C + 2 * 0 = C from by ring, show E + 0 = E from by ring,
        show B + 1 + 3 * 0 = B + 1 from by ring, show D + 2 * 0 = D from by ring]
    exists 0
  | succ j ih =>
    intro B C D E
    rw [show C + 2 * (j + 1) = (C + 2 * j) + 2 from by ring,
        show E + (j + 1) = (E + j) + 1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (B + 3) C (D + 2) E)
    rw [show (B + 3) + 1 + 3 * j = B + 1 + 3 * (j + 1) from by ring,
        show (D + 2) + 2 * j = D + 2 * (j + 1) from by ring]
    finish

/-- Coupled `R2`/`R3` drain (covering the final two phases): with `c = 0` and the
carry invariant `2a + e ≥ 1`, registers `a` and `b` fully drain, landing on the next
canonical state. The exit is pinned by the conserved quantities `2a+4b+d` and
`2a+3b+e`. Proved by strong induction on the strictly decreasing measure `a + 3b`. -/
theorem drain : ∀ M a b d e, a + 3 * b = M → 2 * a + e ≥ 1 →
    (⟨a, b, 0, d, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, 2 * a + 4 * b + d, 2 * a + 3 * b + e⟩ := by
  intro M
  induction' M using Nat.strongRecOn with M ih
  intro a b d e hM hpos
  rcases b with _ | b
  · rcases a with _ | a
    · rw [show 2 * 0 + 4 * 0 + d = d from by ring,
          show 2 * 0 + 3 * 0 + e = e from by ring]
      exists 0
    · have step0 : (⟨a + 1, 0, 0, d, e⟩ : Q) [fm]⊢* ⟨a, 0, 0, d + 2, e + 2⟩ := by
        step fm; finish
      refine stepStar_trans step0 ?_
      have := ih (a + 3 * 0) (by omega) a 0 (d + 2) (e + 2) rfl (by omega)
      rw [show 2 * a + 4 * 0 + (d + 2) = 2 * (a + 1) + 4 * 0 + d from by ring,
          show 2 * a + 3 * 0 + (e + 2) = 2 * (a + 1) + 3 * 0 + e from by ring] at this
      exact this
  · rcases e with _ | e
    · rcases a with _ | a
      · omega
      · have step0 : (⟨a + 1, b + 1, 0, d, 0⟩ : Q) [fm]⊢* ⟨a, b + 1, 0, d + 2, 2⟩ := by
          step fm; finish
        refine stepStar_trans step0 ?_
        have := ih (a + 3 * (b + 1)) (by omega) a (b + 1) (d + 2) 2 rfl (by omega)
        rw [show 2 * a + 4 * (b + 1) + (d + 2) = 2 * (a + 1) + 4 * (b + 1) + d from by ring,
            show 2 * a + 3 * (b + 1) + 2 = 2 * (a + 1) + 3 * (b + 1) + 0 from by ring] at this
        exact this
    · have step0 : (⟨a, b + 1, 0, d, e + 1⟩ : Q) [fm]⊢* ⟨a + 2, b, 0, d, e⟩ := by
        apply step_stepStar; rcases a with _ | a <;> rfl
      refine stepStar_trans step0 ?_
      have := ih (a + 2 + 3 * b) (by omega) (a + 2) b d e rfl (by omega)
      rw [show 2 * (a + 2) + 4 * b + d = 2 * a + 4 * (b + 1) + d from by ring,
          show 2 * (a + 2) + 3 * b + e = 2 * a + 3 * (b + 1) + (e + 1) from by ring] at this
      exact this

/-- The canonical macro-step: `(0,0,0, 2K+2, K+2+g) ⊢⁺ (0,0,0, 14K+16, 9K+11+g)`,
i.e. `(d, e) ↦ (7d+2, 4d+e+1)`. -/
theorem macroStep (K g : ℕ) :
    (⟨0, 0, 0, 2 * K + 2, K + 2 + g⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 14 * K + 16, 9 * K + 11 + g⟩ := by
  -- Phase 1: R4 transfer d → c.
  have h1 : (⟨0, 0, 0, 2 * K + 2, K + 2 + g⟩ : Q) [fm]⊢* ⟨0, 0, 2 * K + 2, 0, K + 2 + g⟩ := by
    have := r4drain (2 * K + 2) 0 (K + 2 + g)
    rw [show (0 : ℕ) + (2 * K + 2) = 2 * K + 2 from by ring] at this; exact this
  -- Phase 2: R5 single step.
  have h2 : (⟨0, 0, 2 * K + 2, 0, K + 2 + g⟩ : Q) [fm]⊢* ⟨1, 0, 2 * K + 2, 0, K + 1 + g⟩ := by
    rw [show K + 2 + g = (K + 1 + g) + 1 from by ring]; step fm; finish
  -- Phase 3a: opening R1.
  have h3a : (⟨1, 0, 2 * K + 2, 0, K + 1 + g⟩ : Q) [fm]⊢* ⟨0, 2, 2 * K + 1, 1, K + 1 + g⟩ := by
    step fm; finish
  -- Phase 3b: R2,R1,R1 super-rounds bringing c down to 1.
  have h3b : (⟨0, 2, 2 * K + 1, 1, K + 1 + g⟩ : Q) [fm]⊢* ⟨0, 3 * K + 2, 1, 2 * K + 1, g + 1⟩ := by
    have := chain211 K 1 1 1 (g + 1)
    rw [show 1 + 1 + 3 * K = 3 * K + 2 from by ring, show (1 : ℕ) + 1 = 2 from rfl,
        show 1 + 2 * K = 2 * K + 1 from by ring, show g + 1 + K = K + 1 + g from by ring] at this
    exact this
  -- Phase 3c: closing R2, R1.
  have h3c : (⟨0, 3 * K + 2, 1, 2 * K + 1, g + 1⟩ : Q) [fm]⊢* ⟨1, 3 * K + 3, 0, 2 * K + 2, g⟩ := by
    step fm; step fm; finish
  -- Phases 4+5: coupled drain to the next canonical state.
  have h4 : (⟨1, 3 * K + 3, 0, 2 * K + 2, g⟩ : Q) [fm]⊢* ⟨0, 0, 0, 14 * K + 16, 9 * K + 11 + g⟩ := by
    have := drain (1 + 3 * (3 * K + 3)) 1 (3 * K + 3) (2 * K + 2) g rfl (by omega)
    rw [show 2 * 1 + 4 * (3 * K + 3) + (2 * K + 2) = 14 * K + 16 from by ring,
        show 2 * 1 + 3 * (3 * K + 3) + g = 9 * K + 11 + g from by ring] at this
    exact this
  have hall := stepStar_trans h1 (stepStar_trans h2 (stepStar_trans h3a
    (stepStar_trans h3b (stepStar_trans h3c h4))))
  exact stepStar_stepPlus hall (by intro heq; simp only [Prod.mk.injEq] at heq; omega)

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨0, 0, 0, 2, 2⟩) (by execute fm 1)
  apply progress_nonhalt_simple (fm := fm) (A := ℕ × ℕ)
    (fun p ↦ (⟨0, 0, 0, 2 * p.1 + 2, p.1 + 2 + p.2⟩ : Q)) (0, 0)
  intro p
  obtain ⟨K, g⟩ := p
  refine ⟨(7 * K + 7, 2 * K + 2 + g), ?_⟩
  show (⟨0, 0, 0, 2 * K + 2, K + 2 + g⟩ : Q) [fm]⊢⁺
    ⟨0, 0, 0, 2 * (7 * K + 7) + 2, (7 * K + 7) + 2 + (2 * K + 2 + g)⟩
  rw [show 2 * (7 * K + 7) + 2 = 14 * K + 16 from by ring,
      show (7 * K + 7) + 2 + (2 * K + 2 + g) = 9 * K + 11 + g from by ring]
  exact macroStep K g

end Sz23_694_unofficial_448
