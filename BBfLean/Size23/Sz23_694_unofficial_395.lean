import BBfLean.FM
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# sz23_694_unofficial #395: [5/6, 44/245, 3773/2, 3/11, 2/7]

Vector representation:
```
-1 -1  1  0  0
 2  0 -1 -2  1
-1  0  0  3  1
 0  1  0  0 -1
 1  0  0 -1  0
```

This Fractran program doesn't halt.

The orbit settles into canonical states `(0, b, 0, d, 0)`. From such a state the
machine first opens with `R5,R1,R2` and then runs a `[R1,R1,R2]` super-round loop
that transfers `b` into register `c` while shuttling `d` into the `e`-counter,
reaching `(2, 0, (b-1)/2, d-b-2, (b+1)/2)`. A second engine (`engine2`) then drains
both `a` and `c` through the `R2`/`R3` interplay — `R2` fires whenever `c ≥ 1 ∧ d ≥ 2`
and `R3` otherwise, with the invariant `a ≥ 1 ∨ d ≥ 2` keeping the process valid and
`a + 3c` as a strictly decreasing measure — landing on `(0, 0, 0, b+d+2, 2b+1)`.
Finally `R4` drains the `e`-counter into `b`, giving the next canonical state
`(0, 2b+1, 0, b+d+2, 0)`. So `b ↦ 2b+1` (`b = 2^n·2 - 1`, starting `b = 3`) and
`d ↦ b+d+2`, with the gap `d-b` growing by `1` each round; the size register grows
without bound, so the machine never halts.

Author: Claude
Tokens used: 134506
-/

namespace Sz23_694_unofficial_395

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c+1, d+2, e⟩ => some ⟨a+2, b, c, d, e+1⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+3, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a+1, b, c, d, e⟩
  | _ => none

/-- `R2` step with symbolic `a` (needs `b = 0`). -/
theorem stepR2 (a c d e : ℕ) : ((a, 0, c+1, d+2, e) : Q) [fm]⊢ (a+2, 0, c, d, e+1) := by
  rcases a with _ | a <;> rfl

/-- `R3` step draining `a` when `c = 0`. -/
theorem stepR3c0 (a d e : ℕ) : ((a+1, 0, 0, d, e) : Q) [fm]⊢ (a, 0, 0, d+3, e+1) := by
  rcases d with _ | _ | d <;> rfl

/-- `R3` step when `d = 0` (so `R2` cannot fire). -/
theorem stepR3d0 (a c e : ℕ) : ((a+1, 0, c, 0, e) : Q) [fm]⊢ (a, 0, c, 3, e+1) := by
  rcases c with _ | c <;> rfl

/-- `R3` step when `d = 1` (so `R2` cannot fire). -/
theorem stepR3d1 (a c e : ℕ) : ((a+1, 0, c, 1, e) : Q) [fm]⊢ (a, 0, c, 4, e+1) := by
  rcases c with _ | c <;> rfl

/-- The `a`/`c` drain engine: with `b = 0`, register `R2` fires when `c ≥ 1 ∧ d ≥ 2`
and `R3` otherwise. The measure `a + 3c` strictly decreases each step and the
invariant `1 ≤ a ∨ 2 ≤ d` keeps the process valid, ending at
`(0, 0, 0, d+3a+4c, e+a+3c)`. -/
theorem engine2 : ∀ M a c d e, a + 3 * c ≤ M → (1 ≤ a ∨ 2 ≤ d) →
    ((a, 0, c, d, e) : Q) [fm]⊢* (0, 0, 0, d + 3 * a + 4 * c, e + a + 3 * c) := by
  intro M
  induction M with
  | zero =>
    intro a c d e hM _
    have ha : a = 0 := by omega
    have hc : c = 0 := by omega
    subst ha; subst hc
    rw [show d + 3 * 0 + 4 * 0 = d from by ring, show e + 0 + 3 * 0 = e from by ring]
    finish
  | succ M ih =>
    intro a c d e hM hpre
    rcases c with _ | c
    · -- c = 0
      rcases a with _ | a
      · -- a = 0: base
        rw [show d + 3 * 0 + 4 * 0 = d from by ring, show e + 0 + 3 * 0 = e from by ring]
        finish
      · -- a = a+1: R3 drains a
        apply stepStar_trans (step_stepStar (stepR3c0 a d e))
        have h := ih a 0 (d + 3) (e + 1) (by omega) (by omega)
        rw [show d + 3 * (a + 1) + 4 * 0 = (d + 3) + 3 * a + 4 * 0 from by ring,
            show e + (a + 1) + 3 * 0 = (e + 1) + a + 3 * 0 from by ring]
        exact h
    · -- c = c+1
      rcases Nat.lt_or_ge d 2 with hd | hd
      · -- d < 2: R3 fires, needs a ≥ 1
        rcases a with _ | a
        · omega
        · interval_cases d
          · -- d = 0
            apply stepStar_trans (step_stepStar (stepR3d0 a (c + 1) e))
            have h := ih a (c + 1) 3 (e + 1) (by omega) (by omega)
            rw [show (0 : ℕ) + 3 * (a + 1) + 4 * (c + 1) = 3 + 3 * a + 4 * (c + 1) from by ring,
                show e + (a + 1) + 3 * (c + 1) = (e + 1) + a + 3 * (c + 1) from by ring]
            exact h
          · -- d = 1
            apply stepStar_trans (step_stepStar (stepR3d1 a (c + 1) e))
            have h := ih a (c + 1) 4 (e + 1) (by omega) (by omega)
            rw [show (1 : ℕ) + 3 * (a + 1) + 4 * (c + 1) = 4 + 3 * a + 4 * (c + 1) from by ring,
                show e + (a + 1) + 3 * (c + 1) = (e + 1) + a + 3 * (c + 1) from by ring]
            exact h
      · -- d ≥ 2: R2 fires
        obtain ⟨d, rfl⟩ : ∃ d', d = d' + 2 := ⟨d - 2, by omega⟩
        apply stepStar_trans (step_stepStar (stepR2 a c d e))
        have h := ih (a + 2) c d (e + 1) (by omega) (by omega)
        rw [show (d + 2) + 3 * a + 4 * (c + 1) = d + 3 * (a + 2) + 4 * c from by ring,
            show e + a + 3 * (c + 1) = (e + 1) + (a + 2) + 3 * c from by ring]
        exact h

/-- The `[R1,R1,R2]` super-round loop, transferring `b` into `c` (`b` even). -/
theorem mainLoop : ∀ k C D E, ((2, 2 * k, C, D + 2 * k, E) : Q) [fm]⊢* (2, 0, C + k, D, E + k) := by
  intro k
  induction k with
  | zero =>
    intro C D E
    rw [show 2 * 0 = 0 from by ring, show D + 2 * 0 = D from by ring,
        show C + 0 = C from by ring, show E + 0 = E from by ring]
    finish
  | succ k ih =>
    intro C D E
    rw [show 2 * (k + 1) = 2 * k + 2 from by ring]
    apply stepStar_trans
      (show ((2, 2 * k + 2, C, D + 2 * k + 2, E) : Q) [fm]⊢* (2, 2 * k, C + 1, D + 2 * k, E + 1) by
        step fm; step fm; step fm; finish)
    have h := ih (C + 1) D (E + 1)
    rw [show C + (k + 1) = (C + 1) + k from by ring, show E + (k + 1) = (E + 1) + k from by ring]
    exact h

/-- The opening `R5,R1,R2`. -/
theorem opening (b₁ d₂ : ℕ) : ((0, b₁+1, 0, d₂+3, 0) : Q) [fm]⊢⁺ (2, b₁, 0, d₂, 1) := by
  step fm; step fm; step fm; finish

/-- `R4` drains the `e`-counter into `b`. -/
theorem drainE : ∀ E B D, ((0, B, 0, D, E) : Q) [fm]⊢* (0, B + E, 0, D, 0) := by
  intro E
  induction E with
  | zero => intro B D; rw [show B + 0 = B from by ring]; finish
  | succ E ih =>
    intro B D
    apply stepStar_trans (step_stepStar
      (show ((0, B, 0, D, E+1) : Q) [fm]⊢ (0, B+1, 0, D, E) by rcases D with _ | D <;> rfl))
    have h := ih (B + 1) D
    rw [show B + (E + 1) = (B + 1) + E from by ring]
    exact h

/-- Canonical macro-transition `(0, 2m+3, 0, 2m+g+6, 0) ⊢⁺ (0, 4m+7, 0, 4m+g+11, 0)`
i.e. `b ↦ 2b+1`, `d ↦ b+d+2`, gap `d-b ↦ (d-b)+1`. -/
theorem macroStep (m g : ℕ) :
    ((0, 2 * m + 3, 0, 2 * m + g + 6, 0) : Q) [fm]⊢⁺ (0, 4 * m + 7, 0, 4 * m + g + 11, 0) := by
  have hOpen : ((0, 2 * m + 3, 0, 2 * m + g + 6, 0) : Q) [fm]⊢⁺ (2, 2 * m + 2, 0, 2 * m + g + 3, 1) := by
    have h := opening (2 * m + 2) (2 * m + g + 3)
    rw [show 2 * m + 2 + 1 = 2 * m + 3 from by ring,
        show 2 * m + g + 3 + 3 = 2 * m + g + 6 from by ring] at h
    exact h
  have hLoop : ((2, 2 * m + 2, 0, 2 * m + g + 3, 1) : Q) [fm]⊢* (2, 0, m + 1, g + 1, m + 2) := by
    have h := mainLoop (m + 1) 0 (g + 1) 1
    rw [show (g + 1) + 2 * (m + 1) = 2 * m + g + 3 from by ring,
        show 2 * (m + 1) = 2 * m + 2 from by ring,
        show 0 + (m + 1) = m + 1 from by ring, show 1 + (m + 1) = m + 2 from by ring] at h
    exact h
  have hEng : ((2, 0, m + 1, g + 1, m + 2) : Q) [fm]⊢* (0, 0, 0, 4 * m + g + 11, 4 * m + 7) := by
    have h := engine2 (3 * m + 5) 2 (m + 1) (g + 1) (m + 2) (by omega) (by omega)
    rw [show (g + 1) + 3 * 2 + 4 * (m + 1) = 4 * m + g + 11 from by ring,
        show (m + 2) + 2 + 3 * (m + 1) = 4 * m + 7 from by ring] at h
    exact h
  have hDrain : ((0, 0, 0, 4 * m + g + 11, 4 * m + 7) : Q) [fm]⊢* (0, 4 * m + 7, 0, 4 * m + g + 11, 0) := by
    have h := drainE (4 * m + 7) 0 (4 * m + g + 11)
    rw [show 0 + (4 * m + 7) = 4 * m + 7 from by ring] at h
    exact h
  exact stepPlus_stepStar_stepPlus hOpen (stepStar_trans hLoop (stepStar_trans hEng hDrain))

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ((0, 3, 0, 6, 0) : Q)) (by execute fm 10)
  apply progress_nonhalt_simple (fm := fm) (A := ℕ × ℕ)
    (fun p ↦ ((0, 2 * p.1 + 3, 0, 2 * p.1 + p.2 + 6, 0) : Q)) (0, 0)
  intro p
  obtain ⟨m, g⟩ := p
  refine ⟨(2 * m + 2, g + 1), ?_⟩
  show ((0, 2 * m + 3, 0, 2 * m + g + 6, 0) : Q) [fm]⊢⁺
    (0, 2 * (2 * m + 2) + 3, 0, 2 * (2 * m + 2) + (g + 1) + 6, 0)
  rw [show 2 * (2 * m + 2) + 3 = 4 * m + 7 from by ring,
      show 2 * (2 * m + 2) + (g + 1) + 6 = 4 * m + g + 11 from by ring]
  exact macroStep m g

end Sz23_694_unofficial_395
