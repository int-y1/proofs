import BBfLean.FM
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# sz23_694_unofficial #510: [7/15, 99/28, 88/3, 5/11, 3/2]

Vector representation:
```
 0 -1 -1  1  0
-2  2  0 -1  1
 3 -1  0  0  1
 0  0  1  0 -1
-1  1  0  0  0
```

This Fractran program doesn't halt.

The orbit settles into canonical states `(a, 0, 0, 0, e)`. From such a state the
machine first drains `e` into `c` (`R4`), then runs a doubling engine that consumes
the `c`-counter to rebuild `e`, ending at the next canonical `(a+e+2, 0, 0, 0, 2e+1)`;
so `e` follows `e ↦ 2e+1` (`e = 2^n-1`) while `a ↦ a+e+2`, and the gap `a-e` grows by
`1` each round. The engine is: an entry (`R5,R1,R2`) reaches a `b=2` round-form, then a
super-round `R1,R1,R2` consumes `c` two at a time (`roundChain`), and a final
interdependent `R2/R3` drain empties the `b` and `d` buffers while conserving
`a+3b+4d` (proved by strong induction on the measure `b+3d`, which strictly decreases
by one each step). Because the gap `a-e ≥ 3` is maintained, the canonical family is
closed and `e` grows without bound, so the machine never halts.

Author: Claude
Tokens used: 156364
-/

namespace Sz23_694_unofficial_510

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a+2, b, c, d+1, e⟩ => some ⟨a, b+2, c, d, e+1⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+3, b, c, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d, e⟩
  | _ => none

/-- Explicit `R2` step (generic over the symbolic register `b`). -/
theorem stepR2 (a b d ee : ℕ) : ((a + 2, b, 0, d + 1, ee) : Q) [fm]⊢ (a, b + 2, 0, d, ee + 1) := by
  rcases b with _ | b <;> rfl

/-- Explicit `R3` step when `c = d = 0` (generic over the symbolic register `a`). -/
theorem stepR3 (a b ee : ℕ) : ((a, b + 1, 0, 0, ee) : Q) [fm]⊢ (a + 3, b, 0, 0, ee + 1) := by
  rcases a with _ | _ | a <;> rfl

/-- Explicit `R4` step draining `e` into `c` (generic over symbolic `a`, `c`). -/
theorem stepR4 (a c e : ℕ) : ((a, 0, c, 0, e + 1) : Q) [fm]⊢ (a, 0, c + 1, 0, e) := by
  rcases a with _ | _ | a <;> rfl

/-- `R4`-drift: `(a, 0, c, 0, e)` moves the whole of `e` into `c`. -/
theorem driftE : ∀ e a c, ((a, 0, c, 0, e) : Q) [fm]⊢* (a, 0, c + e, 0, 0) := by
  intro e; induction e with
  | zero => intro a c; simp only [Nat.add_zero]; finish
  | succ e ih =>
    intro a c
    refine stepStar_trans (step_stepStar (stepR4 a c e)) ?_
    have h := ih a (c + 1)
    rw [show c + 1 + e = c + (e + 1) from by ring] at h
    exact h

/-- Entry `R5,R1,R2` into round-form. -/
theorem entry (C g : ℕ) :
    ((C + 1 + g + 3, 0, C + 1, 0, 0) : Q) [fm]⊢⁺ (C + g + 1, 2, C, 0, 1) := by
  step fm
  step fm
  step fm
  rw [show C + g + 1 = C + 1 + g from by ring]
  finish

/-- The super-round `R1,R1,R2` repeated `k` times, consuming `c` two at a time. -/
theorem roundChain : ∀ k A c d e,
    ((A + 2 * k, 2, c + 2 * k, d, e) : Q) [fm]⊢* (A, 2, c, d + k, e + k) := by
  intro k; induction k with
  | zero => intro A c d e; simp only [Nat.mul_zero, Nat.add_zero]; finish
  | succ k ih =>
    intro A c d e
    rw [show A + 2 * (k + 1) = (A + 2 * k) + 2 from by ring,
        show c + 2 * (k + 1) = (c + 2 * k + 1) + 1 from by ring]
    step fm
    step fm
    step fm
    have h := ih A c (d + 1) (e + 1)
    rw [show d + 1 + k = d + (k + 1) from by ring, show e + 1 + k = e + (k + 1) from by ring] at h
    exact h

/-- `roundChain` specialised to `c = 0`. -/
theorem roundChain0 (k A d e : ℕ) :
    ((A + 2 * k, 2, 2 * k, d, e) : Q) [fm]⊢* (A, 2, 0, d + k, e + k) := by
  have h := roundChain k A 0 d e
  rwa [Nat.zero_add] at h

/-- `roundChain` specialised to `c = 1`. -/
theorem roundChain1 (k A d e : ℕ) :
    ((A + 2 * k, 2, 2 * k + 1, d, e) : Q) [fm]⊢* (A, 2, 1, d + k, e + k) := by
  have h := roundChain k A 1 d e
  rwa [show 1 + 2 * k = 2 * k + 1 from by ring] at h

/-- Interdependent `R2/R3` drain: from `(a, b, 0, d, ee)` (with the non-stuck invariant
`2 ≤ a ∨ 1 ≤ b ∨ d = 0`) the buffers `b, d` empty into `a` and `ee`, conserving
`a + 3b + 4d`; measure `b + 3d` decreases by one each step. -/
theorem drain : ∀ M a b d ee, b + 3 * d ≤ M → (2 ≤ a ∨ 1 ≤ b ∨ d = 0) →
    ((a, b, 0, d, ee) : Q) [fm]⊢* (a + 3 * b + 4 * d, 0, 0, 0, ee + b + 3 * d) := by
  intro M
  induction M with
  | zero =>
    intro a b d ee hM _
    obtain ⟨rfl, rfl⟩ : b = 0 ∧ d = 0 := by omega
    rw [show a + 3 * 0 + 4 * 0 = a from by ring, show ee + 0 + 3 * 0 = ee from by ring]
    finish
  | succ M ih =>
    intro a b d ee hM hJ
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · rcases Nat.eq_zero_or_pos b with rfl | hb
      · rw [show a + 3 * 0 + 4 * 0 = a from by ring, show ee + 0 + 3 * 0 = ee from by ring]
        finish
      · obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
        refine stepStar_trans (step_stepStar (stepR3 a b' ee)) ?_
        rw [show a + 3 * (b' + 1) + 4 * 0 = (a + 3) + 3 * b' + 4 * 0 from by ring,
            show ee + (b' + 1) + 3 * 0 = (ee + 1) + b' + 3 * 0 from by ring]
        exact ih (a + 3) b' 0 (ee + 1) (by omega) (by omega)
    · obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
      rcases Nat.lt_or_ge a 2 with ha | ha
      · have hb : 1 ≤ b := by omega
        obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
        interval_cases a
        · step fm
          rw [show (0 : ℕ) + 3 * (b' + 1) + 4 * (d' + 1) = 3 + 3 * b' + 4 * (d' + 1) from by ring,
              show ee + (b' + 1) + 3 * (d' + 1) = (ee + 1) + b' + 3 * (d' + 1) from by ring]
          exact ih 3 b' (d' + 1) (ee + 1) (by omega) (by omega)
        · step fm
          rw [show (1 : ℕ) + 3 * (b' + 1) + 4 * (d' + 1) = 4 + 3 * b' + 4 * (d' + 1) from by ring,
              show ee + (b' + 1) + 3 * (d' + 1) = (ee + 1) + b' + 3 * (d' + 1) from by ring]
          exact ih 4 b' (d' + 1) (ee + 1) (by omega) (by omega)
      · obtain ⟨a', rfl⟩ : ∃ a', a = a' + 2 := ⟨a - 2, by omega⟩
        refine stepStar_trans (step_stepStar (stepR2 a' b d' ee)) ?_
        rw [show (a' + 2) + 3 * b + 4 * (d' + 1) = a' + 3 * (b + 2) + 4 * d' from by ring,
            show ee + b + 3 * (d' + 1) = (ee + 1) + (b + 2) + 3 * d' from by ring]
        exact ih a' (b + 2) d' (ee + 1) (by omega) (by omega)

/-- Canonical macro-transition: `(e+g+3, 0, 0, 0, e) ⊢⁺ (2e+g+5, 0, 0, 0, 2e+1)`. -/
theorem macroStep (e g : ℕ) :
    ((e + g + 3, 0, 0, 0, e) : Q) [fm]⊢⁺ (2 * e + g + 5, 0, 0, 0, 2 * e + 1) := by
  rcases e with _ | C
  · step fm
    step fm
    finish
  · refine stepStar_stepPlus_stepPlus (driftE (C + 1) (C + 1 + g + 3) 0) ?_
    rw [Nat.zero_add]
    refine stepPlus_stepStar_stepPlus (entry C g) ?_
    obtain ⟨R, rfl | rfl⟩ := Nat.even_or_odd' C
    · rw [show 2 * R + g + 1 = (g + 1) + 2 * R from by ring]
      apply stepStar_trans (roundChain0 R (g + 1) 0 1)
      rw [Nat.zero_add]
      have hdr := drain (2 + 3 * R) (g + 1) 2 R (1 + R) (by omega) (by omega)
      rw [show 2 * (2 * R + 1) + g + 5 = (g + 1) + 3 * 2 + 4 * R from by ring,
          show 2 * (2 * R + 1) + 1 = (1 + R) + 2 + 3 * R from by ring]
      exact hdr
    · rw [show 2 * R + 1 + g + 1 = (g + 2) + 2 * R from by ring]
      apply stepStar_trans (roundChain1 R (g + 2) 0 1)
      rw [Nat.zero_add]
      step fm
      have hdr := drain (1 + 3 * (R + 1)) (g + 2) 1 (R + 1) (1 + R) (by omega) (by omega)
      rw [show 2 * (2 * R + 1 + 1) + g + 5 = (g + 2) + 3 * 1 + 4 * (R + 1) from by ring,
          show 2 * (2 * R + 1 + 1) + 1 = (1 + R) + 1 + 3 * (R + 1) from by ring]
      exact hdr

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ((6, 0, 0, 0, 3) : Q)) (by execute fm 8)
  apply progress_nonhalt_simple (fm := fm) (A := ℕ × ℕ)
    (fun p ↦ ((p.1 + p.2 + 3, 0, 0, 0, p.1) : Q)) (3, 0)
  intro p
  obtain ⟨e, g⟩ := p
  refine ⟨(2 * e + 1, g + 1), ?_⟩
  show ((e + g + 3, 0, 0, 0, e) : Q) [fm]⊢⁺ ((2 * e + 1) + (g + 1) + 3, 0, 0, 0, 2 * e + 1)
  rw [show (2 * e + 1) + (g + 1) + 3 = 2 * e + g + 5 from by ring]
  exact macroStep e g

end Sz23_694_unofficial_510
