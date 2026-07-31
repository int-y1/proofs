import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #130: [100/63, 7/22, 27/2, 11/5, 7/3]

Vector representation:
```
 2 -2  2 -1  0
-1  0  0  1 -1
-1  3  0  0  0
 0  0 -1  0  1
 0 -1  0  1  0
```

This Fractran program doesn't halt.

The orbit settles into the canonical family `(0, b, c, 0, 0)` with the clean
deterministic recurrence `c ↦ 2*c+2`, `b ↦ b+c+3`; the size register `c` grows
exponentially. Widening the family with a "gap" carry `g = b - c` (which increases
by one each cycle) keeps the transition in a single regime for the whole reachable
orbit, so the machine is a plain exponential non-halter, not a Cryptid. Each cycle
decomposes into: draining `c` into `e` (R4), one R5, a doubling phase of R1/R2
rounds, an R2 tail, and an R1/R3 drain governed by the monovariant `a + 3*d + 3*e`
(strictly decreasing) together with the conserved quantities `3*a+b+4*d+e` and
`c+2*d+2*e` that fix the next `b` and `c`.

Author: Claude (Opus 4.8)
Tokens used: 171233
-/

namespace Sz23_694_unofficial_130

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+2, c, d+1, e⟩ => some ⟨a+2, b, c+2, d, e⟩
  | ⟨a+1, b, c, d, e+1⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+3, c, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | _ => none

/-- Canonical family, parameterized by `(h, s)`: gap `g = h + 4`, size `c = h + s + 4`. -/
def Cf : ℕ × ℕ → Q := fun p => (0, 2 * p.1 + p.2 + 8, p.1 + p.2 + 4, 0, 0)

/-- Next index in the family. -/
def nxt : ℕ × ℕ → ℕ × ℕ := fun p => (p.1 + 1, p.1 + 2 * p.2 + 5)

/-- Phase A: drain `c` into `e` (R4), with `a = d = 0`. -/
theorem phaseA : ∀ c b e, (0, b, c, 0, e) [fm]⊢* (0, b, 0, 0, e + c) := by
  intro c
  induction' c with c ih <;> intro b e
  · exists 0
  · step fm
    rw [show e + (c + 1) = (e + 1) + c from by ring]
    exact ih b (e + 1)

/-- Pure R3 drain of `a` into `b` (with `d = e = 0`). -/
theorem drainA : ∀ a b c, (a, b, c, 0, 0) [fm]⊢* (0, 3 * a + b, c, 0, 0) := by
  intro a
  induction' a with a ih <;> intro b c
  · rw [show 3 * 0 + b = b from by ring]; exists 0
  · step fm
    rw [show 3 * (a + 1) + b = 3 * a + (b + 3) from by ring]
    exact ih (b + 3) c

/-- Generic R2 step when `d = 0` (so R1 cannot preempt regardless of `b`). -/
theorem r2step0 : ∀ a b c e, (a + 1, b, c, 0, e + 1) [fm]⊢ (a, b, c, 1, e) := by
  intro a b c e
  rcases b with _ | _ | b <;> rfl

/-- Doubling rounds: each round is R1 then R2. -/
theorem roundchain : ∀ k a b c e, (a, b + 2 * k, c, 1, e + k) [fm]⊢* (a + k, b, c + 2 * k, 1, e) := by
  intro k
  induction' k with k ih <;> intro a b c e
  · rw [show b + 2 * 0 = b from by ring, show e + 0 = e from by ring,
        show a + 0 = a from by ring, show c + 2 * 0 = c from by ring]
    exists 0
  · rw [show b + 2 * (k + 1) = (b + 2 * k) + 2 from by ring,
        show e + (k + 1) = (e + k) + 1 from by ring]
    step fm
    apply stepStar_trans (step_stepStar (r2step0 (a + 1) (b + 2 * k) (c + 2) (e + k)))
    rw [show a + (k + 1) = (a + 1) + k from by ring,
        show c + 2 * (k + 1) = (c + 2) + 2 * k from by ring]
    exact ih (a + 1) b (c + 2) e

/-- R2 tail with `b = 0`: drain `e` into `d`. -/
theorem drainE0 : ∀ j a c d, (a + j, 0, c, d, j) [fm]⊢* (a, 0, c, d + j, 0) := by
  intro j
  induction' j with j ih <;> intro a c d
  · rw [show a + 0 = a from by ring, show d + 0 = d from by ring]; exists 0
  · rw [show a + (j + 1) = (a + j) + 1 from by ring]
    step fm
    rw [show d + (j + 1) = (d + 1) + j from by ring]
    exact ih a c (d + 1)

/-- R2 tail with `b = 1`: drain `e` into `d`. -/
theorem drainE1 : ∀ j a c d, (a + j, 1, c, d, j) [fm]⊢* (a, 1, c, d + j, 0) := by
  intro j
  induction' j with j ih <;> intro a c d
  · rw [show a + 0 = a from by ring, show d + 0 = d from by ring]; exists 0
  · rw [show a + (j + 1) = (a + j) + 1 from by ring]
    step fm
    rw [show d + (j + 1) = (d + 1) + j from by ring]
    exact ih a c (d + 1)

/-- Final drain: interleaved R1/R3, ending at a canonical state. Strong induction on
`a + 3*d`; the predicate `1 ≤ a ∨ d = 0 ∨ 2 ≤ b` is preserved and rules out the bad
`a = 0 ∧ d ≥ 1 ∧ b < 2` state where R4 would fire prematurely. -/
theorem phaseD : ∀ N a b c d, a + 3 * d = N → (1 ≤ a ∨ d = 0 ∨ 2 ≤ b) →
    (a, b, c, d, 0) [fm]⊢* (0, 3 * a + b + 4 * d, c + 2 * d, 0, 0) := by
  intro N
  induction' N using Nat.strongRecOn with N ih
  intro a b c d hN hPd
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [show 3 * a + b + 4 * 0 = 3 * a + b from by ring, show c + 2 * 0 = c from by ring]
    exact drainA a b c
  · obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    rcases Nat.lt_or_ge b 2 with hb | hb
    · have ha : 1 ≤ a := by
        rcases hPd with h | h | h
        · exact h
        · omega
        · omega
      obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      rcases b with _ | _ | b
      · step fm
        rw [show 3 * (a + 1) + 0 + 4 * (d + 1) = 3 * a + 3 + 4 * (d + 1) from by ring]
        exact ih (a + 3 * (d + 1)) (by omega) a 3 c (d + 1) rfl (Or.inr (Or.inr (by omega)))
      · step fm
        rw [show 3 * (a + 1) + 1 + 4 * (d + 1) = 3 * a + 4 + 4 * (d + 1) from by ring]
        exact ih (a + 3 * (d + 1)) (by omega) a 4 c (d + 1) rfl (Or.inr (Or.inr (by omega)))
      · exact absurd hb (by omega)
    · obtain ⟨b, rfl⟩ : ∃ b', b = b' + 2 := ⟨b - 2, by omega⟩
      step fm
      rw [show 3 * a + (b + 2) + 4 * (d + 1) = 3 * (a + 2) + b + 4 * d from by ring,
          show c + 2 * (d + 1) = (c + 2) + 2 * d from by ring]
      exact ih (a + 2 + 3 * d) (by omega) (a + 2) b (c + 2) d rfl (Or.inl (by omega))

/-- The canonical macro-step. -/
theorem cycle : ∀ p : ℕ × ℕ, (Cf p) [fm]⊢⁺ Cf (nxt p) := by
  intro ⟨h, s⟩
  simp only [Cf, nxt]
  obtain ⟨t, rfl | rfl⟩ := Nat.even_or_odd' s
  · -- s = 2 * t
    apply stepStar_stepPlus_stepPlus (phaseA (h + 2 * t + 4) (2 * h + 2 * t + 8) 0)
    rw [Nat.zero_add]
    rw [show 2 * h + 2 * t + 8 = (2 * h + 2 * t + 7) + 1 from by ring]
    apply step_stepStar_stepPlus
      (show (0, (2 * h + 2 * t + 7) + 1, 0, 0, h + 2 * t + 4) [fm]⊢
        (0, 2 * h + 2 * t + 7, 0, 1, h + 2 * t + 4) by unfold fm; rfl)
    rw [show 2 * h + 2 * t + 7 = 1 + 2 * (h + t + 3) from by ring,
        show h + 2 * t + 4 = (t + 1) + (h + t + 3) from by ring]
    apply stepStar_trans (roundchain (h + t + 3) 0 1 0 (t + 1))
    rw [Nat.zero_add, Nat.zero_add,
        show 2 * (h + t + 3) = 2 * h + 2 * t + 6 from by ring,
        show h + t + 3 = (h + 2) + (t + 1) from by ring]
    apply stepStar_trans (drainE1 (t + 1) (h + 2) (2 * h + 2 * t + 6) 1)
    rw [show 1 + (t + 1) = t + 2 from by ring]
    rw [show 2 * (h + 1) + (h + 2 * (2 * t) + 5) + 8 = 3 * (h + 2) + 1 + 4 * (t + 2) from by ring,
        show (h + 1) + (h + 2 * (2 * t) + 5) + 4 = (2 * h + 2 * t + 6) + 2 * (t + 2) from by ring]
    exact phaseD ((h + 2) + 3 * (t + 2)) (h + 2) 1 (2 * h + 2 * t + 6) (t + 2) rfl (Or.inl (by omega))
  · -- s = 2 * t + 1
    apply stepStar_stepPlus_stepPlus (phaseA (h + 2 * t + 5) (2 * h + 2 * t + 9) 0)
    rw [Nat.zero_add]
    rw [show 2 * h + 2 * t + 9 = (2 * h + 2 * t + 8) + 1 from by ring]
    apply step_stepStar_stepPlus
      (show (0, (2 * h + 2 * t + 8) + 1, 0, 0, h + 2 * t + 5) [fm]⊢
        (0, 2 * h + 2 * t + 8, 0, 1, h + 2 * t + 5) by unfold fm; rfl)
    rw [show 2 * h + 2 * t + 8 = 0 + 2 * (h + t + 4) from by ring,
        show h + 2 * t + 5 = (t + 1) + (h + t + 4) from by ring]
    apply stepStar_trans (roundchain (h + t + 4) 0 0 0 (t + 1))
    rw [Nat.zero_add, Nat.zero_add,
        show 2 * (h + t + 4) = 2 * h + 2 * t + 8 from by ring,
        show h + t + 4 = (h + 3) + (t + 1) from by ring]
    apply stepStar_trans (drainE0 (t + 1) (h + 3) (2 * h + 2 * t + 8) 1)
    rw [show 1 + (t + 1) = t + 2 from by ring]
    rw [show 2 * (h + 1) + (h + 2 * (2 * t + 1) + 5) + 8 = 3 * (h + 3) + 0 + 4 * (t + 2) from by ring,
        show (h + 1) + (h + 2 * (2 * t + 1) + 5) + 4 = (2 * h + 2 * t + 8) + 2 * (t + 2) from by ring]
    exact phaseD ((h + 3) + 3 * (t + 2)) (h + 3) 0 (2 * h + 2 * t + 8) (t + 2) rfl (Or.inl (by omega))

theorem nonhalt : ¬halts fm c₀ := by
  refine stepStar_not_halts_not_halts (c₂ := Cf (1, 1)) ?_ ?_
  · unfold c₀; execute fm 17
  · exact progress_nonhalt_simple Cf (1, 1) (fun p => ⟨nxt p, cycle p⟩)

end Sz23_694_unofficial_130
