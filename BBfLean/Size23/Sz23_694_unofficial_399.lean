import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #399: [5/6, 484/245, 343/2, 3/11, 5/7]

Vector representation:
```
-1 -1  1  0  0
 2  0 -1 -2  2
-1  0  0  3  0
 0  1  0  0 -1
 0  0  1 -1  0
```

This Fractran program doesn't halt.

The orbit settles into the canonical family `(0, 0, 0, d, e)` with the clean
deterministic recurrence `e ↦ 2*e+2` and gap `d - e ↦ (d - e) + 1`; the size
register `e` grows exponentially. The map is a single-regime affine odometer (no
parity or residue split), so the machine is a plain exponential non-halter, not a
Cryptid. Each cycle decomposes into: draining `e` into `b` (R4), one R5 to seed
`c`, a doubling phase of `R2,R1,R1` rounds that turns `b` into `c` while doubling
`e`, and a final `R2/R3` drain of `c` governed by the conserved quantity `e + 2*c`
(fixing the next `e`) together with the step count `#R3 = a + 2*c` (fixing the
next `d`), ending on the next canonical state.

Author: Claude (Opus 4.8)
Tokens used: 92101
-/

namespace Sz23_694_unofficial_399

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c+1, d+2, e⟩ => some ⟨a+2, b, c, d, e+2⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+3, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+1, d, e⟩
  | _ => none

/-- Canonical family, parameterized by `(f, j)`: size `e = 2*f + 2`, `d = 2*f + j + 6`. -/
def Cf : ℕ × ℕ → Q := fun p => (0, 0, 0, 2 * p.1 + p.2 + 6, 2 * p.1 + 2)

/-- Next index in the family: `e ↦ 2*e+2` (so `f ↦ 2*f+2`), gap `↦ gap+1` (so `j ↦ j+1`). -/
def nxt : ℕ × ℕ → ℕ × ℕ := fun p => (2 * p.1 + 2, p.2 + 1)

/-- Phase 1: drain `e` into `b` via R4 (with `a = c = 0`). -/
theorem phaseR4 : ∀ e b D, (0, b, 0, D, e) [fm]⊢* (0, b + e, 0, D, 0) := by
  intro e
  induction' e with e ih <;> intro b D
  · rw [show b + 0 = b from by ring]; exists 0
  · step fm
    rw [show b + (e + 1) = (b + 1) + e from by ring]
    exact ih (b + 1) D

/-- Doubling rounds: each round is `R2, R1, R1`, moving `b` into `c` while doubling `e`. -/
theorem roundchain : ∀ k b c d e,
    (0, b + 2 * k, c + 1, d + 2 * k, e) [fm]⊢* (0, b, c + 1 + k, d, e + 2 * k) := by
  intro k
  induction' k with k ih <;> intro b c d e
  · rw [show b + 2 * 0 = b from by ring, show c + 1 + 0 = c + 1 from by ring,
        show d + 2 * 0 = d from by ring, show e + 2 * 0 = e from by ring]
    exists 0
  · rw [show b + 2 * (k + 1) = (b + 2 * k) + 2 from by ring,
        show d + 2 * (k + 1) = (d + 2 * k) + 2 from by ring,
        show c + 1 + (k + 1) = (c + 1) + 1 + k from by ring,
        show e + 2 * (k + 1) = (e + 2) + 2 * k from by ring]
    step fm
    step fm
    step fm
    exact ih b (c + 1) d (e + 2)

/-- Pure R3 drain of `a` into `d` (with `b = c = 0`). -/
theorem drainA : ∀ a d e, (a, 0, 0, d, e) [fm]⊢* (0, 0, 0, d + 3 * a, e) := by
  intro a
  induction' a with a ih <;> intro d e
  · rw [show d + 3 * 0 = d from by ring]; exists 0
  · step fm
    rw [show d + 3 * (a + 1) = (d + 3) + 3 * a from by ring]
    exact ih (d + 3) e

/-- Final drain: interleaved R2/R3 emptying `c`, ending on a canonical state. Strong
induction on `a + 3*c`. The invariant `1 ≤ a ∨ 2 ≤ d ∨ c = 0` is preserved and rules
out the bad `a = 0 ∧ c ≥ 1 ∧ d < 2` state where R4 would fire prematurely. -/
theorem phaseC : ∀ N a c d e, a + 3 * c = N → (1 ≤ a ∨ 2 ≤ d ∨ c = 0) →
    (a, 0, c, d, e) [fm]⊢* (0, 0, 0, d + 3 * a + 4 * c, e + 2 * c) := by
  intro N
  induction' N using Nat.strongRecOn with N ih
  intro a c d e hN hInv
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · rw [show d + 3 * a + 4 * 0 = d + 3 * a from by ring, show e + 2 * 0 = e from by ring]
    exact drainA a d e
  · obtain ⟨c, rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    rcases Nat.lt_or_ge d 2 with hd | hd
    · have ha : 1 ≤ a := by
        rcases hInv with h | h | h
        · exact h
        · omega
        · omega
      obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      rcases d with _ | _ | d
      · step fm
        rw [show (0 : ℕ) + 3 * (a + 1) + 4 * (c + 1) = 3 + 3 * a + 4 * (c + 1) from by ring]
        exact ih (a + 3 * (c + 1)) (by omega) a (c + 1) 3 e rfl (Or.inr (Or.inl (by omega)))
      · step fm
        rw [show (1 : ℕ) + 3 * (a + 1) + 4 * (c + 1) = 4 + 3 * a + 4 * (c + 1) from by ring]
        exact ih (a + 3 * (c + 1)) (by omega) a (c + 1) 4 e rfl (Or.inr (Or.inl (by omega)))
      · exact absurd hd (by omega)
    · obtain ⟨d, rfl⟩ : ∃ d', d = d' + 2 := ⟨d - 2, by omega⟩
      step fm
      rw [show (d + 2) + 3 * a + 4 * (c + 1) = d + 3 * (a + 2) + 4 * c from by ring,
          show e + 2 * (c + 1) = (e + 2) + 2 * c from by ring]
      exact ih ((a + 2) + 3 * c) (by omega) (a + 2) c d (e + 2) rfl (Or.inl (by omega))

/-- The canonical macro-step. -/
theorem cycle : ∀ p : ℕ × ℕ, (Cf p) [fm]⊢⁺ Cf (nxt p) := by
  intro ⟨f, j⟩
  simp only [Cf, nxt]
  apply stepStar_stepPlus_stepPlus (phaseR4 (2 * f + 2) 0 (2 * f + j + 6))
  rw [Nat.zero_add]
  rw [show 2 * f + j + 6 = (2 * f + j + 5) + 1 from by ring]
  apply step_stepStar_stepPlus
    (show (0, 2 * f + 2, 0, (2 * f + j + 5) + 1, 0) [fm]⊢
      (0, 2 * f + 2, 1, 2 * f + j + 5, 0) by unfold fm; rfl)
  rw [show 2 * f + 2 = 0 + 2 * (f + 1) from by ring,
      show (1 : ℕ) = 0 + 1 from by ring,
      show 2 * f + j + 5 = (j + 3) + 2 * (f + 1) from by ring]
  apply stepStar_trans (roundchain (f + 1) 0 0 (j + 3) 0)
  rw [Nat.zero_add, Nat.zero_add,
      show 1 + (f + 1) = f + 2 from by ring,
      show 2 * (2 * (f + 1)) + (j + 1) + 6 = (j + 3) + 3 * 0 + 4 * (f + 2) from by ring,
      show 2 * (2 * (f + 1)) + 2 = (2 * (f + 1)) + 2 * (f + 2) from by ring]
  exact phaseC (3 * (f + 2)) 0 (f + 2) (j + 3) (2 * (f + 1)) (by ring)
    (Or.inr (Or.inl (by omega)))

theorem nonhalt : ¬halts fm c₀ := by
  refine stepStar_not_halts_not_halts (c₂ := Cf (0, 0)) ?_ ?_
  · unfold c₀; execute fm 5
  · exact progress_nonhalt_simple Cf (0, 0) (fun p => ⟨nxt p, cycle p⟩)

end Sz23_694_unofficial_399
