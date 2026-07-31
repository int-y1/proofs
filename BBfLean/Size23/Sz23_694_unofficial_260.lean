import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #260: [28/15, 9/22, 25/2, 121/7, 6/5]

Vector representation:
```
 2 -1 -1  1  0
-1  2  0  0 -1
-1  0  2  0  0
 0  0  0 -1  2
 1  1 -1  0  0
```

This Fractran program doesn't halt.

## Orbit structure

The reachable orbit runs through the canonical family `(0, 0, c, 0, e)` with
registers `a`, `b`, `d` empty. Writing `c = 2·m + 2` and `e = m + g`, every
canonical state advances by a clean affine map:
`(m, g) ↦ (2 + 3·m + 2·g, m + 2·g)`, i.e. `c ↦ c + 4·e + 4` and `e ↦ 4·e + 2`.
Both `c` and `e` grow without bound, so the machine runs forever. The slack
invariant `g ≤ 3·m + 2` is preserved by the map and holds at the start.

Each macro-step decomposes into six phases:
* **Phase A** (`R5,R1`): opens the round, seeding `(3, 0, 2·m, 1, e)`.
* **Phase B** (`phaseB`, `R2,R1,R1` blocks): consumes all of `c` against `e`,
  building up `a` and `d`.
* **Phase C** (`phaseC`, `R2` repeated): drains the remaining `e` into `b`.
* **Phase D** (`phaseD`, `R3,R1,R1` blocks): drains `b`, refilling `a` and `d`.
* **Phase E** (`phaseE`, `R3` repeated): drains `a` into the fresh `c`.
* **Phase F** (`phaseF`, `R4` repeated): drains `d` into the fresh `e`.

Author: Claude Opus 4.8
Tokens used: 156494
-/

namespace Sz23_694_unofficial_260

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+2, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e+1⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+2, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c, d, e+2⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+1, b+1, c, d, e⟩
  | _ => none

/-- Phase B (`R2,R1,R1` blocks): consumes `2·k` of `c` against `k` of `e`,
adding `3·k` to `a` and `2·k` to `d`. -/
theorem phaseB : ∀ k a d e, (⟨a + 1, 0, 2 * k, d, e + k⟩ : Q) [fm]⊢* ⟨a + 1 + 3 * k, 0, 0, d + 2 * k, e⟩ := by
  intro k; induction k with
  | zero => intro a d e; simp only [Nat.mul_zero, Nat.add_zero]; finish
  | succ k ih =>
    intro a d e
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 from by ring,
        show e + (k + 1) = (e + k) + 1 from by ring]
    step fm; step fm; step fm
    rw [show a + 1 + 3 * (k + 1) = (a + 3) + 1 + 3 * k from by ring,
        show d + (2 * k + 1 + 1) = d + 2 + 2 * k from by ring]
    exact ih (a + 3) (d + 2) e

/-- Phase C (`R2` repeated): drains `k` units of `e` into `b`. -/
theorem phaseC : ∀ k a b d, (⟨a + k, b, 0, d, k⟩ : Q) [fm]⊢* ⟨a, b + 2 * k, 0, d, 0⟩ := by
  intro k; induction k with
  | zero => intro a b d; simp only [Nat.mul_zero, Nat.add_zero]; finish
  | succ k ih =>
    intro a b d
    rw [show a + (k + 1) = (a + k) + 1 from by ring]
    step fm
    rw [show b + 2 * (k + 1) = (b + 2) + 2 * k from by ring]
    exact ih a (b + 2) d

/-- Phase D (`R3,R1,R1` blocks): drains `2·k` of `b`, adding `3·k` to `a` and
`2·k` to `d`. -/
theorem phaseD : ∀ k a d, (⟨a + 1, 2 * k, 0, d, 0⟩ : Q) [fm]⊢* ⟨a + 1 + 3 * k, 0, 0, d + 2 * k, 0⟩ := by
  intro k; induction k with
  | zero => intro a d; simp only [Nat.mul_zero, Nat.add_zero]; finish
  | succ k ih =>
    intro a d
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 from by ring]
    step fm; step fm; step fm
    rw [show a + 1 + 3 * (k + 1) = (a + 3) + 1 + 3 * k from by ring,
        show d + (2 * k + 1 + 1) = d + 2 + 2 * k from by ring]
    exact ih (a + 3) (d + 2)

/-- Phase E (`R3` repeated): drains `k` of `a` into `c` as `2·k`. -/
theorem phaseE : ∀ k c d, (⟨k, 0, c, d, 0⟩ : Q) [fm]⊢* ⟨0, 0, c + 2 * k, d, 0⟩ := by
  intro k; induction k with
  | zero => intro c d; simp only [Nat.mul_zero, Nat.add_zero]; finish
  | succ k ih =>
    intro c d
    step fm
    rw [show c + 2 * (k + 1) = (c + 2) + 2 * k from by ring]
    exact ih (c + 2) d

/-- Phase F (`R4` repeated): drains `k` of `d` into `e` as `2·k`. -/
theorem phaseF : ∀ k c e, (⟨0, 0, c, k, e⟩ : Q) [fm]⊢* ⟨0, 0, c, 0, e + 2 * k⟩ := by
  intro k; induction k with
  | zero => intro c e; simp only [Nat.mul_zero, Nat.add_zero]; finish
  | succ k ih =>
    intro c e
    step fm
    rw [show e + 2 * (k + 1) = (e + 2) + 2 * k from by ring]
    exact ih c (e + 2)

/-- Canonical macro-step. -/
theorem macroStep (m g : ℕ) (hg : g ≤ 3 * m + 2) :
    (⟨0, 0, 2 * m + 2, 0, m + g⟩ : Q) [fm]⊢⁺ ⟨0, 0, 6 + 6 * m + 4 * g, 0, 2 + 4 * m + 4 * g⟩ := by
  obtain ⟨a2, ha2⟩ : ∃ a2, a2 + g = 3 + 3 * m := ⟨3 + 3 * m - g, by omega⟩
  obtain ⟨a3, ha3⟩ : ∃ a3, a3 + 1 = a2 := ⟨a2 - 1, by omega⟩
  -- Phase A: R5, R1.
  rw [show 2 * m + 2 = 2 * m + 1 + 1 from by ring]
  step fm
  step fm
  -- now at (3, 0, 2*m, 1, m+g); reorder e and run phase B.
  rw [show m + g = g + m from by ring]
  apply stepStar_trans (phaseB m 2 1 g)
  -- now at (2+1+3*m, 0, 0, 1+2*m, g).
  rw [show 2 + 1 + 3 * m = a2 + g from by omega]
  apply stepStar_trans (phaseC g a2 0 (1 + 2 * m))
  -- now at (a2, 0+2*g, 0, 1+2*m, 0).
  rw [show (0 : ℕ) + 2 * g = 2 * g from by ring, show a2 = a3 + 1 from by omega]
  apply stepStar_trans (phaseD g a3 (1 + 2 * m))
  -- now at (a3+1+3*g, 0, 0, 1+2*m+2*g, 0).
  rw [show a3 + 1 + 3 * g = 3 + 3 * m + 2 * g from by omega]
  apply stepStar_trans (phaseE (3 + 3 * m + 2 * g) 0 (1 + 2 * m + 2 * g))
  -- now at (0, 0, 0+2*(3+3*m+2*g), 1+2*m+2*g, 0).
  rw [show (0 : ℕ) + 2 * (3 + 3 * m + 2 * g) = 6 + 6 * m + 4 * g from by ring]
  apply stepStar_trans (phaseF (1 + 2 * m + 2 * g) (6 + 6 * m + 4 * g) 0)
  rw [show (0 : ℕ) + 2 * (1 + 2 * m + 2 * g) = 2 + 4 * m + 4 * g from by ring]
  finish

/-- Opening: `c₀` reaches the first canonical state `(0,0,2,0,0)`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 2, 0, 0⟩ : Q) := by
  execute fm 1

/-- The machine does not halt. -/
theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts bootstrap
  apply progress_nonhalt (fm := fm)
    (P := fun q => ∃ m g : ℕ, q = (⟨0, 0, 2 * m + 2, 0, m + g⟩ : Q) ∧ g ≤ 3 * m + 2)
  · rintro c ⟨m, g, rfl, hg⟩
    refine ⟨_, ⟨2 + 3 * m + 2 * g, m + 2 * g, rfl, by omega⟩, ?_⟩
    rw [show 2 * (2 + 3 * m + 2 * g) + 2 = 6 + 6 * m + 4 * g from by ring,
        show (2 + 3 * m + 2 * g) + (m + 2 * g) = 2 + 4 * m + 4 * g from by ring]
    exact macroStep m g hg
  · exact ⟨0, 0, by norm_num, by norm_num⟩

end Sz23_694_unofficial_260
