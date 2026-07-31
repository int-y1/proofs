import BBfLean.FM
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# sz23_694_unofficial #93: [1/6, 275/21, 9/11, 4/5, 1617/2]

Vector representation:
```
-1 -1  0  0  0
 0 -1  2 -1  1
 0  2  0  0 -1
 2  0 -1  0  0
-1  1  0  2  1
```

This Fractran program doesn't halt.

## Orbit structure

The reachable orbit passes through the canonical family `(a, 0, 0, 0, 0)` with
`a` odd. Starting from `a = 1` the orbit is `1, 3, 5, 9, 15, 23, 35, 53, 81, …`,
growing by a factor `≈ 3/2` per macro-step. A generic canonical state `(a,0,0,0,0)`
halts iff `a ≡ 0 (mod 4)`; every odd `a` advances to another odd value, so the
odd family is closed and never halts. The macro map splits on `a mod 4`:

* `(4j+1, 0,0,0,0) ⊢⁺ (6j+3, 0,0,0,0)`
* `(4j+3, 0,0,0,0) ⊢⁺ (6j+5, 0,0,0,0)`

Each macro-step decomposes into: a *top drain* moving `a` into `d` in blocks of
`(a-4, d+2)`; a short *residual* phase seeding `c`; a *super-round* `R3,R2,R2`
chain that drains `d` into `c`; an *e-drain* tail; a `b`/`c` *reduce* phase; and a
final `R4` *escalator* refilling `a`.

Author: Claude Opus 4.8
Tokens used: 130076
-/

namespace Sz23_694_unofficial_93

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d+1, e⟩ => some ⟨a, b, c+2, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d+2, e+1⟩
  | _ => none

/-- Top drain: each `R5,R1,R3,R1,R1` block moves `(a-4, d+2)`. -/
theorem topdrain : ∀ k r d, (⟨r + 4 * k, 0, 0, d, 0⟩ : Q) [fm]⊢* ⟨r, 0, 0, d + 2 * k, 0⟩ := by
  intro k
  induction k with
  | zero => intro r d; rw [show r + 4 * 0 = r from by ring, show d + 2 * 0 = d from by ring]; finish
  | succ k ih =>
    intro r d
    rw [show r + 4 * (k + 1) = (r + 4 * k) + 4 from by ring]
    step fm; step fm; step fm; step fm; step fm
    apply stepStar_trans (ih r (d + 2))
    rw [show d + 2 * (k + 1) = (d + 2) + 2 * k from by ring]; finish

/-- Super-round `R3,R2,R2`: each round moves `(c+4, d-2, e+1)`. -/
theorem superRound : ∀ k c e, (⟨0, 0, c, 2 * k + 1, e + 1⟩ : Q) [fm]⊢* ⟨0, 0, c + 4 * k, 1, k + e + 1⟩ := by
  intro k
  induction k with
  | zero =>
    intro c e
    rw [show 2 * 0 + 1 = 1 from by ring, show c + 4 * 0 = c from by ring,
      show 0 + e + 1 = e + 1 from by ring]; finish
  | succ k ih =>
    intro c e
    rw [show 2 * (k + 1) + 1 = 2 * k + 3 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (c + 4) (e + 1))
    rw [show c + 4 * (k + 1) = (c + 4) + 4 * k from by ring,
      show (k + 1) + e + 1 = k + (e + 1) + 1 from by ring]; finish

/-- `e`-drain (`R3` repeated): every unit of `e` adds two to `b`. -/
theorem edrain : ∀ e b c, (⟨0, b, c, 0, e⟩ : Q) [fm]⊢* ⟨0, b + 2 * e, c, 0, 0⟩ := by
  intro e
  induction e with
  | zero => intro b c; rw [show b + 2 * 0 = b from by ring]; finish
  | succ e ih =>
    intro b c
    step fm
    apply stepStar_trans (ih (b + 2) c)
    rw [show b + 2 * (e + 1) = (b + 2) + 2 * e from by ring]; finish

/-- Tail of the super-round: finish the last `d`-unit and drain `e` into `b`. -/
theorem tail : ∀ f c, (⟨0, 0, c, 1, f + 1⟩ : Q) [fm]⊢* ⟨0, 2 * f + 3, c + 2, 0, 0⟩ := by
  intro f c
  step fm; step fm
  apply stepStar_trans (edrain (f + 1) 1 (c + 2))
  rw [show 2 * f + 3 = 1 + 2 * (f + 1) from by ring]; finish

/-- `b`/`c` reduce (`R4,R1,R1`): each round spends one `c` to remove two `b`. -/
theorem cdrainB : ∀ k c, (⟨0, 2 * k + 1, c + k, 0, 0⟩ : Q) [fm]⊢* ⟨0, 1, c, 0, 0⟩ := by
  intro k
  induction k with
  | zero => intro c; rw [show 2 * 0 + 1 = 1 from by ring, show c + 0 = c from by ring]; finish
  | succ k ih =>
    intro c
    rw [show 2 * (k + 1) + 1 = 2 * k + 3 from by ring, show c + (k + 1) = (c + k) + 1 from by ring]
    step fm; step fm; step fm
    exact ih c

/-- `R4` escalator: all of `c` is moved into `a`. -/
theorem cpure : ∀ c a, (⟨a, 0, c, 0, 0⟩ : Q) [fm]⊢* ⟨a + 2 * c, 0, 0, 0, 0⟩ := by
  intro c
  induction c with
  | zero => intro a; rw [show a + 2 * 0 = a from by ring]; finish
  | succ c ih =>
    intro a
    step fm
    apply stepStar_trans (ih (a + 2))
    rw [show a + 2 * (c + 1) = (a + 2) + 2 * c from by ring]; finish

/-- Final reduce: `(0,1,c+1,0,0)` escalates to `(2c+1,0,0,0,0)`. -/
theorem phase4final : ∀ c, (⟨0, 1, c + 1, 0, 0⟩ : Q) [fm]⊢* ⟨2 * c + 1, 0, 0, 0, 0⟩ := by
  intro c
  step fm; step fm
  apply stepStar_trans (cpure c 1)
  rw [show 2 * c + 1 = 1 + 2 * c from by ring]; finish

/-- Macro-step for `a ≡ 1 (mod 4)`: `(4j+1) ↦ (6j+3)`. -/
theorem macroM1 (j : ℕ) : (⟨4 * j + 1, 0, 0, 0, 0⟩ : Q) [fm]⊢⁺ ⟨6 * j + 3, 0, 0, 0, 0⟩ := by
  rw [show 4 * j + 1 = 1 + 4 * j from by ring]
  apply stepStar_stepPlus_stepPlus (topdrain j 1 0)
  rw [show 0 + 2 * j = 2 * j from by ring]
  step fm; step fm
  apply stepStar_trans (superRound j 2 1)
  apply stepStar_trans (tail (j + 1) (2 + 4 * j))
  rw [show 2 * (j + 1) + 3 = 2 * (j + 2) + 1 from by ring,
    show (2 + 4 * j) + 2 = (3 * j + 2) + (j + 2) from by ring]
  apply stepStar_trans (cdrainB (j + 2) (3 * j + 2))
  rw [show 3 * j + 2 = (3 * j + 1) + 1 from by ring]
  apply stepStar_trans (phase4final (3 * j + 1))
  rw [show 6 * j + 3 = 2 * (3 * j + 1) + 1 from by ring]; finish

/-- Macro-step for `a ≡ 3 (mod 4)`: `(4j+3) ↦ (6j+5)`. -/
theorem macroM2 (j : ℕ) : (⟨4 * j + 3, 0, 0, 0, 0⟩ : Q) [fm]⊢⁺ ⟨6 * j + 5, 0, 0, 0, 0⟩ := by
  rw [show 4 * j + 3 = 3 + 4 * j from by ring]
  apply stepStar_stepPlus_stepPlus (topdrain j 3 0)
  rw [show 0 + 2 * j = 2 * j from by ring]
  step fm; step fm; step fm; step fm; step fm
  apply stepStar_trans (superRound j 2 0)
  apply stepStar_trans (tail j (2 + 4 * j))
  rw [show 2 * j + 3 = 2 * (j + 1) + 1 from by ring,
    show (2 + 4 * j) + 2 = (3 * j + 3) + (j + 1) from by ring]
  apply stepStar_trans (cdrainB (j + 1) (3 * j + 3))
  rw [show 3 * j + 3 = (3 * j + 2) + 1 from by ring]
  apply stepStar_trans (phase4final (3 * j + 2))
  rw [show 6 * j + 5 = 2 * (3 * j + 2) + 1 from by ring]; finish

/-- Every odd canonical state advances to another odd canonical state. -/
theorem advanceOdd (a : ℕ) (ha : a % 2 = 1) :
    ∃ a', a' % 2 = 1 ∧ (⟨a, 0, 0, 0, 0⟩ : Q) [fm]⊢⁺ ⟨a', 0, 0, 0, 0⟩ := by
  obtain ⟨k, j, hj, rfl⟩ : ∃ k j, j < 4 ∧ a = 4 * k + j :=
    ⟨a / 4, a % 4, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod a 4).symm⟩
  interval_cases j
  · exfalso; omega
  · exact ⟨6 * k + 3, by omega, macroM1 k⟩
  · exfalso; omega
  · exact ⟨6 * k + 5, by omega, macroM2 k⟩

/-- The machine does not halt. -/
theorem nonhalt : ¬halts fm c₀ := by
  apply progress_nonhalt (fun q => ∃ a, a % 2 = 1 ∧ q = (⟨a, 0, 0, 0, 0⟩ : Q))
  · rintro q ⟨a, ha, rfl⟩
    obtain ⟨a', ha', htr⟩ := advanceOdd a ha
    exact ⟨⟨a', 0, 0, 0, 0⟩, ⟨a', ha', rfl⟩, htr⟩
  · exact ⟨1, by norm_num, rfl⟩

end Sz23_694_unofficial_93
