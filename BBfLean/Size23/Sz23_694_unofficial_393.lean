import BBfLean.FM
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# sz23_694_unofficial #393: [5/6, 4/35, 539/2, 3/7, 98/33]

Vector representation:
```
-1 -1  1  0  0
 2  0 -1 -1  0
-1  0  0  2  1
 0  1  0 -1  0
 1 -1  0  2 -1
```

This Fractran program doesn't halt.

## Orbit structure

The reachable orbit runs through the canonical family `(0, 0, 0, d, e)` with
`d ≡ 2 (mod 3)` and `e ≥ ⌊d/6⌋ + 1`. Sampling only `(d, e)` naively makes the induced
map look Collatz-like (both `d` and `e` grow by a factor `≈ 3/2` with irregular
rounding). Widening to `d mod 6` reveals a clean base-6 odometer. Each macro first
pours `d` into `b` (rule `R4`), then repeatedly removes six units of `b` per
"super-round" (`R5,R1,R2,R1,R1,R2,R1,R1`, producing three units of `c` and consuming
one unit of `e`), and finally drains the accumulated `c`/`a` back into `d` and `e`
through the interleaved `R3,R2,R2` chain. Writing `d = 6m + s` with `s ∈ {2, 5}` the
counter of rounds is exactly `m + 1`, giving the affine advance
`(d, e) ↦ (d + 3(m+1), d + e - (m+1))`. This preserves `d ≡ 2 (mod 3)` (so `d` is never
a multiple of `6`, which would stall the drain and halt) and keeps `e ≥ ⌊d/6⌋ + 1`, so
`d` strictly grows forever and the machine never halts.

Author: Claude
Tokens used: 190881
-/

namespace Sz23_694_unofficial_393

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+2, e+1⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a, b+1, c, d, e+1⟩ => some ⟨a+1, b, c, d+2, e⟩
  | _ => none

/-- Phase 1 (`R4` repeated): with `a = c = 0`, pour `d` into `b`. -/
theorem phase1 (d : ℕ) : ∀ b e, (⟨0, b, 0, d, e⟩ : Q) [fm]⊢* ⟨0, b + d, 0, 0, e⟩ := by
  induction d with
  | zero => intro b e; simp only [Nat.add_zero]; finish
  | succ d ih =>
    intro b e
    step fm
    apply stepStar_trans (ih (b + 1) e)
    rw [show b + 1 + d = b + (d + 1) from by ring]
    finish

/-- One super-round (`R5,R1,R2,R1,R1,R2,R1,R1`): removes six units of `b`, adds three
units of `c`, and consumes one unit of `e`. -/
theorem round (b C f : ℕ) : (⟨0, b + 6, C, 0, f + 1⟩ : Q) [fm]⊢* ⟨0, b, C + 3, 0, f⟩ := by
  rw [show b + 6 = b + 1 + 1 + 1 + 1 + 1 + 1 from by ring]
  step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm
  finish

/-- Phase 2: `m` super-rounds drain `b` down to its residue while building `c`. -/
theorem rounds (m : ℕ) : ∀ b C f,
    (⟨0, 6 * m + b, C, 0, m + f⟩ : Q) [fm]⊢* ⟨0, b, 3 * m + C, 0, f⟩ := by
  induction m with
  | zero => intro b C f; simp only [Nat.mul_zero, Nat.zero_add]; finish
  | succ m ih =>
    intro b C f
    rw [show 6 * (m + 1) + b = (6 * m + b) + 6 from by ring,
      show (m + 1) + f = (m + f) + 1 from by ring]
    apply stepStar_trans (round (6 * m + b) C (m + f))
    rw [show 3 * (m + 1) + C = 3 * m + (C + 3) from by ring]
    exact ih b (C + 3) f

/-- `a`-drain (`R3` repeated): with `b = c = 0`, all of `a` moves into `d` and `e`. -/
theorem drainA (a : ℕ) : ∀ D e, (⟨a, 0, 0, D, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, 2 * a + D, e + a⟩ := by
  induction a with
  | zero => intro D e; simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero]; finish
  | succ a ih =>
    intro D e
    step fm
    apply stepStar_trans (ih (D + 2) (e + 1))
    rw [show 2 * (a + 1) + D = 2 * a + (D + 2) from by ring,
      show e + (a + 1) = (e + 1) + a from by ring]
    finish

/-- Single `R2` step, valid even when the leading register may be zero. -/
theorem r2step (a c d e : ℕ) : (⟨a, 0, c + 1, d + 1, e⟩ : Q) [fm]⊢ ⟨a + 2, 0, c, d, e⟩ := by
  rcases a with _ | a <;> rfl

/-- General drain (`R3,R2,R2` chain then `a`-drain): `(a+1,0,C,D,e)` collapses to a
canonical state. -/
theorem drainG (C : ℕ) : ∀ a D e,
    (⟨a + 1, 0, C, D, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, 2 * a + 2 + 3 * C + D, e + a + 1 + 2 * C⟩ := by
  induction C with
  | zero =>
    intro a D e
    have h := drainA (a + 1) D e
    rw [show 2 * a + 2 + 3 * 0 + D = 2 * (a + 1) + D from by ring,
      show e + a + 1 + 2 * 0 = e + (a + 1) from by ring]
    exact h
  | succ C ih =>
    intro a D e
    rcases D with _ | D
    · step fm
      apply stepStar_trans (step_stepStar (r2step a C 1 (e + 1)))
      rw [show 2 * a + 2 + 3 * (C + 1) + 0 = 2 * (a + 1) + 2 + 3 * C + 1 from by ring,
        show e + a + 1 + 2 * (C + 1) = (e + 1) + (a + 1) + 1 + 2 * C from by ring]
      exact ih (a + 1) 1 (e + 1)
    · step fm
      rw [show 2 * a + 2 + 3 * (C + 1) + (D + 1) = 2 * (a + 2) + 2 + 3 * C + D from by ring,
        show e + a + 1 + 2 * (C + 1) = e + (a + 2) + 1 + 2 * C from by ring]
      exact ih (a + 2) D e

/-- `R5` step (valid with `c` symbolic and `d = 0`). -/
theorem R5g (b c e : ℕ) : (⟨0, b + 1, c, 0, e + 1⟩ : Q) [fm]⊢ ⟨1, b, c, 2, e⟩ := by
  rcases c with _ | c <;> rfl

/-- `R1` step (valid with `c`, `d` symbolic). -/
theorem R1g (a b c d e : ℕ) : (⟨a + 1, b + 1, c, d, e⟩ : Q) [fm]⊢ ⟨a, b, c + 1, d, e⟩ := by
  rcases c with _ | c <;> rcases d with _ | d <;> rfl

/-- `R2` step (valid with `c` symbolic and leading register `0`). -/
theorem R2g (b c d e : ℕ) : (⟨0, b, c + 1, d + 1, e⟩ : Q) [fm]⊢ ⟨2, b, c, d, e⟩ := by
  rcases b with _ | b <;> rfl

/-- Canonical advance for `d = 6m + 2`. -/
theorem macro_s2 (m g : ℕ) :
    (⟨0, 0, 0, 6 * m + 2, m + 1 + g⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 9 * m + 5, 6 * m + 2 + g⟩ := by
  have p1 := phase1 (6 * m + 2) 0 (m + 1 + g)
  rw [show (0 : ℕ) + (6 * m + 2) = 6 * m + 2 from by ring] at p1
  have p2 := rounds m 2 0 (g + 1)
  rw [show 3 * m + 0 = 3 * m from by ring, show m + (g + 1) = m + 1 + g from by ring] at p2
  apply stepStar_stepPlus_stepPlus (stepStar_trans p1 p2)
  apply step_stepStar_stepPlus (R5g 1 (3 * m) g)
  apply stepStar_trans (step_stepStar (R1g 0 0 (3 * m) 2 g))
  apply stepStar_trans (step_stepStar (R2g 0 (3 * m) 1 g))
  rw [show (9 * m + 5 : ℕ) = 2 * 1 + 2 + 3 * (3 * m) + 1 from by ring,
    show (6 * m + 2 + g : ℕ) = g + 1 + 1 + 2 * (3 * m) from by ring]
  exact drainG (3 * m) 1 1 g

/-- Canonical advance for `d = 6m + 5`. -/
theorem macro_s5 (m g : ℕ) :
    (⟨0, 0, 0, 6 * m + 5, m + 1 + g⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 9 * m + 8, 6 * m + 5 + g⟩ := by
  have p1 := phase1 (6 * m + 5) 0 (m + 1 + g)
  rw [show (0 : ℕ) + (6 * m + 5) = 6 * m + 5 from by ring] at p1
  have p2 := rounds m 5 0 (g + 1)
  rw [show 3 * m + 0 = 3 * m from by ring, show m + (g + 1) = m + 1 + g from by ring] at p2
  apply stepStar_stepPlus_stepPlus (stepStar_trans p1 p2)
  apply step_stepStar_stepPlus (R5g 4 (3 * m) g)
  apply stepStar_trans (step_stepStar (R1g 0 3 (3 * m) 2 g))
  apply stepStar_trans (step_stepStar (R2g 3 (3 * m) 1 g))
  apply stepStar_trans (step_stepStar (R1g 1 2 (3 * m) 1 g))
  apply stepStar_trans (step_stepStar (R1g 0 1 (3 * m + 1) 1 g))
  apply stepStar_trans (step_stepStar (R2g 1 (3 * m + 1) 0 g))
  apply stepStar_trans (step_stepStar (R1g 1 0 (3 * m + 1) 0 g))
  rw [show (9 * m + 8 : ℕ) = 2 * 0 + 2 + 3 * (3 * m + 2) + 0 from by ring,
    show (6 * m + 5 + g : ℕ) = g + 0 + 1 + 2 * (3 * m + 2) from by ring]
  exact drainG (3 * m + 2) 0 0 g

/-- Every canonical state advances to another one in the same family. -/
theorem advance (d e : ℕ) (hm : d % 3 = 2) (he : e ≥ d / 6 + 1) :
    ∃ d' e', d' % 3 = 2 ∧ e' ≥ d' / 6 + 1 ∧ (⟨0, 0, 0, d, e⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, d', e'⟩ := by
  obtain ⟨k, j, hj, rfl⟩ : ∃ k j, j < 6 ∧ d = 6 * k + j :=
    ⟨d / 6, d % 6, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod d 6).symm⟩
  interval_cases j
  · exfalso; omega
  · exfalso; omega
  · obtain ⟨g, rfl⟩ : ∃ g, e = k + 1 + g := ⟨e - (k + 1), by omega⟩
    exact ⟨9 * k + 5, 6 * k + 2 + g, by omega, by omega, macro_s2 k g⟩
  · exfalso; omega
  · exfalso; omega
  · obtain ⟨g, rfl⟩ : ∃ g, e = k + 1 + g := ⟨e - (k + 1), by omega⟩
    exact ⟨9 * k + 8, 6 * k + 5 + g, by omega, by omega, macro_s5 k g⟩

/-- Opening: `c₀` reaches the first canonical state `(0,0,0,2,1)`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 0, 2, 1⟩ : Q) := by execute fm 1

/-- The machine does not halt. -/
theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts bootstrap
  apply progress_nonhalt (fun q => ∃ d e, d % 3 = 2 ∧ e ≥ d / 6 + 1 ∧ q = (⟨0, 0, 0, d, e⟩ : Q))
  · rintro q ⟨d, e, hm, he, rfl⟩
    obtain ⟨d', e', hm', he', htr⟩ := advance d e hm he
    exact ⟨⟨0, 0, 0, d', e'⟩, ⟨d', e', hm', he', rfl⟩, htr⟩
  · exact ⟨2, 1, by norm_num, by norm_num, rfl⟩

end Sz23_694_unofficial_393
