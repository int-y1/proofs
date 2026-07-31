import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #43: [1/1575, 20/21, 15/2, 49/5, 3/7]

Vector representation:
```
 0 -2 -2 -1
 2 -1  1 -1
-1  1  1  0
 0  0 -1  2
 0  1  0 -1
```

This Fractran program doesn't halt.

## Orbit structure

The reachable orbit runs through the canonical family `(0, 0, 0, d)` with `d` odd
and `d ≥ 3` (registers `a`, `b`, `c` empty). On this family the machine advances by
a clean affine map that depends only on `d mod 4`:

* `d ≡ 3 (mod 4)`, i.e. `d = 4k+3`, steps to `d' = 14k+7 = (7d-7)/2`;
* `d ≡ 1 (mod 4)`, i.e. `d = 4k+5`, steps to `d' = 14k+19 = (7d+3)/2`.

In both cases `d'` is again odd and `≥ 3`, and `d'/d → 7/2`, so the register `d`
grows without bound and the machine runs forever. (The single state `(0,0,0,1)`
does halt, but it is never reached: the orbit starts at `d = 7` and every advance
lands on `d ≥ 7`.)

## Proof structure

Each canonical macro-step `(0,0,0,d) ⊢⁺ (0,0,0,d')` decomposes into phases captured
by the reusable lemmas below: an opening `R5` and the `R2,R3` build-up (`phase2`),
draining `a` into `b,c` (`drainA`), the `R4,R1,R1` super-round that removes four
units of `b` per round (`bloop`), two short tails (`tail3`, and `tail1` for the
`d ≡ 1` case), and the final `R4` drain of `c` back into `d` (`cdrain`). `macro3`
and `macro1` assemble these for the two residue classes, `advance` dispatches on
`d mod 4`, and `progress_nonhalt` turns the covered transition table into `¬halts`.

Author: Claude Opus 4.8
Tokens used: 131918
-/

namespace Sz23_694_unofficial_43

def Q := ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+2, c+2, d+1⟩ => some ⟨a, b, c, d⟩
  | ⟨a, b+1, c, d+1⟩ => some ⟨a+2, b, c+1, d⟩
  | ⟨a+1, b, c, d⟩ => some ⟨a, b+1, c+1, d⟩
  | ⟨a, b, c+1, d⟩ => some ⟨a, b, c, d+2⟩
  | ⟨a, b, c, d+1⟩ => some ⟨a, b+1, c, d⟩
  | _ => none

/-- Build-up chain (`R2` then `R3` repeated): each round moves one unit of `d`
into `a` while adding two to `c`, keeping `b = 1`. -/
theorem chainA : ∀ n a c, (⟨a, 1, c, n + 1⟩ : Q) [fm]⊢* ⟨a + n, 1, c + 2 * n, 1⟩ := by
  intro n; induction n with
  | zero => intro a c; rw [show a + 0 = a from by ring, show c + 2 * 0 = c from by ring]; finish
  | succ n ih =>
    intro a c
    step fm; step fm
    apply stepStar_trans (ih (a + 1) (c + 2))
    rw [show a + 1 + n = a + (n + 1) from by ring, show c + 2 + 2 * n = c + 2 * (n + 1) from by ring]
    finish

/-- Opening macro: `R5` then the build-up chain, ending with `R2`. -/
theorem phase2 : ∀ m, (⟨0, 0, 0, m + 2⟩ : Q) [fm]⊢⁺ ⟨m + 2, 0, 2 * m + 1, 0⟩ := by
  intro m
  step fm
  apply stepStar_trans (chainA m 0 0)
  rw [show (0 : ℕ) + m = m from by ring, show (0 : ℕ) + 2 * m = 2 * m from by ring]
  step fm
  finish

/-- `a`-drain (`R3` repeated): with `d = 0`, all of `a` moves into `b` and `c`. -/
theorem drainA : ∀ n b c, (⟨n, b, c, 0⟩ : Q) [fm]⊢* ⟨0, b + n, c + n, 0⟩ := by
  intro n; induction n with
  | zero => intro b c; rw [show b + 0 = b from by ring, show c + 0 = c from by ring]; finish
  | succ n ih =>
    intro b c
    step fm
    apply stepStar_trans (ih (b + 1) (c + 1))
    rw [show b + 1 + n = b + (n + 1) from by ring, show c + 1 + n = c + (n + 1) from by ring]
    finish

/-- `b`-drain super-round (`R4,R1,R1`): each round removes four units of `b` and
five units of `c`. -/
theorem bloop : ∀ k b c, (⟨0, b + 4 * k, c + 5 * k, 0⟩ : Q) [fm]⊢* ⟨0, b, c, 0⟩ := by
  intro k; induction k with
  | zero => intro b c; rw [show b + 4 * 0 = b from by ring, show c + 5 * 0 = c from by ring]; finish
  | succ k ih =>
    intro b c
    rw [show b + 4 * (k + 1) = (b + 4 * k) + 4 from by ring,
      show c + 5 * (k + 1) = (c + 5 * k) + 5 from by ring]
    step fm; step fm; step fm
    exact ih b c

/-- Tail for the `d ≡ 3` case: `(0,3,c+3,0) ⊢⁺ (0,0,c,1)`. -/
theorem tail3 : ∀ c, (⟨0, 3, c + 3, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, c, 1⟩ := by
  intro c
  step fm; step fm; step fm; step fm; step fm; step fm; step fm
  finish

/-- Extra tail for the `d ≡ 1` case: `(0,1,c+1,0) ⊢⁺ (0,3,c+6,0)`. -/
theorem tail1 : ∀ c, (⟨0, 1, c + 1, 0⟩ : Q) [fm]⊢⁺ ⟨0, 3, c + 6, 0⟩ := by
  intro c
  step fm; step fm; step fm; step fm; step fm; step fm; step fm
  finish

/-- Final `c`-drain (`R4` repeated): with `a = b = 0`, all of `c` moves into `d`. -/
theorem cdrain : ∀ c e, (⟨0, 0, c, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, e + 2 * c⟩ := by
  intro c; induction c with
  | zero => intro e; rw [show e + 2 * 0 = e from by ring]; finish
  | succ c ih =>
    intro e
    step fm
    apply stepStar_trans (ih (e + 2))
    rw [show e + 2 + 2 * c = e + 2 * (c + 1) from by ring]; finish

/-- Canonical advance for `d ≡ 3 (mod 4)`: `d = 4k+3 ↦ 14k+7`. -/
theorem macro3 (k : ℕ) : (⟨0, 0, 0, 4 * k + 3⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 14 * k + 7⟩ := by
  rw [show (4 * k + 3 : ℕ) = (4 * k + 1) + 2 from by ring]
  apply stepPlus_stepStar_stepPlus (phase2 (4 * k + 1))
  apply stepStar_trans (drainA ((4 * k + 1) + 2) 0 (2 * (4 * k + 1) + 1))
  rw [show (0 : ℕ) + ((4 * k + 1) + 2) = 3 + 4 * k from by ring,
    show (2 * (4 * k + 1) + 1) + ((4 * k + 1) + 2) = (7 * k + 6) + 5 * k from by ring]
  apply stepStar_trans (bloop k 3 (7 * k + 6))
  rw [show (7 * k + 6 : ℕ) = (7 * k + 3) + 3 from by ring]
  apply stepStar_trans (stepPlus_stepStar (tail3 (7 * k + 3)))
  rw [show (14 * k + 7 : ℕ) = 1 + 2 * (7 * k + 3) from by ring]
  exact cdrain (7 * k + 3) 1

/-- Canonical advance for `d ≡ 1 (mod 4)` (with `d ≥ 5`): `d = 4k+5 ↦ 14k+19`. -/
theorem macro1 (k : ℕ) : (⟨0, 0, 0, 4 * k + 5⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 14 * k + 19⟩ := by
  rw [show (4 * k + 5 : ℕ) = (4 * k + 3) + 2 from by ring]
  apply stepPlus_stepStar_stepPlus (phase2 (4 * k + 3))
  apply stepStar_trans (drainA ((4 * k + 3) + 2) 0 (2 * (4 * k + 3) + 1))
  rw [show (0 : ℕ) + ((4 * k + 3) + 2) = 1 + 4 * (k + 1) from by ring,
    show (2 * (4 * k + 3) + 1) + ((4 * k + 3) + 2) = (7 * k + 7) + 5 * (k + 1) from by ring]
  apply stepStar_trans (bloop (k + 1) 1 (7 * k + 7))
  rw [show (7 * k + 7 : ℕ) = (7 * k + 6) + 1 from by ring]
  apply stepStar_trans (stepPlus_stepStar (tail1 (7 * k + 6)))
  rw [show (7 * k + 6) + 6 = (7 * k + 9) + 3 from by ring]
  apply stepStar_trans (stepPlus_stepStar (tail3 (7 * k + 9)))
  rw [show (14 * k + 19 : ℕ) = 1 + 2 * (7 * k + 9) from by ring]
  exact cdrain (7 * k + 9) 1

/-- Every canonical state `(0,0,0,d)` with `d ≥ 3` odd advances to another. -/
theorem advance (d : ℕ) (h3 : 3 ≤ d) (hodd : d % 2 = 1) :
    ∃ d', 3 ≤ d' ∧ d' % 2 = 1 ∧ (⟨0, 0, 0, d⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, d'⟩ := by
  rcases (by omega : d % 4 = 1 ∨ d % 4 = 3) with h | h
  · obtain ⟨k, rfl⟩ : ∃ k, d = 4 * k + 5 := ⟨(d - 5) / 4, by omega⟩
    exact ⟨14 * k + 19, by omega, by omega, macro1 k⟩
  · obtain ⟨k, rfl⟩ : ∃ k, d = 4 * k + 3 := ⟨(d - 3) / 4, by omega⟩
    exact ⟨14 * k + 7, by omega, by omega, macro3 k⟩

/-- Opening: `c₀` reaches the first canonical state `(0,0,0,7)`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 0, 7⟩ : Q) := by
  execute fm 18

/-- The machine does not halt. -/
theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts bootstrap
  apply progress_nonhalt (fun q => ∃ d, 3 ≤ d ∧ d % 2 = 1 ∧ q = (⟨0, 0, 0, d⟩ : Q))
  · rintro q ⟨d, h3, hodd, rfl⟩
    obtain ⟨d', h3', hodd', htr⟩ := advance d h3 hodd
    exact ⟨⟨0, 0, 0, d'⟩, ⟨d', h3', hodd', rfl⟩, htr⟩
  · exact ⟨7, by omega, by omega, rfl⟩

end Sz23_694_unofficial_43
