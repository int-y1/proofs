import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #540: [7/30, 9/35, 5324/3, 5/11, 3/2]

Vector representation:
```
-1 -1 -1  1  0
 0  2 -1 -1  0
 2 -1  0  0  3
 0  0  1  0 -1
-1  1  0  0  0
```

This Fractran program doesn't halt.

## Orbit structure

Writing states as `(a,b,c,d,e)`, after a 175-step bootstrap the orbit enters the
canonical family `(A, 0, 0, 0, E)` (only `a` and `e` nonzero), which multiplies the
size registers by roughly `5/3`. This machine has the same rule set as #533 but with
the `R2`/`R3` priority swapped, so the intermediate path differs while the net
canonical→canonical maps are identical. One macro round runs four phases: (1) an `R4`
chain moves all of `e` into `c`, giving `(A,0,E,0,0)`; (2) `R5,R1` open a drain and a
repeated `R2,R1,R1` super-round drains `c` into `d` (rate 3) while `a` is spent at
rate 2, followed by a short residue-dependent tail selected by `E mod 3`; (3,4) an
`R4,R2,R3,R3` growth block repeated `d` times converts `d` back into `a` (`+4`) and
`e` (`+5`), landing on the next canonical `(A',0,0,0,E')`. The key is that the drain
is a race between `a` (spent at rate 2) and `c=E` (spent at rate 3): once
`3A ≥ 2E + 7`, `c` always exhausts first, giving three clean affine macros. That
inequality (together with `E ≥ 10`) is preserved by every macro and both `A` and `E`
grow like `(5/3)ⁿ`, so the machine never reaches a dead state and runs forever.

Author: Claude
Tokens used: 60963
-/

namespace Sz23_694_unofficial_540

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c+1, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+2, b, c, d, e+3⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d, e⟩
  | _ => none

/-- Phase 1 (`R4` repeated): with `b = d = 0`, all of `e` moves into `c`. -/
theorem cchain : ∀ e a c, (⟨a, 0, c, 0, e⟩ : Q) [fm]⊢* ⟨a, 0, c + e, 0, 0⟩ := by
  intro e
  induction e with
  | zero => intro a c; simp only [Nat.add_zero]; finish
  | succ e ih =>
    intro a c
    step fm
    apply stepStar_trans (ih a (c + 1))
    rw [show (c + 1) + e = c + (e + 1) from by ring]
    finish

/-- One drain super-round (`R2,R1,R1`): removes `(3,2)` from `(c,a)`, adds `1` to `d`. -/
theorem dunit : ∀ a c d, (⟨a + 2, 0, c + 3, d + 1, 0⟩ : Q) [fm]⊢* ⟨a, 0, c, d + 2, 0⟩ := by
  intro a c d
  step fm; step fm; step fm; finish

/-- Iterated drain super-rounds. -/
theorem dchain : ∀ k a c d, (⟨2 * k + a, 0, 3 * k + c, d + 1, 0⟩ : Q) [fm]⊢*
    ⟨a, 0, c, d + 1 + k, 0⟩ := by
  intro k
  induction k with
  | zero => intro a c d; simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero]; finish
  | succ k ih =>
    intro a c d
    rw [show 2 * (k + 1) + a = (2 * k + a) + 2 from by ring,
      show 3 * (k + 1) + c = (3 * k + c) + 3 from by ring]
    apply stepStar_trans (dunit (2 * k + a) (3 * k + c) d)
    apply stepStar_trans (ih a c (d + 1))
    rw [show (d + 1) + 1 + k = d + 1 + (k + 1) from by ring]
    finish

/-- Drain from `(2k+a+1, 1, 3k+c+1, 0, 0)`: opening `R1` then `k` super-rounds. -/
theorem draina : ∀ k a c, (⟨2 * k + a + 1, 1, 3 * k + c + 1, 0, 0⟩ : Q) [fm]⊢*
    ⟨a, 0, c, k + 1, 0⟩ := by
  intro k a c
  step fm
  apply stepStar_trans (dchain k a c 0)
  rw [show 0 + 1 + k = k + 1 from by ring]
  finish

/-- One growth block (`R4,R2,R3,R3`): spends one unit of `d` to add `4` to `a` and `5` to `e`. -/
theorem gblock : ∀ a d e, (⟨a, 0, 0, d + 1, e + 1⟩ : Q) [fm]⊢* ⟨a + 4, 0, 0, d, e + 6⟩ := by
  intro a d e
  step fm; step fm; step fm; step fm; finish

/-- Iterated growth blocks: drains all of `d` into `a` (`+4`) and `e` (`+5`). -/
theorem gchain : ∀ D a e, (⟨a, 0, 0, D, e + 1⟩ : Q) [fm]⊢* ⟨a + 4 * D, 0, 0, 0, e + 1 + 5 * D⟩ := by
  intro D
  induction D with
  | zero => intro a e; simp only [Nat.mul_zero, Nat.add_zero]; finish
  | succ D ih =>
    intro a e
    apply stepStar_trans (gblock a D e)
    rw [show e + 6 = (e + 5) + 1 from by ring]
    apply stepStar_trans (ih (a + 4) (e + 5))
    rw [show (a + 4) + 4 * D = a + 4 * (D + 1) from by ring,
      show (e + 5) + 1 + 5 * D = e + 1 + 5 * (D + 1) from by ring]
    finish

/-- Macro for `E ≡ 1 (mod 3)`: `E = 3m+1`, `A = 2m+3+g`. -/
theorem macroR1 : ∀ m g, (⟨2 * m + 3 + g, 0, 0, 0, 3 * m + 1⟩ : Q) [fm]⊢⁺
    ⟨4 * m + 6 + g, 0, 0, 0, 5 * m + 8⟩ := by
  intro m g
  apply stepStar_stepPlus_stepPlus (cchain (3 * m + 1) (2 * m + 3 + g) 0)
  simp only [Nat.zero_add]
  rw [show 2 * m + 3 + g = (2 * m + 2 + g) + 1 from by ring]
  step fm
  rw [show 2 * m + 2 + g = 2 * m + (g + 1) + 1 from by ring,
    show 3 * m + 1 = 3 * m + 0 + 1 from by ring]
  apply stepStar_trans (draina m (g + 1) 0)
  step fm
  step fm
  apply stepStar_trans (gchain (m + 1) (g + 2) 2)
  rw [show (g + 2) + 4 * (m + 1) = 4 * m + 6 + g from by ring,
    show 2 + 1 + 5 * (m + 1) = 5 * m + 8 from by ring]
  finish

/-- Macro for `E ≡ 0 (mod 3)`: `E = 3m+3`, `A = 2m+3+g`. -/
theorem macroR0 : ∀ m g, (⟨2 * m + 3 + g, 0, 0, 0, 3 * m + 3⟩ : Q) [fm]⊢⁺
    ⟨4 * m + 6 + g, 0, 0, 0, 5 * m + 8⟩ := by
  intro m g
  apply stepStar_stepPlus_stepPlus (cchain (3 * m + 3) (2 * m + 3 + g) 0)
  simp only [Nat.zero_add]
  rw [show 2 * m + 3 + g = (2 * m + 2 + g) + 1 from by ring]
  step fm
  rw [show 2 * m + 2 + g = 2 * m + (g + 1) + 1 from by ring,
    show 3 * m + 3 = 3 * m + 2 + 1 from by ring]
  apply stepStar_trans (draina m (g + 1) 2)
  step fm
  step fm
  step fm
  apply stepStar_trans (gchain (m + 1) (g + 2) 2)
  rw [show (g + 2) + 4 * (m + 1) = 4 * m + 6 + g from by ring,
    show 2 + 1 + 5 * (m + 1) = 5 * m + 8 from by ring]
  finish

/-- Macro for `E ≡ 2 (mod 3)`: `E = 3m+2`, `A = 2m+2+g`. -/
theorem macroR2 : ∀ m g, (⟨2 * m + 2 + g, 0, 0, 0, 3 * m + 2⟩ : Q) [fm]⊢⁺
    ⟨4 * m + 4 + g, 0, 0, 0, 5 * m + 6⟩ := by
  intro m g
  apply stepStar_stepPlus_stepPlus (cchain (3 * m + 2) (2 * m + 2 + g) 0)
  simp only [Nat.zero_add]
  rw [show 2 * m + 2 + g = (2 * m + 1 + g) + 1 from by ring]
  step fm
  rw [show 2 * m + 1 + g = 2 * m + g + 1 from by ring,
    show 3 * m + 2 = 3 * m + 1 + 1 from by ring]
  apply stepStar_trans (draina m g 1)
  step fm
  step fm
  step fm
  apply stepStar_trans (gchain m (g + 4) 5)
  rw [show (g + 4) + 4 * m = 4 * m + 4 + g from by ring,
    show 5 + 1 + 5 * m = 5 * m + 6 from by ring]
  finish

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨39, 0, 0, 0, 48⟩) (by execute fm 175)
  apply progress_nonhalt (fm := fm)
    (P := fun c => ∃ A E, c = (⟨A, 0, 0, 0, E⟩ : Q) ∧ 3 * A ≥ 2 * E + 7 ∧ E ≥ 10)
  · intro c hc
    obtain ⟨A, E, rfl, hAE, hE⟩ := hc
    have hmod : E % 3 = 0 ∨ E % 3 = 1 ∨ E % 3 = 2 := by omega
    rcases hmod with h | h | h
    · obtain ⟨m, rfl⟩ : ∃ m, E = 3 * m + 3 := ⟨E / 3 - 1, by omega⟩
      obtain ⟨g, rfl⟩ : ∃ g, A = 2 * m + 3 + g := ⟨A - (2 * m + 3), by omega⟩
      exact ⟨⟨4 * m + 6 + g, 0, 0, 0, 5 * m + 8⟩, ⟨_, _, rfl, by omega, by omega⟩, macroR0 m g⟩
    · obtain ⟨m, rfl⟩ : ∃ m, E = 3 * m + 1 := ⟨E / 3, by omega⟩
      obtain ⟨g, rfl⟩ : ∃ g, A = 2 * m + 3 + g := ⟨A - (2 * m + 3), by omega⟩
      exact ⟨⟨4 * m + 6 + g, 0, 0, 0, 5 * m + 8⟩, ⟨_, _, rfl, by omega, by omega⟩, macroR1 m g⟩
    · obtain ⟨m, rfl⟩ : ∃ m, E = 3 * m + 2 := ⟨E / 3, by omega⟩
      obtain ⟨g, rfl⟩ : ∃ g, A = 2 * m + 2 + g := ⟨A - (2 * m + 2), by omega⟩
      exact ⟨⟨4 * m + 4 + g, 0, 0, 0, 5 * m + 6⟩, ⟨_, _, rfl, by omega, by omega⟩, macroR2 m g⟩
  · exact ⟨39, 48, rfl, by omega, by omega⟩

end Sz23_694_unofficial_540
