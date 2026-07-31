import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #575: [8/15, 147/22, 35/2, 11/49, 3/7]

Vector representation:
```
 3 -1 -1  0  0
-1  1  0  2 -1
-1  0  1  1  0
 0  0  0 -2  1
 0  1  0 -1  0
```

This Fractran program doesn't halt.

The orbit is recurrent on the canonical family `K(m,g) = (0, 0, m+g+1, 2m+1, 0)` (register
`d` always odd, `c` always positive). From a canonical state, `R4` folds the odd register
`d` down to `1` while filling `e` with `m`, then `R5`/`R1` reach the grind start
`(3, 0, m+g, 0, m)`. An `R2`/`R1` alternation then runs `m` rounds (each round nets
`a += 2`, `c -= 1`, `d += 2`, `e -= 1`), draining `e` to `0` and landing on
`(2m+3, 0, g, 2m, 0)`; the invariant `c = g ≥ 0` (equivalently `f = m+g ≥ m`) keeps `c`
positive so `R1` never stalls. Finally an `R3` chain drains `a` into `c` and `d`, landing on
the next canonical state `(0, 0, 2m+g+3, 4m+3, 0)`. The induced map is `m ↦ 2m+1`,
`g ↦ g+1` (equivalently `f ↦ f+m+2`), so both indices grow without bound and the machine
never halts. (This is register-relabel-similar to #446 but the fraction order flips rule
priority, so the phase decomposition was re-derived.)

Author: Claude
Tokens used: 70786
-/

namespace Sz23_694_unofficial_575

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+3, b, c, d, e⟩
  | ⟨a+1, b, c, d, e+1⟩ => some ⟨a, b+1, c, d+2, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+1, d+1, e⟩
  | ⟨a, b, c, d+2, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+1, c, d, e⟩
  | _ => none

/-- Canonical family. -/
def K : ℕ × ℕ → Q := fun ⟨m, g⟩ ↦ ⟨0, 0, m + g + 1, 2 * m + 1, 0⟩

/-- `R4` chain: fold `2*k` units of `d` into `e` (each `R4` moves `2` from `d` to `1` of `e`). -/
theorem r4chain : ∀ k c d e, (⟨0, 0, c, d + 2 * k, e⟩ : Q) [fm]⊢* ⟨0, 0, c, d, e + k⟩ := by
  intro k
  induction k with
  | zero => intro c d e; rw [show d + 2 * 0 = d from by ring, show e + 0 = e from by ring]; exists 0
  | succ k ih =>
    intro c d e
    rw [show d + 2 * (k + 1) = (d + 2 * k) + 2 from by ring]
    step fm
    rw [show e + (k + 1) = (e + 1) + k from by ring]
    exact ih c d (e + 1)

/-- Grind alternation: `k` rounds of `R2` then `R1`; each round nets `a += 2`, `c -= 1`,
`d += 2`, `e -= 1`. -/
theorem g1chain : ∀ k a c d e,
    (⟨a + 1, 0, c + k, d, e + k⟩ : Q) [fm]⊢* ⟨a + 1 + 2 * k, 0, c, d + 2 * k, e⟩ := by
  intro k
  induction k with
  | zero =>
    intro a c d e
    rw [show c + 0 = c from by ring, show e + 0 = e from by ring,
        show a + 1 + 2 * 0 = a + 1 from by ring, show d + 2 * 0 = d from by ring]
    exists 0
  | succ k ih =>
    intro a c d e
    rw [show c + (k + 1) = (c + k) + 1 from by ring, show e + (k + 1) = (e + k) + 1 from by ring]
    step fm
    step fm
    rw [show a + 1 + 2 * (k + 1) = (a + 2) + 1 + 2 * k from by ring,
        show d + 2 * (k + 1) = (d + 2) + 2 * k from by ring]
    exact ih (a + 2) c (d + 2) e

/-- `R3` chain: drain `k` units of `a` into `c` and `d`. -/
theorem r3chain : ∀ k a c d, (⟨a + k, 0, c, d, 0⟩ : Q) [fm]⊢* ⟨a, 0, c + k, d + k, 0⟩ := by
  intro k
  induction k with
  | zero => intro a c d; rw [show a + 0 = a from by ring, show c + 0 = c from by ring, show d + 0 = d from by ring]; exists 0
  | succ k ih =>
    intro a c d
    rw [show a + (k + 1) = (a + k) + 1 from by ring]
    step fm
    rw [show c + (k + 1) = (c + 1) + k from by ring, show d + (k + 1) = (d + 1) + k from by ring]
    exact ih a (c + 1) (d + 1)

/-- Canonical macro: `K(m,g) ⊢⁺ K(2m+1, g+1)`. -/
theorem macroStep : ∀ m g,
    (⟨0, 0, m + g + 1, 2 * m + 1, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 2 * m + g + 3, 4 * m + 3, 0⟩ := by
  intro m g
  have hA := r4chain m (m + g + 1) 1 0
  rw [show (1 : ℕ) + 2 * m = 2 * m + 1 from by ring, show (0 : ℕ) + m = m from by ring] at hA
  apply stepStar_stepPlus_stepPlus hA
  step fm
  step fm
  have hD := g1chain m 2 g 0 0
  rw [show (2 : ℕ) + 1 = 3 from by ring, show g + m = m + g from by ring,
      show (0 : ℕ) + m = m from by ring, show (2 : ℕ) + 1 + 2 * m = 2 * m + 3 from by ring,
      show (0 : ℕ) + 2 * m = 2 * m from by ring] at hD
  have hE := r3chain (2 * m + 3) 0 g (2 * m)
  rw [show (0 : ℕ) + (2 * m + 3) = 2 * m + 3 from by ring,
      show g + (2 * m + 3) = 2 * m + g + 3 from by ring,
      show 2 * m + (2 * m + 3) = 4 * m + 3 from by ring] at hE
  exact stepStar_trans hD hE

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := K (1, 1)) (by execute fm 6)
  apply progress_nonhalt_simple (fm := fm) K (1, 1)
  intro ⟨m, g⟩
  refine ⟨(2 * m + 1, g + 1), ?_⟩
  show (⟨0, 0, m + g + 1, 2 * m + 1, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, (2 * m + 1) + (g + 1) + 1, 2 * (2 * m + 1) + 1, 0⟩
  rw [show (2 * m + 1) + (g + 1) + 1 = 2 * m + g + 3 from by ring,
      show 2 * (2 * m + 1) + 1 = 4 * m + 3 from by ring]
  exact macroStep m g

end Sz23_694_unofficial_575
