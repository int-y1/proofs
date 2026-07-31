import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #123: [1/90, 15/77, 49/5, 2/7, 6655/2]

Vector representation:
```
-1 -2 -1  0  0
 0  1  1 -1 -1
 0  0 -1  2  0
 1  0  0 -1  0
-1  0  1  0  3
```

This Fractran program doesn't halt.

## Orbit structure

The reachable orbit runs through the canonical family of "peak" states
`(a, b, 0, 0, 0)` with `4 ≤ a` and the gap `g = a - b ∈ {1, 2}`.  Writing the
peak as `(a, b)`, one macro-step (peak to next peak) is a clean piecewise-affine
`×3/2` odometer dispatched on the parity of `a` and the gap `g`:

* `a = 2m`,   `g = 1` : `(2m, 2m-1) ↦ (3m,   3m-1)`  (`g` stays `1`)
* `a = 2m+1`, `g = 1` : `(2m+1, 2m) ↦ (3m+5, 3m+3)`  (`g` becomes `2`)
* `a = 2m`,   `g = 2` : `(2m, 2m-2) ↦ (3m,   3m-2)`  (`g` stays `2`)
* `a = 2m+1`, `g = 2` : `(2m+1, 2m-1) ↦ (3m-2, 3m-3)`  (`g` becomes `1`)

The gap therefore always stays in `{1, 2}` and, since every rule sends `a` to at
least `3m-2 ≥ 4`, the invariant `4 ≤ a ∧ g ∈ {1,2}` is preserved.  The machine
halts only from a peak with `g = 0` (i.e. `a = b`, both even), which this family
never reaches, so the orbit runs forever.

Each macro decomposes into: a `(R5,R1)` pair-drain of `(a,b)` into `e`, a short
constant cap, an `R2,R2,R3` odometer draining `e` into `b`, an `R3` chain draining
`c` into `d`, and a final `R4` chain refilling `a`.  The bootstrap
`(1,0,0,0,0) ⊢* (5,3,0,0,0)` enters the family (`a = 5`, `g = 2`).

Author: Claude Opus 4.8
Tokens used: 211730
-/

namespace Sz23_694_unofficial_123

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+2, c+1, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b, c, d+1, e+1⟩ => some ⟨a, b+1, c+1, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b, c, d+2, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a+1, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+1, d, e+3⟩
  | _ => none

/-- Transport a `⊢*` fact along componentwise equalities of the endpoints. -/
theorem starCongr {a b c d e a' b' c' d' e' A B C D E A' B' C' D' E' : ℕ}
    (h : (a, b, c, d, e) [fm]⊢* (a', b', c', d', e'))
    (h1 : A = a) (h2 : B = b) (h3 : C = c) (h4 : D = d) (h5 : E = e)
    (h6 : A' = a') (h7 : B' = b') (h8 : C' = c') (h9 : D' = d') (h10 : E' = e') :
    (A, B, C, D, E) [fm]⊢* (A', B', C', D', E') := by
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact h

/-- Convenience: all ten endpoint equalities discharged by `omega`. -/
macro "star " h:term : tactic =>
  `(tactic| exact starCongr $h (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega))

/-- Pair-drain: `k` iterations of `(R5, R1)` remove `(2,2)` from `(a,b)` and add
`3` to `e`. -/
theorem pairDrain (A B : ℕ) : ∀ k E,
    (A + 2 * k, B + 2 * k, 0, 0, E) [fm]⊢* (A, B, 0, 0, E + 3 * k) := by
  intro k
  induction' k with k ih <;> intro E
  · finish
  · have h1 : (A + 2 * (k + 1), B + 2 * (k + 1), 0, 0, E) [fm]⊢*
        (A + 2 * k, B + 2 * k, 0, 0, E + 3) := by
      rw [show A + 2 * (k + 1) = (A + 2 * k + 1) + 1 from by ring,
          show B + 2 * (k + 1) = (B + 2 * k + 1) + 1 from by ring]
      execute fm 2
    refine stepStar_trans h1 ?_
    star (ih (E + 3))

/-- Phase 4: drain `c` into `d` (each `R3` moves one unit of `c` to `+2` on `d`). -/
theorem phase4 (B : ℕ) : ∀ C D, (0, B, C, D, 0) [fm]⊢* (0, B, 0, D + 2 * C, 0) := by
  intro C
  induction' C with C ih <;> intro D
  · finish
  · have s : (0, B, C + 1, D, 0) [fm]⊢ (0, B, C, D + 2, 0) := by
      rcases D with _ | D <;> rfl
    refine stepStar_trans (step_stepStar s) ?_
    star (ih (D + 2))

/-- Phase 5: drain `d` into `a` via `R4`. -/
theorem phase5 (B : ℕ) : ∀ D A, (A, B, 0, D, 0) [fm]⊢* (A + D, B, 0, 0, 0) := by
  intro D
  induction' D with D ih <;> intro A
  · finish
  · have s : (A, B, 0, D + 1, 0) [fm]⊢ (A + 1, B, 0, D, 0) := by
      rcases A with _ | A <;> rcases B with _ | _ | B <;> rfl
    refine stepStar_trans (step_stepStar s) ?_
    star (ih (A + 1))

/-- Tail: from `(0, B, C, D, 0)` drain `c` then `d` to the peak `(D + 2C, B)`. -/
theorem tail (B C D : ℕ) : (0, B, C, D, 0) [fm]⊢* (D + 2 * C, B, 0, 0, 0) := by
  refine stepStar_trans (phase4 B C D) ?_
  star (phase5 B (D + 2 * C) 0)

/-- Odometer + tail: from `(0, B, C, 2, E)` drain `e` (into `b`), then `c`, then
`d`, landing on the peak `(E + 2C + 2, B + E)`. -/
theorem FIN : ∀ E B C, (0, B, C, 2, E) [fm]⊢* (E + 2 * C + 2, B + E, 0, 0, 0) := by
  intro E
  induction' E using Nat.strongRecOn with E ih
  intro B C
  rcases E with _ | _ | E
  · star (tail B C 2)
  · refine stepStar_trans
      (show (0, B, C, 2, 1) [fm]⊢* (0, B + 1, C, 3, 0) from by execute fm 2) ?_
    star (tail (B + 1) C 3)
  · refine stepStar_trans
      (show (0, B, C, 2, E + 1 + 1) [fm]⊢* (0, B + 2, C + 1, 2, E) from by execute fm 3) ?_
    star (ih E (by omega) (B + 2) (C + 1))

/-- Even `a`, gap `1`. -/
theorem macroEG1 (j : ℕ) :
    (2 * j + 4, 2 * j + 3, 0, 0, 0) [fm]⊢⁺ (3 * j + 6, 3 * j + 5, 0, 0, 0) := by
  have pd : (2 * j + 4, 2 * j + 3, 0, 0, 0) [fm]⊢* (2, 1, 0, 0, 3 * j + 3) :=
    by star (pairDrain 2 1 (j + 1) 0)
  have cap : (2, 1, 0, 0, 3 * j + 3) [fm]⊢⁺ (0, 1, 0, 2, 3 * j + 4) := by execute fm 6
  have fin : (0, 1, 0, 2, 3 * j + 4) [fm]⊢* (3 * j + 6, 3 * j + 5, 0, 0, 0) :=
    by star (FIN (3 * j + 4) 1 0)
  exact stepStar_stepPlus_stepPlus pd (stepPlus_stepStar_stepPlus cap fin)

/-- Odd `a`, gap `1`. -/
theorem macroOG1 (j : ℕ) :
    (2 * j + 5, 2 * j + 4, 0, 0, 0) [fm]⊢⁺ (3 * j + 11, 3 * j + 9, 0, 0, 0) := by
  have pd : (2 * j + 5, 2 * j + 4, 0, 0, 0) [fm]⊢* (1, 0, 0, 0, 3 * j + 6) :=
    by star (pairDrain 1 0 (j + 2) 0)
  have cap : (1, 0, 0, 0, 3 * j + 6) [fm]⊢⁺ (0, 0, 0, 2, 3 * j + 9) := by execute fm 2
  have fin : (0, 0, 0, 2, 3 * j + 9) [fm]⊢* (3 * j + 11, 3 * j + 9, 0, 0, 0) :=
    by star (FIN (3 * j + 9) 0 0)
  exact stepStar_stepPlus_stepPlus pd (stepPlus_stepStar_stepPlus cap fin)

/-- Even `a`, gap `2`. -/
theorem macroEG2 (j : ℕ) :
    (2 * j + 4, 2 * j + 2, 0, 0, 0) [fm]⊢⁺ (3 * j + 6, 3 * j + 4, 0, 0, 0) := by
  have pd : (2 * j + 4, 2 * j + 2, 0, 0, 0) [fm]⊢* (2, 0, 0, 0, 3 * j + 3) :=
    by star (pairDrain 2 0 (j + 1) 0)
  have cap : (2, 0, 0, 0, 3 * j + 3) [fm]⊢⁺ (0, 0, 0, 2, 3 * j + 4) := by execute fm 6
  have fin : (0, 0, 0, 2, 3 * j + 4) [fm]⊢* (3 * j + 6, 3 * j + 4, 0, 0, 0) :=
    by star (FIN (3 * j + 4) 0 0)
  exact stepStar_stepPlus_stepPlus pd (stepPlus_stepStar_stepPlus cap fin)

/-- Odd `a`, gap `2`. -/
theorem macroOG2 (j : ℕ) :
    (2 * j + 5, 2 * j + 3, 0, 0, 0) [fm]⊢⁺ (3 * j + 4, 3 * j + 3, 0, 0, 0) := by
  have pd : (2 * j + 5, 2 * j + 3, 0, 0, 0) [fm]⊢* (3, 1, 0, 0, 3 * j + 3) :=
    by star (pairDrain 3 1 (j + 1) 0)
  have cap : (3, 1, 0, 0, 3 * j + 3) [fm]⊢⁺ (0, 1, 0, 2, 3 * j + 2) := by execute fm 10
  have fin : (0, 1, 0, 2, 3 * j + 2) [fm]⊢* (3 * j + 4, 3 * j + 3, 0, 0, 0) :=
    by star (FIN (3 * j + 2) 1 0)
  exact stepStar_stepPlus_stepPlus pd (stepPlus_stepStar_stepPlus cap fin)

theorem nonhalt : ¬halts fm c₀ := by
  have boot : c₀ [fm]⊢* (5, 3, 0, 0, 0) := by unfold c₀; execute fm 13
  apply stepStar_not_halts_not_halts boot
  apply progress_nonhalt
    (fun c => ∃ a b, c = ((a : ℕ), b, 0, 0, 0) ∧ 4 ≤ a ∧ b + 1 ≤ a ∧ a ≤ b + 2)
  · rintro c ⟨a, b, rfl, ha, hb1, hb2⟩
    have hpar : a % 2 = 0 ∨ a % 2 = 1 := by omega
    have hgap : a = b + 1 ∨ a = b + 2 := by omega
    rcases hgap with hg | hg <;> rcases hpar with hp | hp
    · -- gap 1, even
      obtain ⟨j, rfl⟩ : ∃ j, a = 2 * j + 4 := ⟨(a - 4) / 2, by omega⟩
      obtain rfl : b = 2 * j + 3 := by omega
      exact ⟨(3 * j + 6, 3 * j + 5, 0, 0, 0),
        ⟨3 * j + 6, 3 * j + 5, rfl, by omega, by omega, by omega⟩, macroEG1 j⟩
    · -- gap 1, odd
      obtain ⟨j, rfl⟩ : ∃ j, a = 2 * j + 5 := ⟨(a - 5) / 2, by omega⟩
      obtain rfl : b = 2 * j + 4 := by omega
      exact ⟨(3 * j + 11, 3 * j + 9, 0, 0, 0),
        ⟨3 * j + 11, 3 * j + 9, rfl, by omega, by omega, by omega⟩, macroOG1 j⟩
    · -- gap 2, even
      obtain ⟨j, rfl⟩ : ∃ j, a = 2 * j + 4 := ⟨(a - 4) / 2, by omega⟩
      obtain rfl : b = 2 * j + 2 := by omega
      exact ⟨(3 * j + 6, 3 * j + 4, 0, 0, 0),
        ⟨3 * j + 6, 3 * j + 4, rfl, by omega, by omega, by omega⟩, macroEG2 j⟩
    · -- gap 2, odd
      obtain ⟨j, rfl⟩ : ∃ j, a = 2 * j + 5 := ⟨(a - 5) / 2, by omega⟩
      obtain rfl : b = 2 * j + 3 := by omega
      exact ⟨(3 * j + 4, 3 * j + 3, 0, 0, 0),
        ⟨3 * j + 4, 3 * j + 3, rfl, by omega, by omega, by omega⟩, macroOG2 j⟩
  · exact ⟨5, 3, rfl, by omega, by omega, by omega⟩

end Sz23_694_unofficial_123
