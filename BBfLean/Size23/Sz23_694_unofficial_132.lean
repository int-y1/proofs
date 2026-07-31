import BBfLean.FM
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# sz23_694_unofficial #132: [11/105, 10/3, 9/22, 343/2, 6/7]

Vector representation:
```
 0 -1 -1 -1  1
 1 -1  1  0  0
-1  2  0  0 -1
-1  0  0  3  0
 1  1  0 -1  0
```

This Fractran program doesn't halt.

Writing states as `(a,b,c,d,e)`, the orbit passes through the canonical family
`(A, 0, C, 0, 0)` with `C ∈ {2A-3, 2A-2, 2A-1}` (a carry `k = 2A-C ∈ {1,2,3}`).
A naive look at the induced `(A,C)`-map is Collatz-like, but widening the family
with this carry turns it into a clean base-3 odometer: from `(A,0,C,0,0)` the
machine dumps `a` into `d` (`R4`), runs a `descent` (`R5,R1,R3,R1,R1` blocks moving
`3` out of `c` and `4` out of `d`, growing `e`), a residue-selected `d`-elimination
loop, and an `ascent` (`R3,R2,R2` growth), reaching `(A',0,C',0,0)` with
`A' = 2 + 2·⌊C/3⌋` and `C' = 1 + (C mod 3) + 4·⌊C/3⌋`.  The new carry is
`2A'-C' = 3 - (C mod 3) ∈ {1,2,3}`, so the carry never escapes `{1,2,3}` and the
size register grows by a factor `≈ 4/3` forever.  No global invariant is left
unproven; `advance` covers all three residue classes and `progress_nonhalt` turns
the covered transition table into `¬halts`.

Author: Claude Code (Opus 4.8)
Tokens used: 203679
-/

namespace Sz23_694_unofficial_132

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d+1, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+1, b, c+1, d, e⟩
  | ⟨a+1, b, c, d, e+1⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+3, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a+1, b+1, c, d, e⟩
  | _ => none

/-- Explicit `R2` step when `d = 0` (rules out the competing `R1`, which needs
`d ≥ 1`, even though `c` is symbolic). -/
theorem r2d0 : ∀ a b c e, (⟨a, b+1, c, 0, e⟩ : Q) [fm]⊢ ⟨a+1, b, c+1, 0, e⟩ := by
  intro a b c e; cases c <;> rfl

/-- Dump phase (`R4` repeated): all of `a` moves into `d` (tripled). -/
theorem dump : ∀ A c d, (⟨A, 0, c, d, 0⟩ : Q) [fm]⊢* ⟨0, 0, c, d + 3 * A, 0⟩ := by
  intro A; induction A with
  | zero => intro c d; rw [show d + 3 * 0 = d from by ring]; finish
  | succ A ih =>
    intro c d
    step fm
    apply stepStar_trans (ih c (d + 3))
    rw [show (d + 3) + 3 * A = d + 3 * (A + 1) from by ring]; finish

/-- Descent (`R5,R1,R3,R1,R1` blocks): each block moves `3` out of `c` and `4`
out of `d`, growing `e` by `2`. -/
theorem descent : ∀ u c d e, (⟨0, 0, c + 3 * u, d + 4 * u, e⟩ : Q) [fm]⊢* ⟨0, 0, c, d, e + 2 * u⟩ := by
  intro u; induction u with
  | zero =>
    intro c d e
    rw [show c + 3 * 0 = c from by ring, show d + 4 * 0 = d from by ring,
        show e + 2 * 0 = e from by ring]; finish
  | succ u ih =>
    intro c d e
    rw [show c + 3 * (u + 1) = (c + 3 * u) + 3 from by ring,
        show d + 4 * (u + 1) = (d + 4 * u) + 4 from by ring]
    step fm; step fm; step fm; step fm; step fm
    apply stepStar_trans (ih c d (e + 2))
    rw [show (e + 2) + 2 * u = e + 2 * (u + 1) from by ring]; finish

/-- Ascent (`R3,R2,R2` rounds): each round grows `a` by `1` and `c` by `2`,
consuming one unit of `e`. -/
theorem ascent : ∀ e a c, (⟨a + 1, 0, c, 0, e⟩ : Q) [fm]⊢* ⟨a + 1 + e, 0, c + 2 * e, 0, 0⟩ := by
  intro e; induction e with
  | zero => intro a c; rw [show a + 1 + 0 = a + 1 from by ring, show c + 2 * 0 = c from by ring]; finish
  | succ e ih =>
    intro a c
    step fm
    apply stepStar_trans (step_stepStar (r2d0 a 1 c e))
    apply stepStar_trans (step_stepStar (r2d0 (a + 1) 0 (c + 1) e))
    apply stepStar_trans (ih (a + 1) (c + 2))
    rw [show a + 1 + 1 + e = a + 1 + (e + 1) from by ring,
        show c + 1 + 1 + 2 * e = c + 2 * (e + 1) from by ring]; finish

/-- `d`-elimination loop for `c ≡ 2 (mod 3)` (state `(0,1,0,·,·)`). -/
theorem loop2 : ∀ n E, (⟨0, 1, 0, n, E + 1⟩ : Q) [fm]⊢* ⟨0, 1, 0, 0, E + 1⟩ := by
  intro n; induction n with
  | zero => intro E; finish
  | succ n ih => intro E; step fm; step fm; step fm; exact ih E

/-- `d`-elimination loop for `c ≡ 1 (mod 3)` (state `(1,0,0,·,·)`). -/
theorem loop1 : ∀ n E, (⟨1, 0, 0, n, E + 1⟩ : Q) [fm]⊢* ⟨1, 0, 0, 0, E + 1⟩ := by
  intro n; induction n with
  | zero => intro E; finish
  | succ n ih => intro E; step fm; step fm; step fm; exact ih E

/-- `d`-elimination loop for `c ≡ 0 (mod 3)` (state `(1,1,0,·,·)`). -/
theorem loop0 : ∀ n E, (⟨1, 1, 0, n, E + 1⟩ : Q) [fm]⊢* ⟨1, 1, 0, 0, E + 1⟩ := by
  intro n; induction n with
  | zero => intro E; finish
  | succ n ih => intro E; step fm; step fm; step fm; exact ih E

/-- Tail for `c ≡ 2 (mod 3)`. -/
theorem tail2 : ∀ e d, (⟨0, 0, 2, d + 3, e⟩ : Q) [fm]⊢⁺ ⟨2 + e, 0, 3 + 2 * e, 0, 0⟩ := by
  intro e d
  step fm; step fm; step fm; step fm
  apply stepStar_trans (loop2 d e)
  step fm; step fm; step fm; step fm
  apply stepStar_trans (ascent e 1 3)
  rw [show 1 + 1 + e = 2 + e from by ring]; finish

/-- Tail for `c ≡ 1 (mod 3)`. -/
theorem tail1 : ∀ e d, (⟨0, 0, 1, d + 2, e⟩ : Q) [fm]⊢⁺ ⟨2 + e, 0, 2 + 2 * e, 0, 0⟩ := by
  intro e d
  step fm; step fm
  apply stepStar_trans (loop1 d e)
  step fm; step fm; step fm
  apply stepStar_trans (ascent e 1 2)
  rw [show 1 + 1 + e = 2 + e from by ring]; finish

/-- Tail for `c ≡ 0 (mod 3)` (needs `e ≥ 1`, encoded as `e + 1`). -/
theorem tail0 : ∀ e d, (⟨0, 0, 0, d + 2, e + 1⟩ : Q) [fm]⊢⁺ ⟨3 + e, 0, 3 + 2 * e, 0, 0⟩ := by
  intro e d
  step fm; step fm; step fm; step fm
  apply stepStar_trans (loop0 d e)
  step fm; step fm; step fm; step fm
  apply stepStar_trans (ascent e 2 3)
  rw [show 2 + 1 + e = 3 + e from by ring]; finish

/-- Every canonical state `(A,0,C,0,0)` with `A ≥ 2` and `C+1 ≤ 2A ≤ C+3`
advances to another such canonical state. -/
theorem advance : ∀ A C, 2 ≤ A → C + 1 ≤ 2 * A → 2 * A ≤ C + 3 →
    ∃ A' C', 2 ≤ A' ∧ C' + 1 ≤ 2 * A' ∧ 2 * A' ≤ C' + 3 ∧
      (⟨A, 0, C, 0, 0⟩ : Q) [fm]⊢⁺ ⟨A', 0, C', 0, 0⟩ := by
  intro A C hA h1 h2
  obtain ⟨u, j, hj, rfl⟩ : ∃ u j, j < 3 ∧ C = 3 * u + j :=
    ⟨C / 3, C % 3, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod C 3).symm⟩
  obtain ⟨dr, hdr⟩ : ∃ dr, 3 * A = 4 * u + dr := ⟨3 * A - 4 * u, by omega⟩
  have hds : (⟨A, 0, 3 * u + j, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, j, dr, 2 * u⟩ := by
    apply stepStar_trans (dump A (3 * u + j) 0)
    have hde := descent u j dr 0
    rw [show (0 : ℕ) + 2 * u = 2 * u from by ring] at hde
    rw [show (0 : ℕ) + 3 * A = dr + 4 * u from by omega, show (3 * u + j : ℕ) = j + 3 * u from by ring]
    exact hde
  interval_cases j
  · obtain ⟨w, rfl⟩ : ∃ w, u = w + 1 := ⟨u - 1, by omega⟩
    obtain ⟨d, rfl⟩ : ∃ d, dr = d + 2 := ⟨dr - 2, by omega⟩
    refine ⟨3 + (2 * w + 1), 3 + 2 * (2 * w + 1), by omega, by omega, by omega, ?_⟩
    apply stepStar_stepPlus_stepPlus hds
    rw [show 2 * (w + 1) = (2 * w + 1) + 1 from by ring]
    exact tail0 (2 * w + 1) d
  · obtain ⟨d, rfl⟩ : ∃ d, dr = d + 2 := ⟨dr - 2, by omega⟩
    refine ⟨2 + 2 * u, 2 + 2 * (2 * u), by omega, by omega, by omega, ?_⟩
    apply stepStar_stepPlus_stepPlus hds
    exact tail1 (2 * u) d
  · obtain ⟨d, rfl⟩ : ∃ d, dr = d + 3 := ⟨dr - 3, by omega⟩
    refine ⟨2 + 2 * u, 3 + 2 * (2 * u), by omega, by omega, by omega, ?_⟩
    apply stepStar_stepPlus_stepPlus hds
    exact tail2 (2 * u) d

/-- The machine does not halt. -/
theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨2, 0, 2, 0, 0⟩) (by execute fm 28)
  apply progress_nonhalt (fun q => ∃ A C, 2 ≤ A ∧ C + 1 ≤ 2 * A ∧ 2 * A ≤ C + 3 ∧
    q = (⟨A, 0, C, 0, 0⟩ : Q))
  · rintro q ⟨A, C, hA, h1, h2, rfl⟩
    obtain ⟨A', C', hA', h1', h2', htr⟩ := advance A C hA h1 h2
    exact ⟨⟨A', 0, C', 0, 0⟩, ⟨A', C', hA', h1', h2', rfl⟩, htr⟩
  · exact ⟨2, 2, by norm_num, by norm_num, by norm_num, rfl⟩

end Sz23_694_unofficial_132
