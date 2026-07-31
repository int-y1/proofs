import BBfLean.FM
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# sz23_694_unofficial #527: [7/30, 33/2, 4/77, 125/11, 22/5]

Vector representation:
```
-1 -1 -1  1  0
-1  1  0  0  1
 2  0  0 -1 -1
 0  0  3  0 -1
 1  0 -1  0  1
```

This Fractran program doesn't halt.

This machine is a left-rotation of the registers of #132 (same rule order and
priority), so the same base-3 odometer drives it.  Writing states as `(a,b,c,d,e)`,
the orbit passes through the canonical family `(0, B, 0, 0, E)` with
`B ∈ {2E-3, 2E-2, 2E-1}` (a carry `k = 2E-B ∈ {1,2,3}`).  A naive look at the
induced `(B,E)`-map is Collatz-like, but widening the family with this carry turns
it into a clean base-3 odometer: from `(0,B,0,0,E)` the machine dumps `e` into `c`
(`R4`, tripled), runs a `descent` (`R5,R1,R3,R1,R1` blocks moving `3` out of `b`
and `4` out of `c`, growing `d`), a residue-selected `c`-elimination loop, and an
`ascent` (`R3,R2,R2` growth), reaching `(0,B',0,0,E')` with `E' = 2 + 2·⌊B/3⌋` and
`B' = 1 + (B mod 3) + 4·⌊B/3⌋`.  The new carry is `2E'-B' = 3 - (B mod 3) ∈ {1,2,3}`,
so the carry never escapes `{1,2,3}` and the size register grows by a factor `≈ 4/3`
forever.  No global invariant is left unproven; `advance` covers all three residue
classes and `progress_nonhalt` turns the covered transition table into `¬halts`.

Author: Claude
Tokens used: 67959
-/

namespace Sz23_694_unofficial_527

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c+1, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d, e+1⟩
  | ⟨a, b, c, d+1, e+1⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+3, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+1, b, c, d, e+1⟩
  | _ => none

/-- Explicit `R2` step when the `R1`-blocker (`c`-slot) is absent. -/
theorem r2d0 : ∀ a b c e, (⟨b+1, c, 0, e, a⟩ : Q) [fm]⊢ ⟨b, c+1, 0, e, a+1⟩ := by
  intro a b c e; cases c <;> rfl

/-- Dump phase (`R4` repeated): all of `e` moves into `c` (tripled). -/
theorem dump : ∀ A c d, (⟨0, c, d, 0, A⟩ : Q) [fm]⊢* ⟨0, c, d + 3 * A, 0, 0⟩ := by
  intro A; induction A with
  | zero => intro c d; rw [show d + 3 * 0 = d from by ring]; finish
  | succ A ih =>
    intro c d
    step fm
    apply stepStar_trans (ih c (d + 3))
    rw [show (d + 3) + 3 * A = d + 3 * (A + 1) from by ring]; finish

/-- Descent (`R5,R1,R3,R1,R1` blocks): each block moves `3` out of `b` and `4`
out of `c`, growing `d` by `2`. -/
theorem descent : ∀ u c d e, (⟨0, c + 3 * u, d + 4 * u, e, 0⟩ : Q) [fm]⊢* ⟨0, c, d, e + 2 * u, 0⟩ := by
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

/-- Ascent (`R3,R2,R2` rounds): each round grows `e` by `1` and `b` by `2`,
consuming one unit of `d`. -/
theorem ascent : ∀ e a c, (⟨0, c, 0, e, a + 1⟩ : Q) [fm]⊢* ⟨0, c + 2 * e, 0, 0, a + 1 + e⟩ := by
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

/-- `c`-elimination loop for `B ≡ 2 (mod 3)`. -/
theorem loop2 : ∀ n E, (⟨1, 0, n, E + 1, 0⟩ : Q) [fm]⊢* ⟨1, 0, 0, E + 1, 0⟩ := by
  intro n; induction n with
  | zero => intro E; finish
  | succ n ih => intro E; step fm; step fm; step fm; exact ih E

/-- `c`-elimination loop for `B ≡ 1 (mod 3)`. -/
theorem loop1 : ∀ n E, (⟨0, 0, n, E + 1, 1⟩ : Q) [fm]⊢* ⟨0, 0, 0, E + 1, 1⟩ := by
  intro n; induction n with
  | zero => intro E; finish
  | succ n ih => intro E; step fm; step fm; step fm; exact ih E

/-- `c`-elimination loop for `B ≡ 0 (mod 3)`. -/
theorem loop0 : ∀ n E, (⟨1, 0, n, E + 1, 1⟩ : Q) [fm]⊢* ⟨1, 0, 0, E + 1, 1⟩ := by
  intro n; induction n with
  | zero => intro E; finish
  | succ n ih => intro E; step fm; step fm; step fm; exact ih E

/-- Tail for `B ≡ 2 (mod 3)`. -/
theorem tail2 : ∀ e d, (⟨0, 2, d + 3, e, 0⟩ : Q) [fm]⊢⁺ ⟨0, 3 + 2 * e, 0, 0, 2 + e⟩ := by
  intro e d
  step fm; step fm; step fm; step fm
  apply stepStar_trans (loop2 d e)
  step fm; step fm; step fm; step fm
  apply stepStar_trans (ascent e 1 3)
  rw [show 1 + 1 + e = 2 + e from by ring]; finish

/-- Tail for `B ≡ 1 (mod 3)`. -/
theorem tail1 : ∀ e d, (⟨0, 1, d + 2, e, 0⟩ : Q) [fm]⊢⁺ ⟨0, 2 + 2 * e, 0, 0, 2 + e⟩ := by
  intro e d
  step fm; step fm
  apply stepStar_trans (loop1 d e)
  step fm; step fm; step fm
  apply stepStar_trans (ascent e 1 2)
  rw [show 1 + 1 + e = 2 + e from by ring]; finish

/-- Tail for `B ≡ 0 (mod 3)` (needs `E ≥ 1`, encoded as `e + 1`). -/
theorem tail0 : ∀ e d, (⟨0, 0, d + 2, e + 1, 0⟩ : Q) [fm]⊢⁺ ⟨0, 3 + 2 * e, 0, 0, 3 + e⟩ := by
  intro e d
  step fm; step fm; step fm; step fm
  apply stepStar_trans (loop0 d e)
  step fm; step fm; step fm; step fm
  apply stepStar_trans (ascent e 2 3)
  rw [show 2 + 1 + e = 3 + e from by ring]; finish

/-- Every canonical state `(0,B,0,0,E)` with `E ≥ 2` and `B+1 ≤ 2E ≤ B+3`
advances to another such canonical state. -/
theorem advance : ∀ A C, 2 ≤ A → C + 1 ≤ 2 * A → 2 * A ≤ C + 3 →
    ∃ A' C', 2 ≤ A' ∧ C' + 1 ≤ 2 * A' ∧ 2 * A' ≤ C' + 3 ∧
      (⟨0, C, 0, 0, A⟩ : Q) [fm]⊢⁺ ⟨0, C', 0, 0, A'⟩ := by
  intro A C hA h1 h2
  obtain ⟨u, j, hj, rfl⟩ : ∃ u j, j < 3 ∧ C = 3 * u + j :=
    ⟨C / 3, C % 3, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod C 3).symm⟩
  obtain ⟨dr, hdr⟩ : ∃ dr, 3 * A = 4 * u + dr := ⟨3 * A - 4 * u, by omega⟩
  have hds : (⟨0, 3 * u + j, 0, 0, A⟩ : Q) [fm]⊢* ⟨0, j, dr, 2 * u, 0⟩ := by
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
  apply stepStar_not_halts_not_halts (c₂ := ⟨0, 2, 0, 0, 2⟩) (by execute fm 10)
  apply progress_nonhalt (fun q => ∃ A C, 2 ≤ A ∧ C + 1 ≤ 2 * A ∧ 2 * A ≤ C + 3 ∧
    q = (⟨0, C, 0, 0, A⟩ : Q))
  · rintro q ⟨A, C, hA, h1, h2, rfl⟩
    obtain ⟨A', C', hA', h1', h2', htr⟩ := advance A C hA h1 h2
    exact ⟨⟨0, C', 0, 0, A'⟩, ⟨A', C', hA', h1', h2', rfl⟩, htr⟩
  · exact ⟨2, 2, by norm_num, by norm_num, by norm_num, rfl⟩

end Sz23_694_unofficial_527
