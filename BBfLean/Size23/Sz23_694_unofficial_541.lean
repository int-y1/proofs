import BBfLean.FM
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# sz23_694_unofficial #541: [7/30, 9/77, 55/3, 8/11, 33/2]

Vector representation:
```
-1 -1 -1  1  0
 0  2  0 -1 -1
 0 -1  1  0  1
 3  0  0  0 -1
-1  1  0  0  1
```

This Fractran program doesn't halt.

Writing states as `(a,b,c,d,e)`, the orbit passes through the canonical family
`(0, 0, C, 0, E)` carrying the invariant `2E - C ∈ {1,2,3}`.  Each macro first
dumps `e` into `a` (tripled) via `R4`, then runs a `R5,R1,R3,R1,R1` descent whose
each block moves four units of `a` and three of `c` into two of `d`.  A
residue-specific tail (dispatched on `C mod 3`) drains the remaining `a` with a
short `R2,R3,R1` / `R3,R2,R1` loop, and a rebuild of interleaved `R3,R2` pairs
followed by an `R2` drain reconstructs the next canonical `c` and `e`.  The
induced map is the clean base-3 odometer `C' = C + ⌊C/3⌋ + 1`,
`E' = 2⌊C/3⌋ + 2`, so the size register grows by a factor `≈ 4/3` forever.  This
is the same abstract map as the matrix-similar #535, but #541 swaps the priority
of `55/3` and `9/77`, so the internal phase lemmas are fully re-derived (the
descent and dump port, the tails/rebuild/drain do not).  `advance` covers all
three residue classes and `progress_nonhalt` turns the covered transition table
into `¬halts`.

Author: Claude
Tokens used: 100140
-/

namespace Sz23_694_unofficial_541

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c+1, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b, c, d+1, e+1⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a+3, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d, e+1⟩
  | _ => none

/-- Dump phase (`R4` repeated): all of `e` moves into `a` (tripled). -/
theorem dump : ∀ E a c, (⟨a, 0, c, 0, E⟩ : Q) [fm]⊢* ⟨a + 3 * E, 0, c, 0, 0⟩ := by
  intro E; induction E with
  | zero => intro a c; rw [show a + 3 * 0 = a from by ring]; finish
  | succ E ih =>
    intro a c
    step fm
    apply stepStar_trans (ih (a + 3) c)
    rw [show (a + 3) + 3 * E = a + 3 * (E + 1) from by ring]; finish

/-- Descent (`R5,R1,R3,R1,R1` blocks): each block moves `4` out of `a` and `3`
out of `c`, growing `d` by `2`. -/
theorem descent : ∀ q a c d, (⟨a + 4 * q, 0, c + 3 * q, d, 0⟩ : Q) [fm]⊢* ⟨a, 0, c, d + 2 * q, 0⟩ := by
  intro q; induction q with
  | zero =>
    intro a c d
    rw [show a + 4 * 0 = a from by ring, show c + 3 * 0 = c from by ring,
        show d + 2 * 0 = d from by ring]; finish
  | succ q ih =>
    intro a c d
    rw [show a + 4 * (q + 1) = (a + 4 * q) + 4 from by ring,
        show c + 3 * (q + 1) = (c + 3 * q) + 3 from by ring]
    step fm; step fm; step fm; step fm; step fm
    apply stepStar_trans (ih a c (d + 2))
    rw [show (d + 2) + 2 * q = d + 2 * (q + 1) from by ring]; finish

/-- Rebuild phase (`R3,R2` blocks): drains `d` while growing `b` and `c` by `1`
per unit, keeping `e = 1`. -/
theorem rebuild : ∀ D b c, (⟨0, b, c, D, 1⟩ : Q) [fm]⊢* ⟨0, b + D, c + D, 0, 1⟩ := by
  intro D; induction D with
  | zero => intro b c; rw [show b + 0 = b from by ring, show c + 0 = c from by ring]; finish
  | succ D ih =>
    intro b c
    step fm; step fm
    apply stepStar_trans (ih (b + 1) (c + 1))
    rw [show b + (D + 1) = (b + 1) + D from by ring,
        show c + (D + 1) = (c + 1) + D from by ring]; finish

/-- `b`-drain (`R2` repeated): all of `b` moves into `c` and `e`. -/
theorem bdrain : ∀ b c e, (⟨0, b, c, 0, e⟩ : Q) [fm]⊢* ⟨0, 0, c + b, 0, e + b⟩ := by
  intro b; induction b with
  | zero => intro c e; rw [show c + 0 = c from by ring, show e + 0 = e from by ring]; finish
  | succ b ih =>
    intro c e
    step fm
    apply stepStar_trans (ih (c + 1) (e + 1))
    rw [show c + (b + 1) = (c + 1) + b from by ring,
        show e + (b + 1) = (e + 1) + b from by ring]; finish

/-- Rebuild followed by the closing `R2` drain. -/
theorem rebuildDrain : ∀ D b c, (⟨0, b, c, D, 1⟩ : Q) [fm]⊢* ⟨0, 0, c + b + 2 * D, 0, b + D + 1⟩ := by
  intro D b c
  apply stepStar_trans (rebuild D b c)
  rw [show c + b + 2 * D = (c + D) + (b + D) from by ring,
      show b + D + 1 = 1 + (b + D) from by ring]
  exact bdrain (b + D) (c + D) 1

/-- `a`-drain loop for residue `2` (`R2,R3,R1` per unit). -/
theorem adrainA : ∀ a D, (⟨a, 1, 0, D + 1, 0⟩ : Q) [fm]⊢* ⟨0, 1, 0, D + 1, 0⟩ := by
  intro a; induction a with
  | zero => intro D; finish
  | succ a ih => intro D; step fm; step fm; step fm; exact ih D

/-- `a`-drain loop for residue `1` (`R3,R2,R1` per unit, `b = 0`). -/
theorem adrainB : ∀ a D, (⟨a, 0, 0, D + 1, 1⟩ : Q) [fm]⊢* ⟨0, 0, 0, D + 1, 1⟩ := by
  intro a; induction a with
  | zero => intro D; finish
  | succ a ih => intro D; step fm; step fm; step fm; exact ih D

/-- `a`-drain loop for residue `0` (`R3,R2,R1` per unit, `b = 1`). -/
theorem adrainC : ∀ a D, (⟨a, 1, 0, D + 1, 1⟩ : Q) [fm]⊢* ⟨0, 1, 0, D + 1, 1⟩ := by
  intro a; induction a with
  | zero => intro D; finish
  | succ a ih => intro D; step fm; step fm; step fm; exact ih D

/-- Tail for `C ≡ 0 (mod 3)` (needs the `d`-register `≥ 1`, encoded as `d + 1`). -/
theorem tail0 : ∀ a d, (⟨a + 1, 0, 0, d + 1, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 2 * d + 3, 0, d + 3⟩ := by
  intro a d
  step fm
  apply stepStar_trans (adrainC a d)
  rw [show 2 * d + 3 = 0 + 1 + 2 * (d + 1) from by ring,
      show d + 3 = 1 + (d + 1) + 1 from by ring]
  exact rebuildDrain (d + 1) 1 0

/-- Tail for `C ≡ 1 (mod 3)`. -/
theorem tail1 : ∀ a d, (⟨a + 2, 0, 1, d, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 2 * d + 2, 0, d + 2⟩ := by
  intro a d
  step fm; step fm
  apply stepStar_trans (adrainB a d)
  rw [show 2 * d + 2 = 0 + 0 + 2 * (d + 1) from by ring,
      show d + 2 = 0 + (d + 1) + 1 from by ring]
  exact rebuildDrain (d + 1) 0 0

/-- Tail for `C ≡ 2 (mod 3)`. -/
theorem tail2 : ∀ a d, (⟨a + 3, 0, 2, d, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 2 * d + 3, 0, d + 2⟩ := by
  intro a d
  step fm; step fm; step fm; step fm
  apply stepStar_trans (adrainA a d)
  step fm
  rw [show 2 * d + 3 = 1 + 0 + 2 * (d + 1) from by ring,
      show d + 2 = 0 + (d + 1) + 1 from by ring]
  exact rebuildDrain (d + 1) 0 1

/-- Every canonical state `(0,0,C,0,E)` with `E ≥ 2` and `C+1 ≤ 2E ≤ C+3`
advances to another such canonical state. -/
theorem advance : ∀ C E, 2 ≤ E → C + 1 ≤ 2 * E → 2 * E ≤ C + 3 →
    ∃ C' E', 2 ≤ E' ∧ C' + 1 ≤ 2 * E' ∧ 2 * E' ≤ C' + 3 ∧
      (⟨0, 0, C, 0, E⟩ : Q) [fm]⊢⁺ ⟨0, 0, C', 0, E'⟩ := by
  intro C E hE h1 h2
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 3 ∧ C = 3 * q + r :=
    ⟨C / 3, C % 3, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod C 3).symm⟩
  obtain ⟨A, hA⟩ : ∃ A, 3 * E = A + 4 * q := ⟨3 * E - 4 * q, by omega⟩
  have hds : (⟨0, 0, 3 * q + r, 0, E⟩ : Q) [fm]⊢* ⟨A, 0, r, 2 * q, 0⟩ := by
    apply stepStar_trans (dump E 0 (3 * q + r))
    rw [show (0 : ℕ) + 3 * E = A + 4 * q from by omega, show 3 * q + r = r + 3 * q from by ring]
    have hde := descent q A r 0
    rw [show (0 : ℕ) + 2 * q = 2 * q from by ring] at hde
    exact hde
  interval_cases r
  · obtain ⟨w, rfl⟩ : ∃ w, q = w + 1 := ⟨q - 1, by omega⟩
    obtain ⟨a0, rfl⟩ : ∃ a0, A = a0 + 1 := ⟨A - 1, by omega⟩
    refine ⟨2 * (2 * w + 1) + 3, (2 * w + 1) + 3, by omega, by omega, by omega, ?_⟩
    apply stepStar_stepPlus_stepPlus hds
    rw [show 2 * (w + 1) = (2 * w + 1) + 1 from by ring]
    exact tail0 a0 (2 * w + 1)
  · obtain ⟨a1, rfl⟩ : ∃ a1, A = a1 + 2 := ⟨A - 2, by omega⟩
    refine ⟨2 * (2 * q) + 2, (2 * q) + 2, by omega, by omega, by omega, ?_⟩
    apply stepStar_stepPlus_stepPlus hds
    exact tail1 a1 (2 * q)
  · obtain ⟨a2, rfl⟩ : ∃ a2, A = a2 + 3 := ⟨A - 3, by omega⟩
    refine ⟨2 * (2 * q) + 3, (2 * q) + 2, by omega, by omega, by omega, ?_⟩
    apply stepStar_stepPlus_stepPlus hds
    exact tail2 a2 (2 * q)

/-- The machine does not halt. -/
theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨0, 0, 1, 0, 2⟩) (by execute fm 2)
  apply progress_nonhalt (fun q => ∃ C E, 2 ≤ E ∧ C + 1 ≤ 2 * E ∧ 2 * E ≤ C + 3 ∧
    q = (⟨0, 0, C, 0, E⟩ : Q))
  · rintro q ⟨C, E, hE, h1, h2, rfl⟩
    obtain ⟨C', E', hE', h1', h2', htr⟩ := advance C E hE h1 h2
    exact ⟨⟨0, 0, C', 0, E'⟩, ⟨C', E', hE', h1', h2', rfl⟩, htr⟩
  · exact ⟨1, 2, by norm_num, by norm_num, by norm_num, rfl⟩

end Sz23_694_unofficial_541
