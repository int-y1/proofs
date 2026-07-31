import BBfLean.FM
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# sz23_694_unofficial #531: [7/30, 4/77, 33/2, 125/11, 22/5]

Vector representation:
```
-1 -1 -1  1  0
 2  0  0 -1 -1
-1  1  0  0  1
 0  0  3  0 -1
 1  0 -1  0  1
```

This Fractran program doesn't halt.

This machine has the same five rules as the already-proven #527, but the two
"mover" rules `d,e ↦ a+2` and `a ↦ b,e+1` are swapped in priority, so `d,e` is
consumed eagerly.  Writing states as `(a,b,c,d,e)`, the orbit still passes through
the canonical family `(0, B, 0, 0, E)` with carry `2E-B ∈ {1,2,3}`, and the induced
`(B,E)`-map is the identical clean base-3 odometer: `E' = 2 + 2·⌊B/3⌋` and
`B' = 1 + (B mod 3) + 4·⌊B/3⌋`, so the size register grows by a factor `≈ 4/3`
forever.  The opening `dump` (`R4`, tripling `e` into `c`) and `descent`
(`Rc5,R1,Rde,R1,R1` blocks moving `3` out of `b`, `4` out of `c`, growing `d` by 2)
are unchanged from #527, but because `Rde` now outranks `Rab` the tail is an
interleaved `c`-elimination loop followed by an `Rde,Rab` "ascent" that drains `d`
into `a` and then `a` into `b`; these were re-derived here.  `advance` covers all
three residue classes and `progress_nonhalt` turns the covered transition table
into `¬halts`.

Author: Claude
Tokens used: 101599
-/

namespace Sz23_694_unofficial_531

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c+1, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b, c, d+1, e+1⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+3, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+1, b, c, d, e+1⟩
  | _ => none

/-- Dump phase (`R4` repeated): all of `e` moves into `c` (tripled). -/
theorem dump : ∀ A c d, (⟨0, c, d, 0, A⟩ : Q) [fm]⊢* ⟨0, c, d + 3 * A, 0, 0⟩ := by
  intro A; induction A with
  | zero => intro c d; rw [show d + 3 * 0 = d from by ring]; finish
  | succ A ih =>
    intro c d
    step fm
    apply stepStar_trans (ih c (d + 3))
    rw [show (d + 3) + 3 * A = d + 3 * (A + 1) from by ring]; finish

/-- Descent (`Rc5,R1,Rde,R1,R1` blocks): each block moves `3` out of `b` and `4`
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

/-- Pair phase of the ascent (`Rde,Rab` per unit): drains `d` into `a` and `b`. -/
theorem pairPhase : ∀ d a b, (⟨a, b, 0, d, 1⟩ : Q) [fm]⊢* ⟨a + d, b + d, 0, 0, 1⟩ := by
  intro d; induction d with
  | zero => intro a b; rw [show a + 0 = a from by ring, show b + 0 = b from by ring]; finish
  | succ d ih =>
    intro a b
    step fm; step fm
    apply stepStar_trans (ih (a + 1) (b + 1))
    rw [show a + 1 + d = a + (d + 1) from by ring, show b + 1 + d = b + (d + 1) from by ring]; finish

/-- Tail of the ascent (`Rab` repeated): drains `a` into `b`. -/
theorem aDrain : ∀ a b e, (⟨a, b, 0, 0, e⟩ : Q) [fm]⊢* ⟨0, a + b, 0, 0, a + e⟩ := by
  intro a; induction a with
  | zero => intro b e; rw [show 0 + b = b from by ring, show 0 + e = e from by ring]; finish
  | succ a ih =>
    intro b e
    step fm
    apply stepStar_trans (ih (b + 1) (e + 1))
    rw [show a + 1 + b = a + (b + 1) from by ring, show a + 1 + e = a + (e + 1) from by ring]; finish

/-- Combined ascent: `(a,b,0,d,1) ⊢* (0, a+b+2d, 0,0, a+d+1)`. -/
theorem ascent : ∀ d a b, (⟨a, b, 0, d, 1⟩ : Q) [fm]⊢* ⟨0, a + b + 2 * d, 0, 0, a + d + 1⟩ := by
  intro d a b
  apply stepStar_trans (pairPhase d a b)
  apply stepStar_trans (aDrain (a + d) (b + d) 1)
  rw [show (a + d) + (b + d) = a + b + 2 * d from by ring]; finish

/-- `c`-elimination loop for `B ≡ 2 (mod 3)` (`Rde,R1,Rab` per unit). -/
theorem loop2 : ∀ n D, (⟨0, 1, n, D + 1, 1⟩ : Q) [fm]⊢* ⟨0, 1, 0, D + 1, 1⟩ := by
  intro n; induction n with
  | zero => intro D; finish
  | succ n ih => intro D; step fm; step fm; step fm; exact ih D

/-- `c`-elimination loop for `B ≡ 1 (mod 3)` (`Rde,Rab,R1` per unit). -/
theorem loop1 : ∀ n D, (⟨0, 0, n, D + 1, 1⟩ : Q) [fm]⊢* ⟨0, 0, 0, D + 1, 1⟩ := by
  intro n; induction n with
  | zero => intro D; finish
  | succ n ih => intro D; step fm; step fm; step fm; exact ih D

/-- `c`-elimination loop for `B ≡ 0 (mod 3)` (`Rde,Rab,R1` per unit). -/
theorem loop0 : ∀ n D, (⟨1, 0, n, D + 1, 1⟩ : Q) [fm]⊢* ⟨1, 0, 0, D + 1, 1⟩ := by
  intro n; induction n with
  | zero => intro D; finish
  | succ n ih => intro D; step fm; step fm; step fm; exact ih D

/-- Tail for `B ≡ 2 (mod 3)`. -/
theorem tail2 : ∀ D C0, (⟨0, 2, C0 + 2, D, 0⟩ : Q) [fm]⊢⁺ ⟨0, 2 * D + 3, 0, 0, D + 2⟩ := by
  intro D C0
  step fm; step fm
  apply stepStar_trans (loop2 C0 D)
  apply stepStar_trans (ascent (D + 1) 0 1)
  rw [show 0 + 1 + 2 * (D + 1) = 2 * D + 3 from by ring, show 0 + (D + 1) + 1 = D + 2 from by ring]; finish

/-- Tail for `B ≡ 1 (mod 3)`. -/
theorem tail1 : ∀ D C0, (⟨0, 1, C0 + 2, D, 0⟩ : Q) [fm]⊢⁺ ⟨0, 2 * D + 2, 0, 0, D + 2⟩ := by
  intro D C0
  step fm; step fm
  apply stepStar_trans (loop1 C0 D)
  apply stepStar_trans (ascent (D + 1) 0 0)
  rw [show 0 + 0 + 2 * (D + 1) = 2 * D + 2 from by ring, show 0 + (D + 1) + 1 = D + 2 from by ring]; finish

/-- Tail for `B ≡ 0 (mod 3)` (needs the `d`-register `≥ 1`, encoded as `d + 1`). -/
theorem tail0 : ∀ d C0, (⟨0, 0, C0 + 1, d + 1, 0⟩ : Q) [fm]⊢⁺ ⟨0, 2 * d + 3, 0, 0, d + 3⟩ := by
  intro d C0
  step fm
  apply stepStar_trans (loop0 C0 d)
  apply stepStar_trans (ascent (d + 1) 1 0)
  rw [show 1 + 0 + 2 * (d + 1) = 2 * d + 3 from by ring, show 1 + (d + 1) + 1 = d + 3 from by ring]; finish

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
    obtain ⟨d, rfl⟩ : ∃ d, dr = d + 1 := ⟨dr - 1, by omega⟩
    refine ⟨(2 * w + 1) + 3, 2 * (2 * w + 1) + 3, by omega, by omega, by omega, ?_⟩
    apply stepStar_stepPlus_stepPlus hds
    rw [show 2 * (w + 1) = (2 * w + 1) + 1 from by ring]
    exact tail0 (2 * w + 1) d
  · obtain ⟨d, rfl⟩ : ∃ d, dr = d + 2 := ⟨dr - 2, by omega⟩
    refine ⟨2 * u + 2, 2 * (2 * u) + 2, by omega, by omega, by omega, ?_⟩
    apply stepStar_stepPlus_stepPlus hds
    exact tail1 (2 * u) d
  · obtain ⟨d, rfl⟩ : ∃ d, dr = d + 2 := ⟨dr - 2, by omega⟩
    refine ⟨2 * u + 2, 2 * (2 * u) + 3, by omega, by omega, by omega, ?_⟩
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

end Sz23_694_unofficial_531
