import BBfLean.FM
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# sz23_694_unofficial #333: [4/15, 3/154, 35/2, 1331/5, 10/11]

Vector representation:
```
 2 -1 -1  0  0
-1  1  0 -1 -1
-1  0  1  1  0
 0  0 -1  0  3
 1  0  1  0 -1
```

This Fractran program doesn't halt.

Writing states as `(a,b,c,d,e)`, the orbit passes through the canonical family
`(0, 0, C, D, 0)` with `D ∈ {2C-3, 2C-2, 2C-1}` (a carry `k = 2C-D ∈ {1,2,3}`).
A naive look at the induced `(C,D)`-map is Collatz-like, but widening the family
with this carry turns it into a clean base-3 odometer dispatched on `D mod 3`.
From `(0,0,C,D,0)` the machine first drains `c` into `e` (`R4`, giving `e = 3C`),
then runs a `grind` of `R5,R1,R2,R2,R2` super-blocks (each moving `3` out of `d`
and `4` out of `e` while growing `b` by `2`), a residue-selected tail, an
`e`-draining loop (`R3,R1,R2`), an `ascent` (`R3,R1` rounds turning `b` into `a`
and `d`), and a final `R3` chain, reaching `(0,0,C',D',0)` with
`C' = 2·⌊D/3⌋ + 2` and `D' = 4·⌊D/3⌋ + 1 + (D mod 3)`.  The new carry is
`2C'-D' = 3 - (D mod 3) ∈ {1,2,3}`, so the carry never escapes `{1,2,3}` and the
size register grows by a factor `≈ 4/3` forever.  No global invariant is left
unproven; `advance` covers all three residue classes and `progress_nonhalt` turns
the covered transition table into `¬halts`.

Author: Claude
Tokens used: 153581
-/

namespace Sz23_694_unofficial_333

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d+1, e+1⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+1, d+1, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b, c, d, e+3⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a+1, b, c+1, d, e⟩
  | _ => none

/-- Descent (`R4` repeated): all of `c` moves into `e` (tripled). -/
theorem descent : ∀ C d e, (⟨0, 0, C, d, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, d, e + 3 * C⟩ := by
  intro C
  induction C with
  | zero => intro d e; simp only [Nat.mul_zero, Nat.add_zero]; finish
  | succ C ih =>
    intro d e
    step fm
    rw [show e + 3 * (C + 1) = (e + 3) + 3 * C from by ring]
    exact ih d (e + 3)

/-- First grind super-block (`b = 0` case): `R5,R2,R1,R2,R2`. -/
theorem firstblock : ∀ d e, (⟨0, 0, 0, d + 3, e + 4⟩ : Q) [fm]⊢* ⟨0, 2, 0, d, e⟩ := by
  intro d e; step fm; step fm; step fm; step fm; step fm; finish

/-- Grind super-block (`b ≥ 1` case): `R5,R1,R2,R2,R2`, moving `3` out of `d`,
`4` out of `e`, and growing `b` by `2`. -/
theorem blockB : ∀ b d e, (⟨0, b + 2, 0, d + 3, e + 4⟩ : Q) [fm]⊢* ⟨0, b + 4, 0, d, e⟩ := by
  intro b d e; step fm; step fm; step fm; step fm; step fm; finish

/-- Iterated grind super-blocks starting from `b ≥ 2`. -/
theorem grindB : ∀ n b d e, (⟨0, b + 2, 0, d + 3 * n, e + 4 * n⟩ : Q) [fm]⊢* ⟨0, (b + 2) + 2 * n, 0, d, e⟩ := by
  intro n
  induction n with
  | zero => intro b d e; simp only [Nat.mul_zero, Nat.add_zero]; finish
  | succ n ih =>
    intro b d e
    rw [show d + 3 * (n + 1) = (d + 3) + 3 * n from by ring,
        show e + 4 * (n + 1) = (e + 4) + 4 * n from by ring]
    apply stepStar_trans (ih b (d + 3) (e + 4))
    rw [show (b + 2) + 2 * n = (b + 2 * n) + 2 from by ring]
    apply stepStar_trans (blockB (b + 2 * n) d e)
    rw [show (b + 2) + 2 * (n + 1) = (b + 2 * n) + 4 from by ring]
    finish

/-- Full grind: from `(0,0,0,D,E)` with `D = d + 3(n+1)`, `E = e + 4(n+1)`. -/
theorem grind : ∀ n d e, (⟨0, 0, 0, d + 3 * (n + 1), e + 4 * (n + 1)⟩ : Q) [fm]⊢* ⟨0, 2 * (n + 1), 0, d, e⟩ := by
  intro n d e
  rw [show d + 3 * (n + 1) = (d + 3 * n) + 3 from by ring,
      show e + 4 * (n + 1) = (e + 4 * n) + 4 from by ring]
  apply stepStar_trans (firstblock (d + 3 * n) (e + 4 * n))
  rw [show 2 * (n + 1) = 2 + 2 * n from by ring]
  exact grindB n 0 d e

/-- `e`-draining loop (`R3,R1,R2`): `a` and `b` stay fixed. -/
theorem loop : ∀ e a b, (⟨a + 1, b + 1, 0, 0, e⟩ : Q) [fm]⊢* ⟨a + 1, b + 1, 0, 0, 0⟩ := by
  intro e
  induction e with
  | zero => intro a b; finish
  | succ e ih =>
    intro a b
    step fm; step fm; step fm
    exact ih a b

/-- Ascent (`R3,R1` rounds): each round turns one `b` into one `a` and one `d`. -/
theorem ascent : ∀ b a d, (⟨a + 1, b, 0, d, 0⟩ : Q) [fm]⊢* ⟨a + 1 + b, 0, 0, d + b, 0⟩ := by
  intro b
  induction b with
  | zero => intro a d; simp only [Nat.add_zero]; finish
  | succ b ih =>
    intro a d
    step fm; step fm
    rw [show a + 1 + (b + 1) = (a + 1) + 1 + b from by ring,
        show d + (b + 1) = (d + 1) + b from by ring]
    exact ih (a + 1) (d + 1)

/-- Final `R3` chain: `a` is dumped into `c` and `d`. -/
theorem final : ∀ A c d, (⟨A, 0, c, d, 0⟩ : Q) [fm]⊢* ⟨0, 0, c + A, d + A, 0⟩ := by
  intro A
  induction A with
  | zero => intro c d; simp only [Nat.add_zero]; finish
  | succ A ih =>
    intro c d
    step fm
    rw [show c + (A + 1) = (c + 1) + A from by ring,
        show d + (A + 1) = (d + 1) + A from by ring]
    exact ih (c + 1) (d + 1)

/-- Loop + ascent + final: drain `e`, then grow the next canonical state. -/
theorem finish_macro : ∀ e a b, (⟨a + 1, b + 1, 0, 0, e⟩ : Q) [fm]⊢* ⟨0, 0, a + b + 2, a + 2 * b + 3, 0⟩ := by
  intro e a b
  apply stepStar_trans (loop e a b)
  apply stepStar_trans (ascent (b + 1) a 0)
  rw [show a + 1 + (b + 1) = a + b + 2 from by ring, show 0 + (b + 1) = b + 1 from by ring]
  apply stepStar_trans (final (a + b + 2) 0 (b + 1))
  rw [show 0 + (a + b + 2) = a + b + 2 from by ring,
      show (b + 1) + (a + b + 2) = a + 2 * b + 3 from by ring]
  finish

/-- Tail for `D ≡ 0 (mod 3)`. -/
theorem tail0 : ∀ n f, 1 ≤ f → (⟨0, 2 * n + 2, 0, 0, f⟩ : Q) [fm]⊢⁺ ⟨0, 0, 2 * n + 4, 4 * n + 5, 0⟩ := by
  intro n f hf
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  step fm; step fm
  have h := finish_macro g 2 (2 * n)
  rw [show 2 + 2 * n + 2 = 2 * n + 4 from by ring, show 2 + 2 * (2 * n) + 3 = 4 * n + 5 from by ring] at h
  exact h

/-- Tail for `D ≡ 1 (mod 3)`. -/
theorem tail1 : ∀ n f, 2 ≤ f → (⟨0, 2 * n + 2, 0, 1, f⟩ : Q) [fm]⊢⁺ ⟨0, 0, 2 * n + 4, 4 * n + 6, 0⟩ := by
  intro n f hf
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 2 := ⟨f - 2, by omega⟩
  step fm; step fm; step fm
  have h := finish_macro g 1 (2 * n + 1)
  rw [show 1 + (2 * n + 1) + 2 = 2 * n + 4 from by ring,
      show 1 + 2 * (2 * n + 1) + 3 = 4 * n + 6 from by ring] at h
  exact h

/-- Tail for `D ≡ 2 (mod 3)`. -/
theorem tail2 : ∀ n f, 3 ≤ f → (⟨0, 2 * n + 2, 0, 2, f⟩ : Q) [fm]⊢⁺ ⟨0, 0, 2 * n + 4, 4 * n + 7, 0⟩ := by
  intro n f hf
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 3 := ⟨f - 3, by omega⟩
  step fm; step fm; step fm; step fm
  have h := finish_macro g 0 (2 * n + 2)
  rw [show 0 + (2 * n + 2) + 2 = 2 * n + 4 from by ring,
      show 0 + 2 * (2 * n + 2) + 3 = 4 * n + 7 from by ring] at h
  exact h

/-- Every canonical state `(0,0,C,D,0)` with `2 ≤ C`, `D+1 ≤ 2C ≤ D+3`, `3 ≤ D`
advances to another such canonical state. -/
theorem advance : ∀ C D, 2 ≤ C → D + 1 ≤ 2 * C → 2 * C ≤ D + 3 → 3 ≤ D →
    ∃ C' D', 2 ≤ C' ∧ D' + 1 ≤ 2 * C' ∧ 2 * C' ≤ D' + 3 ∧ 3 ≤ D' ∧
      (⟨0, 0, C, D, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, C', D', 0⟩ := by
  intro C D hC h1 h2 hD
  obtain ⟨m, j, hj, rfl⟩ : ∃ m j, j < 3 ∧ D = 3 * m + j :=
    ⟨D / 3, D % 3, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod D 3).symm⟩
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  obtain ⟨f, hf⟩ : ∃ f, 3 * C = f + 4 * (n + 1) := ⟨3 * C - 4 * (n + 1), by omega⟩
  have hpre : (⟨0, 0, C, 3 * (n + 1) + j, 0⟩ : Q) [fm]⊢* ⟨0, 2 * (n + 1), 0, j, f⟩ := by
    apply stepStar_trans (descent C (3 * (n + 1) + j) 0)
    rw [show (0 : ℕ) + 3 * C = f + 4 * (n + 1) from by omega,
        show 3 * (n + 1) + j = j + 3 * (n + 1) from by ring]
    exact grind n j f
  interval_cases j
  · refine ⟨2 * n + 4, 4 * n + 5, by omega, by omega, by omega, by omega, ?_⟩
    exact stepStar_stepPlus_stepPlus hpre (tail0 n f (by omega))
  · refine ⟨2 * n + 4, 4 * n + 6, by omega, by omega, by omega, by omega, ?_⟩
    exact stepStar_stepPlus_stepPlus hpre (tail1 n f (by omega))
  · refine ⟨2 * n + 4, 4 * n + 7, by omega, by omega, by omega, by omega, ?_⟩
    exact stepStar_stepPlus_stepPlus hpre (tail2 n f (by omega))

/-- The machine does not halt. -/
theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨0, 0, 2, 3, 0⟩) (by execute fm 29)
  apply progress_nonhalt (fun q => ∃ C D, 2 ≤ C ∧ D + 1 ≤ 2 * C ∧ 2 * C ≤ D + 3 ∧ 3 ≤ D ∧
    q = (⟨0, 0, C, D, 0⟩ : Q))
  · rintro q ⟨C, D, hC, h1, h2, hD, rfl⟩
    obtain ⟨C', D', hC', h1', h2', hD', htr⟩ := advance C D hC h1 h2 hD
    exact ⟨⟨0, 0, C', D', 0⟩, ⟨C', D', hC', h1', h2', hD', rfl⟩, htr⟩
  · exact ⟨2, 3, by norm_num, by norm_num, by norm_num, by norm_num, rfl⟩

end Sz23_694_unofficial_333
