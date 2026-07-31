import BBfLean.FM
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# sz23_694_unofficial #79: [1/6, 175/2, 4/33, 3/7, 121/5, 3/11]

Vector representation:
```
-1 -1  0  0  0
-1  0  2  1  0
 2 -1  0  0 -1
 0  1  0 -1  0
 0  0 -1  0  2
 0  1  0  0 -1
```

This Fractran program doesn't halt.

## Orbit structure

From the start state the machine reaches the "pure `e`" canonical state
`(0,0,0,0,17)`, and thereafter it runs through the family `(0,0,0,0,E)` with `E`
odd and `E ≥ 3`. The `e = E` count is expanded into the `c`/`d` registers, `d`
is drained into `b`, a six-per-`c` `b`-drain reduces `b` (its residue `E mod 6`
picks the endgame), and finally `c` is drained back into `e`. Writing `E`
according to its residue mod 6 (only `1,3,5` occur, since `E` is odd), every
canonical state advances by a clean affine map to another odd `E' ≥ 3`:

* `E = 6n+3 ↦ 46n+15`
* `E = 6n+5 ↦ 46n+47`
* `E = 6n+7 ↦ 46n+59`

The multiplier is `≈ 23/3 > 1`, so `E` grows on every macro-step, stays odd, and
never collapses: the machine runs forever.

Author: Claude Opus 4.8
Tokens used: 128932
-/

namespace Sz23_694_unofficial_79

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+2, d+1, e⟩
  | ⟨a, b+1, c, d, e+1⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b, c, d, e+2⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b+1, c, d, e⟩
  | _ => none

/-- Pump round (`R2,R2,R4,R3`): while `e ≥ 1`, each unit of `e` grows `c` by four
and `d` by one. -/
theorem pump : ∀ f C D, (⟨2, 0, C, D, f⟩ : Q) [fm]⊢* ⟨2, 0, C + 4 * f, D + f, 0⟩ := by
  intro f; induction f with
  | zero => intro C D; rw [show C + 4 * 0 = C from by ring, show D + 0 = D from by ring]; finish
  | succ f ih =>
    intro C D
    step fm; step fm; step fm; step fm
    apply stepStar_trans (ih (C + 4) (D + 1))
    rw [show (C + 4) + 4 * f = C + 4 * (f + 1) from by ring,
      show (D + 1) + f = D + (f + 1) from by ring]; finish

/-- Expand phase: `(0,0,0,0,m+2) ⊢⁺ (0,0,4m+4,m+2,0)`. -/
theorem phase1 (m : ℕ) : (⟨0, 0, 0, 0, m + 2⟩ : Q) [fm]⊢⁺ ⟨0, 0, 4 * m + 4, m + 2, 0⟩ := by
  step fm; step fm
  apply stepStar_trans (pump m 0 0)
  rw [show (0 : ℕ) + 4 * m = 4 * m from by ring, show (0 : ℕ) + m = m from by ring]
  step fm; step fm
  rw [show (4 * m + 2) + 2 = 4 * m + 4 from by ring, show (m + 1) + 1 = m + 2 from by ring]; finish

/-- `d`-drain (`R4` repeated): all of `d` moves into `b`. -/
theorem phase2 : ∀ D b C, (⟨0, b, C, D, 0⟩ : Q) [fm]⊢* ⟨0, b + D, C, 0, 0⟩ := by
  intro D; induction D with
  | zero => intro b C; rw [show b + 0 = b from by ring]; finish
  | succ D ih =>
    intro b C
    step fm
    apply stepStar_trans (ih (b + 1) C)
    rw [show (b + 1) + D = b + (D + 1) from by ring]; finish

/-- One `b`-drain super-round (`R5,R3,R1,R1,R3,R1,R1`): spends one `c` to remove
six `b`. -/
theorem bround1 (b c : ℕ) : (⟨0, b + 6, c + 1, 0, 0⟩ : Q) [fm]⊢* ⟨0, b, c, 0, 0⟩ := by
  step fm; step fm; step fm; step fm; step fm; step fm; step fm; finish

/-- `b`-drain (`n` super-rounds): removes `6n` from `b` and `n` from `c`. -/
theorem bround (n b c : ℕ) : (⟨0, b + 6 * n, c + n, 0, 0⟩ : Q) [fm]⊢* ⟨0, b, c, 0, 0⟩ := by
  induction n with
  | zero => rw [show b + 6 * 0 = b from by ring, show c + 0 = c from by ring]; finish
  | succ n ih =>
    rw [show b + 6 * (n + 1) = (b + 6 * n) + 6 from by ring,
      show c + (n + 1) = (c + n) + 1 from by ring]
    exact stepStar_trans (bround1 (b + 6 * n) (c + n)) ih

/-- Endgame for `b = 3` (`R5,R3,R1,R1`): produces a `(0,0,c,0,1)` drain state. -/
theorem end3 (c : ℕ) : (⟨0, 3, c + 1, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, c, 0, 1⟩ := by
  step fm; step fm; step fm; step fm; finish

/-- Endgame for `b = 1`: reduces to the `b = 3` endgame with `c` grown by seven. -/
theorem end1 (c : ℕ) : (⟨0, 1, c + 1, 0, 0⟩ : Q) [fm]⊢* ⟨0, 3, c + 8, 0, 0⟩ := by
  step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm
  finish

/-- Endgame for `b = 5`: reduces to the `b = 1` endgame with `c` grown by one. -/
theorem end5 (c : ℕ) : (⟨0, 5, c + 1, 0, 0⟩ : Q) [fm]⊢* ⟨0, 1, c + 2, 0, 0⟩ := by
  step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm; finish

/-- Final drain (`R5` repeated): all of `c` moves into `e`. -/
theorem drain : ∀ c e, (⟨0, 0, c, 0, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, 0, e + 2 * c⟩ := by
  intro c; induction c with
  | zero => intro e; rw [show e + 2 * 0 = e from by ring]; finish
  | succ c ih =>
    intro e
    step fm
    apply stepStar_trans (ih (e + 2))
    rw [show (e + 2) + 2 * c = e + 2 * (c + 1) from by ring]; finish

/-- Canonical advance for `E ≡ 3 (mod 6)`: `6n+3 ↦ 46n+15`. -/
theorem macro_j3 (n : ℕ) : (⟨0, 0, 0, 0, 6 * n + 3⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 0, 46 * n + 15⟩ := by
  rw [show 6 * n + 3 = (6 * n + 1) + 2 from by ring]
  apply stepPlus_stepStar_stepPlus (phase1 (6 * n + 1))
  rw [show 4 * (6 * n + 1) + 4 = 24 * n + 8 from by ring,
    show (6 * n + 1) + 2 = 6 * n + 3 from by ring]
  apply stepStar_trans (phase2 (6 * n + 3) 0 (24 * n + 8))
  rw [show (0 : ℕ) + (6 * n + 3) = 3 + 6 * n from by ring,
    show 24 * n + 8 = (23 * n + 8) + n from by ring]
  apply stepStar_trans (bround n 3 (23 * n + 8))
  rw [show 23 * n + 8 = (23 * n + 7) + 1 from by ring]
  apply stepStar_trans (end3 (23 * n + 7))
  apply stepStar_trans (drain (23 * n + 7) 1)
  rw [show 1 + 2 * (23 * n + 7) = 46 * n + 15 from by ring]; finish

/-- Canonical advance for `E ≡ 5 (mod 6)`: `6n+5 ↦ 46n+47`. -/
theorem macro_j5 (n : ℕ) : (⟨0, 0, 0, 0, 6 * n + 5⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 0, 46 * n + 47⟩ := by
  rw [show 6 * n + 5 = (6 * n + 3) + 2 from by ring]
  apply stepPlus_stepStar_stepPlus (phase1 (6 * n + 3))
  rw [show 4 * (6 * n + 3) + 4 = 24 * n + 16 from by ring,
    show (6 * n + 3) + 2 = 6 * n + 5 from by ring]
  apply stepStar_trans (phase2 (6 * n + 5) 0 (24 * n + 16))
  rw [show (0 : ℕ) + (6 * n + 5) = 5 + 6 * n from by ring,
    show 24 * n + 16 = (23 * n + 16) + n from by ring]
  apply stepStar_trans (bround n 5 (23 * n + 16))
  rw [show 23 * n + 16 = (23 * n + 15) + 1 from by ring]
  apply stepStar_trans (end5 (23 * n + 15))
  rw [show 23 * n + 17 = (23 * n + 16) + 1 from by ring]
  apply stepStar_trans (end1 (23 * n + 16))
  rw [show (23 * n + 16) + 8 = (23 * n + 23) + 1 from by ring]
  apply stepStar_trans (end3 (23 * n + 23))
  apply stepStar_trans (drain (23 * n + 23) 1)
  rw [show 1 + 2 * (23 * n + 23) = 46 * n + 47 from by ring]; finish

/-- Canonical advance for `E ≡ 1 (mod 6)`: `6n+7 ↦ 46n+59`. -/
theorem macro_j1 (n : ℕ) : (⟨0, 0, 0, 0, 6 * n + 7⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 0, 46 * n + 59⟩ := by
  rw [show 6 * n + 7 = (6 * n + 5) + 2 from by ring]
  apply stepPlus_stepStar_stepPlus (phase1 (6 * n + 5))
  rw [show 4 * (6 * n + 5) + 4 = 24 * n + 24 from by ring,
    show (6 * n + 5) + 2 = 6 * n + 7 from by ring]
  apply stepStar_trans (phase2 (6 * n + 7) 0 (24 * n + 24))
  rw [show (0 : ℕ) + (6 * n + 7) = 1 + 6 * (n + 1) from by ring,
    show 24 * n + 24 = (23 * n + 23) + (n + 1) from by ring]
  apply stepStar_trans (bround (n + 1) 1 (23 * n + 23))
  rw [show 23 * n + 23 = (23 * n + 22) + 1 from by ring]
  apply stepStar_trans (end1 (23 * n + 22))
  rw [show (23 * n + 22) + 8 = (23 * n + 29) + 1 from by ring]
  apply stepStar_trans (end3 (23 * n + 29))
  apply stepStar_trans (drain (23 * n + 29) 1)
  rw [show 1 + 2 * (23 * n + 29) = 46 * n + 59 from by ring]; finish

/-- Every canonical state `(0,0,0,0,E)` with `E` odd and `E ≥ 3` advances to
another such canonical state. -/
theorem advance (E : ℕ) (hodd : E % 2 = 1) (hE : 3 ≤ E) :
    ∃ E', E' % 2 = 1 ∧ 3 ≤ E' ∧ (⟨0, 0, 0, 0, E⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 0, E'⟩ := by
  obtain ⟨n, j, hj, rfl⟩ : ∃ n j, j < 6 ∧ E = 6 * n + j :=
    ⟨E / 6, E % 6, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod E 6).symm⟩
  interval_cases j
  · exfalso; omega
  · obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [show 6 * (n + 1) + 1 = 6 * n + 7 from by ring]
    exact ⟨46 * n + 59, by omega, by omega, macro_j1 n⟩
  · exfalso; omega
  · exact ⟨46 * n + 15, by omega, by omega, macro_j3 n⟩
  · exfalso; omega
  · exact ⟨46 * n + 47, by omega, by omega, macro_j5 n⟩

/-- The machine does not halt. -/
theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨0, 0, 0, 0, 17⟩) (by execute fm 25)
  apply progress_nonhalt (fun q => ∃ E, E % 2 = 1 ∧ 3 ≤ E ∧ q = (⟨0, 0, 0, 0, E⟩ : Q))
  · rintro q ⟨E, hodd, hE, rfl⟩
    obtain ⟨E', h1, h2, htr⟩ := advance E hodd hE
    exact ⟨⟨0, 0, 0, 0, E'⟩, ⟨E', h1, h2, rfl⟩, htr⟩
  · exact ⟨17, by norm_num, by norm_num, rfl⟩

end Sz23_694_unofficial_79
