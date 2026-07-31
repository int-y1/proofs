import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #258: [28/15, 9/22, 1225/2, 11/7, 2/5]

Vector representation:
```
 2 -1 -1  1  0
-1  2  0  0 -1
-1  0  2  2  0
 0  0  0 -1  1
 1  0 -1  0  0
```

This Fractran program doesn't halt.

The reachable orbit visits canonical states of the form `(0,0,C,D,0)`. Widening
the family with the second coordinate `D` (rather than tracking `C` alone, whose
induced map looks Collatz-like) turns the machine into a clean two-parameter affine
map `(C,D) ↦ (C + 4D + 1, 8D + 2)`. Each macro step (1) moves `D` from register `d`
into `e` (rule R4), (2) runs `⌊C/2⌋` interleaved `R5,R2,R1,R1` rounds that pair `c`
down against `e` while pumping `a`, (3) drains the remaining `e` into `b` (rule R2),
(4) runs `R3,R1,R1` rounds pairing `b` down while pumping `d`, and (5) drains `a`
back into `c` and `d` (rule R3), landing on the next canonical state. The residue of
`C` mod 2 only changes a short settling tail (an extra `c=1`/`b=1` leftover for even
`C`); both parities obey the same affine map. The linear invariant `D + 4 ≤ 2C` (with
`C ≤ 2D + 1`) is preserved and guarantees each macro completes, so the family is
closed and the machine steps forever.

Author: Claude Opus 4.8
Tokens used: 125361
-/

namespace Sz23_694_unofficial_258

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+2, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e+1⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+2, d+2, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+1, b, c, d, e⟩
  | _ => none

/-- Phase A: rule R4 transfers register `d` into `e`. -/
theorem phaseA : ∀ D C e, (⟨0, 0, C, D, e⟩ : Q) [fm]⊢* ⟨0, 0, C, 0, e + D⟩ := by
  intro D; induction D with
  | zero => intro C e; rw [show e + 0 = e from by ring]; finish
  | succ D ih =>
    intro C e
    step fm
    apply stepStar_trans (ih C (e + 1))
    rw [show (e + 1) + D = e + (D + 1) from by ring]; finish

/-- Phase B rounds: each `R2,R1,R1` round removes `2` from `c` and `1` from `e`,
adding `3` to `a` and `2` to `d`. -/
theorem roundsB : ∀ j a c d e, (⟨a + 1, 0, 2 * j + c, d, j + e⟩ : Q) [fm]⊢*
    ⟨a + 1 + 3 * j, 0, c, d + 2 * j, e⟩ := by
  intro j; induction j with
  | zero =>
    intro a c d e
    rw [show 2 * 0 + c = c from by ring, show 0 + e = e from by ring,
      show a + 1 + 3 * 0 = a + 1 from by ring, show d + 2 * 0 = d from by ring]; finish
  | succ j ih =>
    intro a c d e
    rw [show 2 * (j + 1) + c = (2 * j + c) + 1 + 1 from by ring,
      show (j + 1) + e = (j + e) + 1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (a + 3) c (d + 2) e)
    rw [show (a + 3) + 1 + 3 * j = a + 1 + 3 * (j + 1) from by ring,
      show (d + 2) + 2 * j = d + 2 * (j + 1) from by ring]; finish

/-- Phase B tail: rule R2 drains register `e` into `b`. -/
theorem drainE : ∀ e a b d, (⟨a + e, b, 0, d, e⟩ : Q) [fm]⊢* ⟨a, b + 2 * e, 0, d, 0⟩ := by
  intro e; induction e with
  | zero => intro a b d; rw [show a + 0 = a from by ring, show b + 2 * 0 = b from by ring]; finish
  | succ e ih =>
    intro a b d
    rw [show a + (e + 1) = (a + e) + 1 from by ring]
    step fm
    apply stepStar_trans (ih a (b + 2) d)
    rw [show (b + 2) + 2 * e = b + 2 * (e + 1) from by ring]; finish

/-- Phase C rounds: each `R3,R1,R1` round removes `2` from `b`, adding `3` to `a`
and `4` to `d`. -/
theorem roundsC : ∀ j a b d, (⟨a + 1, 2 * j + b, 0, d, 0⟩ : Q) [fm]⊢*
    ⟨a + 1 + 3 * j, b, 0, d + 4 * j, 0⟩ := by
  intro j; induction j with
  | zero =>
    intro a b d
    rw [show 2 * 0 + b = b from by ring, show a + 1 + 3 * 0 = a + 1 from by ring,
      show d + 4 * 0 = d from by ring]; finish
  | succ j ih =>
    intro a b d
    rw [show 2 * (j + 1) + b = (2 * j + b) + 1 + 1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (a + 3) b (d + 4))
    rw [show (a + 3) + 1 + 3 * j = a + 1 + 3 * (j + 1) from by ring,
      show (d + 4) + 4 * j = d + 4 * (j + 1) from by ring]; finish

/-- Phase D: rule R3 drains register `a` into `c` and `d`. -/
theorem drainA : ∀ a c d, (⟨a, 0, c, d, 0⟩ : Q) [fm]⊢* ⟨0, 0, c + 2 * a, d + 2 * a, 0⟩ := by
  intro a; induction a with
  | zero => intro c d; rw [show c + 2 * 0 = c from by ring, show d + 2 * 0 = d from by ring]; finish
  | succ a ih =>
    intro c d
    step fm
    apply stepStar_trans (ih (c + 2) (d + 2))
    rw [show (c + 2) + 2 * a = c + 2 * (a + 1) from by ring,
      show (d + 2) + 2 * a = d + 2 * (a + 1) from by ring]; finish

/-- Macro for odd `C = 2k+1`. -/
theorem macroOdd (k G : ℕ) (h : G ≤ 3 * k) :
    (⟨0, 0, 2 * k + 1, k + G, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 6 * k + 4 * G + 2, 8 * k + 8 * G + 2, 0⟩ := by
  apply stepStar_stepPlus_stepPlus (phaseA (k + G) (2 * k + 1) 0)
  simp only [Nat.zero_add]
  step fm
  apply stepStar_trans (roundsB k 0 0 0 G)
  simp only [Nat.zero_add]
  rw [show 1 + 3 * k = (1 + 3 * k - G) + G from by omega]
  apply stepStar_trans (drainE G (1 + 3 * k - G) 0 (2 * k))
  simp only [Nat.zero_add]
  rw [show 1 + 3 * k - G = (3 * k - G) + 1 from by omega]
  apply stepStar_trans (roundsC G (3 * k - G) 0 (2 * k))
  rw [show (3 * k - G) + 1 + 3 * G = 1 + 3 * k + 2 * G from by omega]
  apply stepStar_trans (drainA (1 + 3 * k + 2 * G) 0 (2 * k + 4 * G))
  rw [show 0 + 2 * (1 + 3 * k + 2 * G) = 6 * k + 4 * G + 2 from by ring,
    show (2 * k + 4 * G) + 2 * (1 + 3 * k + 2 * G) = 8 * k + 8 * G + 2 from by ring]; finish

/-- Macro for even `C = 2(K+1)`. -/
theorem macroEven (K G : ℕ) (h : G ≤ 3 * K + 1) :
    (⟨0, 0, 2 * K + 2, (K + 1) + G, 0⟩ : Q) [fm]⊢⁺
      ⟨0, 0, 6 * K + 4 * G + 7, 8 * K + 8 * G + 10, 0⟩ := by
  apply stepStar_stepPlus_stepPlus (phaseA ((K + 1) + G) (2 * K + 2) 0)
  simp only [Nat.zero_add]
  rw [show 2 * K + 2 = (2 * K + 1) + 1 from by ring]
  step fm
  rw [show K + 1 + G = K + (G + 1) from by ring]
  apply stepStar_trans (roundsB K 0 1 0 (G + 1))
  simp only [Nat.zero_add]
  rw [show 1 + 3 * K = 3 * K + 1 from by ring]
  step fm; step fm
  rw [show 3 * K + 2 = (3 * K + 2 - G) + G from by omega]
  apply stepStar_trans (drainE G (3 * K + 2 - G) 1 (2 * K + 1))
  rw [show 3 * K + 2 - G = (3 * K + 1 - G) + 1 from by omega,
    show 1 + 2 * G = 2 * G + 1 from by ring]
  apply stepStar_trans (roundsC G (3 * K + 1 - G) 1 (2 * K + 1))
  rw [show (3 * K + 1 - G) + 1 + 3 * G = (3 * K + 1 + 2 * G) + 1 from by omega]
  step fm; step fm
  rw [show 3 * K + 1 + 2 * G + 2 = 3 * K + 3 + 2 * G from by ring,
    show 2 * K + 1 + 4 * G + 2 + 1 = 2 * K + 4 + 4 * G from by ring]
  apply stepStar_trans (drainA (3 * K + 3 + 2 * G) 1 (2 * K + 4 + 4 * G))
  rw [show 1 + 2 * (3 * K + 3 + 2 * G) = 6 * K + 4 * G + 7 from by ring,
    show (2 * K + 4 + 4 * G) + 2 * (3 * K + 3 + 2 * G) = 8 * K + 8 * G + 10 from by ring]; finish

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨0, 0, 11, 18, 0⟩ : Q)) (by execute fm 17)
  apply progress_nonhalt (P := fun q ↦ ∃ C D,
    q = (⟨0, 0, C, D, 0⟩ : Q) ∧ 2 ≤ C ∧ D + 4 ≤ 2 * C ∧ C ≤ 2 * D + 1)
  · rintro q ⟨C, D, rfl, hC, h1, h2⟩
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' C
    · -- even C = 2k
      rcases k with _ | K
      · omega
      · obtain ⟨G, rfl⟩ : ∃ G, D = (K + 1) + G := ⟨D - (K + 1), by omega⟩
        refine ⟨⟨0, 0, 6 * K + 4 * G + 7, 8 * K + 8 * G + 10, 0⟩,
          ⟨_, _, rfl, by omega, by omega, by omega⟩, ?_⟩
        rw [show 2 * (K + 1) = 2 * K + 2 from by ring]
        exact macroEven K G (by omega)
    · -- odd C = 2k+1
      obtain ⟨G, rfl⟩ : ∃ G, D = k + G := ⟨D - k, by omega⟩
      refine ⟨⟨0, 0, 6 * k + 4 * G + 2, 8 * k + 8 * G + 2, 0⟩,
        ⟨_, _, rfl, by omega, by omega, by omega⟩, ?_⟩
      exact macroOdd k G (by omega)
  · exact ⟨11, 18, rfl, by omega, by omega, by omega⟩

end Sz23_694_unofficial_258
