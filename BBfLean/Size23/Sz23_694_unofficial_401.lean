import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #401: [5/6, 49/2, 2/385, 33/7, 220/3]

Vector representation:
```
-1 -1  1  0  0
-1  0  0  2  0
 1  0 -1 -1 -1
 0  1  0 -1  1
 2 -1  1  0  1
```

This Fractran program doesn't halt.

The orbit is recurrent on the two-parameter canonical family `C(k) = (0, 0, 0, 6k+2, 2k²+k)`.
Each macro runs three phases: an `R4` chain that pours `d` into `b` and `e` (reaching
`(0,D,0,0,E+D)`), a `b`-drain of `R5,R1,R1` rounds plus a `b mod 3` tail (here `R5` also
increments `e`), and a `c`-drain (`R3`,`R2` alternation) that rebuilds `d` while subtracting
from `e` exactly what the `b`-drain added, so `e` never runs out. The net effect maps
`D ↦ D+2` when `D ≡ 2 (mod 3)` and `D ↦ D+4` when `D ≡ 1 (mod 3)`, while `e` accumulates the
triangular numbers. Starting from `D=2`, the residue oscillates `2,1,2,1,…` forever and never
hits `0 (mod 3)` (which would halt), so a two-step macro `C(k) ⊢⁺ C(k+1)` keeps the orbit
alive and the machine never halts.

Author: Claude
Tokens used: 65129
-/

namespace Sz23_694_unofficial_401

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+2, e⟩
  | ⟨a, b, c+1, d+1, e+1⟩ => some ⟨a+1, b, c, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+1, c, d, e+1⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+2, b, c+1, d, e+1⟩
  | _ => none

/-- `R4` chain: with `a = c = 0`, each step moves one unit of `d` into `b` and `e`. -/
theorem phaseA : ∀ D b e, (⟨0, b, 0, D, e⟩ : Q) [fm]⊢* ⟨0, b + D, 0, 0, e + D⟩ := by
  intro D; induction D with
  | zero =>
    intro b e
    rw [show b + 0 = b from by ring, show e + 0 = e from by ring]; exists 0
  | succ D ih =>
    intro b e
    step fm
    apply stepStar_trans (ih (b + 1) (e + 1))
    rw [show b + 1 + D = b + (D + 1) from by ring,
        show e + 1 + D = e + (D + 1) from by ring]; finish

/-- `b`-drain rounds (`R5`,`R1`,`R1`): each round removes 3 from `b`, adds 3 to `c`, adds 1 to `e`. -/
theorem rounds : ∀ m b c e, (⟨0, b + 3 * m, c, 0, e⟩ : Q) [fm]⊢* ⟨0, b, c + 3 * m, 0, e + m⟩ := by
  intro m; induction m with
  | zero =>
    intro b c e
    rw [show b + 3 * 0 = b from by ring, show c + 3 * 0 = c from by ring,
        show e + 0 = e from by ring]; exists 0
  | succ m ih =>
    intro b c e
    rw [show b + 3 * (m + 1) = (b + 3 * m) + 3 from by ring]
    step fm
    step fm
    step fm
    apply stepStar_trans (ih b (c + 3) (e + 1))
    rw [show c + 3 + 3 * m = c + 3 * (m + 1) from by ring,
        show e + 1 + m = e + (m + 1) from by ring]; finish

/-- `b ≡ 2 (mod 3)` tail (`R5`,`R1`,`R2`): lands in a `c`-drain start state, `e += 1`. -/
theorem tailX : ∀ c e, (⟨0, 2, c, 0, e⟩ : Q) [fm]⊢⁺ ⟨0, 0, c + 2, 2, e + 1⟩ := by
  intro c e
  step fm
  step fm
  step fm
  finish

/-- `b ≡ 1 (mod 3)` tail (`R5`,`R2`,`R2`): lands in a `c`-drain start state, `e += 1`. -/
theorem tailY : ∀ c e, (⟨0, 1, c, 0, e⟩ : Q) [fm]⊢⁺ ⟨0, 0, c + 1, 4, e + 1⟩ := by
  intro c e
  step fm
  step fm
  step fm
  finish

/-- `c`-drain (`R3`,`R2` alternation): each round moves one unit of `c` and `e`,
net `+1` to `d`; `d` stays positive throughout. -/
theorem cdrain : ∀ n c d e, (⟨0, 0, c + n, d + 1, e + n⟩ : Q) [fm]⊢* ⟨0, 0, c, d + 1 + n, e⟩ := by
  intro n; induction n with
  | zero =>
    intro c d e
    rw [show c + 0 = c from by ring, show d + 1 + 0 = d + 1 from by ring,
        show e + 0 = e from by ring]; exists 0
  | succ n ih =>
    intro c d e
    rw [show c + (n + 1) = (c + n) + 1 from by ring,
        show e + (n + 1) = (e + n) + 1 from by ring]
    step fm
    step fm
    apply stepStar_trans (ih c (d + 1) e)
    rw [show d + 1 + (n + 1) = d + 1 + 1 + n from by ring]; finish

/-- Macro for `D = 6k+2` (`D ≡ 2 mod 3`): `C(D,E) ⊢⁺ C(D+2, E+2k+1)`. -/
theorem macroX (k E : ℕ) :
    (⟨0, 0, 0, 6 * k + 2, E⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 6 * k + 4, E + (2 * k + 1)⟩ := by
  have pA : (⟨0, 0, 0, 6 * k + 2, E⟩ : Q) [fm]⊢* ⟨0, 6 * k + 2, 0, 0, E + (6 * k + 2)⟩ := by
    have h := phaseA (6 * k + 2) 0 E
    rwa [show 0 + (6 * k + 2) = 6 * k + 2 from by ring] at h
  have pB : (⟨0, 6 * k + 2, 0, 0, E + (6 * k + 2)⟩ : Q) [fm]⊢* ⟨0, 2, 6 * k, 0, E + (8 * k + 2)⟩ := by
    have h := rounds (2 * k) 2 0 (E + (6 * k + 2))
    rwa [show 2 + 3 * (2 * k) = 6 * k + 2 from by ring,
         show 0 + 3 * (2 * k) = 6 * k from by ring,
         show E + (6 * k + 2) + 2 * k = E + (8 * k + 2) from by ring] at h
  have pC : (⟨0, 2, 6 * k, 0, E + (8 * k + 2)⟩ : Q) [fm]⊢⁺ ⟨0, 0, 6 * k + 2, 2, E + (8 * k + 3)⟩ := by
    have h := tailX (6 * k) (E + (8 * k + 2))
    rwa [show E + (8 * k + 2) + 1 = E + (8 * k + 3) from by ring] at h
  have pD : (⟨0, 0, 6 * k + 2, 2, E + (8 * k + 3)⟩ : Q) [fm]⊢* ⟨0, 0, 0, 6 * k + 4, E + (2 * k + 1)⟩ := by
    have h := cdrain (6 * k + 2) 0 1 (E + (2 * k + 1))
    rwa [show 0 + (6 * k + 2) = 6 * k + 2 from by ring, show (1 : ℕ) + 1 = 2 from by ring,
         show E + (2 * k + 1) + (6 * k + 2) = E + (8 * k + 3) from by ring,
         show 1 + 1 + (6 * k + 2) = 6 * k + 4 from by ring] at h
  refine stepStar_stepPlus_stepPlus pA ?_
  refine stepStar_stepPlus_stepPlus pB ?_
  exact stepPlus_stepStar_stepPlus pC pD

/-- Macro for `D = 6k+4` (`D ≡ 1 mod 3`): `C(D,E) ⊢⁺ C(D+4, E+2k+2)`. -/
theorem macroY (k E : ℕ) :
    (⟨0, 0, 0, 6 * k + 4, E⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 6 * k + 8, E + (2 * k + 2)⟩ := by
  have pA : (⟨0, 0, 0, 6 * k + 4, E⟩ : Q) [fm]⊢* ⟨0, 6 * k + 4, 0, 0, E + (6 * k + 4)⟩ := by
    have h := phaseA (6 * k + 4) 0 E
    rwa [show 0 + (6 * k + 4) = 6 * k + 4 from by ring] at h
  have pB : (⟨0, 6 * k + 4, 0, 0, E + (6 * k + 4)⟩ : Q) [fm]⊢* ⟨0, 1, 6 * k + 3, 0, E + (8 * k + 5)⟩ := by
    have h := rounds (2 * k + 1) 1 0 (E + (6 * k + 4))
    rwa [show 1 + 3 * (2 * k + 1) = 6 * k + 4 from by ring,
         show 0 + 3 * (2 * k + 1) = 6 * k + 3 from by ring,
         show E + (6 * k + 4) + (2 * k + 1) = E + (8 * k + 5) from by ring] at h
  have pC : (⟨0, 1, 6 * k + 3, 0, E + (8 * k + 5)⟩ : Q) [fm]⊢⁺ ⟨0, 0, 6 * k + 4, 4, E + (8 * k + 6)⟩ := by
    have h := tailY (6 * k + 3) (E + (8 * k + 5))
    rwa [show 6 * k + 3 + 1 = 6 * k + 4 from by ring,
         show E + (8 * k + 5) + 1 = E + (8 * k + 6) from by ring] at h
  have pD : (⟨0, 0, 6 * k + 4, 4, E + (8 * k + 6)⟩ : Q) [fm]⊢* ⟨0, 0, 0, 6 * k + 8, E + (2 * k + 2)⟩ := by
    have h := cdrain (6 * k + 4) 0 3 (E + (2 * k + 2))
    rwa [show 0 + (6 * k + 4) = 6 * k + 4 from by ring, show (3 : ℕ) + 1 = 4 from by ring,
         show E + (2 * k + 2) + (6 * k + 4) = E + (8 * k + 6) from by ring,
         show 3 + 1 + (6 * k + 4) = 6 * k + 8 from by ring] at h
  refine stepStar_stepPlus_stepPlus pA ?_
  refine stepStar_stepPlus_stepPlus pB ?_
  exact stepPlus_stepStar_stepPlus pC pD

/-- Full macro `C(k) ⊢⁺ C(k+1)` with `C(k) = (0,0,0,6k+2, 2k²+k)`. -/
theorem main_trans (k : ℕ) :
    (⟨0, 0, 0, 6 * k + 2, 2 * k * k + k⟩ : Q) [fm]⊢⁺
      ⟨0, 0, 0, 6 * (k + 1) + 2, 2 * (k + 1) * (k + 1) + (k + 1)⟩ := by
  have hX := macroX k (2 * k * k + k)
  have hY := macroY k (2 * k * k + k + (2 * k + 1))
  rw [show 6 * (k + 1) + 2 = 6 * k + 8 from by ring,
      show 2 * (k + 1) * (k + 1) + (k + 1) = 2 * k * k + k + (2 * k + 1) + (2 * k + 2) from by ring]
  exact stepPlus_stepStar_stepPlus hX (stepPlus_stepStar hY)

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨0, 0, 0, 2, 0⟩) (by execute fm 1)
  apply progress_nonhalt_simple (fm := fm) (A := ℕ)
    (fun k ↦ (⟨0, 0, 0, 6 * k + 2, 2 * k * k + k⟩ : Q)) 0
  intro k
  exact ⟨k + 1, main_trans k⟩

end Sz23_694_unofficial_401
