import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #501: [7/15, 8/3, 3/154, 55/2, 63/5]

Vector representation:
```
 0 -1 -1  1  0
 3 -1  0  0  0
-1  1  0 -1 -1
-1  0  1  0  1
 0  2 -1  1  0
```

This Fractran program doesn't halt.

The orbit is recurrent on the canonical family `C(A) = (A, 0, 0, 0, 0)`. Each macro
runs three phases: an `R4` chain that pours `a` into `c` and `e` (reaching
`(0,0,A,0,A)`), a `c`-drain of `R5,R1,R1` rounds (each removing 3 from `c` and adding
3 to `d`) ending in a short `c mod 3` tail, and a `d`-drain (`R3`,`R2` alternation)
that rebuilds `a`. The net effect maps `A ↦ 2A+6` when `A ≡ 1 (mod 3)` and `A ↦ 2A+3`
when `A ≡ 2 (mod 3)`; an `A ≡ 0 (mod 3)` state would halt (the `c`-drain empties `c`
with `a=b=0`, leaving nothing to fire). Starting from `A=1`, the residue oscillates
`1,2,1,2,…` forever and never hits `0 (mod 3)`, so a two-step macro
`C(3k+1) ⊢⁺ C(6k+8) ⊢⁺ C(12k+19)` keeps the orbit alive and the machine never halts.

Author: Claude
Tokens used: 74300
-/

namespace Sz23_694_unofficial_501

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+3, b, c, d, e⟩
  | ⟨a+1, b, c, d+1, e+1⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+1, d, e+1⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b+2, c, d+1, e⟩
  | _ => none

/-- `R4` chain: with `b = d = 0`, each step moves one unit of `a` into `c` and `e`. -/
theorem phaseA : ∀ A c e, (⟨A, 0, c, 0, e⟩ : Q) [fm]⊢* ⟨0, 0, c + A, 0, e + A⟩ := by
  intro A; induction A with
  | zero =>
    intro c e
    rw [show c + 0 = c from by ring, show e + 0 = e from by ring]; exists 0
  | succ A ih =>
    intro c e
    step fm
    apply stepStar_trans (ih (c + 1) (e + 1))
    rw [show c + 1 + A = c + (A + 1) from by ring,
        show e + 1 + A = e + (A + 1) from by ring]; finish

/-- `c`-drain rounds (`R5`,`R1`,`R1`): each round removes 3 from `c` and adds 3 to `d`. -/
theorem rounds : ∀ m c d e, (⟨0, 0, c + 3 * m, d, e⟩ : Q) [fm]⊢* ⟨0, 0, c, d + 3 * m, e⟩ := by
  intro m; induction m with
  | zero =>
    intro c d e
    rw [show c + 3 * 0 = c from by ring, show d + 3 * 0 = d from by ring]; exists 0
  | succ m ih =>
    intro c d e
    rw [show c + 3 * (m + 1) = (c + 3 * m) + 3 from by ring]
    step fm
    step fm
    step fm
    apply stepStar_trans (ih c (d + 3) e)
    rw [show d + 3 + 3 * m = d + 3 * (m + 1) from by ring]; finish

/-- `c ≡ 1 (mod 3)` tail (`R5`,`R2`,`R2`): lands in a `d`-drain start state with `a = 6`. -/
theorem tail1 : ∀ d e, (⟨0, 0, 1, d, e⟩ : Q) [fm]⊢⁺ ⟨6, 0, 0, d + 1, e⟩ := by
  intro d e
  step fm
  step fm
  step fm
  finish

/-- `c ≡ 2 (mod 3)` tail (`R5`,`R1`,`R2`): lands in a `d`-drain start state with `a = 3`. -/
theorem tail2 : ∀ d e, (⟨0, 0, 2, d, e⟩ : Q) [fm]⊢⁺ ⟨3, 0, 0, d + 2, e⟩ := by
  intro d e
  step fm
  step fm
  step fm
  finish

/-- `d`-drain (`R3`,`R2` alternation): each round moves one unit of `d` and `e`,
adding `2` to `a`; `a` stays positive throughout. -/
theorem phase3 : ∀ D a, (⟨a + 1, 0, 0, D, D⟩ : Q) [fm]⊢* ⟨a + 1 + 2 * D, 0, 0, 0, 0⟩ := by
  intro D; induction D with
  | zero =>
    intro a
    rw [show a + 1 + 2 * 0 = a + 1 from by ring]; exists 0
  | succ D ih =>
    intro a
    step fm
    step fm
    apply stepStar_trans (ih (a + 2))
    rw [show a + 2 + 1 + 2 * D = a + 1 + 2 * (D + 1) from by ring]; finish

/-- Macro for `A = 3k+1` (`A ≡ 1 mod 3`): `C(3k+1) ⊢⁺ C(6k+8)`. -/
theorem macroX (k : ℕ) : (⟨3 * k + 1, 0, 0, 0, 0⟩ : Q) [fm]⊢⁺ ⟨6 * k + 8, 0, 0, 0, 0⟩ := by
  have pA : (⟨3 * k + 1, 0, 0, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, 3 * k + 1, 0, 3 * k + 1⟩ := by
    have h := phaseA (3 * k + 1) 0 0
    rwa [show 0 + (3 * k + 1) = 3 * k + 1 from by ring] at h
  have pB : (⟨0, 0, 3 * k + 1, 0, 3 * k + 1⟩ : Q) [fm]⊢* ⟨0, 0, 1, 3 * k, 3 * k + 1⟩ := by
    have h := rounds k 1 0 (3 * k + 1)
    rwa [show 1 + 3 * k = 3 * k + 1 from by ring, show 0 + 3 * k = 3 * k from by ring] at h
  have pC : (⟨0, 0, 1, 3 * k, 3 * k + 1⟩ : Q) [fm]⊢⁺ ⟨6, 0, 0, 3 * k + 1, 3 * k + 1⟩ :=
    tail1 (3 * k) (3 * k + 1)
  have pD : (⟨6, 0, 0, 3 * k + 1, 3 * k + 1⟩ : Q) [fm]⊢* ⟨6 * k + 8, 0, 0, 0, 0⟩ := by
    have h := phase3 (3 * k + 1) 5
    rwa [show 5 + 1 = 6 from by ring, show 5 + 1 + 2 * (3 * k + 1) = 6 * k + 8 from by ring] at h
  refine stepStar_stepPlus_stepPlus pA ?_
  refine stepStar_stepPlus_stepPlus pB ?_
  exact stepPlus_stepStar_stepPlus pC pD

/-- Macro for `A = 3k+2` (`A ≡ 2 mod 3`): `C(3k+2) ⊢⁺ C(6k+7)`. -/
theorem macroY (k : ℕ) : (⟨3 * k + 2, 0, 0, 0, 0⟩ : Q) [fm]⊢⁺ ⟨6 * k + 7, 0, 0, 0, 0⟩ := by
  have pA : (⟨3 * k + 2, 0, 0, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, 3 * k + 2, 0, 3 * k + 2⟩ := by
    have h := phaseA (3 * k + 2) 0 0
    rwa [show 0 + (3 * k + 2) = 3 * k + 2 from by ring] at h
  have pB : (⟨0, 0, 3 * k + 2, 0, 3 * k + 2⟩ : Q) [fm]⊢* ⟨0, 0, 2, 3 * k, 3 * k + 2⟩ := by
    have h := rounds k 2 0 (3 * k + 2)
    rwa [show 2 + 3 * k = 3 * k + 2 from by ring, show 0 + 3 * k = 3 * k from by ring] at h
  have pC : (⟨0, 0, 2, 3 * k, 3 * k + 2⟩ : Q) [fm]⊢⁺ ⟨3, 0, 0, 3 * k + 2, 3 * k + 2⟩ :=
    tail2 (3 * k) (3 * k + 2)
  have pD : (⟨3, 0, 0, 3 * k + 2, 3 * k + 2⟩ : Q) [fm]⊢* ⟨6 * k + 7, 0, 0, 0, 0⟩ := by
    have h := phase3 (3 * k + 2) 2
    rwa [show 2 + 1 = 3 from by ring, show 2 + 1 + 2 * (3 * k + 2) = 6 * k + 7 from by ring] at h
  refine stepStar_stepPlus_stepPlus pA ?_
  refine stepStar_stepPlus_stepPlus pB ?_
  exact stepPlus_stepStar_stepPlus pC pD

theorem nonhalt : ¬halts fm c₀ := by
  apply progress_nonhalt_simple (fm := fm) (A := ℕ)
    (fun k ↦ (⟨3 * k + 1, 0, 0, 0, 0⟩ : Q)) 0
  intro k
  refine ⟨4 * k + 6, ?_⟩
  show (⟨3 * k + 1, 0, 0, 0, 0⟩ : Q) [fm]⊢⁺ ⟨3 * (4 * k + 6) + 1, 0, 0, 0, 0⟩
  rw [show 3 * (4 * k + 6) + 1 = 6 * (2 * k + 2) + 7 from by ring]
  refine stepPlus_trans (macroX k) ?_
  have h := macroY (2 * k + 2)
  rwa [show 3 * (2 * k + 2) + 2 = 6 * k + 8 from by ring] at h

end Sz23_694_unofficial_501
