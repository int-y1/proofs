import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #402: [5/6, 49/2, 2/385, 363/7, 20/3]

Vector representation:
```
-1 -1  1  0  0
-1  0  0  2  0
 1  0 -1 -1 -1
 0  1  0 -1  2
 2 -1  1  0  0
```

This Fractran program doesn't halt.

The orbit is recurrent on the canonical family `C(k, e) = (0, 0, 0, 6k+2, e)`. Each
macro runs three phases identical in shape to #400: an `R4` chain that pours `d` into
`b` while doubling into `e` (reaching `(0,D,0,0,e+2D)`), a `b`-drain of `R5,R1,R1`
rounds ending in a short `b mod 3` tail, and a `c`-drain (`R3`,`R2` alternation) that
rebuilds `d`. The `d`-register follows the same `+2 / +4` progression as #400
(`d ≡ 2 (mod 3) ↦ +2`, `d ≡ 1 (mod 3) ↦ +4`), so `d` cycles through residues
`2,1,2,1,…` and never reaches `0 (mod 3)` (which would halt). The only new behaviour
versus #400 is that `R4` pumps `e` by `+2` per unit instead of `+1`, so `e` grows
quadratically (`e = 6k²` at the `d = 6k+2` canonical points) but never blocks any
rule. A two-step macro `C(k) ⊢⁺ C(k+1)` keeps the orbit alive forever.

Author: Claude
Tokens used: 53707
-/

namespace Sz23_694_unofficial_402

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+2, e⟩
  | ⟨a, b, c+1, d+1, e+1⟩ => some ⟨a+1, b, c, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+1, c, d, e+2⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+2, b, c+1, d, e⟩
  | _ => none

/-- `R4` chain: with `a = c = 0`, each step moves one unit of `d` into `b` and two into `e`. -/
theorem phaseA : ∀ D b e, (⟨0, b, 0, D, e⟩ : Q) [fm]⊢* ⟨0, b + D, 0, 0, e + 2 * D⟩ := by
  intro D; induction D with
  | zero =>
    intro b e
    rw [show b + 0 = b from by ring, show e + 2 * 0 = e from by ring]; exists 0
  | succ D ih =>
    intro b e
    step fm
    apply stepStar_trans (ih (b + 1) (e + 2))
    rw [show b + 1 + D = b + (D + 1) from by ring,
        show e + 2 + 2 * D = e + 2 * (D + 1) from by ring]; finish

/-- `b`-drain rounds (`R5`,`R1`,`R1`): each round removes 3 from `b` and adds 3 to `c`. -/
theorem rounds : ∀ m b c e, (⟨0, b + 3 * m, c, 0, e⟩ : Q) [fm]⊢* ⟨0, b, c + 3 * m, 0, e⟩ := by
  intro m; induction m with
  | zero =>
    intro b c e
    rw [show b + 3 * 0 = b from by ring, show c + 3 * 0 = c from by ring]; exists 0
  | succ m ih =>
    intro b c e
    rw [show b + 3 * (m + 1) = (b + 3 * m) + 3 from by ring]
    step fm
    step fm
    step fm
    apply stepStar_trans (ih b (c + 3) e)
    rw [show c + 3 + 3 * m = c + 3 * (m + 1) from by ring]; finish

/-- `b ≡ 2 (mod 3)` tail (`R5`,`R1`,`R2`): lands in a `c`-drain start state. -/
theorem tailX : ∀ c e, (⟨0, 2, c, 0, e⟩ : Q) [fm]⊢⁺ ⟨0, 0, c + 2, 2, e⟩ := by
  intro c e
  step fm
  step fm
  step fm
  finish

/-- `b ≡ 1 (mod 3)` tail (`R5`,`R2`,`R2`): lands in a `c`-drain start state. -/
theorem tailY : ∀ c e, (⟨0, 1, c, 0, e⟩ : Q) [fm]⊢⁺ ⟨0, 0, c + 1, 4, e⟩ := by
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

/-- Macro for `D = 6k+2` (`D ≡ 2 mod 3`): `C(6k+2, e) ⊢⁺ C(6k+4, e+6k+2)`. -/
theorem macroX (k e : ℕ) :
    (⟨0, 0, 0, 6 * k + 2, e⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 6 * k + 4, e + 6 * k + 2⟩ := by
  have pA : (⟨0, 0, 0, 6 * k + 2, e⟩ : Q) [fm]⊢* ⟨0, 6 * k + 2, 0, 0, e + 12 * k + 4⟩ := by
    have h := phaseA (6 * k + 2) 0 e
    rwa [show 0 + (6 * k + 2) = 6 * k + 2 from by ring,
         show e + 2 * (6 * k + 2) = e + 12 * k + 4 from by ring] at h
  have pB : (⟨0, 6 * k + 2, 0, 0, e + 12 * k + 4⟩ : Q) [fm]⊢* ⟨0, 2, 6 * k, 0, e + 12 * k + 4⟩ := by
    have h := rounds (2 * k) 2 0 (e + 12 * k + 4)
    rwa [show 2 + 3 * (2 * k) = 6 * k + 2 from by ring,
         show 0 + 3 * (2 * k) = 6 * k from by ring] at h
  have pC : (⟨0, 2, 6 * k, 0, e + 12 * k + 4⟩ : Q) [fm]⊢⁺ ⟨0, 0, 6 * k + 2, 2, e + 12 * k + 4⟩ :=
    tailX (6 * k) (e + 12 * k + 4)
  have pD : (⟨0, 0, 6 * k + 2, 2, e + 12 * k + 4⟩ : Q) [fm]⊢* ⟨0, 0, 0, 6 * k + 4, e + 6 * k + 2⟩ := by
    have h := cdrain (6 * k + 2) 0 1 (e + 6 * k + 2)
    rwa [show 0 + (6 * k + 2) = 6 * k + 2 from by ring, show (1 : ℕ) + 1 = 2 from by ring,
         show e + 6 * k + 2 + (6 * k + 2) = e + 12 * k + 4 from by ring,
         show 1 + 1 + (6 * k + 2) = 6 * k + 4 from by ring] at h
  refine stepStar_stepPlus_stepPlus pA ?_
  refine stepStar_stepPlus_stepPlus pB ?_
  exact stepPlus_stepStar_stepPlus pC pD

/-- Macro for `D = 6k+4` (`D ≡ 1 mod 3`): `C(6k+4, e) ⊢⁺ C(6(k+1)+2, e+6k+4)`. -/
theorem macroY (k e : ℕ) :
    (⟨0, 0, 0, 6 * k + 4, e⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 6 * k + 8, e + 6 * k + 4⟩ := by
  have pA : (⟨0, 0, 0, 6 * k + 4, e⟩ : Q) [fm]⊢* ⟨0, 6 * k + 4, 0, 0, e + 12 * k + 8⟩ := by
    have h := phaseA (6 * k + 4) 0 e
    rwa [show 0 + (6 * k + 4) = 6 * k + 4 from by ring,
         show e + 2 * (6 * k + 4) = e + 12 * k + 8 from by ring] at h
  have pB : (⟨0, 6 * k + 4, 0, 0, e + 12 * k + 8⟩ : Q) [fm]⊢* ⟨0, 1, 6 * k + 3, 0, e + 12 * k + 8⟩ := by
    have h := rounds (2 * k + 1) 1 0 (e + 12 * k + 8)
    rwa [show 1 + 3 * (2 * k + 1) = 6 * k + 4 from by ring,
         show 0 + 3 * (2 * k + 1) = 6 * k + 3 from by ring] at h
  have pC : (⟨0, 1, 6 * k + 3, 0, e + 12 * k + 8⟩ : Q) [fm]⊢⁺ ⟨0, 0, 6 * k + 4, 4, e + 12 * k + 8⟩ := by
    have h := tailY (6 * k + 3) (e + 12 * k + 8)
    rwa [show 6 * k + 3 + 1 = 6 * k + 4 from by ring] at h
  have pD : (⟨0, 0, 6 * k + 4, 4, e + 12 * k + 8⟩ : Q) [fm]⊢* ⟨0, 0, 0, 6 * k + 8, e + 6 * k + 4⟩ := by
    have h := cdrain (6 * k + 4) 0 3 (e + 6 * k + 4)
    rwa [show 0 + (6 * k + 4) = 6 * k + 4 from by ring, show (3 : ℕ) + 1 = 4 from by ring,
         show e + 6 * k + 4 + (6 * k + 4) = e + 12 * k + 8 from by ring,
         show 3 + 1 + (6 * k + 4) = 6 * k + 8 from by ring] at h
  refine stepStar_stepPlus_stepPlus pA ?_
  refine stepStar_stepPlus_stepPlus pB ?_
  exact stepPlus_stepStar_stepPlus pC pD

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨0, 0, 0, 2, 0⟩) (by execute fm 1)
  apply progress_nonhalt_simple (fm := fm) (A := ℕ × ℕ)
    (fun p ↦ (⟨0, 0, 0, 6 * p.1 + 2, p.2⟩ : Q)) (0, 0)
  intro p
  refine ⟨(p.1 + 1, p.2 + 12 * p.1 + 6), ?_⟩
  show (⟨0, 0, 0, 6 * p.1 + 2, p.2⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 6 * (p.1 + 1) + 2, p.2 + 12 * p.1 + 6⟩
  rw [show 6 * (p.1 + 1) + 2 = 6 * p.1 + 8 from by ring,
      show p.2 + 12 * p.1 + 6 = (p.2 + 6 * p.1 + 2) + 6 * p.1 + 4 from by ring]
  exact stepPlus_stepStar_stepPlus (macroX p.1 p.2)
    (stepPlus_stepStar (macroY p.1 (p.2 + 6 * p.1 + 2)))

end Sz23_694_unofficial_402
