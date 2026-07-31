import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #405: [5/6, 49/3, 3/385, 22/7, 495/2]

Vector representation:
```
-1 -1  1  0  0
 0 -1  0  2  0
 0  1 -1 -1 -1
 1  0  0 -1  1
-1  2  1  0  1
```

This Fractran program doesn't halt.

The orbit is recurrent on the canonical family `C(k, e) = (0, 0, 0, 6k+5, e)`. Each
macro runs three phases: an `R4` chain that pours `d` into `a` and `e` (reaching
`(D,0,0,0,e+D)`), an `a`-drain of `R5,R1,R1` rounds ending in a short `a mod 3` tail,
and a `c`-drain (`R3`,`R2` alternation) that rebuilds `d` while draining the `e` carry.
The net effect maps `d ↦ d+2` when `d ≡ 2 (mod 3)` and `d ↦ d+4` when `d ≡ 1 (mod 3)`
(and grows `e`); a `d ≡ 0 (mod 3)` state would halt (nothing fires when `a=b=d=0` and
`c,e>0`). Starting from `d=5`, the residue oscillates `2,1,2,1,…` forever and never hits
`0 (mod 3)`, so the two-step macro `C(6k+5,e) ⊢⁺ C(6k+7,e') ⊢⁺ C(6(k+1)+5,e'')` keeps
the orbit alive and the machine never halts.

Author: Claude
Tokens used: 73114
-/

namespace Sz23_694_unofficial_405

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d+2, e⟩
  | ⟨a, b, c+1, d+1, e+1⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a+1, b, c, d, e+1⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+2, c+1, d, e+1⟩
  | _ => none

/-- `R4` chain: with `b = c = 0`, each step moves one unit of `d` into `a` and `e`. -/
theorem phaseA : ∀ D a e, (⟨a, 0, 0, D, e⟩ : Q) [fm]⊢* ⟨a + D, 0, 0, 0, e + D⟩ := by
  intro D; induction D with
  | zero =>
    intro a e
    rw [show a + 0 = a from by ring, show e + 0 = e from by ring]; exists 0
  | succ D ih =>
    intro a e
    step fm
    apply stepStar_trans (ih (a + 1) (e + 1))
    rw [show a + 1 + D = a + (D + 1) from by ring,
        show e + 1 + D = e + (D + 1) from by ring]; finish

/-- `a`-drain rounds (`R5`,`R1`,`R1`): each round removes 3 from `a`, adds 3 to `c`, 1 to `e`. -/
theorem rounds : ∀ m a c e, (⟨a + 3 * m, 0, c, 0, e⟩ : Q) [fm]⊢* ⟨a, 0, c + 3 * m, 0, e + m⟩ := by
  intro m; induction m with
  | zero =>
    intro a c e
    rw [show a + 3 * 0 = a from by ring, show c + 3 * 0 = c from by ring,
        show e + 0 = e from by ring]; exists 0
  | succ m ih =>
    intro a c e
    rw [show a + 3 * (m + 1) = (a + 3 * m) + 3 from by ring]
    step fm
    step fm
    step fm
    apply stepStar_trans (ih a (c + 3) (e + 1))
    rw [show c + 3 + 3 * m = c + 3 * (m + 1) from by ring,
        show e + 1 + m = e + (m + 1) from by ring]; finish

/-- `a ≡ 2 (mod 3)` tail (`R5`,`R1`,`R2`): lands in a `c`-drain start state. -/
theorem tailX : ∀ c e, (⟨2, 0, c, 0, e⟩ : Q) [fm]⊢⁺ ⟨0, 0, c + 2, 2, e + 1⟩ := by
  intro c e
  step fm
  step fm
  step fm
  finish

/-- `a ≡ 1 (mod 3)` tail (`R5`,`R2`,`R2`): lands in a `c`-drain start state. -/
theorem tailY : ∀ c e, (⟨1, 0, c, 0, e⟩ : Q) [fm]⊢⁺ ⟨0, 0, c + 1, 4, e + 1⟩ := by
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
    rw [show d + 1 + 1 + n = d + 1 + (n + 1) from by ring]; finish

/-- Macro for `d = 6k+5` (`d ≡ 2 mod 3`): `C(6k+5, e) ⊢⁺ C(6k+7, e+2k+2)`. -/
theorem macroX (k e : ℕ) : (⟨0, 0, 0, 6 * k + 5, e⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 6 * k + 7, e + 2 * k + 2⟩ := by
  have pA : (⟨0, 0, 0, 6 * k + 5, e⟩ : Q) [fm]⊢* ⟨6 * k + 5, 0, 0, 0, e + (6 * k + 5)⟩ := by
    have h := phaseA (6 * k + 5) 0 e
    rwa [show (0 : ℕ) + (6 * k + 5) = 6 * k + 5 from by ring] at h
  have pB : (⟨6 * k + 5, 0, 0, 0, e + (6 * k + 5)⟩ : Q) [fm]⊢* ⟨2, 0, 6 * k + 3, 0, e + 8 * k + 6⟩ := by
    have h := rounds (2 * k + 1) 2 0 (e + (6 * k + 5))
    rwa [show 2 + 3 * (2 * k + 1) = 6 * k + 5 from by ring,
         show (0 : ℕ) + 3 * (2 * k + 1) = 6 * k + 3 from by ring,
         show e + (6 * k + 5) + (2 * k + 1) = e + 8 * k + 6 from by ring] at h
  have pC : (⟨2, 0, 6 * k + 3, 0, e + 8 * k + 6⟩ : Q) [fm]⊢⁺ ⟨0, 0, 6 * k + 5, 2, e + 8 * k + 7⟩ := by
    have h := tailX (6 * k + 3) (e + 8 * k + 6)
    rwa [show 6 * k + 3 + 2 = 6 * k + 5 from by ring,
         show e + 8 * k + 6 + 1 = e + 8 * k + 7 from by ring] at h
  have pD : (⟨0, 0, 6 * k + 5, 2, e + 8 * k + 7⟩ : Q) [fm]⊢* ⟨0, 0, 0, 6 * k + 7, e + 2 * k + 2⟩ := by
    have h := cdrain (6 * k + 5) 0 1 (e + 2 * k + 2)
    rwa [show (0 : ℕ) + (6 * k + 5) = 6 * k + 5 from by ring, show (1 : ℕ) + 1 = 2 from by ring,
         show e + 2 * k + 2 + (6 * k + 5) = e + 8 * k + 7 from by ring,
         show 1 + 1 + (6 * k + 5) = 6 * k + 7 from by ring] at h
  refine stepStar_stepPlus_stepPlus pA ?_
  refine stepStar_stepPlus_stepPlus pB ?_
  exact stepPlus_stepStar_stepPlus pC pD

/-- Macro for `d = 6k+7` (`d ≡ 1 mod 3`): `C(6k+7, e) ⊢⁺ C(6(k+1)+5, e+2k+3)`. -/
theorem macroY (k e : ℕ) : (⟨0, 0, 0, 6 * k + 7, e⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 6 * k + 11, e + 2 * k + 3⟩ := by
  have pA : (⟨0, 0, 0, 6 * k + 7, e⟩ : Q) [fm]⊢* ⟨6 * k + 7, 0, 0, 0, e + (6 * k + 7)⟩ := by
    have h := phaseA (6 * k + 7) 0 e
    rwa [show (0 : ℕ) + (6 * k + 7) = 6 * k + 7 from by ring] at h
  have pB : (⟨6 * k + 7, 0, 0, 0, e + (6 * k + 7)⟩ : Q) [fm]⊢* ⟨1, 0, 6 * k + 6, 0, e + 8 * k + 9⟩ := by
    have h := rounds (2 * k + 2) 1 0 (e + (6 * k + 7))
    rwa [show 1 + 3 * (2 * k + 2) = 6 * k + 7 from by ring,
         show (0 : ℕ) + 3 * (2 * k + 2) = 6 * k + 6 from by ring,
         show e + (6 * k + 7) + (2 * k + 2) = e + 8 * k + 9 from by ring] at h
  have pC : (⟨1, 0, 6 * k + 6, 0, e + 8 * k + 9⟩ : Q) [fm]⊢⁺ ⟨0, 0, 6 * k + 7, 4, e + 8 * k + 10⟩ := by
    have h := tailY (6 * k + 6) (e + 8 * k + 9)
    rwa [show 6 * k + 6 + 1 = 6 * k + 7 from by ring,
         show e + 8 * k + 9 + 1 = e + 8 * k + 10 from by ring] at h
  have pD : (⟨0, 0, 6 * k + 7, 4, e + 8 * k + 10⟩ : Q) [fm]⊢* ⟨0, 0, 0, 6 * k + 11, e + 2 * k + 3⟩ := by
    have h := cdrain (6 * k + 7) 0 3 (e + 2 * k + 3)
    rwa [show (0 : ℕ) + (6 * k + 7) = 6 * k + 7 from by ring, show (3 : ℕ) + 1 = 4 from by ring,
         show e + 2 * k + 3 + (6 * k + 7) = e + 8 * k + 10 from by ring,
         show 3 + 1 + (6 * k + 7) = 6 * k + 11 from by ring] at h
  refine stepStar_stepPlus_stepPlus pA ?_
  refine stepStar_stepPlus_stepPlus pB ?_
  exact stepPlus_stepStar_stepPlus pC pD

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨0, 0, 0, 5, 0⟩) (by execute fm 5)
  apply progress_nonhalt_simple (fm := fm) (A := ℕ × ℕ)
    (fun p ↦ (⟨0, 0, 0, 6 * p.1 + 5, p.2⟩ : Q)) (0, 0)
  intro p
  obtain ⟨k, e⟩ := p
  refine ⟨(k + 1, e + 4 * k + 5), ?_⟩
  show (⟨0, 0, 0, 6 * k + 5, e⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 6 * (k + 1) + 5, e + 4 * k + 5⟩
  rw [show 6 * (k + 1) + 5 = 6 * k + 11 from by ring,
      show e + 4 * k + 5 = e + 2 * k + 2 + 2 * k + 3 from by ring]
  exact stepPlus_stepStar_stepPlus (macroX k e) (stepPlus_stepStar (macroY k (e + 2 * k + 2)))

end Sz23_694_unofficial_405
