import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #491: [7/15, 4/3, 3/154, 55/2, 693/5]

Vector representation:
```
 0 -1 -1  1  0
 2 -1  0  0  0
-1  1  0 -1 -1
-1  0  1  0  1
 0  2 -1  1  1
```

This Fractran program doesn't halt.

The orbit is recurrent on the canonical family `C(k, g) = (0, 0, 6k+5, 0, 4k+3+g)`,
where `c` is the size register and `e` is a growing accumulator. Each macro runs four
phases: a `c`-drain of `R5,R1,R1` rounds (each round removes 3 from `c` and adds 3 to
`d`, 1 to `e`) plus a short `c mod 3` tail, an `R3,R2` escalator that drains `d` back
into `a`, and an `R4` chain that pours `a` into `c` and `e` for the next canonical
state. The net effect maps `c ↦ c+2` when `c ≡ 2 (mod 3)` and `c ↦ c+4` when
`c ≡ 1 (mod 3)`; a `c ≡ 0 (mod 3)` state would halt. Starting from `c=5`, the residue
oscillates `2,1,2,1,…` forever and never hits `0 (mod 3)`, so the two-step macro
`C(k,g) ⊢⁺ C(k+1, g+4k+7)` keeps the orbit alive and the machine never halts.

Author: Claude
Tokens used: 99044
-/

namespace Sz23_694_unofficial_491

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d+1, e+1⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+1, d, e+1⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b+2, c, d+1, e+1⟩
  | _ => none

/-- `c`-drain rounds (`R5`,`R1`,`R1`): each round removes 3 from `c`, adds 3 to `d`
and 1 to `e`, leaving `b = 0`. -/
theorem roundsA : ∀ m c d e, (⟨0, 0, c + 3 * m, d, e⟩ : Q) [fm]⊢* ⟨0, 0, c, d + 3 * m, e + m⟩ := by
  intro m; induction m with
  | zero =>
    intro c d e; exists 0
  | succ m ih =>
    intro c d e
    rw [show c + 3 * (m + 1) = (c + 3 * m) + 3 from by ring]
    step fm
    step fm
    step fm
    apply stepStar_trans (ih c (d + 3) (e + 1))
    rw [show d + 3 + 3 * m = d + 3 * (m + 1) from by ring,
        show e + 1 + m = e + (m + 1) from by ring]; finish

/-- `c ≡ 2 (mod 3)` tail (`R5`,`R1`,`R2`): lands in the escalator start state. -/
theorem tailA_r2 : ∀ d e, (⟨0, 0, 2, d, e⟩ : Q) [fm]⊢⁺ ⟨2, 0, 0, d + 2, e + 1⟩ := by
  intro d e
  step fm
  step fm
  step fm
  finish

/-- `c ≡ 1 (mod 3)` tail (`R5`,`R2`,`R2`): lands in the escalator start state. -/
theorem tailA_r1 : ∀ d e, (⟨0, 0, 1, d, e⟩ : Q) [fm]⊢⁺ ⟨4, 0, 0, d + 1, e + 1⟩ := by
  intro d e
  step fm
  step fm
  step fm
  finish

/-- `R3,R2` escalator: each round drains one unit of `d` (and `e`) into `a` (net `+1`);
`e` stays positive throughout since it is written as `e + n`. -/
theorem escalate : ∀ n a e, (⟨a + 1, 0, 0, n, e + n⟩ : Q) [fm]⊢* ⟨a + 1 + n, 0, 0, 0, e⟩ := by
  intro n; induction n with
  | zero =>
    intro a e; exists 0
  | succ n ih =>
    intro a e
    step fm
    step fm
    apply stepStar_trans (ih (a + 1) e)
    rw [show a + 1 + 1 + n = a + 1 + (n + 1) from by ring]; finish

/-- `R4` chain: with `b = d = 0`, each step moves one unit of `a` into `c` and `e`. -/
theorem drainA : ∀ a c e, (⟨a, 0, c, 0, e⟩ : Q) [fm]⊢* ⟨0, 0, c + a, 0, e + a⟩ := by
  intro a; induction a with
  | zero =>
    intro c e; exists 0
  | succ a ih =>
    intro c e
    step fm
    apply stepStar_trans (ih (c + 1) (e + 1))
    rw [show c + 1 + a = c + (a + 1) from by ring,
        show e + 1 + a = e + (a + 1) from by ring]; finish

/-- Macro for `c = 6k+5` (`c ≡ 2 mod 3`): `C(6k+5) ⊢⁺ C(6k+7)`. -/
theorem macroR2 (k g : ℕ) :
    (⟨0, 0, 6 * k + 5, 0, 4 * k + 3 + g⟩ : Q) [fm]⊢⁺ ⟨0, 0, 6 * k + 7, 0, g + 6 * k + 7⟩ := by
  have pA : (⟨0, 0, 6 * k + 5, 0, 4 * k + 3 + g⟩ : Q) [fm]⊢* ⟨0, 0, 2, 6 * k + 3, 6 * k + 4 + g⟩ := by
    have h := roundsA (2 * k + 1) 2 0 (4 * k + 3 + g)
    rwa [show 2 + 3 * (2 * k + 1) = 6 * k + 5 from by ring,
         show 0 + 3 * (2 * k + 1) = 6 * k + 3 from by ring,
         show 4 * k + 3 + g + (2 * k + 1) = 6 * k + 4 + g from by ring] at h
  have pB : (⟨0, 0, 2, 6 * k + 3, 6 * k + 4 + g⟩ : Q) [fm]⊢⁺ ⟨2, 0, 0, 6 * k + 5, 6 * k + 5 + g⟩ := by
    have h := tailA_r2 (6 * k + 3) (6 * k + 4 + g)
    rwa [show 6 * k + 3 + 2 = 6 * k + 5 from by ring,
         show 6 * k + 4 + g + 1 = 6 * k + 5 + g from by ring] at h
  have pC : (⟨2, 0, 0, 6 * k + 5, 6 * k + 5 + g⟩ : Q) [fm]⊢* ⟨6 * k + 7, 0, 0, 0, g⟩ := by
    have h := escalate (6 * k + 5) 1 g
    rwa [show (1 : ℕ) + 1 = 2 from by ring,
         show g + (6 * k + 5) = 6 * k + 5 + g from by ring,
         show 1 + 1 + (6 * k + 5) = 6 * k + 7 from by ring] at h
  have pD : (⟨6 * k + 7, 0, 0, 0, g⟩ : Q) [fm]⊢* ⟨0, 0, 6 * k + 7, 0, g + 6 * k + 7⟩ := by
    have h := drainA (6 * k + 7) 0 g
    rwa [show 0 + (6 * k + 7) = 6 * k + 7 from by ring,
         show g + (6 * k + 7) = g + 6 * k + 7 from by ring] at h
  exact stepStar_stepPlus_stepPlus pA (stepPlus_stepStar_stepPlus (stepPlus_stepStar_stepPlus pB pC) pD)

/-- Macro for `c = 6k+7` (`c ≡ 1 mod 3`): `C(6k+7) ⊢⁺ C(6k+11)`. -/
theorem macroR1 (k g : ℕ) :
    (⟨0, 0, 6 * k + 7, 0, g + 6 * k + 7⟩ : Q) [fm]⊢⁺ ⟨0, 0, 6 * k + 11, 0, g + 8 * k + 14⟩ := by
  have pA : (⟨0, 0, 6 * k + 7, 0, g + 6 * k + 7⟩ : Q) [fm]⊢* ⟨0, 0, 1, 6 * k + 6, g + 8 * k + 9⟩ := by
    have h := roundsA (2 * k + 2) 1 0 (g + 6 * k + 7)
    rwa [show 1 + 3 * (2 * k + 2) = 6 * k + 7 from by ring,
         show 0 + 3 * (2 * k + 2) = 6 * k + 6 from by ring,
         show g + 6 * k + 7 + (2 * k + 2) = g + 8 * k + 9 from by ring] at h
  have pB : (⟨0, 0, 1, 6 * k + 6, g + 8 * k + 9⟩ : Q) [fm]⊢⁺ ⟨4, 0, 0, 6 * k + 7, g + 8 * k + 10⟩ := by
    have h := tailA_r1 (6 * k + 6) (g + 8 * k + 9)
    rwa [show 6 * k + 6 + 1 = 6 * k + 7 from by ring,
         show g + 8 * k + 9 + 1 = g + 8 * k + 10 from by ring] at h
  have pC : (⟨4, 0, 0, 6 * k + 7, g + 8 * k + 10⟩ : Q) [fm]⊢* ⟨6 * k + 11, 0, 0, 0, g + 2 * k + 3⟩ := by
    have h := escalate (6 * k + 7) 3 (g + 2 * k + 3)
    rwa [show (3 : ℕ) + 1 = 4 from by ring,
         show g + 2 * k + 3 + (6 * k + 7) = g + 8 * k + 10 from by ring,
         show 3 + 1 + (6 * k + 7) = 6 * k + 11 from by ring] at h
  have pD : (⟨6 * k + 11, 0, 0, 0, g + 2 * k + 3⟩ : Q) [fm]⊢* ⟨0, 0, 6 * k + 11, 0, g + 8 * k + 14⟩ := by
    have h := drainA (6 * k + 11) 0 (g + 2 * k + 3)
    rwa [show 0 + (6 * k + 11) = 6 * k + 11 from by ring,
         show g + 2 * k + 3 + (6 * k + 11) = g + 8 * k + 14 from by ring] at h
  exact stepStar_stepPlus_stepPlus pA (stepPlus_stepStar_stepPlus (stepPlus_stepStar_stepPlus pB pC) pD)

/-- Two-step macro closing the canonical family: `C(k,g) ⊢⁺ C(k+1, g+4k+7)`. -/
theorem cycle (k g : ℕ) :
    (⟨0, 0, 6 * k + 5, 0, 4 * k + 3 + g⟩ : Q) [fm]⊢⁺
      ⟨0, 0, 6 * (k + 1) + 5, 0, 4 * (k + 1) + 3 + (g + 4 * k + 7)⟩ := by
  have h1 := macroR2 k g
  have h2 := macroR1 k g
  rw [show 6 * (k + 1) + 5 = 6 * k + 11 from by ring,
      show 4 * (k + 1) + 3 + (g + 4 * k + 7) = g + 8 * k + 14 from by ring]
  exact stepPlus_stepStar_stepPlus h1 (stepPlus_stepStar h2)

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨0, 0, 5, 0, 6⟩) (by execute fm 11)
  apply progress_nonhalt_simple (fm := fm) (A := ℕ × ℕ)
    (fun p ↦ (⟨0, 0, 6 * p.1 + 5, 0, 4 * p.1 + 3 + p.2⟩ : Q)) (0, 3)
  intro p
  refine ⟨(p.1 + 1, p.2 + 4 * p.1 + 7), ?_⟩
  show (⟨0, 0, 6 * p.1 + 5, 0, 4 * p.1 + 3 + p.2⟩ : Q) [fm]⊢⁺
    ⟨0, 0, 6 * (p.1 + 1) + 5, 0, 4 * (p.1 + 1) + 3 + (p.2 + 4 * p.1 + 7)⟩
  exact cycle p.1 p.2

end Sz23_694_unofficial_491
