import BBfLean.FM
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# sz23_694_unofficial #419: [5/6, 77/2, 8/35, 3/7, 686/11]

Vector representation:
```
-1 -1  1  0  0
-1  0  0  1  1
 3  0 -1 -1  0
 0  1  0 -1  0
 1  0  0  3 -1
```

This Fractran program doesn't halt. The reachable orbit passes through canonical
states `(0,0,0,d,e)` and each reaches the next canonical state via a clean
piecewise-affine macro (a base-10 odometer): `e ↦ e + 2d` while
`d ↦ d + 4 + 4⌊d/10⌋`. Writing `d = 10(k+1)+r` with `r < 10`, the size register
grows to `14(k+1)+r+4 ≥ 18`, which is again `≥ 10`, so the family is closed and `d`
strictly increases without bound. The macro decomposes as: drain `d` into `b`; run
`⌊d/10⌋+1` "super-rounds" that each convert 10 units of `b` into 7 units of `c`
(using the fifth rule to refill `d`); then a residue-`r` finishing phase that drains
the residual `b`; and finally a `c`-drain (rules R3,R2,R2,R2 per unit converting one
`c` into `d+2`, `e+3`). Since `10 ≤ d ≤ e` is preserved and `d` grows, no halting
state is ever reached.

Author: Claude
Tokens used: 141067
-/

namespace Sz23_694_unofficial_419

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+1, e+1⟩
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a+3, b, c, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a+1, b, c, d+3, e⟩
  | _ => none

/-! ## Elementary steps and register-transfer chains -/

/-- Single R5 step, generic over the (possibly zero) symbolic register `c`. -/
theorem stepR5 (b c e : ℕ) : ((0, b, c, 0, e+1):Q) [fm]⊢ (1, b, c, 3, e) := by
  rcases c with _|c <;> rfl

/-- Drain `d` fully into `b` (rule R4 repeated). -/
theorem drainD : ∀ d b e, ((0, b, 0, d, e):Q) [fm]⊢* (0, b+d, 0, 0, e) := by
  intro d; induction' d with d ih <;> intro b e
  · simp only [Nat.add_zero]; finish
  · step fm
    rw [show b+(d+1) = (b+1)+d from by ring]
    exact ih (b+1) e

/-- The `c`-drain: R3,R2,R2,R2 per unit converts one `c` into `d+2`, `e+3`. -/
theorem cDrain : ∀ C D E, ((0, 0, C, D+1, E):Q) [fm]⊢* (0, 0, 0, D+1+2*C, E+3*C) := by
  intro C; induction' C with C ih <;> intro D E
  · simp only [Nat.mul_zero, Nat.add_zero]; finish
  · step fm; step fm; step fm; step fm
    rw [show D+1+2*(C+1) = (D+2)+1+2*C from by ring,
        show E+3*(C+1) = (E+3)+3*C from by ring,
        show D+3 = (D+2)+1 from by ring]
    exact ih (D+2) (E+3)

/-! ## Super-round: convert 10 of `b` into 7 of `c`, refilling `d` via R5 -/

/-- One super-round (valid for any `b ≥ 10`, parameterized as `B+10`). -/
theorem superRound (B C E : ℕ) : ((0, B+10, C, 0, E+1):Q) [fm]⊢* (0, B, C+7, 0, E) := by
  refine stepStar_trans (step_stepStar (stepR5 (B+10) C E)) ?_
  step fm; step fm; step fm; step fm; step fm; step fm; step fm
  step fm; step fm; step fm; step fm; step fm; step fm
  finish

/-- Iterate `q` super-rounds. -/
theorem rounds : ∀ q B C E, ((0, B+10*q, C, 0, E+q):Q) [fm]⊢* (0, B, C+7*q, 0, E) := by
  intro q; induction' q with q ih <;> intro B C E
  · simp only [Nat.mul_zero, Nat.add_zero]; finish
  · have s1 := superRound (B+10*q) C (E+q)
    have s2 := ih B (C+7) E
    rw [show B+10*(q+1) = (B+10*q)+10 from by ring,
        show E+(q+1) = (E+q)+1 from by ring,
        show C+7*(q+1) = (C+7)+7*q from by ring]
    exact stepStar_trans s1 s2

/-! ## Residue finishing phase (drain residual `b`, then `c`) -/

/-- Finish from residual `b = r < 10`: `(0,r,C,0,f+1) ⊢⁺ (0,0,0, 2C+r+4, 3C+f+2r+1)`. -/
theorem finishDrain (r C f : ℕ) (hr : r < 10) :
    ((0, r, C, 0, f+1):Q) [fm]⊢⁺ (0, 0, 0, 2*C+r+4, 3*C+f+2*r+1) := by
  refine stepPlus_stepStar_stepPlus (step_stepPlus (stepR5 r C f)) ?_
  interval_cases r
  · step fm
    rw [show (2*C+0+4:ℕ) = 3+1+2*C from by ring,
        show (3*C+f+2*0+1:ℕ) = (f+1)+3*C from by ring]
    exact cDrain C 3 (f+1)
  · step fm
    rw [show (2*C+1+4:ℕ) = 2+1+2*(C+1) from by ring,
        show (3*C+f+2*1+1:ℕ) = f+3*(C+1) from by ring]
    exact cDrain (C+1) 2 f
  · step fm; step fm; step fm; step fm; step fm
    rw [show (2*C+2+4:ℕ) = 3+1+2*(C+1) from by ring,
        show (3*C+f+2*2+1:ℕ) = (f+2)+3*(C+1) from by ring]
    exact cDrain (C+1) 3 (f+2)
  · step fm; step fm; step fm; step fm; step fm
    rw [show (2*C+3+4:ℕ) = 2+1+2*(C+2) from by ring,
        show (3*C+f+2*3+1:ℕ) = (f+1)+3*(C+2) from by ring]
    exact cDrain (C+2) 2 (f+1)
  · step fm; step fm; step fm; step fm; step fm
    rw [show (2*C+4+4:ℕ) = 1+1+2*(C+3) from by ring,
        show (3*C+f+2*4+1:ℕ) = f+3*(C+3) from by ring]
    exact cDrain (C+3) 1 f
  · step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm
    rw [show (2*C+5+4:ℕ) = 2+1+2*(C+3) from by ring,
        show (3*C+f+2*5+1:ℕ) = (f+2)+3*(C+3) from by ring]
    exact cDrain (C+3) 2 (f+2)
  · step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm
    rw [show (2*C+6+4:ℕ) = 1+1+2*(C+4) from by ring,
        show (3*C+f+2*6+1:ℕ) = (f+1)+3*(C+4) from by ring]
    exact cDrain (C+4) 1 (f+1)
  · step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm
    rw [show (2*C+7+4:ℕ) = 0+1+2*(C+5) from by ring,
        show (3*C+f+2*7+1:ℕ) = f+3*(C+5) from by ring]
    exact cDrain (C+5) 0 f
  · step fm; step fm; step fm; step fm; step fm; step fm; step fm
    step fm; step fm; step fm; step fm; step fm; step fm
    rw [show (2*C+8+4:ℕ) = 1+1+2*(C+5) from by ring,
        show (3*C+f+2*8+1:ℕ) = (f+2)+3*(C+5) from by ring]
    exact cDrain (C+5) 1 (f+2)
  · step fm; step fm; step fm; step fm; step fm; step fm; step fm
    step fm; step fm; step fm; step fm; step fm; step fm
    rw [show (2*C+9+4:ℕ) = 0+1+2*(C+6) from by ring,
        show (3*C+f+2*9+1:ℕ) = (f+1)+3*(C+6) from by ring]
    exact cDrain (C+6) 0 (f+1)

/-! ## Canonical → canonical macro -/

/-- `(0,0,0, 10(k+1)+r, (k+2)+f) ⊢⁺ (0,0,0, 14(k+1)+r+4, ·)`, the odometer step. -/
theorem mainMacro (k r f : ℕ) (hr : r < 10) :
    ((0, 0, 0, 10*(k+1)+r, (k+2)+f):Q) [fm]⊢⁺
      (0, 0, 0, 2*(7*(k+1))+r+4, 3*(7*(k+1))+f+2*r+1) := by
  have h1 := drainD (10*(k+1)+r) 0 ((k+2)+f)
  rw [Nat.zero_add] at h1
  have h2 := rounds (k+1) r 0 (1+f)
  rw [Nat.zero_add] at h2
  have h3 := finishDrain r (7*(k+1)) f hr
  rw [show r+10*(k+1) = 10*(k+1)+r from by ring,
      show (1+f)+(k+1) = (k+2)+f from by ring,
      show (1:ℕ)+f = f+1 from by ring] at h2
  exact stepStar_stepPlus_stepPlus (stepStar_trans h1 h2) h3

/-! ## Main theorem -/

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ((0,0,0,13,31):Q)) (by execute fm 82)
  apply progress_nonhalt (fm := fm)
    (P := fun q ↦ ∃ d e, q = ((0,0,0,d,e):Q) ∧ 10 ≤ d ∧ d ≤ e)
  · rintro q ⟨d, e, rfl, hd, hde⟩
    obtain ⟨k, hk⟩ : ∃ k, d/10 = k+1 := ⟨d/10 - 1, by omega⟩
    obtain ⟨r, hr, hdeq⟩ : ∃ r, r < 10 ∧ d = 10*(k+1) + r :=
      ⟨d % 10, by omega, by omega⟩
    obtain ⟨f, hf⟩ : ∃ f, e = (k+2) + f := ⟨e - (k+2), by omega⟩
    subst hdeq
    subst hf
    exact ⟨((0, 0, 0, 2*(7*(k+1))+r+4, 3*(7*(k+1))+f+2*r+1):Q),
      ⟨2*(7*(k+1))+r+4, 3*(7*(k+1))+f+2*r+1, rfl, by omega, by omega⟩,
      mainMacro k r f hr⟩
  · exact ⟨13, 31, rfl, by omega, by omega⟩

end Sz23_694_unofficial_419
