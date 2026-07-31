import BBfLean.FM
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# sz23_694_unofficial #428: [5/6, 8/35, 77/2, 3/7, 686/11]

Vector representation:
```
-1 -1  1  0  0
 3  0 -1 -1  0
-1  0  0  1  1
 0  1  0 -1  0
 1  0  0  3 -1
```

This Fractran program doesn't halt. It is the priority-swapped sibling of #419
(fractions 2 and 3 are exchanged, flipping the priority of the `(c,d)↦a` rule above
the `a↦(d,e)` rule), yet its canonical orbit is identical: the reachable states are
`(0,0,0,d,e)` and each reaches the next canonical state via the same clean
piecewise-affine macro (a base-10 odometer): `e ↦ e + 2d` while
`d ↦ d + 4 + 4⌊d/10⌋`. Writing `d = 10(k+1)+r` with `r < 10`, the size register grows
to `14(k+1)+r+4 ≥ 18 ≥ 10`, so the family is closed and `d` strictly increases without
bound. Although the macro's net effect matches #419, the priority swap changes the
internal path: the macro decomposes as drain `d` into `b` (R4); run `⌊d/10⌋+1`
super-rounds each converting 10 of `b` into 7 of `c` (R5 refills `d`, then R1/`(c,d)↦a`
ferry); a residue-`r` front that clears the residual `b`; then a `c`-drain built from
`Ra`/`(c,d)↦a` pairs (`c ↦ 0`, `a ↦ a+2c`, `e ↦ e+c`) followed by an `a`-drain
(`a ↦ 0`, `d,e ↦ +a`). Since `10 ≤ d ≤ e` is preserved and `d` grows, no halting state
is ever reached.

Author: Claude
Tokens used: 107652
-/

namespace Sz23_694_unofficial_428

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a+3, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+1, e+1⟩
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

/-! ## `c`-drain and `a`-drain (the tail phases) -/

/-- `c`-drain: `Ra` then `(c,d)↦a` per unit converts one `c` into `a+2`, `e+1`. -/
theorem cPair : ∀ Cc A E, ((A+1, 0, Cc, 0, E):Q) [fm]⊢* (A+1+2*Cc, 0, 0, 0, E+Cc) := by
  intro Cc; induction' Cc with Cc ih <;> intro A E
  · simp only [Nat.mul_zero, Nat.add_zero]; finish
  · step fm; step fm
    rw [show A+1+2*(Cc+1) = (A+2)+1+2*Cc from by ring,
        show E+(Cc+1) = (E+1)+Cc from by ring]
    exact ih (A+2) (E+1)

/-- `a`-drain: `Ra` repeated moves all of `a` into `d` and `e`. -/
theorem aDrain : ∀ A Dd E, ((A, 0, 0, Dd, E):Q) [fm]⊢* (0, 0, 0, Dd+A, E+A) := by
  intro A; induction' A with A ih <;> intro Dd E
  · simp only [Nat.add_zero]; finish
  · step fm
    rw [show Dd+(A+1) = (Dd+1)+A from by ring, show E+(A+1) = (E+1)+A from by ring]
    exact ih (Dd+1) (E+1)

/-- Combined tail: `c`-drain then `a`-drain. -/
theorem aTail (A Cc E : ℕ) :
    ((A+1, 0, Cc, 0, E):Q) [fm]⊢* (0, 0, 0, A+1+2*Cc, A+1+3*Cc+E) := by
  have h1 := cPair Cc A E
  have h2 := aDrain (A+1+2*Cc) 0 (E+Cc)
  rw [Nat.zero_add] at h2
  rw [show (E+Cc)+(A+1+2*Cc) = A+1+3*Cc+E from by ring] at h2
  exact stepStar_trans h1 h2

/-! ## Residue finishing phase (clear residual `b`, then drain `c` and `a`) -/

/-- Finish from residual `b = r < 10`: `(0,r,C,0,f+1) ⊢⁺ (0,0,0, 2C+r+4, 3C+f+2r+1)`. -/
theorem finishDrain (r C f : ℕ) (hr : r < 10) (hC : 3 ≤ C) :
    ((0, r, C, 0, f+1):Q) [fm]⊢⁺ (0, 0, 0, 2*C+r+4, 3*C+f+2*r+1) := by
  obtain ⟨D, rfl⟩ : ∃ D, C = D + 3 := ⟨C - 3, by omega⟩
  refine stepPlus_stepStar_stepPlus (step_stepPlus (stepR5 r (D+3) f)) ?_
  interval_cases r
  · step fm; step fm; step fm
    rw [show 2*(D+3)+0+4 = 9+1+2*D from by ring,
        show 3*(D+3)+f+2*0+1 = 9+1+3*D+f from by ring]
    exact aTail 9 D f
  · step fm; step fm; step fm; step fm
    rw [show 2*(D+3)+1+4 = 8+1+2*(D+1) from by ring,
        show 3*(D+3)+f+2*1+1 = 8+1+3*(D+1)+f from by ring]
    exact aTail 8 (D+1) f
  · step fm; step fm; step fm; step fm; step fm
    rw [show 2*(D+3)+2+4 = 7+1+2*(D+2) from by ring,
        show 3*(D+3)+f+2*2+1 = 7+1+3*(D+2)+f from by ring]
    exact aTail 7 (D+2) f
  · step fm; step fm; step fm; step fm; step fm; step fm
    rw [show 2*(D+3)+3+4 = 6+1+2*(D+3) from by ring,
        show 3*(D+3)+f+2*3+1 = 6+1+3*(D+3)+f from by ring]
    exact aTail 6 (D+3) f
  · step fm; step fm; step fm; step fm; step fm; step fm; step fm
    rw [show 2*(D+3)+4+4 = 5+1+2*(D+4) from by ring,
        show 3*(D+3)+f+2*4+1 = 5+1+3*(D+4)+f from by ring]
    exact aTail 5 (D+4) f
  · step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm
    rw [show 2*(D+3)+5+4 = 4+1+2*(D+5) from by ring,
        show 3*(D+3)+f+2*5+1 = 4+1+3*(D+5)+f from by ring]
    exact aTail 4 (D+5) f
  · step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm
    rw [show 2*(D+3)+6+4 = 3+1+2*(D+6) from by ring,
        show 3*(D+3)+f+2*6+1 = 3+1+3*(D+6)+f from by ring]
    exact aTail 3 (D+6) f
  · step fm; step fm; step fm; step fm; step fm
    step fm; step fm; step fm; step fm; step fm
    rw [show 2*(D+3)+7+4 = 2+1+2*(D+7) from by ring,
        show 3*(D+3)+f+2*7+1 = 2+1+3*(D+7)+f from by ring]
    exact aTail 2 (D+7) f
  · step fm; step fm; step fm; step fm; step fm; step fm
    step fm; step fm; step fm; step fm; step fm
    rw [show 2*(D+3)+8+4 = 1+1+2*(D+8) from by ring,
        show 3*(D+3)+f+2*8+1 = 1+1+3*(D+8)+f from by ring]
    exact aTail 1 (D+8) f
  · step fm; step fm; step fm; step fm; step fm; step fm
    step fm; step fm; step fm; step fm; step fm; step fm
    rw [show 2*(D+3)+9+4 = 0+1+2*(D+9) from by ring,
        show 3*(D+3)+f+2*9+1 = 0+1+3*(D+9)+f from by ring]
    exact aTail 0 (D+9) f

/-! ## Canonical → canonical macro -/

/-- `(0,0,0, 10(k+1)+r, (k+2)+f) ⊢⁺ (0,0,0, 14(k+1)+r+4, ·)`, the odometer step. -/
theorem mainMacro (k r f : ℕ) (hr : r < 10) :
    ((0, 0, 0, 10*(k+1)+r, (k+2)+f):Q) [fm]⊢⁺
      (0, 0, 0, 2*(7*(k+1))+r+4, 3*(7*(k+1))+f+2*r+1) := by
  have h1 := drainD (10*(k+1)+r) 0 ((k+2)+f)
  rw [Nat.zero_add] at h1
  have h2 := rounds (k+1) r 0 (1+f)
  rw [Nat.zero_add] at h2
  have h3 := finishDrain r (7*(k+1)) f hr (by omega)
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

end Sz23_694_unofficial_428
