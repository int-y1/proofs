import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #177: [14/15, 9/22, 1625/2, 11/7, 14/13]

Vector representation:
```
 1 -1 -1  1  0  0
-1  2  0  0 -1  0
-1  0  3  0  0  1
 0  0  0 -1  1  0
 1  0  0  1  0 -1
```

This Fractran program doesn't halt.

## Orbit structure

The registers correspond to primes `a=2, b=3, c=5, d=7, e=11, f=13`. From `c₀` the
orbit settles into the canonical family `(0,0,c,d,0,f)` (only `c`, `d`, `f` nonzero).
One macro-step maps `(c,d,f) ↦ (c+d+3, 2d+1, f+d)`: the register `d` doubles
(`d ↦ 2d+1`) while `c` and `f` grow linearly relative to `d`. So the orbit grows
without bound and never halts.

Each macro decomposes into three phases. First `R4` drains `d` into `e` giving
`(0,0,c,0,d,f)`. Then the `R5` opener consumes one `f` producing `(1,0,c,1,d,f-1)`.
Finally a single "grind" phase runs rules `R1`, `R2`, `R3` (in priority order, never
touching `R4`/`R5`) until `a=b=e=0`; a firing-count computation shows this grind sends
`(a,b,c,d,e,f) ↦ (0,0, c+3a+2b+e, d+b+2e, 0, f+a+b+e)`. Applied to the post-opener
state this yields exactly `(c+d+3, 2d+1, f+d)`, unifying both internal regimes (the
one where `e` runs out first and the one where `c` runs out first). The grind is proved
by strong induction on the measure `a+2b+4e` under the invariants `a+c ≥ e+1` (so `c`
never empties while `e>0`, keeping the machine off rule `R4`) and `a+b ≥ 1 ∨ e = 0`.
The canonical invariant `c ≥ d+3` (with `f ≥ 1`) is preserved by the macro
(`c+d+3 ≥ (2d+1)+3`) and supplies the grind's `a+c ≥ e+1` at the opener, so the family
is closed and `progress_nonhalt` closes the goal.

Author: Claude Code (Opus 4.8)
Tokens used: 178281
-/

namespace Sz23_694_unofficial_177

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e, f⟩ => some ⟨a+1, b, c, d+1, e, f⟩
  | ⟨a+1, b, c, d, e+1, f⟩ => some ⟨a, b+2, c, d, e, f⟩
  | ⟨a+1, b, c, d, e, f⟩ => some ⟨a, b, c+3, d, e, f+1⟩
  | ⟨a, b, c, d+1, e, f⟩ => some ⟨a, b, c, d, e+1, f⟩
  | ⟨a, b, c, d, e, f+1⟩ => some ⟨a+1, b, c, d+1, e, f⟩
  | _ => none

/-- Componentwise congruence for canonical tuples (avoids `simp`/`omega` `True`-conjunct
issues when reconciling the two syntactic forms of a macro's target). -/
theorem qeq {a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 : ℕ}
    (h1 : a1 = b1) (h2 : a2 = b2) (h3 : a3 = b3)
    (h4 : a4 = b4) (h5 : a5 = b5) (h6 : a6 = b6) :
    ((a1,a2,a3,a4,a5,a6):Q) = ((b1,b2,b3,b4,b5,b6):Q) := by
  subst h1 h2 h3 h4 h5 h6; rfl

/-- Phase A: rule `R4` drains register `d` into register `e`. -/
theorem phaseA : ∀ D c e f, ((0,0,c,D,e,f):Q) [fm]⊢* (0,0,c,0,e+D,f) := by
  intro D; induction' D with D ih <;> intro c e f
  · simp only [Nat.add_zero]; finish
  · step fm
    rw [show e+(D+1) = (e+1)+D from by ring]
    exact ih c (e+1) f

/-- Opener: rule `R5` consumes one `f`, seeding the grind. -/
theorem opener : ∀ c D F, ((0,0,c,0,D,F+1):Q) [fm]⊢* (1,0,c,1,D,F) := by
  intro c D F; step fm; finish

/-- The grind: with rules `R1`, `R2`, `R3` (priority order, `R4`/`R5` never fire under
the invariants), drain `a`, `b`, `e` to `0`. Firing counts give the closed form below. -/
theorem grind : ∀ N a b c d e f, a + 2*b + 4*e ≤ N → a + c ≥ e + 1 → (a + b ≥ 1 ∨ e = 0) →
    ((a,b,c,d,e,f):Q) [fm]⊢* (0, 0, c + 3*a + 2*b + e, d + b + 2*e, 0, f + a + b + e) := by
  intro N; induction N with
  | zero =>
    intro a b c d e f hN _ _
    have hz : a = 0 ∧ b = 0 ∧ e = 0 := by omega
    obtain ⟨rfl, rfl, rfl⟩ := hz
    finish
  | succ N ih =>
    intro a b c d e f hN h1 h2
    rcases b with _ | B
    · rcases a with _ | A
      · -- a = 0, b = 0 : then e = 0, canonical target
        have he : e = 0 := by omega
        subst he
        finish
      · rcases e with _ | E
        · -- R3 (a≥1, b=0, e=0)
          step fm
          have hb : A + 2*0 + 4*0 ≤ N := by omega
          have hi1 : A + (c+3) ≥ 0 + 1 := by omega
          have hi2 : A + 0 ≥ 1 ∨ (0:ℕ) = 0 := Or.inr rfl
          have h := ih A 0 (c+3) d 0 (f+1) hb hi1 hi2
          rw [show ((0,0,(c+3)+3*A+2*0+0, d+0+2*0, 0, (f+1)+A+0+0):Q)
                = (0,0, c+3*(A+1)+2*0+0, d+0+2*0, 0, f+(A+1)+0+0) from qeq (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)] at h
          exact h
        · -- R2 (a≥1, b=0, e≥1)
          step fm
          have hb : A + 2*2 + 4*E ≤ N := by omega
          have hi1 : A + c ≥ E + 1 := by omega
          have hi2 : A + 2 ≥ 1 ∨ E = 0 := Or.inl (by omega)
          have h := ih A 2 c d E f hb hi1 hi2
          rw [show ((0,0, c+3*A+2*2+E, d+2+2*E, 0, f+A+2+E):Q)
                = (0,0, c+3*(A+1)+2*0+(E+1), d+0+2*(E+1), 0, f+(A+1)+0+(E+1)) from qeq (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)] at h
          exact h
    · rcases c with _ | C
      · rcases a with _ | A
        · -- a = 0, c = 0 : impossible (a+c ≥ e+1 ≥ 1)
          exfalso; omega
        · rcases e with _ | E
          · -- R3 (a≥1, c=0, e=0)
            step fm
            have hb : A + 2*(B+1) + 4*0 ≤ N := by omega
            have hi1 : A + 3 ≥ 0 + 1 := by omega
            have hi2 : A + (B+1) ≥ 1 ∨ (0:ℕ) = 0 := Or.inr rfl
            have h := ih A (B+1) 3 d 0 (f+1) hb hi1 hi2
            rw [show ((0,0, 3+3*A+2*(B+1)+0, d+(B+1)+2*0, 0, (f+1)+A+(B+1)+0):Q)
                  = (0,0, 0+3*(A+1)+2*(B+1)+0, d+(B+1)+2*0, 0, f+(A+1)+(B+1)+0) from qeq (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)] at h
            exact h
          · -- R2 (a≥1, c=0, e≥1)
            step fm
            have hb : A + 2*(B+1+2) + 4*E ≤ N := by omega
            have hi1 : A + 0 ≥ E + 1 := by omega
            have hi2 : A + (B+1+2) ≥ 1 ∨ E = 0 := Or.inl (by omega)
            have h := ih A (B+1+2) 0 d E f hb hi1 hi2
            rw [show ((0,0, 0+3*A+2*(B+1+2)+E, d+(B+1+2)+2*E, 0, f+A+(B+1+2)+E):Q)
                  = (0,0, 0+3*(A+1)+2*(B+1)+(E+1), d+(B+1)+2*(E+1), 0, f+(A+1)+(B+1)+(E+1))
                  from qeq (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)] at h
            exact h
      · -- R1 (b≥1, c≥1)
        step fm
        have hb : (a+1) + 2*B + 4*e ≤ N := by omega
        have hi1 : (a+1) + C ≥ e + 1 := by omega
        have hi2 : (a+1) + B ≥ 1 ∨ e = 0 := Or.inl (by omega)
        have h := ih (a+1) B C (d+1) e f hb hi1 hi2
        rw [show ((0,0, C+3*(a+1)+2*B+e, (d+1)+B+2*e, 0, f+(a+1)+B+e):Q)
              = (0,0, (C+1)+3*a+2*(B+1)+e, d+(B+1)+2*e, 0, f+a+(B+1)+e) from qeq (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)] at h
        exact h

/-- The canonical → canonical macro `(c,d,f) ↦ (c+d+3, 2d+1, f+d)`. -/
theorem macroStep : ∀ c d F, d + 3 ≤ c →
    ((0,0,c,d,0,F+1):Q) [fm]⊢⁺ (0,0, c+d+3, 2*d+1, 0, (F+1)+d) := by
  intro c d F hcd
  refine stepStar_stepPlus ?_ (by intro heq; simp only [Prod.mk.injEq, true_and] at heq; omega)
  have hA : ((0,0,c,d,0,F+1):Q) [fm]⊢* (0,0,c,0,d,F+1) := by
    have h := phaseA d c 0 (F+1)
    rwa [show (0:ℕ)+d = d from by ring] at h
  have hO : ((0,0,c,0,d,F+1):Q) [fm]⊢* (1,0,c,1,d,F) := opener c d F
  have hG : ((1,0,c,1,d,F):Q) [fm]⊢* (0,0, c+d+3, 2*d+1, 0, (F+1)+d) := by
    have hb : (1:ℕ) + 2*0 + 4*d ≤ 1 + 2*0 + 4*d := le_refl _
    have hi1 : (1:ℕ) + c ≥ d + 1 := by omega
    have hi2 : (1:ℕ) + 0 ≥ 1 ∨ d = 0 := Or.inl (by omega)
    have h := grind (1 + 2*0 + 4*d) 1 0 c 1 d F hb hi1 hi2
    rw [show ((0,0, c+3*1+2*0+d, 1+0+2*d, 0, F+1+0+d):Q)
          = (0,0, c+d+3, 2*d+1, 0, (F+1)+d) from qeq (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)] at h
    exact h
  exact stepStar_trans hA (stepStar_trans hO hG)

/-- Canonical invariant: `(0,0,c,d,0,f)` with `f ≥ 1` and `c ≥ d+3`. -/
def P (q : Q) : Prop := ∃ c d F, q = ((0,0,c,d,0,F+1):Q) ∧ d + 3 ≤ c

theorem progress : ∀ q, P q → ∃ q', P q' ∧ q [fm]⊢⁺ q' := by
  rintro q ⟨c, d, F, rfl, hcd⟩
  refine ⟨(0,0, c+d+3, 2*d+1, 0, (F+1)+d), ⟨c+d+3, 2*d+1, F+d, ?_, by omega⟩,
    macroStep c d F hcd⟩
  simp only [Prod.mk.injEq, true_and]; omega

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ((0,0,3,0,0,1):Q)) (by execute fm 1)
  exact progress_nonhalt P progress ⟨3, 0, 0, rfl, by omega⟩

end Sz23_694_unofficial_177
