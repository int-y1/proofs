import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #570: [77/15, 9/91, 250/7, 13/11, 77/2]

Vector representation:
```
 0 -1 -1  1  1  0
 0  2  0 -1  0 -1
 1  0  3 -1  0  0
 0  0  0  0 -1  1
-1  0  0  1  1  0
```

This Fractran program doesn't halt.

## Orbit structure

The registers correspond to primes `a=2, b=3, c=5, d=7, e=11, f=13`. From `c₀` the
orbit settles into the canonical family `(a,0,c,0,e,0)` (only `a`, `c`, `e` nonzero).
One macro-step maps `(a,c,e) ↦ (a+e, c+e+3, 2e+1)`: the register `e` doubles
(`e ↦ 2e+1`) while `a` and `c` grow linearly relative to `e`, so the orbit grows
without bound and never halts. This machine is the exact register-relabelling of the
proven #177 under the permutation `σ : (a,b,c,d,e,f) ↦ (f,b,c,a,d,e)` (verified
numerically: `fm₅₇₀ ∘ σ = σ ∘ fm₁₇₇`, and σ preserves rule priority), so the macro
table and all phase lemmas port verbatim; only the bootstrap is re-derived, since
`c₀` needs `9` opening steps to reach the first canonical state `(2,0,7,0,3,0)`
(not `σ(c₀)`). Each macro decomposes into three phases: rule `R4` transfers `e` into
`f`, the `R5` opener consumes one `a`, and a single "grind" of rules `R1`, `R2`, `R3`
(priority order, never touching `R4`/`R5` under the invariants) drains the auxiliary
registers, proved by strong induction on the measure `a+2b+4e` under invariants
`a+c ≥ e+1` and `a+b ≥ 1 ∨ e = 0`. The canonical invariant `c ≥ e+3` (with `a ≥ 1`)
is preserved by the macro (`c+e+3 ≥ (2e+1)+3`), so the family is closed and
`progress_nonhalt` closes the goal.

Author: Claude (Opus 4.8)
Tokens used: 76974
-/

namespace Sz23_694_unofficial_570

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e, f⟩ => some ⟨a, b, c, d+1, e+1, f⟩
  | ⟨a, b, c, d+1, e, f+1⟩ => some ⟨a, b+2, c, d, e, f⟩
  | ⟨a, b, c, d+1, e, f⟩ => some ⟨a+1, b, c+3, d, e, f⟩
  | ⟨a, b, c, d, e+1, f⟩ => some ⟨a, b, c, d, e, f+1⟩
  | ⟨a+1, b, c, d, e, f⟩ => some ⟨a, b, c, d+1, e+1, f⟩
  | _ => none

/-- Componentwise congruence for canonical tuples (avoids `simp`/`omega` `True`-conjunct
issues when reconciling the two syntactic forms of a macro's target). -/
theorem qeq {a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 : ℕ}
    (h1 : a1 = b1) (h2 : a2 = b2) (h3 : a3 = b3)
    (h4 : a4 = b4) (h5 : a5 = b5) (h6 : a6 = b6) :
    ((a6,a2,a3,a1,a4,a5):Q) = ((b6,b2,b3,b1,b4,b5):Q) := by
  subst h1 h2 h3 h4 h5 h6; rfl

/-- Phase A: rule `R4` transfers register `e` into register `f`. -/
theorem phaseA : ∀ D c e f, ((f,0,c,0,D,e):Q) [fm]⊢* (f,0,c,0,0,e+D) := by
  intro D; induction' D with D ih <;> intro c e f
  · simp only [Nat.add_zero]; finish
  · step fm
    rw [show e+(D+1) = (e+1)+D from by ring]
    exact ih c (e+1) f

/-- Opener: rule `R5` consumes one `a`, seeding the grind. -/
theorem opener : ∀ c D F, ((F+1,0,c,0,0,D):Q) [fm]⊢* (F,0,c,1,1,D) := by
  intro c D F; step fm; finish

/-- The grind: rules `R1`, `R2`, `R3` fire in priority order (`R4`/`R5` never fire
under the invariants), draining the working registers to `0`. Firing counts give the
closed form below. -/
theorem grind : ∀ N a b c d e f, a + 2*b + 4*e ≤ N → a + c ≥ e + 1 → (a + b ≥ 1 ∨ e = 0) →
    ((f,b,c,a,d,e):Q) [fm]⊢* ( f + a + b + e, 0, c + 3*a + 2*b + e,0, d + b + 2*e, 0) := by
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
          rw [show (( (f+1)+A+0+0,0,(c+3)+3*A+2*0+0,0, d+0+2*0, 0):Q)
                = ( f+(A+1)+0+0,0, c+3*(A+1)+2*0+0,0, d+0+2*0, 0) from qeq (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)] at h
          exact h
        · -- R2 (a≥1, b=0, e≥1)
          step fm
          have hb : A + 2*2 + 4*E ≤ N := by omega
          have hi1 : A + c ≥ E + 1 := by omega
          have hi2 : A + 2 ≥ 1 ∨ E = 0 := Or.inl (by omega)
          have h := ih A 2 c d E f hb hi1 hi2
          rw [show (( f+A+2+E,0, c+3*A+2*2+E,0, d+2+2*E, 0):Q)
                = ( f+(A+1)+0+(E+1),0, c+3*(A+1)+2*0+(E+1),0, d+0+2*(E+1), 0) from qeq (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)] at h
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
            rw [show (( (f+1)+A+(B+1)+0,0, 3+3*A+2*(B+1)+0,0, d+(B+1)+2*0, 0):Q)
                  = ( f+(A+1)+(B+1)+0,0, 0+3*(A+1)+2*(B+1)+0,0, d+(B+1)+2*0, 0) from qeq (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)] at h
            exact h
          · -- R2 (a≥1, c=0, e≥1)
            step fm
            have hb : A + 2*(B+1+2) + 4*E ≤ N := by omega
            have hi1 : A + 0 ≥ E + 1 := by omega
            have hi2 : A + (B+1+2) ≥ 1 ∨ E = 0 := Or.inl (by omega)
            have h := ih A (B+1+2) 0 d E f hb hi1 hi2
            rw [show (( f+A+(B+1+2)+E,0, 0+3*A+2*(B+1+2)+E,0, d+(B+1+2)+2*E, 0):Q)
                  = ( f+(A+1)+(B+1)+(E+1),0, 0+3*(A+1)+2*(B+1)+(E+1),0, d+(B+1)+2*(E+1), 0)
                  from qeq (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)] at h
            exact h
      · -- R1 (b≥1, c≥1)
        step fm
        have hb : (a+1) + 2*B + 4*e ≤ N := by omega
        have hi1 : (a+1) + C ≥ e + 1 := by omega
        have hi2 : (a+1) + B ≥ 1 ∨ e = 0 := Or.inl (by omega)
        have h := ih (a+1) B C (d+1) e f hb hi1 hi2
        rw [show (( f+(a+1)+B+e,0, C+3*(a+1)+2*B+e,0, (d+1)+B+2*e, 0):Q)
              = ( f+a+(B+1)+e,0, (C+1)+3*a+2*(B+1)+e,0, d+(B+1)+2*e, 0) from qeq (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)] at h
        exact h

/-- The canonical → canonical macro `(a,c,e) ↦ (a+e, c+e+3, 2e+1)`. -/
theorem macroStep : ∀ c d F, d + 3 ≤ c →
    ((F+1,0,c,0,d,0):Q) [fm]⊢⁺ ( (F+1)+d,0, c+d+3,0, 2*d+1, 0) := by
  intro c d F hcd
  refine stepStar_stepPlus ?_ (by intro heq; simp only [Prod.mk.injEq, true_and] at heq; omega)
  have hA : ((F+1,0,c,0,d,0):Q) [fm]⊢* (F+1,0,c,0,0,d) := by
    have h := phaseA d c 0 (F+1)
    rwa [show (0:ℕ)+d = d from by ring] at h
  have hO : ((F+1,0,c,0,0,d):Q) [fm]⊢* (F,0,c,1,1,d) := opener c d F
  have hG : ((F,0,c,1,1,d):Q) [fm]⊢* ( (F+1)+d,0, c+d+3,0, 2*d+1, 0) := by
    have hb : (1:ℕ) + 2*0 + 4*d ≤ 1 + 2*0 + 4*d := le_refl _
    have hi1 : (1:ℕ) + c ≥ d + 1 := by omega
    have hi2 : (1:ℕ) + 0 ≥ 1 ∨ d = 0 := Or.inl (by omega)
    have h := grind (1 + 2*0 + 4*d) 1 0 c 1 d F hb hi1 hi2
    rw [show (( F+1+0+d,0, c+3*1+2*0+d,0, 1+0+2*d, 0):Q)
          = ( (F+1)+d,0, c+d+3,0, 2*d+1, 0) from qeq (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)] at h
    exact h
  exact stepStar_trans hA (stepStar_trans hO hG)

/-- Canonical invariant: `(a,0,c,0,e,0)` with `a ≥ 1` and `c ≥ e+3`. -/
def P (q : Q) : Prop := ∃ c d F, q = ((F+1,0,c,0,d,0):Q) ∧ d + 3 ≤ c

theorem progress : ∀ q, P q → ∃ q', P q' ∧ q [fm]⊢⁺ q' := by
  rintro q ⟨c, d, F, rfl, hcd⟩
  refine ⟨( (F+1)+d,0, c+d+3,0, 2*d+1, 0), ⟨c+d+3, 2*d+1, F+d, ?_, by omega⟩,
    macroStep c d F hcd⟩
  simp only [Prod.mk.injEq, and_true]; omega

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ((2,0,7,0,3,0):Q)) (by execute fm 9)
  exact progress_nonhalt P progress ⟨7, 3, 1, rfl, by omega⟩

end Sz23_694_unofficial_570
