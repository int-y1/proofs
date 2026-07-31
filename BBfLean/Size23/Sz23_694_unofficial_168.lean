import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #168: [14/15, 27/22, 1625/2, 11/7, 3/13]

Vector representation:
```
 1 -1 -1  1  0  0
-1  3  0  0 -1  0
-1  0  3  0  0  1
 0  0  0 -1  1  0
 0  1  0  0  0 -1
```

This Fractran program doesn't halt.

The canonical family is `(0,0,C,D,0,F)` (registers `c`, `d`, `f` set). From such a
state the `R4` rule first drains `d` into `e`, then a single `R5` (`f ↦ f-1, b ↦ b+1`,
needing `F ≥ 1`) seeds `b`, after which the machine runs a fixed affine "drain"
governed by the measure `μ = a+2b+6e`, which drops by exactly `1` at every step. The
drain uses only rules `R1,R2,R3` (its action on `a`–`e` is identical to sibling #167;
here `R3` additionally increments `f`), so from any state `(a,b,c,d,e,f)` with
`a ≥ 1 ∨ b ≥ 1 ∨ e = 0` and `a+c ≥ e+1` it reaches
`(0,0,3a+2b+c+3e, b+d+3e, 0, f+a+b+2e)` — the `f` increment `a+b+2e` counts the `R3`
firings and follows from the global conserved quantity `7a+b+2c-4d-4e+f = 7`. Applied
to the canonical state this yields the macro
`(0,0,C,D,0,F) ⊢⁺ (0,0,C+3D+2, 3D+1, 0, F+2D)`, so `C ↦ C+3D+2`, `D ↦ 3D+1`,
`F ↦ F+2D`; all grow without bound (starting from `(3,0,1)`), and the guard
`D+1 ≤ C ∧ 1 ≤ F` is preserved (`3D+2 ≤ C+3D+2` and `1 ≤ F+2D`), giving a complete
canonical→canonical transition. Hence the machine runs forever.

Author: Claude Code (Opus 4.8)
Tokens used: 64632
-/

namespace Sz23_694_unofficial_168

def Q := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e, f⟩ => some ⟨a+1, b, c, d+1, e, f⟩
  | ⟨a+1, b, c, d, e+1, f⟩ => some ⟨a, b+3, c, d, e, f⟩
  | ⟨a+1, b, c, d, e, f⟩ => some ⟨a, b, c+3, d, e, f+1⟩
  | ⟨a, b, c, d+1, e, f⟩ => some ⟨a, b, c, d, e+1, f⟩
  | ⟨a, b, c, d, e, f+1⟩ => some ⟨a, b+1, c, d, e, f⟩
  | _ => none

/-- Phase 1 (`R4` repeated): with `a = b = 0`, drain `d` into `e`. -/
theorem phase1 : ∀ D C E F, (⟨0, 0, C, D, E, F⟩ : Q) [fm]⊢* ⟨0, 0, C, 0, D+E, F⟩ := by
  intro D; induction D with
  | zero => intro C E F; rw [show 0+E = E from by ring]; finish
  | succ D ih =>
    intro C E F
    step fm
    apply stepStar_trans (ih C (E+1) F)
    rw [show D+(E+1) = (D+1)+E from by ring]; finish

/-- The uniform affine drain, by strong induction on the measure `μ = a+2b+6e`, which
strictly decreases by `1` at every step (only rules `R1,R2,R3` fire). The safety guard
`a ≥ 1 ∨ b ≥ 1 ∨ e = 0` rules out the stuck configuration `(0,0,c,d,e)` with `e ≥ 1`,
and `a+c ≥ e+1` keeps the orbit off the halting boundary. The end state is
`(0,0,3a+2b+c+3e, b+d+3e, 0, f+a+b+2e)`, the `f` increment counting the `R3` firings. -/
theorem drain : ∀ N, ∀ a b c d e f, a+2*b+6*e = N → (a ≥ 1 ∨ b ≥ 1 ∨ e = 0) →
    a+c ≥ e+1 →
    (⟨a, b, c, d, e, f⟩ : Q) [fm]⊢* ⟨0, 0, 3*a+2*b+c+3*e, b+d+3*e, 0, f+a+b+2*e⟩ := by
  intro N
  induction' N using Nat.strongRecOn with N ih
  intro a b c d e f hN hsafe hpre
  rcases a with _ | a'
  · -- a = 0
    rcases b with _ | b'
    · -- a = 0, b = 0: forced e = 0, terminal
      have he : e = 0 := by omega
      subst he
      rw [show 3*0+2*0+c+3*0 = c from by ring, show 0+d+3*0 = d from by ring,
          show f+0+0+2*0 = f from by ring]; finish
    · -- a = 0, b = b'+1: R1 fires (c ≥ e+1 ≥ 1)
      rcases c with _ | c'
      · exact absurd hpre (by omega)
      · step fm
        rw [show 3*0+2*(b'+1)+(c'+1)+3*e = 3*1+2*b'+c'+3*e from by ring,
            show (b'+1)+d+3*e = b'+(d+1)+3*e from by ring,
            show f+0+(b'+1)+2*e = f+1+b'+2*e from by ring]
        exact ih (1+2*b'+6*e) (by omega) 1 b' c' (d+1) e f (by ring)
          (Or.inl (by omega)) (by omega)
  · -- a = a'+1
    rcases b with _ | b'
    · -- b = 0
      rcases e with _ | e'
      · -- e = 0: R3 fires
        step fm
        rw [show 3*(a'+1)+2*0+c+3*0 = 3*a'+2*0+(c+3)+3*0 from by ring,
            show f+(a'+1)+0+2*0 = (f+1)+a'+0+2*0 from by ring]
        exact ih (a'+2*0+6*0) (by omega) a' 0 (c+3) d 0 (f+1) (by ring)
          (Or.inr (Or.inr rfl)) (by omega)
      · -- e = e'+1: R2 fires
        step fm
        rw [show 3*(a'+1)+2*0+c+3*(e'+1) = 3*a'+2*3+c+3*e' from by ring,
            show 0+d+3*(e'+1) = 3+d+3*e' from by ring,
            show f+(a'+1)+0+2*(e'+1) = f+a'+3+2*e' from by ring]
        exact ih (a'+2*3+6*e') (by omega) a' 3 c d e' f (by ring)
          (Or.inr (Or.inl (by omega))) (by omega)
    · -- b = b'+1
      rcases c with _ | c'
      · -- c = 0
        rcases e with _ | e'
        · -- e = 0: R3 fires
          step fm
          rw [show 3*(a'+1)+2*(b'+1)+0+3*0 = 3*a'+2*(b'+1)+3+3*0 from by ring,
              show f+(a'+1)+(b'+1)+2*0 = (f+1)+a'+(b'+1)+2*0 from by ring]
          exact ih (a'+2*(b'+1)+6*0) (by omega) a' (b'+1) 3 d 0 (f+1) (by ring)
            (Or.inr (Or.inl (by omega))) (by omega)
        · -- e = e'+1: R2 fires
          step fm
          rw [show 3*(a'+1)+2*(b'+1)+0+3*(e'+1) = 3*a'+2*(b'+1+3)+0+3*e' from by ring,
              show (b'+1)+d+3*(e'+1) = (b'+1+3)+d+3*e' from by ring,
              show f+(a'+1)+(b'+1)+2*(e'+1) = f+a'+(b'+1+3)+2*e' from by ring]
          exact ih (a'+2*(b'+1+3)+6*e') (by omega) a' (b'+1+3) 0 d e' f (by ring)
            (Or.inr (Or.inl (by omega))) (by omega)
      · -- c = c'+1: R1 fires
        step fm
        rw [show 3*(a'+1)+2*(b'+1)+(c'+1)+3*e = 3*(a'+2)+2*b'+c'+3*e from by ring,
            show (b'+1)+d+3*e = b'+(d+1)+3*e from by ring,
            show f+(a'+1)+(b'+1)+2*e = f+(a'+2)+b'+2*e from by ring]
        exact ih ((a'+2)+2*b'+6*e) (by omega) (a'+2) b' c' (d+1) e f (by ring)
          (Or.inl (by omega)) (by omega)

/-- Canonical→canonical macro: `(0,0,C,D,0,F) ⊢⁺ (0,0,C+3D+2, 3D+1, 0, F+2D)`. -/
theorem macro_step : ∀ C D F, D+1 ≤ C → 1 ≤ F →
    (⟨0, 0, C, D, 0, F⟩ : Q) [fm]⊢⁺ ⟨0, 0, C+3*D+2, 3*D+1, 0, F+2*D⟩ := by
  intro C D F hCD hF
  obtain ⟨k, rfl⟩ : ∃ k, F = k+1 := ⟨F-1, by omega⟩
  apply stepStar_stepPlus_stepPlus (phase1 D C 0 (k+1))
  rw [show D+0 = D from by ring]
  step fm
  rw [show C+3*D+2 = 3*0+2*1+C+3*D from by ring, show 3*D+1 = 1+0+3*D from by ring,
      show (k+1)+2*D = k+0+1+2*D from by ring]
  exact drain (0+2*1+6*D) 0 1 C 0 D k (by ring) (Or.inr (Or.inl (by omega))) (by omega)

/-- Invariant: a canonical state `(0,0,C,D,0,F)` with `D+1 ≤ C` and `1 ≤ F`. -/
def P : Q → Prop := fun q ↦ ∃ C D F, q = (⟨0, 0, C, D, 0, F⟩ : Q) ∧ D+1 ≤ C ∧ 1 ≤ F

/-- The macro forms a complete canonical→canonical transition. -/
theorem progress : ∀ q, P q → ∃ q', P q' ∧ q [fm]⊢⁺ q' := by
  intro q hq
  obtain ⟨C, D, F, rfl, hCD, hF⟩ := hq
  exact ⟨⟨0, 0, C+3*D+2, 3*D+1, 0, F+2*D⟩,
    ⟨C+3*D+2, 3*D+1, F+2*D, rfl, by omega, by omega⟩, macro_step C D F hCD hF⟩

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨0, 0, 3, 0, 0, 1⟩ : Q)) (by execute fm 1)
  exact progress_nonhalt P progress ⟨3, 0, 1, rfl, by omega, by omega⟩

end Sz23_694_unofficial_168
