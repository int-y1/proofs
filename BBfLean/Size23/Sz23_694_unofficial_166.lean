import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #166: [14/15, 27/22, 125/2, 11/7, 22/5]

Vector representation:
```
 1 -1 -1  1  0
-1  3  0  0 -1
-1  0  3  0  0
 0  0  0 -1  1
 1  0 -1  0  1
```

This Fractran program doesn't halt.

The canonical family is `(0,0,C,D,0)` (registers `c` and `d` set). Unlike its sibling
#165 (last fraction `14/5`, whose `R5` rule feeds `d`), machine #166 has last fraction
`22/5`, so `R5` sends `c ↦ c-1, e ↦ e+1`. From a canonical state the `R4` rule first
drains `d` into `e`, then a single `R5` seeds `a` (and one more `e`), after which the
machine runs the same fixed affine "drain" as #165 (rules `R1,R2,R3` only; `R4`/`R5`
never re-fire under the guard). That drain, governed by the measure `μ = a+2b+6e` which
drops by exactly `1` each step, takes any `(a,b,c,d,e)` with `a ≥ 1 ∨ b ≥ 1 ∨ e = 0`
and `a+c ≥ e+1` to `(0,0,3a+2b+c+3e, b+d+3e, 0)`. Applied to the canonical state this
yields the macro `(0,0,C,D,0) ⊢⁺ (0,0,C+3D+5,3D+3,0)`, so `C ↦ C+3D+5` and `D ↦ 3D+3`;
both grow without bound (starting from `(3,0)`), and the guard `D+2 ≤ C` is preserved
(`3D+5 ≤ C+3D+5`), giving a complete canonical→canonical transition. Hence the machine
runs forever.

Author: Claude Opus 4.8
Tokens used: 119777
-/

namespace Sz23_694_unofficial_166

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+1, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e+1⟩ => some ⟨a, b+3, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+3, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+1, b, c, d, e+1⟩
  | _ => none

/-- Phase 1 (`R4` repeated): with `a = b = 0`, drain `d` into `e`. -/
theorem phase1 : ∀ D C E, (⟨0, 0, C, D, E⟩ : Q) [fm]⊢* ⟨0, 0, C, 0, D+E⟩ := by
  intro D; induction D with
  | zero => intro C E; rw [show 0+E = E from by ring]; finish
  | succ D ih =>
    intro C E
    step fm
    apply stepStar_trans (ih C (E+1))
    rw [show D+(E+1) = (D+1)+E from by ring]; finish

/-- The uniform affine drain, by strong induction on the measure `μ = a+2b+6e`, which
strictly decreases by `1` at every step (only rules `R1,R2,R3` fire). The safety guard
`a ≥ 1 ∨ b ≥ 1 ∨ e = 0` rules out the stuck configuration `(0,0,c,d,e)` with `e ≥ 1`,
and `a+c ≥ e+1` keeps the orbit off the halting boundary (and prevents `R4`/`R5` from
firing). The end state is `(0,0,3a+2b+c+3e, b+d+3e, 0)`. -/
theorem drain : ∀ N, ∀ a b c d e, a+2*b+6*e = N → (a ≥ 1 ∨ b ≥ 1 ∨ e = 0) →
    a+c ≥ e+1 → (⟨a, b, c, d, e⟩ : Q) [fm]⊢* ⟨0, 0, 3*a+2*b+c+3*e, b+d+3*e, 0⟩ := by
  intro N
  induction' N using Nat.strongRecOn with N ih
  intro a b c d e hN hsafe hpre
  rcases a with _ | a'
  · -- a = 0
    rcases b with _ | b'
    · -- a = 0, b = 0: forced e = 0, terminal
      have he : e = 0 := by omega
      subst he
      rw [show 3*0+2*0+c+3*0 = c from by ring, show 0+d+3*0 = d from by ring]; finish
    · -- a = 0, b = b'+1: R1 fires (c ≥ e+1 ≥ 1)
      rcases c with _ | c'
      · exact absurd hpre (by omega)
      · step fm
        rw [show 3*0+2*(b'+1)+(c'+1)+3*e = 3*1+2*b'+c'+3*e from by ring,
            show (b'+1)+d+3*e = b'+(d+1)+3*e from by ring]
        exact ih (1+2*b'+6*e) (by omega) 1 b' c' (d+1) e (by ring)
          (Or.inl (by omega)) (by omega)
  · -- a = a'+1
    rcases b with _ | b'
    · -- b = 0
      rcases e with _ | e'
      · -- e = 0: R3 fires
        step fm
        rw [show 3*(a'+1)+2*0+c+3*0 = 3*a'+2*0+(c+3)+3*0 from by ring]
        exact ih (a'+2*0+6*0) (by omega) a' 0 (c+3) d 0 (by ring)
          (Or.inr (Or.inr rfl)) (by omega)
      · -- e = e'+1: R2 fires
        step fm
        rw [show 3*(a'+1)+2*0+c+3*(e'+1) = 3*a'+2*3+c+3*e' from by ring,
            show 0+d+3*(e'+1) = 3+d+3*e' from by ring]
        exact ih (a'+2*3+6*e') (by omega) a' 3 c d e' (by ring)
          (Or.inr (Or.inl (by omega))) (by omega)
    · -- b = b'+1
      rcases c with _ | c'
      · -- c = 0
        rcases e with _ | e'
        · -- e = 0: R3 fires
          step fm
          rw [show 3*(a'+1)+2*(b'+1)+0+3*0 = 3*a'+2*(b'+1)+3+3*0 from by ring]
          exact ih (a'+2*(b'+1)+6*0) (by omega) a' (b'+1) 3 d 0 (by ring)
            (Or.inr (Or.inl (by omega))) (by omega)
        · -- e = e'+1: R2 fires
          step fm
          rw [show 3*(a'+1)+2*(b'+1)+0+3*(e'+1) = 3*a'+2*(b'+1+3)+0+3*e' from by ring,
              show (b'+1)+d+3*(e'+1) = (b'+1+3)+d+3*e' from by ring]
          exact ih (a'+2*(b'+1+3)+6*e') (by omega) a' (b'+1+3) 0 d e' (by ring)
            (Or.inr (Or.inl (by omega))) (by omega)
      · -- c = c'+1: R1 fires
        step fm
        rw [show 3*(a'+1)+2*(b'+1)+(c'+1)+3*e = 3*(a'+2)+2*b'+c'+3*e from by ring,
            show (b'+1)+d+3*e = b'+(d+1)+3*e from by ring]
        exact ih ((a'+2)+2*b'+6*e) (by omega) (a'+2) b' c' (d+1) e (by ring)
          (Or.inl (by omega)) (by omega)

/-- Canonical→canonical macro: `(0,0,C,D,0) ⊢⁺ (0,0,C+3D+5, 3D+3, 0)`. -/
theorem macro_step : ∀ C D, D+2 ≤ C →
    (⟨0, 0, C, D, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, C+3*D+5, 3*D+3, 0⟩ := by
  intro C D hCD
  obtain ⟨k, rfl⟩ : ∃ k, C = k+1 := ⟨C-1, by omega⟩
  apply stepStar_stepPlus_stepPlus (phase1 D (k+1) 0)
  rw [show D+0 = D from by ring]
  step fm
  rw [show (k+1)+3*D+5 = 3*1+2*0+k+3*(D+1) from by ring,
      show 3*D+3 = 0+0+3*(D+1) from by ring]
  exact drain (1+2*0+6*(D+1)) 1 0 k 0 (D+1) (by ring) (Or.inl (by omega)) (by omega)

/-- Invariant: a canonical state `(0,0,C,D,0)` with `D+2 ≤ C`. -/
def P : Q → Prop := fun q ↦ ∃ C D, q = (⟨0, 0, C, D, 0⟩ : Q) ∧ D+2 ≤ C

/-- The macro forms a complete canonical→canonical transition. -/
theorem progress : ∀ q, P q → ∃ q', P q' ∧ q [fm]⊢⁺ q' := by
  intro q hq
  obtain ⟨C, D, rfl, hCD⟩ := hq
  exact ⟨⟨0, 0, C+3*D+5, 3*D+3, 0⟩, ⟨C+3*D+5, 3*D+3, rfl, by omega⟩, macro_step C D hCD⟩

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨0, 0, 3, 0, 0⟩ : Q)) (by execute fm 1)
  exact progress_nonhalt P progress ⟨3, 0, rfl, by omega⟩

end Sz23_694_unofficial_166
