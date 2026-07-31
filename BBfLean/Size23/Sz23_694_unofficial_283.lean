import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #283: [35/6, 27/55, 8/5, 11/7, 15/2]

Vector representation:
```
-1 -1  1  1  0
 0  3 -1  0 -1
 3  0 -1  0  0
 0  0  0 -1  1
-1  1  1  0  0
```

This Fractran program doesn't halt.

This machine is the register relabeling of sibling #167 that swaps registers `a` and
`c` (columns 1 ↔ 3), keeping the rule order, so `fm₂₈₃ ∘ σ = σ ∘ fm₁₆₇`. The canonical
family is therefore `(C,0,0,D,0)` (registers `a` and `d` set). From such a state the
`R4` rule first drains `d` into `e`, then a single `R5` seeds `b` and `c`, after which
the machine runs a fixed affine "drain" governed by the measure `μ = c+2b+6e`, which
drops by exactly `1` every step (using only rules `R1`–`R4`). From any state
`(a,b,c,d,e)` with `c ≥ 1 ∨ b ≥ 1 ∨ e = 0` and `c+a ≥ e+1` it reaches
`(3c+2b+a+3e, 0, 0, b+d+3e, 0)`. Applied to the canonical state this yields the macro
`(C,0,0,D,0) ⊢⁺ (C+3D+4, 0, 0, 3D+1, 0)`, so `C ↦ C+3D+4` and `D ↦ 3D+1`; both grow
without bound (starting from `(5,1)` after a 4-step bootstrap), and the guard `D+1 ≤ C`
is preserved, giving a complete canonical→canonical transition. Hence the machine runs
forever.

Author: Claude Opus 4.8
Tokens used: 74332
-/

namespace Sz23_694_unofficial_283

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c+1, d+1, e⟩
  | ⟨a, b, c+1, d, e+1⟩ => some ⟨a, b+3, c, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+3, b, c, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c+1, d, e⟩
  | _ => none

/-- Phase 1 (`R4` repeated): with `b = c = 0`, drain `d` into `e`. -/
theorem phase1 : ∀ D C E, (⟨C, 0, 0, D, E⟩ : Q) [fm]⊢* ⟨C, 0, 0, 0, D+E⟩ := by
  intro D; induction D with
  | zero => intro C E; rw [show 0+E = E from by ring]; finish
  | succ D ih =>
    intro C E
    step fm
    apply stepStar_trans (ih C (E+1))
    rw [show D+(E+1) = (D+1)+E from by ring]; finish

/-- The uniform affine drain, by strong induction on the measure `μ = c+2b+6e`, which
strictly decreases by `1` at every step. It uses only rules `R1`–`R4`. The safety guard
`c ≥ 1 ∨ b ≥ 1 ∨ e = 0` rules out the stuck configuration, and `c+a ≥ e+1` keeps the
orbit off the halting boundary. The end state is `(3c+2b+a+3e, 0, 0, b+d+3e, 0)`. -/
theorem drain : ∀ N, ∀ a b c d e, c+2*b+6*e = N → (c ≥ 1 ∨ b ≥ 1 ∨ e = 0) →
    c+a ≥ e+1 → (⟨a, b, c, d, e⟩ : Q) [fm]⊢* ⟨3*c+2*b+a+3*e, 0, 0, b+d+3*e, 0⟩ := by
  intro N
  induction' N using Nat.strongRecOn with N ih
  intro a b c d e hN hsafe hpre
  rcases c with _ | c'
  · -- c = 0
    rcases b with _ | b'
    · -- c = 0, b = 0: forced e = 0, terminal
      have he : e = 0 := by omega
      subst he
      rw [show 3*0+2*0+a+3*0 = a from by ring, show 0+d+3*0 = d from by ring]; finish
    · -- c = 0, b = b'+1: R1 fires (a ≥ e+1 ≥ 1)
      rcases a with _ | a'
      · exact absurd hpre (by omega)
      · step fm
        rw [show 3*0+2*(b'+1)+(a'+1)+3*e = 3*1+2*b'+a'+3*e from by ring,
            show (b'+1)+d+3*e = b'+(d+1)+3*e from by ring]
        exact ih (1+2*b'+6*e) (by omega) a' b' 1 (d+1) e (by ring)
          (Or.inl (by omega)) (by omega)
  · -- c = c'+1
    rcases b with _ | b'
    · -- b = 0
      rcases e with _ | e'
      · -- e = 0: R3 fires
        step fm
        rw [show 3*(c'+1)+2*0+a+3*0 = 3*c'+2*0+(a+3)+3*0 from by ring]
        exact ih (c'+2*0+6*0) (by omega) (a+3) 0 c' d 0 (by ring)
          (Or.inr (Or.inr rfl)) (by omega)
      · -- e = e'+1: R2 fires
        step fm
        rw [show 3*(c'+1)+2*0+a+3*(e'+1) = 3*c'+2*3+a+3*e' from by ring,
            show 0+d+3*(e'+1) = 3+d+3*e' from by ring]
        exact ih (c'+2*3+6*e') (by omega) a 3 c' d e' (by ring)
          (Or.inr (Or.inl (by omega))) (by omega)
    · -- b = b'+1
      rcases a with _ | a'
      · -- a = 0
        rcases e with _ | e'
        · -- e = 0: R3 fires
          step fm
          rw [show 3*(c'+1)+2*(b'+1)+0+3*0 = 3*c'+2*(b'+1)+3+3*0 from by ring]
          exact ih (c'+2*(b'+1)+6*0) (by omega) 3 (b'+1) c' d 0 (by ring)
            (Or.inr (Or.inl (by omega))) (by omega)
        · -- e = e'+1: R2 fires
          step fm
          rw [show 3*(c'+1)+2*(b'+1)+0+3*(e'+1) = 3*c'+2*(b'+1+3)+0+3*e' from by ring,
              show (b'+1)+d+3*(e'+1) = (b'+1+3)+d+3*e' from by ring]
          exact ih (c'+2*(b'+1+3)+6*e') (by omega) 0 (b'+1+3) c' d e' (by ring)
            (Or.inr (Or.inl (by omega))) (by omega)
      · -- a = a'+1: R1 fires
        step fm
        rw [show 3*(c'+1)+2*(b'+1)+(a'+1)+3*e = 3*(c'+2)+2*b'+a'+3*e from by ring,
            show (b'+1)+d+3*e = b'+(d+1)+3*e from by ring]
        exact ih ((c'+2)+2*b'+6*e) (by omega) a' b' (c'+2) (d+1) e (by ring)
          (Or.inl (by omega)) (by omega)

/-- Canonical→canonical macro: `(C,0,0,D,0) ⊢⁺ (C+3D+4, 0, 0, 3D+1, 0)`. -/
theorem macro_step : ∀ C D, D+1 ≤ C →
    (⟨C, 0, 0, D, 0⟩ : Q) [fm]⊢⁺ ⟨C+3*D+4, 0, 0, 3*D+1, 0⟩ := by
  intro C D hCD
  obtain ⟨k, rfl⟩ : ∃ k, C = k+1 := ⟨C-1, by omega⟩
  apply stepStar_stepPlus_stepPlus (phase1 D (k+1) 0)
  rw [show D+0 = D from by ring]
  step fm
  rw [show (k+1)+3*D+4 = 3*1+2*1+k+3*D from by ring, show 3*D+1 = 1+0+3*D from by ring]
  exact drain (1+2*1+6*D) k 1 1 0 D (by ring) (Or.inl (by omega)) (by omega)

/-- Invariant: a canonical state `(C,0,0,D,0)` with `D+1 ≤ C`. -/
def P : Q → Prop := fun q ↦ ∃ C D, q = (⟨C, 0, 0, D, 0⟩ : Q) ∧ D+1 ≤ C

/-- The macro forms a complete canonical→canonical transition. -/
theorem progress : ∀ q, P q → ∃ q', P q' ∧ q [fm]⊢⁺ q' := by
  intro q hq
  obtain ⟨C, D, rfl, hCD⟩ := hq
  exact ⟨⟨C+3*D+4, 0, 0, 3*D+1, 0⟩, ⟨C+3*D+4, 3*D+1, rfl, by omega⟩, macro_step C D hCD⟩

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨5, 0, 0, 1, 0⟩ : Q)) (by execute fm 4)
  exact progress_nonhalt P progress ⟨5, 1, rfl, by omega⟩

end Sz23_694_unofficial_283
