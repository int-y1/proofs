import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #204: [2/105, 3/22, 625/2, 77/5, 4/11]

Vector representation:
```
 1 -1 -1 -1  0
-1  1  0  0 -1
-1  0  4  0  0
 0  0 -1  1  1
 2  0  0  0 -1
```

This Fractran program doesn't halt. It is matrix-similar to the proven holdout #138
(identical after swapping registers `a` and `e`). The reachable orbit passes through
canonical states `(0,0,C,D,0)` with `C % 3 ∈ {1,2}`. Each such state reaches the next
canonical state via a clean piecewise-affine macro (a doubling odometer): writing
`C = 3k+r`, the register `C` grows to `6k+7` (`r=2`) or `6k+8` (`r=1`), while `D` grows
to `D+k+1`. In both cases the new residue `C' % 3` is again in `{1,2}` (`r=2 ↦ 1`,
`r=1 ↦ 2`), so the residue simply alternates `1,2,1,2,…` and is never `0`. Hence the
family is closed and both `C` and `D` grow without bound; the machine never reaches a
dead state. The orbit starts at `(0,0,4,0,0)` (`C=4`), reached from `(1,0,0,0,0)` in one
step.

Author: Claude Code (Opus 4.8)
Tokens used: 78298
-/

namespace Sz23_694_unofficial_204

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d+1, e⟩ => some ⟨a+1, b, c, d, e⟩
  | ⟨a+1, b, c, d, e+1⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+4, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b, c, d+1, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a+2, b, c, d, e⟩
  | _ => none

/-! ## Elementary step lemmas -/

/-- R1: `b,c,d ≥ 1`, `a += 1`. -/
theorem s_R1 (a b c d e : ℕ) : ((e,b+1,c+1,d+1,a) : Q) [fm]⊢ (e+1,b,c,d,a) := rfl

/-- R2: `a ≥ 1`, `e ≥ 1`, transfer `a → b`. -/
theorem s_R2 (a b d e : ℕ) : ((e+1,b,0,d,a+1) : Q) [fm]⊢ (e,b+1,0,d,a) := by
  rcases b with _|b <;> rcases d with _|d <;> rfl

/-- R3 with `b = 0`: drain one `a` into `+4` on `c`. -/
theorem s_R3_b0 (c d e : ℕ) : ((e+1,0,c,d,0) : Q) [fm]⊢ (e,0,c+4,d,0) := by
  rcases c with _|c <;> rcases d with _|d <;> rfl

/-- R3 with `c = 0`: drain one `a` into `+4` on `c`. -/
theorem s_R3_c0 (b d e : ℕ) : ((e+1,b,0,d,0) : Q) [fm]⊢ (e,b,4,d,0) := by
  rcases b with _|b <;> rcases d with _|d <;> rfl

/-- R4: `c ≥ 1`, transfer `c → e` and `+1` on `d`. -/
theorem s_R4 (a c d : ℕ) : ((0,0,c+1,d,a) : Q) [fm]⊢ (0,0,c,d+1,a+1) := by
  rcases a with _|a <;> rcases d with _|d <;> rfl

/-- R5: `e ≥ 1`, `a += 2`. -/
theorem s_R5 (a b d : ℕ) : ((0,b,0,d,a+1) : Q) [fm]⊢ (2,b,0,d,a) := by
  rcases b with _|b <;> rcases d with _|d <;> rfl

/-! ## Phase lemmas -/

/-- Phase A: repeated R4 drains `c` into `e` and `d`. -/
theorem phaseA : ∀ C a d, ((0,0,C,d,a) : Q) [fm]⊢* (0,0,0,d+C,a+C) := by
  intro C; induction' C with cc ih <;> intro a d
  · finish
  · refine stepStar_trans (step_stepStar (s_R4 a cc d)) ?_
    rw [show a+(cc+1) = (a+1)+cc from by ring, show d+(cc+1) = (d+1)+cc from by ring]
    exact ih (a+1) (d+1)

/-- Phase B super-round: `R5,R2,R2` consumes 3 from `e`, produces 2 on `b`. -/
theorem superstep (a b d : ℕ) : ((0,b,0,d,a+3) : Q) [fm]⊢* (0,b+2,0,d,a) := by
  refine stepStar_trans (step_stepStar (s_R5 (a+2) b d)) ?_
  refine stepStar_trans (step_stepStar (s_R2 (a+1) b d 1)) ?_
  refine stepStar_trans (step_stepStar (s_R2 a (b+1) d 0)) ?_
  finish

/-- Phase B: `q` super-rounds converting `e` into `b` (ratio `2/3`). -/
theorem phaseB3 : ∀ q a b d, ((0,b,0,d,a+3*q) : Q) [fm]⊢* (0,b+2*q,0,d,a) := by
  intro q; induction' q with q ih <;> intro a b d
  · finish
  · rw [show a+3*(q+1) = (a+3*q)+3 from by ring, show b+2*(q+1) = (b+2)+2*q from by ring]
    exact stepStar_trans (superstep (a+3*q) b d) (ih a (b+2) d)

/-- `a`-drain via R3 (when `b = 0`): all of `a` becomes `+4` each on `c`. -/
theorem drainE : ∀ e c d, ((e,0,c,d,0) : Q) [fm]⊢* (0,0,c+4*e,d,0) := by
  intro e; induction' e with e ih <;> intro c d
  · finish
  · refine stepStar_trans (step_stepStar (s_R3_b0 c d e)) ?_
    rw [show c+4*(e+1) = (c+4)+4*e from by ring]
    exact ih (c+4) d

/-- Phase C: drain `b` via R1, refilling `c` via R3, until `b = 0`; the invariant
`c + 4*e` grows by `3` per R1, and `d` drops by exactly `b`. -/
theorem drainB : ∀ b cc d e, ((e,b,cc+1,d+b,0) : Q) [fm]⊢* (0,0,cc+1+4*e+3*b,d,0) := by
  intro b
  induction' b with n ih <;> intro cc d e
  · show ((e,0,cc+1,d,0) : Q) [fm]⊢* (0,0,cc+1+4*e,d,0)
    exact drainE e (cc+1) d
  · rcases cc with _ | m
    · have h1 : ((e,n+1,1,d+(n+1),0) : Q) [fm]⊢ (e+1,n,0,d+n,0) := by
        have h := s_R1 0 n 0 (d+n) e
        rw [show d+(n+1) = (d+n)+1 from by ring]; exact h
      have h2 : ((e+1,n,0,d+n,0) : Q) [fm]⊢ (e,n,4,d+n,0) := s_R3_c0 n (d+n) e
      have h3 := ih 3 d e
      show ((e,n+1,1,d+(n+1),0) : Q) [fm]⊢* (0,0,1+4*e+3*(n+1),d,0)
      rw [show (1:ℕ)+4*e+3*(n+1) = 3+1+4*e+3*n from by ring]
      exact stepStar_trans (step_stepStar h1) (stepStar_trans (step_stepStar h2) h3)
    · have h1 : ((e,n+1,m+1+1,d+(n+1),0) : Q) [fm]⊢ (e+1,n,m+1,d+n,0) := by
        have h := s_R1 0 n (m+1) (d+n) e
        rw [show d+(n+1) = (d+n)+1 from by ring]; exact h
      have h3 := ih m d (e+1)
      show ((e,n+1,m+1+1,d+(n+1),0) : Q) [fm]⊢* (0,0,m+1+1+4*e+3*(n+1),d,0)
      rw [show m+1+1+4*e+3*(n+1) = m+1+4*(e+1)+3*n from by ring]
      exact stepStar_trans (step_stepStar h1) h3

/-! ## Canonical → canonical macros, dispatched on `C mod 3` -/

/-- `C = 3k+2  ⟶  6k+7`, `D ⟶ D+k+1`. -/
theorem macro2 (k D : ℕ) : ((0,0,3*k+2,D,0) : Q) [fm]⊢⁺ (0,0,6*k+7,D+k+1,0) := by
  have hA := phaseA (3*k+2) 0 D
  rw [show (0:ℕ)+(3*k+2) = 3*k+2 from by ring, show D+(3*k+2) = D+3*k+2 from by ring] at hA
  have hB := phaseB3 k 2 0 (D+3*k+2)
  rw [show 2+3*k = 3*k+2 from by ring, show (0:ℕ)+2*k = 2*k from by ring] at hB
  have t1 := s_R5 1 (2*k) (D+3*k+2)
  have t2 := s_R2 0 (2*k) (D+3*k+2) 1
  have t3 := s_R3_c0 (2*k+1) (D+3*k+2) 0
  have hD := drainB (2*k+1) 3 (D+k+1) 0
  rw [show (D+k+1)+(2*k+1) = D+3*k+2 from by ring,
      show 3+1+4*0+3*(2*k+1) = 6*k+7 from by ring] at hD
  have chain : ((0,0,3*k+2,D,0) : Q) [fm]⊢* (0,0,6*k+7,D+k+1,0) :=
    stepStar_trans hA (stepStar_trans hB (stepStar_trans (step_stepStar t1)
      (stepStar_trans (step_stepStar t2) (stepStar_trans (step_stepStar t3) hD))))
  exact stepStar_stepPlus chain (by intro h; simp only [Prod.mk.injEq] at h; omega)

/-- `C = 3k+1  ⟶  6k+8`, `D ⟶ D+k+1`. -/
theorem macro1 (k D : ℕ) : ((0,0,3*k+1,D,0) : Q) [fm]⊢⁺ (0,0,6*k+8,D+k+1,0) := by
  have hA := phaseA (3*k+1) 0 D
  rw [show (0:ℕ)+(3*k+1) = 3*k+1 from by ring, show D+(3*k+1) = D+3*k+1 from by ring] at hA
  have hB := phaseB3 k 1 0 (D+3*k+1)
  rw [show 1+3*k = 3*k+1 from by ring, show (0:ℕ)+2*k = 2*k from by ring] at hB
  have t1 := s_R5 0 (2*k) (D+3*k+1)
  have t2 := s_R3_c0 (2*k) (D+3*k+1) 1
  have hD := drainB (2*k) 3 (D+k+1) 1
  rw [show (D+k+1)+2*k = D+3*k+1 from by ring,
      show 3+1+4*1+3*(2*k) = 6*k+8 from by ring] at hD
  have chain : ((0,0,3*k+1,D,0) : Q) [fm]⊢* (0,0,6*k+8,D+k+1,0) :=
    stepStar_trans hA (stepStar_trans hB (stepStar_trans (step_stepStar t1)
      (stepStar_trans (step_stepStar t2) hD)))
  exact stepStar_stepPlus chain (by intro h; simp only [Prod.mk.injEq] at h; omega)

/-! ## Main theorem -/

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ((0,0,4,0,0) : Q)) (by execute fm 1)
  apply progress_nonhalt (fm := fm)
    (P := fun q ↦ ∃ C D, q = ((0,0,C,D,0) : Q) ∧ (C % 3 = 1 ∨ C % 3 = 2))
  · intro q hq
    obtain ⟨C, D, rfl, hC⟩ := hq
    rcases hC with h | h
    · obtain ⟨k, rfl⟩ : ∃ k, C = 3*k+1 := ⟨C/3, by omega⟩
      exact ⟨(0,0,6*k+8,D+k+1,0), ⟨6*k+8, D+k+1, rfl, Or.inr (by omega)⟩, macro1 k D⟩
    · obtain ⟨k, rfl⟩ : ∃ k, C = 3*k+2 := ⟨C/3, by omega⟩
      exact ⟨(0,0,6*k+7,D+k+1,0), ⟨6*k+7, D+k+1, rfl, Or.inl (by omega)⟩, macro2 k D⟩
  · exact ⟨4, 0, rfl, Or.inl (by omega)⟩

end Sz23_694_unofficial_204
