import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #411: [5/6, 539/2, 8/165, 3/7, 55/3]

Vector representation:
```
-1 -1  1  0  0
-1  0  0  2  1
 3 -1 -1  0 -1
 0  1  0 -1  0
 0 -1  1  0  1
```

This Fractran program doesn't halt. It is the same machine as #410 except rule R5
(`(a,b+1,c,d,e) ↦ (a,b,c+1,d,e+1)`) now also increments `e`. The reachable orbit
passes through canonical states `(0,0,0,D,E)` with `D` even, `D ≥ 2` and `2E ≥ D`.
Each such state reaches the next one via a clean piecewise-affine macro dispatched on
`D mod 4`: writing `D = 4m+2` the next state is `(0,0,0,10m+6, E+3m+3)`, and writing
`D = 4m+4` it is `(0,0,0,10m+12, E+3m+5)`. Both keep `D` even and `≥ 2`, and the gap
`g = 2E − D` grows by exactly `2` each macro (it starts at `0`), so `2E ≥ D` stays true
and the family is closed. The only possible halting states have `a=b=c=d=0`, which the
orbit never reaches because every canonical state has `D ≥ 2 > 0`.

Author: Claude
Tokens used: 115350
-/

namespace Sz23_694_unofficial_411

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+2, e+1⟩
  | ⟨a, b+1, c+1, d, e+1⟩ => some ⟨a+3, b, c, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e+1⟩
  | _ => none

/-! ## Elementary step lemmas -/

/-- `d → b` transfer step (R4), valid while `c = 0`. -/
theorem t_A (b d e : ℕ) : ((0,b,0,d+1,e) : Q) [fm]⊢ (0,b+1,0,d,e) := by
  rcases b with _|b <;> rfl

/-- Open a fresh `c` (R5). This is the only step differing from #410: `e` increments. -/
theorem t_B (b e : ℕ) : ((0,b+1,0,0,e) : Q) [fm]⊢ (0,b,1,0,e+1) := by rfl

/-- First R3, entering the super-round phase. -/
theorem t_C0 (b E : ℕ) : ((0,b+1,1,0,E+1) : Q) [fm]⊢ (3,b,0,0,E) := by rfl

/-- `a → d,e` drain step (R2), valid while `b = 0`. -/
theorem t_R2 (j c d E : ℕ) : ((j+1,0,c,d,E) : Q) [fm]⊢ (j,0,c,d+2,E+1) := by rfl

/-- Phase-D step 1 (R4). -/
theorem t_D4 (c d E : ℕ) : ((0,0,c+1,d+1,E) : Q) [fm]⊢ (0,1,c+1,d,E) := by rfl

/-- Phase-D step 2 (R3). -/
theorem t_D3 (c d E : ℕ) : ((0,1,c+1,d,E+1) : Q) [fm]⊢ (3,0,c,d,E) := by
  rcases d with _|d <;> rfl

/-- One super-round `R1 R1 R1 R3`: `b -= 4`, `c += 2`, `E -= 1`. -/
theorem t_C (b c E : ℕ) : ((3,b+4,c,0,E+1) : Q) [fm]⊢* (3,b,c+2,0,E) := by
  step fm; step fm; step fm; step fm; finish

/-- Even-tail `R1 R1`: `b = 2` drains into `c`. -/
theorem t_Ceven (c E : ℕ) : ((3,2,c,0,E) : Q) [fm]⊢* (1,0,c+2,0,E) := by
  step fm; step fm; finish

/-! ## Phase lemmas -/

/-- Phase A: drain `d` (= `n`) into `b`, keeping `c = 0`. -/
theorem PHA : ∀ n b e : ℕ, ((0,b,0,n,e) : Q) [fm]⊢* (0,b+n,0,0,e) := by
  intro n; induction' n with n ih <;> intro b e
  · finish
  · refine stepStar_trans (step_stepStar (t_A b n e)) ?_
    rw [show b+(n+1) = (b+1)+n from by ring]
    exact ih (b+1) e

/-- Phase C: `k` super-rounds. -/
theorem PHC : ∀ k b c E : ℕ, ((3, b+4*k, c, 0, E+k) : Q) [fm]⊢* (3, b, c+2*k, 0, E) := by
  intro k; induction' k with k ih <;> intro b c E
  · finish
  · rw [show b+4*(k+1) = (b+4*k)+4 from by ring, show E+(k+1) = (E+k)+1 from by ring]
    refine stepStar_trans (t_C (b+4*k) c (E+k)) ?_
    rw [show c+2*(k+1) = (c+2)+2*k from by ring]
    exact ih b (c+2) E

/-- R2-drain: transfer all of `a` (= `j`) into `d` (`+2` each) and `e` (`+1` each). -/
theorem PHR2 : ∀ j c d E : ℕ, ((j,0,c,d,E) : Q) [fm]⊢* (0,0,c,d+2*j,E+j) := by
  intro j; induction' j with j ih <;> intro c d E
  · finish
  · refine stepStar_trans (step_stepStar (t_R2 j c d E)) ?_
    rw [show d+2*(j+1) = (d+2)+2*j from by ring, show E+(j+1) = (E+1)+j from by ring]
    exact ih c (d+2) (E+1)

/-- Phase-D round: `c -= 1`, `d += 5`, `E += 2`. -/
theorem t_D (c d E : ℕ) : ((0,0,c+1,d+1,E+1) : Q) [fm]⊢* (0,0,c,d+6,E+3) := by
  refine stepStar_trans (step_stepStar (t_D4 c d (E+1))) ?_
  refine stepStar_trans (step_stepStar (t_D3 c d E)) ?_
  have h := PHR2 3 c d E
  rw [show d+2*3 = d+6 from by ring] at h
  exact h

/-- Phase D: drain `c` (= `n`) into `d` (`+5` each) and `E` (`+2` each). -/
theorem PHD : ∀ n c d E : ℕ, ((0,0,c+n,d+1,E+1) : Q) [fm]⊢* (0,0,c,d+1+5*n,E+1+2*n) := by
  intro n; induction' n with n ih <;> intro c d E
  · finish
  · rw [show c+(n+1) = (c+n)+1 from by ring]
    refine stepStar_trans (t_D (c+n) d E) ?_
    have h := ih c (d+5) (E+2)
    rw [show (d+5)+1 = d+6 from by ring, show (E+2)+1 = E+3 from by ring,
        show (d+5)+1+5*n = d+1+5*(n+1) from by ring,
        show (E+2)+1+2*n = E+1+2*(n+1) from by ring] at h
    exact h

/-! ## Canonical → canonical macros, dispatched on `D mod 4` (`D` always even) -/

/-- Case `D = 4m+2`  ⟶  `D' = 10m+6`, `E' = E+3m+3` (here `E = m+F`). -/
theorem macroA (m F : ℕ) : ((0,0,0,4*m+2,m+F) : Q) [fm]⊢⁺ (0,0,0,10*m+6,4*m+F+3) := by
  have s1 : ((0,0,0,4*m+2,m+F) : Q) [fm]⊢* (0,4*m+2,0,0,m+F) := by
    have h := PHA (4*m+2) 0 (m+F)
    rw [show 0+(4*m+2) = 4*m+2 from by ring] at h; exact h
  have s2 : ((0,4*m+2,0,0,m+F) : Q) [fm]⊢* (0,4*m+1,1,0,m+F+1) := by
    have h := t_B (4*m+1) (m+F)
    rw [show (4*m+1)+1 = 4*m+2 from by ring] at h; exact step_stepStar h
  have s3 : ((0,4*m+1,1,0,m+F+1) : Q) [fm]⊢* (3,4*m,0,0,m+F) := by
    have h := t_C0 (4*m) (m+F)
    rw [show (4*m)+1 = 4*m+1 from by ring, show (m+F)+1 = m+F+1 from by ring] at h
    exact step_stepStar h
  have s4 : ((3,4*m,0,0,m+F) : Q) [fm]⊢* (3,0,2*m,0,F) := by
    have h := PHC m 0 0 F
    rw [show (0:ℕ)+4*m = 4*m from by ring, show F+m = m+F from by ring,
        show (0:ℕ)+2*m = 2*m from by ring] at h
    exact h
  have s5 : ((3,0,2*m,0,F) : Q) [fm]⊢* (0,0,2*m,6,F+3) := by
    have h := PHR2 3 (2*m) 0 F
    rw [show (0:ℕ)+2*3 = 6 from by ring] at h; exact h
  have s6 : ((0,0,2*m,6,F+3) : Q) [fm]⊢* (0,0,0,10*m+6,4*m+F+3) := by
    have h := PHD (2*m) 0 5 (F+2)
    rw [show (0:ℕ)+2*m = 2*m from by ring, show 5+1 = 6 from by ring,
        show (F+2)+1 = F+3 from by ring, show 5+1+5*(2*m) = 10*m+6 from by ring,
        show (F+2)+1+2*(2*m) = 4*m+F+3 from by ring] at h
    exact h
  refine stepStar_stepPlus (stepStar_trans s1 (stepStar_trans s2 (stepStar_trans s3
    (stepStar_trans s4 (stepStar_trans s5 s6))))) ?_
  intro h; simp only [Prod.mk.injEq] at h; omega

/-- Case `D = 4m+4`  ⟶  `D' = 10m+12`, `E' = E+3m+5` (here `E = m+F`). -/
theorem macroB (m F : ℕ) : ((0,0,0,4*m+4,m+F) : Q) [fm]⊢⁺ (0,0,0,10*m+12,4*m+F+5) := by
  have s1 : ((0,0,0,4*m+4,m+F) : Q) [fm]⊢* (0,4*m+4,0,0,m+F) := by
    have h := PHA (4*m+4) 0 (m+F)
    rw [show 0+(4*m+4) = 4*m+4 from by ring] at h; exact h
  have s2 : ((0,4*m+4,0,0,m+F) : Q) [fm]⊢* (0,4*m+3,1,0,m+F+1) := by
    have h := t_B (4*m+3) (m+F)
    rw [show (4*m+3)+1 = 4*m+4 from by ring] at h; exact step_stepStar h
  have s3 : ((0,4*m+3,1,0,m+F+1) : Q) [fm]⊢* (3,4*m+2,0,0,m+F) := by
    have h := t_C0 (4*m+2) (m+F)
    rw [show (4*m+2)+1 = 4*m+3 from by ring, show (m+F)+1 = m+F+1 from by ring] at h
    exact step_stepStar h
  have s4 : ((3,4*m+2,0,0,m+F) : Q) [fm]⊢* (3,2,2*m,0,F) := by
    have h := PHC m 2 0 F
    rw [show 2+4*m = 4*m+2 from by ring, show F+m = m+F from by ring,
        show (0:ℕ)+2*m = 2*m from by ring] at h
    exact h
  have s5 : ((3,2,2*m,0,F) : Q) [fm]⊢* (1,0,2*m+2,0,F) := by
    have h := t_Ceven (2*m) F
    rw [show (2*m)+2 = 2*m+2 from by ring] at h; exact h
  have s6 : ((1,0,2*m+2,0,F) : Q) [fm]⊢* (0,0,2*m+2,2,F+1) := by
    have h := PHR2 1 (2*m+2) 0 F
    rw [show (0:ℕ)+2*1 = 2 from by ring] at h; exact h
  have s7 : ((0,0,2*m+2,2,F+1) : Q) [fm]⊢* (0,0,0,10*m+12,4*m+F+5) := by
    have h := PHD (2*m+2) 0 1 F
    rw [show (0:ℕ)+(2*m+2) = 2*m+2 from by ring, show 1+1 = 2 from by ring,
        show 1+1+5*(2*m+2) = 10*m+12 from by ring,
        show F+1+2*(2*m+2) = 4*m+F+5 from by ring] at h
    exact h
  refine stepStar_stepPlus (stepStar_trans s1 (stepStar_trans s2 (stepStar_trans s3
    (stepStar_trans s4 (stepStar_trans s5 (stepStar_trans s6 s7)))))) ?_
  intro h; simp only [Prod.mk.injEq] at h; omega

/-! ## Main theorem -/

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ((0,0,0,2,1) : Q)) (by execute fm 1)
  apply progress_nonhalt (fm := fm)
    (P := fun q ↦ ∃ D E, q = ((0,0,0,D,E) : Q) ∧ D % 2 = 0 ∧ D ≥ 2 ∧ 2*E ≥ D)
  · intro q hq
    obtain ⟨D, E, hqe, hDeven, hD2, hDE⟩ := hq
    subst hqe
    rcases (by omega : D % 4 = 2 ∨ D % 4 = 0) with h | h
    · obtain ⟨m, rfl⟩ : ∃ m, D = 4*m+2 := ⟨(D-2)/4, by omega⟩
      obtain ⟨F, rfl⟩ : ∃ F, E = m+F := ⟨E-m, by omega⟩
      exact ⟨(0,0,0,10*m+6,4*m+F+3), ⟨10*m+6, 4*m+F+3, rfl, by omega, by omega, by omega⟩,
        macroA m F⟩
    · obtain ⟨m, rfl⟩ : ∃ m, D = 4*m+4 := ⟨(D-4)/4, by omega⟩
      obtain ⟨F, rfl⟩ : ∃ F, E = m+F := ⟨E-m, by omega⟩
      exact ⟨(0,0,0,10*m+12,4*m+F+5), ⟨10*m+12, 4*m+F+5, rfl, by omega, by omega, by omega⟩,
        macroB m F⟩
  · exact ⟨2, 1, rfl, by omega, by omega, by omega⟩

end Sz23_694_unofficial_411
