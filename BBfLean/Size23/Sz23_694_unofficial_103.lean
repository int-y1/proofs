import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #103: [1/6, 4/15, 539/2, 3/11, 25/7, 3/5]

Vector representation:
```
-1 -1  0  0  0
 2 -1 -1  0  0
-1  0  0  2  1
 0  1  0  0 -1
 0  0  2 -1  0
 0  1 -1  0  0
```

This Fractran program doesn't halt. The reachable orbit passes through canonical
states `(0,0,C,0,0)` with `C` odd and `C ≥ 3`, and each such state reaches the next
canonical state via a clean piecewise-affine macro (an odometer of ratio `23/3`):
writing `C = 6m+r`, the register `C` grows to `46m+15` (`r=3`), `46m+47` (`r=5`) or
`46m+59` (`r=1`). All three next values are again odd and `≥ 3`, so the family is
closed and `C` grows without bound. The only halting state, `(0,0,1,0,0)`, has `C=1`
which is never reached because the orbit starts at `C=17` and strictly increases.

Author: Claude Code (Opus 4.8)
Tokens used: 141767
-/

namespace Sz23_694_unofficial_103

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+2, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+2, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b+1, c, d, e⟩
  | _ => none

/-! ## Elementary step lemmas -/

/-- Phase-1 super-round: consume 1 from `c`, produce `+4` to `d`, `+2` to `e`. -/
theorem t_round (c d e : ℕ) : ((0,0,c+1,d,e+1) : Q) [fm]⊢* (0,0,c,d+4,e+2) := by
  step fm; step fm; step fm; step fm; finish

/-- `e`-drain single step (transfer `e` into `b`). -/
theorem t_edrain (b d e : ℕ) : ((0,b,0,d,e+1) : Q) [fm]⊢ (0,b+1,0,d,e) := by
  rcases b with _|b <;> rfl

/-- `b`-drain round: consume 6 from `b`, 1 from `d`. -/
theorem t_bround (B D : ℕ) : ((0,B+6,0,D+1,0) : Q) [fm]⊢* (0,B,0,D,0) := by
  step fm; step fm; step fm; step fm; step fm; step fm; step fm; finish

/-- Tail for `b ≡ 3`: `(0,3,0,D+1,0) ⊢* (0,0,1,D,0)`. -/
theorem t_tail3 (D : ℕ) : ((0,3,0,D+1,0) : Q) [fm]⊢* (0,0,1,D,0) := by
  step fm; step fm; step fm; step fm; finish

/-- Tail for `b = 1`: `(0,1,0,D+1,0) ⊢* (0,0,0,D+8,3)`. -/
theorem t_tail1 (D : ℕ) : ((0,1,0,D+1,0) : Q) [fm]⊢* (0,0,0,D+8,3) := by
  step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm; finish

/-- Tail for `b = 5`: `(0,5,0,D+1,0) ⊢* (0,0,0,D+2,1)`. -/
theorem t_tail5 (D : ℕ) : ((0,5,0,D+1,0) : Q) [fm]⊢* (0,0,0,D+2,1) := by
  step fm; step fm; step fm; step fm; step fm; step fm; step fm; finish

/-- Phase-4 pump single step: transfer 1 from `d` into `+2` on `c`. -/
theorem t_pump1 (c d : ℕ) : ((0,0,c,d+1,0) : Q) [fm]⊢ (0,0,c+2,d,0) := by
  rcases c with _|c <;> rfl

/-! ## Phase lemmas -/

/-- Phase-1 super-rounds: drain `c` (= `n`) into `d` (`+4` each) and `e` (`+1` each). -/
theorem SR : ∀ n d e : ℕ, ((0,0,n,d,e+1) : Q) [fm]⊢* (0,0,0,d+4*n,e+1+n) := by
  intro n; induction' n with n ih <;> intro d e
  · finish
  · refine stepStar_trans (t_round n d e) ?_
    rw [show d+4*(n+1) = (d+4)+4*n from by ring,
        show e+1+(n+1) = (e+1)+1+n from by ring]
    exact ih (d+4) (e+1)

/-- Phase 1: `(0,0,C+2,0,0) ⊢* (0,0,0,4C+4,C+2)`. -/
theorem PH1 (C : ℕ) : ((0,0,C+2,0,0) : Q) [fm]⊢* (0,0,0,4*C+4,C+2) := by
  have opening : ((0,0,C+2,0,0) : Q) [fm]⊢* (0,0,C,4,2) := by
    step fm; step fm; step fm; step fm; finish
  have h := SR C 4 1
  rw [show (4:ℕ)+4*C = 4*C+4 from by ring, show 1+1+C = C+2 from by ring] at h
  exact stepStar_trans opening h

/-- Phase 2: transfer `e` into `b`. -/
theorem PH2 : ∀ e b d : ℕ, ((0,b,0,d,e) : Q) [fm]⊢* (0,b+e,0,d,0) := by
  intro e; induction' e with e ih <;> intro b d
  · finish
  · refine stepStar_trans (step_stepStar (t_edrain b d e)) ?_
    rw [show b+(e+1) = (b+1)+e from by ring]
    exact ih (b+1) d

/-- `b`-drain: `k` rounds of (−6 on `b`, −1 on `d`). -/
theorem BDR : ∀ k B D : ℕ, ((0,B+6*k,0,D+k,0) : Q) [fm]⊢* (0,B,0,D,0) := by
  intro k; induction' k with k ih <;> intro B D
  · finish
  · rw [show B+6*(k+1) = (B+6*k)+6 from by ring, show D+(k+1) = (D+k)+1 from by ring]
    exact stepStar_trans (t_bround (B+6*k) (D+k)) (ih B D)

/-- Phase 4: pump all of `d` into `c` (`+2` each). -/
theorem PUMP : ∀ d c : ℕ, ((0,0,c,d,0) : Q) [fm]⊢* (0,0,c+2*d,0,0) := by
  intro d; induction' d with d ih <;> intro c
  · finish
  · refine stepStar_trans (step_stepStar (t_pump1 c d)) ?_
    rw [show c+2*(d+1) = (c+2)+2*d from by ring]
    exact ih (c+2)

/-! ## Canonical → canonical macros, dispatched on `C mod 6` -/

/-- `C = 6m+3`  ⟶  `46m+15`. -/
theorem macro3 (m : ℕ) : ((0,0,6*m+3,0,0) : Q) [fm]⊢⁺ (0,0,46*m+15,0,0) := by
  have s1 : ((0,0,6*m+3,0,0) : Q) [fm]⊢* (0,0,0,24*m+8,6*m+3) := by
    have h := PH1 (6*m+1)
    rw [show 6*m+1+2 = 6*m+3 from by ring, show 4*(6*m+1)+4 = 24*m+8 from by ring] at h
    exact h
  have s2 : ((0,0,0,24*m+8,6*m+3) : Q) [fm]⊢* (0,6*m+3,0,24*m+8,0) := by
    have h := PH2 (6*m+3) 0 (24*m+8)
    rw [show 0+(6*m+3) = 6*m+3 from by ring] at h; exact h
  have s3 : ((0,6*m+3,0,24*m+8,0) : Q) [fm]⊢* (0,3,0,23*m+8,0) := by
    have h := BDR m 3 (23*m+8)
    rw [show 3+6*m = 6*m+3 from by ring, show 23*m+8+m = 24*m+8 from by ring] at h
    exact h
  have s4 : ((0,3,0,23*m+8,0) : Q) [fm]⊢* (0,0,1,23*m+7,0) := by
    have h := t_tail3 (23*m+7)
    rw [show 23*m+7+1 = 23*m+8 from by ring] at h; exact h
  have s5 : ((0,0,1,23*m+7,0) : Q) [fm]⊢* (0,0,46*m+15,0,0) := by
    have h := PUMP (23*m+7) 1
    rw [show 1+2*(23*m+7) = 46*m+15 from by ring] at h; exact h
  exact stepStar_stepPlus (stepStar_trans s1 (stepStar_trans s2 (stepStar_trans s3
    (stepStar_trans s4 s5)))) (by intro h; simp only [Prod.mk.injEq] at h; omega)

/-- `C = 6m+5`  ⟶  `46m+47`. -/
theorem macro5 (m : ℕ) : ((0,0,6*m+5,0,0) : Q) [fm]⊢⁺ (0,0,46*m+47,0,0) := by
  have s1 : ((0,0,6*m+5,0,0) : Q) [fm]⊢* (0,0,0,24*m+16,6*m+5) := by
    have h := PH1 (6*m+3)
    rw [show 6*m+3+2 = 6*m+5 from by ring, show 4*(6*m+3)+4 = 24*m+16 from by ring] at h
    exact h
  have s2 : ((0,0,0,24*m+16,6*m+5) : Q) [fm]⊢* (0,6*m+5,0,24*m+16,0) := by
    have h := PH2 (6*m+5) 0 (24*m+16)
    rw [show 0+(6*m+5) = 6*m+5 from by ring] at h; exact h
  have s3 : ((0,6*m+5,0,24*m+16,0) : Q) [fm]⊢* (0,5,0,23*m+16,0) := by
    have h := BDR m 5 (23*m+16)
    rw [show 5+6*m = 6*m+5 from by ring, show 23*m+16+m = 24*m+16 from by ring] at h
    exact h
  have s4 : ((0,5,0,23*m+16,0) : Q) [fm]⊢* (0,0,0,23*m+17,1) := by
    have h := t_tail5 (23*m+15)
    rw [show 23*m+15+1 = 23*m+16 from by ring, show 23*m+15+2 = 23*m+17 from by ring] at h
    exact h
  have s5 : ((0,0,0,23*m+17,1) : Q) [fm]⊢* (0,1,0,23*m+17,0) := by
    have h := PH2 1 0 (23*m+17)
    rw [show 0+1 = 1 from by ring] at h; exact h
  have s6 : ((0,1,0,23*m+17,0) : Q) [fm]⊢* (0,0,0,23*m+24,3) := by
    have h := t_tail1 (23*m+16)
    rw [show 23*m+16+1 = 23*m+17 from by ring, show 23*m+16+8 = 23*m+24 from by ring] at h
    exact h
  have s7 : ((0,0,0,23*m+24,3) : Q) [fm]⊢* (0,3,0,23*m+24,0) := by
    have h := PH2 3 0 (23*m+24)
    rw [show 0+3 = 3 from by ring] at h; exact h
  have s8 : ((0,3,0,23*m+24,0) : Q) [fm]⊢* (0,0,1,23*m+23,0) := by
    have h := t_tail3 (23*m+23)
    rw [show 23*m+23+1 = 23*m+24 from by ring] at h; exact h
  have s9 : ((0,0,1,23*m+23,0) : Q) [fm]⊢* (0,0,46*m+47,0,0) := by
    have h := PUMP (23*m+23) 1
    rw [show 1+2*(23*m+23) = 46*m+47 from by ring] at h; exact h
  exact stepStar_stepPlus (stepStar_trans s1 (stepStar_trans s2 (stepStar_trans s3
    (stepStar_trans s4 (stepStar_trans s5 (stepStar_trans s6 (stepStar_trans s7
    (stepStar_trans s8 s9)))))))) (by intro h; simp only [Prod.mk.injEq] at h; omega)

/-- `C = 6m+7`  ⟶  `46m+59`. -/
theorem macro1 (m : ℕ) : ((0,0,6*m+7,0,0) : Q) [fm]⊢⁺ (0,0,46*m+59,0,0) := by
  have s1 : ((0,0,6*m+7,0,0) : Q) [fm]⊢* (0,0,0,24*m+24,6*m+7) := by
    have h := PH1 (6*m+5)
    rw [show 6*m+5+2 = 6*m+7 from by ring, show 4*(6*m+5)+4 = 24*m+24 from by ring] at h
    exact h
  have s2 : ((0,0,0,24*m+24,6*m+7) : Q) [fm]⊢* (0,6*m+7,0,24*m+24,0) := by
    have h := PH2 (6*m+7) 0 (24*m+24)
    rw [show 0+(6*m+7) = 6*m+7 from by ring] at h; exact h
  have s3 : ((0,6*m+7,0,24*m+24,0) : Q) [fm]⊢* (0,1,0,23*m+23,0) := by
    have h := BDR (m+1) 1 (23*m+23)
    rw [show 1+6*(m+1) = 6*m+7 from by ring, show 23*m+23+(m+1) = 24*m+24 from by ring] at h
    exact h
  have s4 : ((0,1,0,23*m+23,0) : Q) [fm]⊢* (0,0,0,23*m+30,3) := by
    have h := t_tail1 (23*m+22)
    rw [show 23*m+22+1 = 23*m+23 from by ring, show 23*m+22+8 = 23*m+30 from by ring] at h
    exact h
  have s5 : ((0,0,0,23*m+30,3) : Q) [fm]⊢* (0,3,0,23*m+30,0) := by
    have h := PH2 3 0 (23*m+30)
    rw [show 0+3 = 3 from by ring] at h; exact h
  have s6 : ((0,3,0,23*m+30,0) : Q) [fm]⊢* (0,0,1,23*m+29,0) := by
    have h := t_tail3 (23*m+29)
    rw [show 23*m+29+1 = 23*m+30 from by ring] at h; exact h
  have s7 : ((0,0,1,23*m+29,0) : Q) [fm]⊢* (0,0,46*m+59,0,0) := by
    have h := PUMP (23*m+29) 1
    rw [show 1+2*(23*m+29) = 46*m+59 from by ring] at h; exact h
  exact stepStar_stepPlus (stepStar_trans s1 (stepStar_trans s2 (stepStar_trans s3
    (stepStar_trans s4 (stepStar_trans s5 (stepStar_trans s6 s7))))))
    (by intro h; simp only [Prod.mk.injEq] at h; omega)

/-! ## Main theorem -/

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (0,0,17,0,0)) (by execute fm 25)
  apply progress_nonhalt (fm := fm)
    (P := fun q ↦ ∃ C, q = ((0,0,C,0,0) : Q) ∧ C % 2 = 1 ∧ C ≥ 3)
  · intro q hq
    obtain ⟨C, hqC, hodd, hge⟩ := hq
    subst hqC
    have h6 : C % 6 = 1 ∨ C % 6 = 3 ∨ C % 6 = 5 := by omega
    rcases h6 with h|h|h
    · obtain ⟨m, rfl⟩ : ∃ m, C = 6*m+7 := ⟨(C-7)/6, by omega⟩
      exact ⟨(0,0,46*m+59,0,0), ⟨46*m+59, rfl, by omega, by omega⟩, macro1 m⟩
    · obtain ⟨m, rfl⟩ : ∃ m, C = 6*m+3 := ⟨(C-3)/6, by omega⟩
      exact ⟨(0,0,46*m+15,0,0), ⟨46*m+15, rfl, by omega, by omega⟩, macro3 m⟩
    · obtain ⟨m, rfl⟩ : ∃ m, C = 6*m+5 := ⟨(C-5)/6, by omega⟩
      exact ⟨(0,0,46*m+47,0,0), ⟨46*m+47, rfl, by omega, by omega⟩, macro5 m⟩
  · exact ⟨17, rfl, by omega, by omega⟩

end Sz23_694_unofficial_103
