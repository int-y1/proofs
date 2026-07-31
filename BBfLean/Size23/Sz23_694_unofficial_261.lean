import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #261: [28/15, 9/22, 325/2, 121/7, 3/13]

Vector representation:
```
 2 -1 -1  1  0  0
-1  2  0  0 -1  0
-1  0  2  0  0  1
 0  0  0 -1  2  0
 0  1  0  0  0 -1
```

This Fractran program doesn't halt. The reachable orbit passes through canonical
states `(0,0,C,D,0,F)` with `1 ≤ D`, `D+1 ≤ C ≤ 4D+1` and `F ≥ 1`, and each such
state reaches the next canonical state via a clean piecewise-affine macro
`(0,0,C,D,0,F) ⊢⁺ (0,0, C+8D+3, 4D+1, 0, F+6D+1)`. The register `D` grows as
`D ↦ 4D+1` (unbounded), and the region `D+1 ≤ C ≤ 4D+1` is closed under the map
(`C ↦ C+8D+3`), so the family is closed and never reaches the halting region
`D ≥ C`. The macro is proved from scratch: a `d`-drain (`R4`), an opening
(`R5,R1`), a phase built from super-rounds `R2,R1,R1` plus an `R2`-drain reaching
the intermediate `(2C-2D, 4D-C+1, 0, C, 0, F-1)`, and a final `a,b`-drain
(`R3,R1,R1` rounds + a pure `R3` run) landing on the next canonical state. The
conserved quantity `7a+b+3c-10d-5e+f = 7` underlies the affine closed form.

Author: Claude Code (Opus 4.8)
Tokens used: 196283
-/

namespace Sz23_694_unofficial_261

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e, f⟩ => some ⟨a+2, b, c, d+1, e, f⟩
  | ⟨a+1, b, c, d, e+1, f⟩ => some ⟨a, b+2, c, d, e, f⟩
  | ⟨a+1, b, c, d, e, f⟩ => some ⟨a, b, c+2, d, e, f+1⟩
  | ⟨a, b, c, d+1, e, f⟩ => some ⟨a, b, c, d, e+2, f⟩
  | ⟨a, b, c, d, e, f+1⟩ => some ⟨a, b+1, c, d, e, f⟩
  | _ => none

/-! ## Elementary step lemmas -/

/-- Super-round `R2,R1,R1`: `(a+1,0,c+2,d,e+1,f) ⊢* (a+4,0,c,d+2,e,f)`. -/
theorem t_super (a c d e f : ℕ) :
    ((a+1,0,c+2,d,e+1,f) : Q) [fm]⊢* (a+4,0,c,d+2,e,f) := by
  step fm; step fm; step fm; finish

/-- Pure `R2` drain step (transfer `e` into `b`), with `c = 0`. -/
theorem t_r2 (a b d e f : ℕ) : ((a+1,b,0,d,e+1,f) : Q) [fm]⊢ (a,b+2,0,d,e,f) := by
  rcases b with _|b <;> rfl

/-- `b`-drain round `R3,R1,R1`: `(a+1,b+2,0,d,0,f) ⊢* (a+4,b,0,d+2,0,f+1)`. -/
theorem t_r3r1r1 (a b d f : ℕ) :
    ((a+1,b+2,0,d,0,f) : Q) [fm]⊢* (a+4,b,0,d+2,0,f+1) := by
  step fm; step fm; step fm; finish

/-- `b = 1` tail of the `b`-drain: `(a+1,1,0,d,0,f) ⊢* (a+2,0,1,d+1,0,f+1)`. -/
theorem t_r3r1_b1 (a d f : ℕ) :
    ((a+1,1,0,d,0,f) : Q) [fm]⊢* (a+2,0,1,d+1,0,f+1) := by
  step fm; step fm; finish

/-- Clear a leftover `c = 1` (even-`C` case): `(a+1,0,1,d,e+1,f) ⊢* (a+2,1,0,d+1,e,f)`. -/
theorem t_cclear (a d e f : ℕ) :
    ((a+1,0,1,d,e+1,f) : Q) [fm]⊢* (a+2,1,0,d+1,e,f) := by
  step fm; step fm; finish

/-- Opening `R5,R1`: `(0,0,c+1,0,e,f+1) ⊢* (2,0,c,1,e,f)`. -/
theorem t_open (c e f : ℕ) : ((0,0,c+1,0,e,f+1) : Q) [fm]⊢* (2,0,c,1,e,f) := by
  step fm; step fm; finish

/-- Pure `R3` step (drain `a` into `c`), with `b = e = 0`. -/
theorem t_pure (a c d f : ℕ) : ((a+1,0,c,d,0,f) : Q) [fm]⊢ (a,0,c+2,d,0,f+1) := by
  rcases c with _|c <;> rfl

/-! ## Phase lemmas -/

/-- `d`-drain (`R4`): `(0,0,c,D,e,f) ⊢* (0,0,c,0,e+2D,f)`. -/
theorem Ddrain (c f : ℕ) : ∀ D e, ((0,0,c,D,e,f) : Q) [fm]⊢* (0,0,c,0,e+2*D,f) := by
  intro D; induction' D with D ih <;> intro e
  · rw [show e+2*0=e from by ring]; finish
  · step fm
    rw [show e+2*(D+1)=(e+2)+2*D from by ring]
    exact ih (e+2)

/-- Super-round chain: `(a+1,0,c+2k,d,e+k,f) ⊢* (a+3k+1,0,c,d+2k,e,f)`. -/
theorem SR : ∀ k a c d e f,
    ((a+1,0,c+2*k,d,e+k,f) : Q) [fm]⊢* (a+3*k+1,0,c,d+2*k,e,f) := by
  intro k; induction' k with k ih <;> intro a c d e f
  · rw [show c+2*0=c from by ring, show e+0=e from by ring,
        show a+3*0+1=a+1 from by ring, show d+2*0=d from by ring]; finish
  · rw [show c+2*(k+1)=(c+2*k)+2 from by ring, show e+(k+1)=(e+k)+1 from by ring,
        show a+3*(k+1)+1=(a+3)+3*k+1 from by ring, show d+2*(k+1)=(d+2)+2*k from by ring]
    exact stepStar_trans (t_super a (c+2*k) d (e+k) f) (ih (a+3) c (d+2) e f)

/-- `R2`-drain chain: `(a+k,b,0,d,k,f) ⊢* (a,b+2k,0,d,0,f)`. -/
theorem R2D : ∀ k a b d f, ((a+k,b,0,d,k,f) : Q) [fm]⊢* (a,b+2*k,0,d,0,f) := by
  intro k; induction' k with k ih <;> intro a b d f
  · rw [show a+0=a from by ring, show b+2*0=b from by ring]; finish
  · refine stepStar_trans (step_stepStar (t_r2 (a+k) b d k f)) ?_
    rw [show b+2*(k+1)=(b+2)+2*k from by ring]
    exact ih a (b+2) d f

/-- `b`-drain chain (`R3,R1,R1` rounds): `(a+1,b+2k,0,d,0,f) ⊢* (a+3k+1,b,0,d+2k,0,f+k)`. -/
theorem BDR2 : ∀ k a b d f,
    ((a+1,b+2*k,0,d,0,f) : Q) [fm]⊢* (a+3*k+1,b,0,d+2*k,0,f+k) := by
  intro k; induction' k with k ih <;> intro a b d f
  · rw [show b+2*0=b from by ring, show a+3*0+1=a+1 from by ring,
        show d+2*0=d from by ring, show f+0=f from by ring]; finish
  · rw [show b+2*(k+1)=(b+2*k)+2 from by ring]
    refine stepStar_trans (t_r3r1r1 a (b+2*k) d f) ?_
    rw [show a+3*(k+1)+1=(a+3)+3*k+1 from by ring, show d+2*(k+1)=(d+2)+2*k from by ring,
        show f+(k+1)=(f+1)+k from by ring]
    exact ih (a+3) b (d+2) (f+1)

/-- Pure `R3` run: `(a,0,c,d,0,f) ⊢* (0,0,c+2a,d,0,f+a)`. -/
theorem PUMP : ∀ a c d f, ((a,0,c,d,0,f) : Q) [fm]⊢* (0,0,c+2*a,d,0,f+a) := by
  intro a; induction' a with a ih <;> intro c d f
  · rw [show c+2*0=c from by ring, show f+0=f from by ring]; finish
  · refine stepStar_trans (step_stepStar (t_pure a c d f)) ?_
    rw [show c+2*(a+1)=(c+2)+2*a from by ring, show f+(a+1)=(f+1)+a from by ring]
    exact ih (c+2) d (f+1)

/-! ## Canonical → canonical macro -/

theorem macro_step (C D F : ℕ) (_hD : 1 ≤ D) (hC : D+1 ≤ C) (hC2 : C ≤ 4*D+1)
    (hF : 1 ≤ F) : ((0,0,C,D,0,F) : Q) [fm]⊢⁺ (0,0,C+8*D+3,4*D+1,0,F+6*D+1) := by
  obtain ⟨f0, rfl⟩ : ∃ f0, F = f0+1 := ⟨F-1, by omega⟩
  obtain ⟨m, hm | hm⟩ := Nat.even_or_odd' C
  · -- C even, C = 2*m
    subst hm
    refine stepStar_stepPlus ?_ (by intro h; simp only [Prod.mk.injEq] at h; omega)
    rw [show (f0+1)+6*D+1 = f0+6*D+2 from by ring]
    have s1 : ((0,0,2*m,D,0,f0+1) : Q) [fm]⊢* (0,0,2*m,0,2*D,f0+1) := by
      have h := Ddrain (2*m) (f0+1) D 0
      rw [show (0:ℕ)+2*D=2*D from by ring] at h; exact h
    have s2 : ((0,0,2*m,0,2*D,f0+1) : Q) [fm]⊢* (2,0,2*m-1,1,2*D,f0) := by
      have h := t_open (2*m-1) (2*D) f0
      rw [show (2*m-1)+1=2*m from by omega] at h; exact h
    have s3 : ((2,0,2*m-1,1,2*D,f0) : Q) [fm]⊢* (3*m-1,0,1,2*m-1,2*D-m+1,f0) := by
      have h := SR (m-1) 1 1 1 (2*D-m+1) f0
      rw [show (1:ℕ)+1=2 from by ring, show (1:ℕ)+2*(m-1)=2*m-1 from by omega,
          show (2*D-m+1)+(m-1)=2*D from by omega,
          show (1:ℕ)+3*(m-1)+1=3*m-1 from by omega] at h
      exact h
    have s4 : ((3*m-1,0,1,2*m-1,2*D-m+1,f0) : Q) [fm]⊢* (3*m,1,0,2*m,2*D-m,f0) := by
      have h := t_cclear (3*m-2) (2*m-1) (2*D-m) f0
      rw [show 3*m-2+1=3*m-1 from by omega, show 3*m-2+2=3*m from by omega,
          show (2*m-1)+1=2*m from by omega] at h
      exact h
    have s5 : ((3*m,1,0,2*m,2*D-m,f0) : Q) [fm]⊢* (4*m-2*D,4*D-2*m+1,0,2*m,0,f0) := by
      have h := R2D (2*D-m) (4*m-2*D) 1 (2*m) f0
      rw [show (4*m-2*D)+(2*D-m)=3*m from by omega,
          show 1+2*(2*D-m)=4*D-2*m+1 from by omega] at h
      exact h
    have s6 : ((4*m-2*D,4*D-2*m+1,0,2*m,0,f0) : Q) [fm]⊢* (m+4*D,1,0,4*D,0,f0+2*D-m) := by
      have h := BDR2 (2*D-m) (4*m-2*D-1) 1 (2*m) f0
      rw [show 4*m-2*D-1+1=4*m-2*D from by omega,
          show 1+2*(2*D-m)=4*D-2*m+1 from by omega,
          show 4*m-2*D-1+3*(2*D-m)+1=m+4*D from by omega,
          show 2*m+2*(2*D-m)=4*D from by omega,
          show f0+(2*D-m)=f0+2*D-m from by omega] at h
      exact h
    have s7 : ((m+4*D,1,0,4*D,0,f0+2*D-m) : Q) [fm]⊢*
        (m+4*D+1,0,1,4*D+1,0,f0+2*D-m+1) := by
      have h := t_r3r1_b1 (m+4*D-1) (4*D) (f0+2*D-m)
      rw [show m+4*D-1+1=m+4*D from by omega, show m+4*D-1+2=m+4*D+1 from by omega] at h
      exact h
    have s8 : ((m+4*D+1,0,1,4*D+1,0,f0+2*D-m+1) : Q) [fm]⊢*
        (0,0,2*m+8*D+3,4*D+1,0,f0+6*D+2) := by
      have h := PUMP (m+4*D+1) 1 (4*D+1) (f0+2*D-m+1)
      rw [show 1+2*(m+4*D+1)=2*m+8*D+3 from by ring,
          show (f0+2*D-m+1)+(m+4*D+1)=f0+6*D+2 from by omega] at h
      exact h
    exact stepStar_trans s1 (stepStar_trans s2 (stepStar_trans s3 (stepStar_trans s4
      (stepStar_trans s5 (stepStar_trans s6 (stepStar_trans s7 s8))))))
  · -- C odd, C = 2*m+1
    subst hm
    refine stepStar_stepPlus ?_ (by intro h; simp only [Prod.mk.injEq] at h; omega)
    rw [show (2*m+1)+8*D+3 = 2*m+8*D+4 from by ring,
        show (f0+1)+6*D+1 = f0+6*D+2 from by ring]
    have s1 : ((0,0,2*m+1,D,0,f0+1) : Q) [fm]⊢* (0,0,2*m+1,0,2*D,f0+1) := by
      have h := Ddrain (2*m+1) (f0+1) D 0
      rw [show (0:ℕ)+2*D=2*D from by ring] at h; exact h
    have s2 : ((0,0,2*m+1,0,2*D,f0+1) : Q) [fm]⊢* (2,0,2*m,1,2*D,f0) := by
      exact t_open (2*m) (2*D) f0
    have s3 : ((2,0,2*m,1,2*D,f0) : Q) [fm]⊢* (3*m+2,0,0,2*m+1,2*D-m,f0) := by
      have h := SR m 1 0 1 (2*D-m) f0
      rw [show (1:ℕ)+1=2 from by ring, show (0:ℕ)+2*m=2*m from by ring,
          show (2*D-m)+m=2*D from by omega, show (1:ℕ)+3*m+1=3*m+2 from by ring,
          show (1:ℕ)+2*m=2*m+1 from by ring] at h
      exact h
    have s4 : ((3*m+2,0,0,2*m+1,2*D-m,f0) : Q) [fm]⊢*
        (4*m+2-2*D,4*D-2*m,0,2*m+1,0,f0) := by
      have h := R2D (2*D-m) (4*m+2-2*D) 0 (2*m+1) f0
      rw [show (4*m+2-2*D)+(2*D-m)=3*m+2 from by omega,
          show (0:ℕ)+2*(2*D-m)=4*D-2*m from by omega] at h
      exact h
    have s5 : ((4*m+2-2*D,4*D-2*m,0,2*m+1,0,f0) : Q) [fm]⊢*
        (m+4*D+2,0,0,4*D+1,0,f0+2*D-m) := by
      have h := BDR2 (2*D-m) (4*m+1-2*D) 0 (2*m+1) f0
      rw [show (4*m+1-2*D)+1=4*m+2-2*D from by omega,
          show (0:ℕ)+2*(2*D-m)=4*D-2*m from by omega,
          show (4*m+1-2*D)+3*(2*D-m)+1=m+4*D+2 from by omega,
          show (2*m+1)+2*(2*D-m)=4*D+1 from by omega,
          show f0+(2*D-m)=f0+2*D-m from by omega] at h
      exact h
    have s6 : ((m+4*D+2,0,0,4*D+1,0,f0+2*D-m) : Q) [fm]⊢*
        (0,0,2*m+8*D+4,4*D+1,0,f0+6*D+2) := by
      have h := PUMP (m+4*D+2) 0 (4*D+1) (f0+2*D-m)
      rw [show (0:ℕ)+2*(m+4*D+2)=2*m+8*D+4 from by ring,
          show (f0+2*D-m)+(m+4*D+2)=f0+6*D+2 from by omega] at h
      exact h
    exact stepStar_trans s1 (stepStar_trans s2 (stepStar_trans s3 (stepStar_trans s4
      (stepStar_trans s5 s6))))

/-! ## Main theorem -/

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (0,0,5,1,0,2)) (by execute fm 5)
  apply progress_nonhalt (fm := fm)
    (P := fun q ↦ ∃ C D F, q = ((0,0,C,D,0,F) : Q) ∧ 1 ≤ D ∧ D+1 ≤ C ∧ C ≤ 4*D+1 ∧ 1 ≤ F)
  · intro q hq
    obtain ⟨C, D, F, hq, hD, hC, hC2, hF⟩ := hq
    subst hq
    exact ⟨(0,0,C+8*D+3,4*D+1,0,F+6*D+1),
      ⟨C+8*D+3, 4*D+1, F+6*D+1, rfl, by omega, by omega, by omega, by omega⟩,
      macro_step C D F hD hC hC2 hF⟩
  · exact ⟨5, 1, 2, rfl, by omega, by omega, by omega, by omega⟩

end Sz23_694_unofficial_261
