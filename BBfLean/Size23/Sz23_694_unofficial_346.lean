import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #346: [4/15, 99/14, 275/2, 91/11, 3/13]

Vector representation:
```
 2 -1 -1  0  0  0
-1  2  0 -1  1  0
-1  0  2  0  1  0
 0  0  0  1 -1  1
 0  1  0  0  0 -1
```

This Fractran program doesn't halt. The orbit settles into the canonical family
`(0,0,c,0,e,f)`, on which the linear quantity `5c - 7e + f = 3` is invariant. One
macro-cycle drains `e` into `d` and `f` (rule R4), pops one `f` into `b` (R5), then
runs an interleaved `R1/R2` "grind" that converts `(c,d)` into `(a,b,e)` and an
`R1/R3` drain that rebuilds `c`, yielding the clean affine map
`(c,e,f) ↦ (c+4e+3, 4e+2, f+e-1)`. Since `e` grows without bound (`e ↦ 4e+2`) and
every canonical state maps to another canonical state satisfying the same
preconditions (`1 ≤ e`, `c ≤ 2e`, `e+1 ≤ 2c`), the machine loops forever. The
grind/drain counts depend on the parity of `c` (which alternates each cycle), so the
macro is proved in two parity cases that both land on the next canonical state.

Author: Claude
Tokens used: 185251
-/

namespace Sz23_694_unofficial_346

def Q := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e, f⟩ => some ⟨a+2, b, c, d, e, f⟩
  | ⟨a+1, b, c, d+1, e, f⟩ => some ⟨a, b+2, c, d, e+1, f⟩
  | ⟨a+1, b, c, d, e, f⟩ => some ⟨a, b, c+2, d, e+1, f⟩
  | ⟨a, b, c, d, e+1, f⟩ => some ⟨a, b, c, d+1, e, f+1⟩
  | ⟨a, b, c, d, e, f+1⟩ => some ⟨a, b+1, c, d, e, f⟩
  | _ => none

/-- Phase A (`R4`): drains `e` into `d` and `f`. -/
theorem phaseA : ∀ e c d f, (⟨0,0,c,d,e,f⟩:Q) [fm]⊢* ⟨0,0,c,d+e,0,f+e⟩ := by
  intro e; induction e with
  | zero => intro c d f; rw [show d+0 = d from by ring, show f+0 = f from by ring]; exists 0
  | succ e ih =>
    intro c d f
    step fm
    apply stepStar_trans (ih c (d+1) (f+1))
    rw [show (d+1)+e = d+(e+1) from by ring, show (f+1)+e = f+(e+1) from by ring]; finish

/-- U-loop (`R1,R1,R2` per unit): the interleaved grind step. -/
theorem uloop : ∀ k a x y z F, (⟨a,2,x+2*k,y+k,z,F⟩:Q) [fm]⊢* ⟨a+3*k,2,x,y,z+k,F⟩ := by
  intro k; induction k with
  | zero =>
    intro a x y z F
    rw [show x+2*0 = x from by ring, show y+0 = y from by ring, show a+3*0 = a from by ring,
        show z+0 = z from by ring]; exists 0
  | succ k ih =>
    intro a x y z F
    rw [show x+2*(k+1) = (x+2*k+1)+1 from by ring, show y+(k+1) = (y+k)+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (a+3) x y (z+1) F)
    rw [show (a+3)+3*k = a+3*(k+1) from by ring, show (z+1)+k = z+(k+1) from by ring]; finish

/-- R2-drain (`R2` repeated): drains `d` into `b` and `e` while `c = 0`. -/
theorem r2drain : ∀ y a b z F, (⟨a+y,b,0,y,z,F⟩:Q) [fm]⊢* ⟨a,b+2*y,0,0,z+y,F⟩ := by
  intro y; induction y with
  | zero =>
    intro a b z F
    rw [show a+0 = a from by ring, show b+2*0 = b from by ring, show z+0 = z from by ring]
    exists 0
  | succ y ih =>
    intro a b z F
    rw [show a+(y+1) = (a+y)+1 from by ring]
    step fm
    apply stepStar_trans (ih a (b+2) (z+1) F)
    rw [show (b+2)+2*y = b+2*(y+1) from by ring, show (z+1)+y = z+(y+1) from by ring]; finish

/-- R3-drain / phase E (`R3` repeated): drains `a` into `c` and `e`. -/
theorem r3drain : ∀ a cc e F, (⟨a,0,cc,0,e,F⟩:Q) [fm]⊢* ⟨0,0,cc+2*a,0,e+a,F⟩ := by
  intro a; induction a with
  | zero => intro cc e F; rw [show cc+2*0 = cc from by ring, show e+0 = e from by ring]; exists 0
  | succ a ih =>
    intro cc e F
    step fm
    apply stepStar_trans (ih (cc+2) (e+1) F)
    rw [show (cc+2)+2*a = cc+2*(a+1) from by ring, show (e+1)+a = e+(a+1) from by ring]; finish

/-- V-loop (`R3,R1,R1` per unit): the interleaved drain that rebuilds `c`. -/
theorem vloop : ∀ m a b e F, (⟨a+1,2*m+b,0,0,e,F⟩:Q) [fm]⊢* ⟨a+1+3*m,b,0,0,e+m,F⟩ := by
  intro m; induction m with
  | zero =>
    intro a b e F
    rw [show 2*0+b = b from by ring, show a+1+3*0 = a+1 from by ring, show e+0 = e from by ring]
    exists 0
  | succ m ih =>
    intro a b e F
    rw [show 2*(m+1)+b = (2*m+b+1)+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (a+3) b (e+1) F)
    rw [show (a+3)+1+3*m = a+1+3*(m+1) from by ring, show (e+1)+m = e+(m+1) from by ring]; finish

/-- One macro-cycle from the odd canonical state `c = 2k+1`. -/
theorem convOdd (k g F : ℕ) (h : g ≤ 3*k) :
    (⟨0, 1, 2*k+1, k+g+1, 0, F⟩ : Q) [fm]⊢* ⟨0, 0, 6*k+4*g+8, 0, 4*k+4*g+6, F⟩ := by
  obtain ⟨A, hA⟩ : ∃ A, 3*k = g + A := ⟨3*k-g, by omega⟩
  have e1 : (⟨0,1,2*k+1,k+g+1,0,F⟩:Q) [fm]⊢* ⟨1,2,2*k,k+g,1,F⟩ := by
    step fm; step fm; finish
  have e2 : (⟨1,2,2*k,k+g,1,F⟩:Q) [fm]⊢* ⟨1+3*k,2,0,g,1+k,F⟩ := by
    have h2 := uloop k 1 0 g 1 F
    rw [show (0:ℕ)+2*k = 2*k from by ring, show g+k = k+g from by ring] at h2
    exact h2
  have e3 : (⟨1+3*k,2,0,g,1+k,F⟩:Q) [fm]⊢* ⟨A+1,2+2*g,0,0,(1+k)+g,F⟩ := by
    have h3 := r2drain g (A+1) 2 (1+k) F
    rw [show (A+1)+g = 1+3*k from by omega] at h3
    exact h3
  have e4 : (⟨A+1,2+2*g,0,0,(1+k)+g,F⟩:Q) [fm]⊢* ⟨A+1+3*(g+1),0,0,0,((1+k)+g)+(g+1),F⟩ := by
    have h4 := vloop (g+1) A 0 ((1+k)+g) F
    rw [show 2*(g+1)+0 = 2+2*g from by ring] at h4
    exact h4
  have e5 : (⟨A+1+3*(g+1),0,0,0,((1+k)+g)+(g+1),F⟩:Q) [fm]⊢*
      ⟨0,0,6*k+4*g+8,0,4*k+4*g+6,F⟩ := by
    have h5 := r3drain (A+1+3*(g+1)) 0 (((1+k)+g)+(g+1)) F
    rw [show (0:ℕ)+2*(A+1+3*(g+1)) = 6*k+4*g+8 from by omega,
        show (((1+k)+g)+(g+1))+(A+1+3*(g+1)) = 4*k+4*g+6 from by omega] at h5
    exact h5
  exact stepStar_trans e1 (stepStar_trans e2 (stepStar_trans e3 (stepStar_trans e4 e5)))

/-- One macro-cycle from the even canonical state `c = 2k+2`. -/
theorem convEven (k g F : ℕ) (h : g ≤ 3*k+2) :
    (⟨0, 1, 2*k+2, k+g+1, 0, F⟩ : Q) [fm]⊢* ⟨0, 0, 6*k+4*g+9, 0, 4*k+4*g+6, F⟩ := by
  obtain ⟨A, hA⟩ : ∃ A, 3*k+2 = g + A := ⟨3*k+2-g, by omega⟩
  have e1 : (⟨0,1,2*k+2,k+g+1,0,F⟩:Q) [fm]⊢* ⟨1,2,2*k+1,k+g,1,F⟩ := by
    step fm; step fm; finish
  have e2 : (⟨1,2,2*k+1,k+g,1,F⟩:Q) [fm]⊢* ⟨1+3*k,2,1,g,1+k,F⟩ := by
    have h2 := uloop k 1 1 g 1 F
    rw [show (1:ℕ)+2*k = 2*k+1 from by ring, show g+k = k+g from by ring] at h2
    exact h2
  have e3 : (⟨1+3*k,2,1,g,1+k,F⟩:Q) [fm]⊢* ⟨A+1,1+2*g,0,0,(1+k)+g,F⟩ := by
    have hR1 : (⟨1+3*k,2,1,g,1+k,F⟩:Q) [fm]⊢* ⟨1+3*k+2,1,0,g,1+k,F⟩ := by step fm; finish
    have h3 := r2drain g (A+1) 1 (1+k) F
    rw [show (A+1)+g = 1+3*k+2 from by omega] at h3
    exact stepStar_trans hR1 h3
  have e4 : (⟨A+1,1+2*g,0,0,(1+k)+g,F⟩:Q) [fm]⊢* ⟨A+1+3*g,1,0,0,((1+k)+g)+g,F⟩ := by
    have h4 := vloop g A 1 ((1+k)+g) F
    rw [show 2*g+1 = 1+2*g from by ring] at h4
    exact h4
  have e5 : (⟨A+1+3*g,1,0,0,((1+k)+g)+g,F⟩:Q) [fm]⊢* ⟨0,0,6*k+4*g+9,0,4*k+4*g+6,F⟩ := by
    have hstep : (⟨A+1+3*g,1,0,0,((1+k)+g)+g,F⟩:Q) [fm]⊢*
        ⟨A+3*g+2,0,1,0,((1+k)+g)+g+1,F⟩ := by
      rw [show A+1+3*g = A+3*g+1 from by ring]
      step fm; step fm; finish
    have h5 := r3drain (A+3*g+2) 1 (((1+k)+g)+g+1) F
    rw [show 1+2*(A+3*g+2) = 6*k+4*g+9 from by omega,
        show (((1+k)+g)+g+1)+(A+3*g+2) = 4*k+4*g+6 from by omega] at h5
    exact stepStar_trans hstep h5
  exact stepStar_trans e1 (stepStar_trans e2 (stepStar_trans e3 (stepStar_trans e4 e5)))

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨0,0,2,0,1,0⟩:Q)) (by execute fm 1)
  refine progress_nonhalt (fm := fm)
    (P := fun q => ∃ c e f, q = (⟨0,0,c,0,e,f⟩:Q) ∧ 1 ≤ e ∧ c ≤ 2*e ∧ e+1 ≤ 2*c) ?_
    ⟨2, 1, 0, rfl, by omega, by omega, by omega⟩
  intro q hq
  obtain ⟨c, e, f, rfl, he, hce, hec⟩ := hq
  obtain ⟨F, hF⟩ : ∃ F, f + e = F + 1 := ⟨f+e-1, by omega⟩
  have hA : (⟨0,0,c,0,e,f⟩:Q) [fm]⊢* ⟨0,0,c,e,0,F+1⟩ := by
    have h := phaseA e c 0 f
    rw [show (0:ℕ)+e = e from by ring, hF] at h
    exact h
  have hB : (⟨0,0,c,e,0,F+1⟩:Q) [fm]⊢ ⟨0,1,c,e,0,F⟩ := by simp [fm]
  rcases Nat.even_or_odd c with ⟨m, hm⟩ | ⟨k, hk⟩
  · obtain ⟨k, hk⟩ : ∃ k, c = 2*k+2 := ⟨m-1, by omega⟩
    obtain ⟨g, hg⟩ : ∃ g, e = k+g+1 := ⟨e-k-1, by omega⟩
    subst hk; subst hg
    have hcv := convEven k g F (by omega)
    exact ⟨(⟨0,0,6*k+4*g+9,0,4*k+4*g+6,F⟩:Q),
      ⟨6*k+4*g+9, 4*k+4*g+6, F, rfl, by omega, by omega, by omega⟩,
      stepStar_stepPlus_stepPlus hA (step_stepStar_stepPlus hB hcv)⟩
  · obtain ⟨g, hg⟩ : ∃ g, e = k+g+1 := ⟨e-k-1, by omega⟩
    subst hk; subst hg
    have hcv := convOdd k g F (by omega)
    exact ⟨(⟨0,0,6*k+4*g+8,0,4*k+4*g+6,F⟩:Q),
      ⟨6*k+4*g+8, 4*k+4*g+6, F, rfl, by omega, by omega, by omega⟩,
      stepStar_stepPlus_stepPlus hA (step_stepStar_stepPlus hB hcv)⟩

end Sz23_694_unofficial_346
