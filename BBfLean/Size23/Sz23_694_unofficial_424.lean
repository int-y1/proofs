import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #424: [5/6, 8/105, 847/2, 3/11, 35/3]

Vector representation:
```
-1 -1  1  0  0
 3 -1 -1 -1  0
-1  0  0  1  2
 0  1  0  0 -1
 0 -1  1  1  0
```

This Fractran program doesn't halt. Writing `f = e/2` (the register `e` is always
even at canonical states), the reachable orbit passes through canonical states
`(0,0,0,d,2f)` with `f ≥ 1`, and the machine walks between them by a clean `5/2`
odometer `f' = ⌊5f/2⌋ + 1`: for even `f = 2m+2` the next value is `f' = 5m+6`, for
odd `f = 2m+1` it is `f' = 5m+3`, both `≥ 1`. Each macro drains `e` into `b` (R4),
halves `b` through `R1³R2` super-rounds (building `c`, shrinking `d`), then drains the
accumulated `c` back into `d` and `e` through `R4 R2 R3³` rounds. The size registers
grow without bound, and every canonical state keeps `e = 2f ≥ 2 > 0`, so the orbit
never reaches a halting configuration (which would require `a = b = e = 0`).

Author: Claude
Tokens used: 127815
-/

namespace Sz23_694_unofficial_424

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b+1, c+1, d+1, e⟩ => some ⟨a+3, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+1, e+2⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c+1, d+1, e⟩
  | _ => none

/-! ## Elementary step lemmas -/

/-- R4: drain one `e` into `b` (valid while `a = c = 0`). -/
theorem t_R4 (b d e : ℕ) : ((0,b,0,d,e+1) : Q) [fm]⊢ (0,b+1,0,d,e) := by
  rcases b with _|b <;> rfl

/-- R5: open a fresh `c` (valid while `a = c = e = 0`). -/
theorem t_R5 (b d : ℕ) : ((0,b+1,0,d,0) : Q) [fm]⊢ (0,b,1,d+1,0) := by rfl

/-- R2 opening step. -/
theorem t_op2 (b d : ℕ) : ((0,b+1,1,d+1,0) : Q) [fm]⊢ (3,b,0,d,0) := by rfl

/-- R3: drain one `a` into `d,e` (valid while `b = 0`). -/
theorem t_R3 (a c d e : ℕ) : ((a+1,0,c,d,e) : Q) [fm]⊢ (a,0,c,d+1,e+2) := by rfl

/-- One super-round `R1 R1 R1 R2`: `b -= 4`, `c += 2`, `d -= 1`. -/
theorem t_SR (b c d : ℕ) : ((3,b+4,c,d+1,0) : Q) [fm]⊢* (3,b,c+2,d,0) := by
  step fm; step fm; step fm; step fm; finish

/-- Even-tail `R1 R1 R3`. -/
theorem t_evenTail (c d : ℕ) : ((3,2,c,d,0) : Q) [fm]⊢* (0,0,c+2,d+1,2) := by
  step fm; step fm; step fm; finish

/-- Phase-C round `R4 R2 R3³`: `c -= 1`, `d += 2`, `e += 5`. -/
theorem t_C (c d e : ℕ) : ((0,0,c+1,d+1,e+1) : Q) [fm]⊢* (0,0,c,d+3,e+6) := by
  step fm; step fm; step fm; step fm; step fm; finish

/-! ## Phase lemmas -/

/-- Phase A: drain all of `e` into `b`, keeping `a = c = 0`. -/
theorem PHA : ∀ e b d : ℕ, ((0,b,0,d,e) : Q) [fm]⊢* (0,b+e,0,d,0) := by
  intro e; induction' e with e ih <;> intro b d
  · finish
  · refine stepStar_trans (step_stepStar (t_R4 b d e)) ?_
    rw [show b+(e+1) = (b+1)+e from by ring]
    exact ih (b+1) d

/-- Phase B: `k` super-rounds. -/
theorem PHB : ∀ k b c D : ℕ, ((3, b+4*k, c, D+k, 0) : Q) [fm]⊢* (3, b, c+2*k, D, 0) := by
  intro k; induction' k with k ih <;> intro b c D
  · finish
  · rw [show b+4*(k+1) = (b+4*k)+4 from by ring, show D+(k+1) = (D+k)+1 from by ring]
    refine stepStar_trans (t_SR (b+4*k) c (D+k)) ?_
    rw [show c+2*(k+1) = (c+2)+2*k from by ring]
    exact ih b (c+2) D

/-- R3-drain: transfer all of `a` (= `j`) into `d` (`+1` each) and `e` (`+2` each). -/
theorem PHR3 : ∀ j c d e : ℕ, ((j,0,c,d,e) : Q) [fm]⊢* (0,0,c,d+j,e+2*j) := by
  intro j; induction' j with j ih <;> intro c d e
  · finish
  · refine stepStar_trans (step_stepStar (t_R3 j c d e)) ?_
    rw [show d+(j+1) = (d+1)+j from by ring, show e+2*(j+1) = (e+2)+2*j from by ring]
    exact ih c (d+1) (e+2)

/-- Phase C: drain `c` (= `k`) into `d` (`+2` each) and `e` (`+5` each). -/
theorem PHC : ∀ k c d e : ℕ, ((0,0,c+k,d+1,e+1) : Q) [fm]⊢* (0,0,c,d+1+2*k,e+1+5*k) := by
  intro k; induction' k with k ih <;> intro c d e
  · finish
  · rw [show c+(k+1) = (c+k)+1 from by ring]
    refine stepStar_trans (t_C (c+k) d e) ?_
    have h := ih c (d+2) (e+5)
    rw [show (d+2)+1 = d+3 from by ring, show (e+5)+1 = e+6 from by ring,
        show (d+2)+1+2*k = d+1+2*(k+1) from by ring,
        show (e+5)+1+5*k = e+1+5*(k+1) from by ring] at h
    exact h

/-! ## Canonical → canonical macros, dispatched on the parity of `f = e/2` -/

/-- Odd `f = 2m+1`  ⟶  `f' = 5m+3`. -/
theorem macroOdd (m n : ℕ) :
    ((0,0,0,2*m+1+n,4*m+2) : Q) [fm]⊢⁺ (0,0,0,5*m+n+4,10*m+6) := by
  have s1 : ((0,0,0,2*m+1+n,4*m+2) : Q) [fm]⊢* (0,4*m+2,0,2*m+1+n,0) := by
    have h := PHA (4*m+2) 0 (2*m+1+n)
    rw [show 0+(4*m+2) = 4*m+2 from by ring] at h; exact h
  have s2 : ((0,4*m+2,0,2*m+1+n,0) : Q) [fm]⊢* (0,4*m+1,1,2*m+2+n,0) := by
    have h := t_R5 (4*m+1) (2*m+1+n)
    rw [show (4*m+1)+1 = 4*m+2 from by ring, show (2*m+1+n)+1 = 2*m+2+n from by ring] at h
    exact step_stepStar h
  have s3 : ((0,4*m+1,1,2*m+2+n,0) : Q) [fm]⊢* (3,4*m,0,2*m+1+n,0) := by
    have h := t_op2 (4*m) (2*m+1+n)
    rw [show (4*m)+1 = 4*m+1 from by ring, show (2*m+1+n)+1 = 2*m+2+n from by ring] at h
    exact step_stepStar h
  have s4 : ((3,4*m,0,2*m+1+n,0) : Q) [fm]⊢* (3,0,2*m,m+1+n,0) := by
    have h := PHB m 0 0 (m+1+n)
    rw [show 0+4*m = 4*m from by ring, show (m+1+n)+m = 2*m+1+n from by ring,
        show 0+2*m = 2*m from by ring] at h
    exact h
  have s5 : ((3,0,2*m,m+1+n,0) : Q) [fm]⊢* (0,0,2*m,m+n+4,6) := by
    have h := PHR3 3 (2*m) (m+1+n) 0
    rw [show (m+1+n)+3 = m+n+4 from by ring, show 0+2*3 = 6 from by ring] at h
    exact h
  have s6 : ((0,0,2*m,m+n+4,6) : Q) [fm]⊢* (0,0,0,5*m+n+4,10*m+6) := by
    have h := PHC (2*m) 0 (m+n+3) 5
    rw [show 0+2*m = 2*m from by ring, show (m+n+3)+1 = m+n+4 from by ring,
        show (5:ℕ)+1 = 6 from by ring,
        show m+n+4+2*(2*m) = 5*m+n+4 from by ring,
        show (6:ℕ)+5*(2*m) = 10*m+6 from by ring] at h
    exact h
  refine stepStar_stepPlus (stepStar_trans s1 (stepStar_trans s2 (stepStar_trans s3
    (stepStar_trans s4 (stepStar_trans s5 s6))))) ?_
  intro hh; simp only [Prod.mk.injEq] at hh; omega

/-- Even `f = 2m+2`  ⟶  `f' = 5m+6`. -/
theorem macroEven (m n : ℕ) :
    ((0,0,0,2*m+2+n,4*m+4) : Q) [fm]⊢⁺ (0,0,0,5*m+n+7,10*m+12) := by
  have s1 : ((0,0,0,2*m+2+n,4*m+4) : Q) [fm]⊢* (0,4*m+4,0,2*m+2+n,0) := by
    have h := PHA (4*m+4) 0 (2*m+2+n)
    rw [show 0+(4*m+4) = 4*m+4 from by ring] at h; exact h
  have s2 : ((0,4*m+4,0,2*m+2+n,0) : Q) [fm]⊢* (0,4*m+3,1,2*m+3+n,0) := by
    have h := t_R5 (4*m+3) (2*m+2+n)
    rw [show (4*m+3)+1 = 4*m+4 from by ring, show (2*m+2+n)+1 = 2*m+3+n from by ring] at h
    exact step_stepStar h
  have s3 : ((0,4*m+3,1,2*m+3+n,0) : Q) [fm]⊢* (3,4*m+2,0,2*m+2+n,0) := by
    have h := t_op2 (4*m+2) (2*m+2+n)
    rw [show (4*m+2)+1 = 4*m+3 from by ring, show (2*m+2+n)+1 = 2*m+3+n from by ring] at h
    exact step_stepStar h
  have s4 : ((3,4*m+2,0,2*m+2+n,0) : Q) [fm]⊢* (3,2,2*m,m+2+n,0) := by
    have h := PHB m 2 0 (m+2+n)
    rw [show 2+4*m = 4*m+2 from by ring, show (m+2+n)+m = 2*m+2+n from by ring,
        show 0+2*m = 2*m from by ring] at h
    exact h
  have s5 : ((3,2,2*m,m+2+n,0) : Q) [fm]⊢* (0,0,2*m+2,m+3+n,2) := by
    have h := t_evenTail (2*m) (m+2+n)
    rw [show (2*m)+2 = 2*m+2 from by ring, show (m+2+n)+1 = m+3+n from by ring] at h
    exact h
  have s6 : ((0,0,2*m+2,m+3+n,2) : Q) [fm]⊢* (0,0,0,5*m+n+7,10*m+12) := by
    have h := PHC (2*m+2) 0 (m+2+n) 1
    rw [show 0+(2*m+2) = 2*m+2 from by ring, show (m+2+n)+1 = m+3+n from by ring,
        show (1:ℕ)+1 = 2 from by ring,
        show m+3+n+2*(2*m+2) = 5*m+n+7 from by ring,
        show (2:ℕ)+5*(2*m+2) = 10*m+12 from by ring] at h
    exact h
  refine stepStar_stepPlus (stepStar_trans s1 (stepStar_trans s2 (stepStar_trans s3
    (stepStar_trans s4 (stepStar_trans s5 s6))))) ?_
  intro hh; simp only [Prod.mk.injEq] at hh; omega

/-! ## Main theorem -/

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (0,0,0,1,2)) (by execute fm 1)
  apply progress_nonhalt (fm := fm)
    (P := fun q ↦ ∃ n f, q = ((0,0,0,f+n,2*f) : Q) ∧ f ≥ 1)
  · intro q hq
    obtain ⟨n, f, hqe, hf⟩ := hq
    subst hqe
    rcases (by omega : f % 2 = 0 ∨ f % 2 = 1) with h | h
    · obtain ⟨m, rfl⟩ : ∃ m, f = 2*m+2 := ⟨(f-2)/2, by omega⟩
      refine ⟨(0,0,0,(5*m+6)+(n+1),2*(5*m+6)), ⟨n+1, 5*m+6, rfl, by omega⟩, ?_⟩
      have hmac := macroEven m n
      rw [show (2*m+2)+n = 2*m+2+n from by ring, show (2:ℕ)*(2*m+2) = 4*m+4 from by ring,
          show (5*m+6)+(n+1) = 5*m+n+7 from by ring, show (2:ℕ)*(5*m+6) = 10*m+12 from by ring]
      exact hmac
    · obtain ⟨m, rfl⟩ : ∃ m, f = 2*m+1 := ⟨f/2, by omega⟩
      refine ⟨(0,0,0,(5*m+3)+(n+1),2*(5*m+3)), ⟨n+1, 5*m+3, rfl, by omega⟩, ?_⟩
      have hmac := macroOdd m n
      rw [show (2*m+1)+n = 2*m+1+n from by ring, show (2:ℕ)*(2*m+1) = 4*m+2 from by ring,
          show (5*m+3)+(n+1) = 5*m+n+4 from by ring, show (2:ℕ)*(5*m+3) = 10*m+6 from by ring]
      exact hmac
  · exact ⟨0, 1, rfl, by omega⟩

end Sz23_694_unofficial_424
