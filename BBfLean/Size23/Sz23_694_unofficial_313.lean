import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #313: [4/15, 1/14, 9/2, 539/3, 75/77]

Vector representation:
```
 2 -1 -1  0  0
-1  0  0 -1  0
-1  2  0  0  0
 0 -1  0  2  1
 0  1  2 -1 -1
```

This Fractran program doesn't halt.

The orbit settles into canonical states `(0, B, 0, 0, E)`. Register `B` runs through
values that are never a multiple of `3`, alternating between the classes `B ≡ 2` and
`B ≡ 1 (mod 3)`. From `B = 3m+2` the machine dumps `B` into `d, e` (rule R4), grinds
`d, e` down into `c` (rounds R5,R1,R2,R2), converts `c` into `a` (super-rounds R1,R1,R3
preserving `2a+b+3c`), and finally drains `a` back into `b` (rule R3), reaching
`B = 6m+10` (class `≡ 1`); symmetrically `B = 3p+1` reaches `B = 6p+5` (class `≡ 2`).
Thus `B` grows without bound and the machine never halts.

Author: Claude
Tokens used: 87530
-/

namespace Sz23_694_unofficial_313

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d+1, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d+2, e+1⟩
  | ⟨a, b, c, d+1, e+1⟩ => some ⟨a, b+1, c+2, d, e⟩
  | _ => none

/-- Phase A: rule R4 dumps register `b` into `d` (doubled) and `e`. -/
theorem phaseA : ∀ b d e, (⟨0, b, 0, d, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, d + 2*b, e + b⟩ := by
  intro b; induction b with
  | zero => intro d e; simp only [Nat.mul_zero, Nat.add_zero]; finish
  | succ b ih =>
    intro d e
    step fm
    apply stepStar_trans (ih (d+2) (e+1))
    rw [show (d+2)+2*b = d+2*(b+1) from by ring, show (e+1)+b = e+(b+1) from by ring]; finish

/-- One drain round (R5,R1,R2,R2) turns `(d+3, e+1)` into a unit of `c` plus `(d, e)`. -/
theorem roundB (c d e : ℕ) : (⟨0, 0, c, d+3, e+1⟩ : Q) [fm]⊢* ⟨0, 0, c+1, d, e⟩ := by
  step fm; step fm; step fm; step fm; finish

/-- Repeated drain rounds convert `d, e` into `c`. -/
theorem roundB_chain : ∀ k c d e, (⟨0, 0, c, d+3*k, e+k⟩ : Q) [fm]⊢* ⟨0, 0, c+k, d, e⟩ := by
  intro k; induction k with
  | zero => intro c d e; simp only [Nat.mul_zero, Nat.add_zero]; finish
  | succ k ih =>
    intro c d e
    rw [show d+3*(k+1) = (d+3*k)+3 from by ring, show e+(k+1) = (e+k)+1 from by ring]
    apply stepStar_trans (roundB c (d+3*k) (e+k))
    apply stepStar_trans (ih (c+1) d e)
    rw [show (c+1)+k = c+(k+1) from by ring]; finish

/-- One super-round (R1,R1,R3) converts `2` units of `c` into `3` of `a`, preserving `b=2`. -/
theorem superRound (a c e : ℕ) : (⟨a, 2, c+2, 0, e⟩ : Q) [fm]⊢* ⟨a+3, 2, c, 0, e⟩ := by
  step fm; step fm; step fm; finish

/-- Repeated super-rounds drain `c` into `a`. -/
theorem superRound_chain : ∀ k a c e, (⟨a, 2, c+2*k, 0, e⟩ : Q) [fm]⊢* ⟨a+3*k, 2, c, 0, e⟩ := by
  intro k; induction k with
  | zero => intro a c e; simp only [Nat.mul_zero, Nat.add_zero]; finish
  | succ k ih =>
    intro a c e
    rw [show c+2*(k+1) = (c+2*k)+2 from by ring]
    apply stepStar_trans (superRound a (c+2*k) e)
    apply stepStar_trans (ih (a+3) c e)
    rw [show (a+3)+3*k = a+3*(k+1) from by ring]; finish

/-- Final drain: rule R3 empties `a` into `b`. -/
theorem drainA : ∀ a b e, (⟨a, b, 0, 0, e⟩ : Q) [fm]⊢* ⟨0, b + 2*a, 0, 0, e⟩ := by
  intro a; induction a with
  | zero => intro b e; simp only [Nat.mul_zero, Nat.add_zero]; finish
  | succ a ih =>
    intro b e
    step fm
    apply stepStar_trans (ih (b+2) e)
    rw [show (b+2)+2*a = b+2*(a+1) from by ring]; finish

/-- Tail for the `≡ 2` case: last drain round opens up `c` via R5. -/
theorem tailM2a (c e : ℕ) : (⟨0, 0, c, 1, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 1, c+2, 0, e⟩ := by
  execute fm 1

/-- Tail for the `≡ 2` case: R1,R3 rebalance to a super-round configuration. -/
theorem tailM2b (c e : ℕ) : (⟨0, 1, c+1, 0, e⟩ : Q) [fm]⊢* ⟨1, 2, c, 0, e⟩ := by
  step fm; step fm; finish

/-- Tail for the `≡ 1` case: R5,R1,R2,R3 reach a super-round configuration. -/
theorem tailM1 (c e : ℕ) : (⟨0, 0, c, 2, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 2, c+1, 0, e⟩ := by
  execute fm 4

/-- Finishing R1 for the `≡ 1` case. -/
theorem oneR1 (a e : ℕ) : (⟨a, 2, 1, 0, e⟩ : Q) [fm]⊢* ⟨a+2, 1, 0, 0, e⟩ := by
  step fm; finish

/-- Canonical step from `B = 3m+2`: reaches `B = 6m+10` (class `≡ 1`). -/
theorem transM2 (m E : ℕ) : (⟨0, 3*m+2, 0, 0, E⟩ : Q) [fm]⊢⁺ ⟨0, 6*m+10, 0, 0, E+m⟩ := by
  have p1 : (⟨0, 3*m+2, 0, 0, E⟩ : Q) [fm]⊢* ⟨0, 0, 0, 6*m+4, E+3*m+2⟩ := by
    have h := phaseA (3*m+2) 0 E
    rwa [show (0:ℕ)+2*(3*m+2) = 6*m+4 from by ring, show E+(3*m+2) = E+3*m+2 from by ring] at h
  have p2 : (⟨0, 0, 0, 6*m+4, E+3*m+2⟩ : Q) [fm]⊢* ⟨0, 0, 2*m+1, 1, E+m+1⟩ := by
    have h := roundB_chain (2*m+1) 0 1 (E+m+1)
    rwa [show 1+3*(2*m+1) = 6*m+4 from by ring, show (E+m+1)+(2*m+1) = E+3*m+2 from by ring,
      show (0:ℕ)+(2*m+1) = 2*m+1 from by ring] at h
  have p3 : (⟨0, 0, 2*m+1, 1, E+m+1⟩ : Q) [fm]⊢⁺ ⟨0, 1, 2*m+3, 0, E+m⟩ := by
    have h := tailM2a (2*m+1) (E+m)
    rwa [show (E+m)+1 = E+m+1 from by ring, show (2*m+1)+2 = 2*m+3 from by ring] at h
  have p4 : (⟨0, 1, 2*m+3, 0, E+m⟩ : Q) [fm]⊢* ⟨3*m+4, 2, 0, 0, E+m⟩ := by
    have hb := tailM2b (2*m+2) (E+m)
    rw [show (2*m+2)+1 = 2*m+3 from by ring] at hb
    have hs := superRound_chain (m+1) 1 0 (E+m)
    rw [show (0:ℕ)+2*(m+1) = 2*m+2 from by ring, show 1+3*(m+1) = 3*m+4 from by ring] at hs
    exact stepStar_trans hb hs
  have p5 : (⟨3*m+4, 2, 0, 0, E+m⟩ : Q) [fm]⊢* ⟨0, 6*m+10, 0, 0, E+m⟩ := by
    have h := drainA (3*m+4) 2 (E+m)
    rwa [show 2+2*(3*m+4) = 6*m+10 from by ring] at h
  exact stepStar_stepPlus_stepPlus (stepStar_trans p1 p2)
    (stepPlus_stepStar_stepPlus p3 (stepStar_trans p4 p5))

/-- Canonical step from `B = 3p+1`: reaches `B = 6p+5` (class `≡ 2`). -/
theorem transM1 (p E : ℕ) : (⟨0, 3*p+1, 0, 0, E⟩ : Q) [fm]⊢⁺ ⟨0, 6*p+5, 0, 0, E+p⟩ := by
  have p1 : (⟨0, 3*p+1, 0, 0, E⟩ : Q) [fm]⊢* ⟨0, 0, 0, 6*p+2, E+3*p+1⟩ := by
    have h := phaseA (3*p+1) 0 E
    rwa [show (0:ℕ)+2*(3*p+1) = 6*p+2 from by ring, show E+(3*p+1) = E+3*p+1 from by ring] at h
  have p2 : (⟨0, 0, 0, 6*p+2, E+3*p+1⟩ : Q) [fm]⊢* ⟨0, 0, 2*p, 2, E+p+1⟩ := by
    have h := roundB_chain (2*p) 0 2 (E+p+1)
    rwa [show 2+3*(2*p) = 6*p+2 from by ring, show (E+p+1)+(2*p) = E+3*p+1 from by ring,
      show (0:ℕ)+(2*p) = 2*p from by ring] at h
  have p3 : (⟨0, 0, 2*p, 2, E+p+1⟩ : Q) [fm]⊢⁺ ⟨0, 2, 2*p+1, 0, E+p⟩ := by
    have h := tailM1 (2*p) (E+p)
    rwa [show (E+p)+1 = E+p+1 from by ring, show (2*p)+1 = 2*p+1 from by ring] at h
  have p4 : (⟨0, 2, 2*p+1, 0, E+p⟩ : Q) [fm]⊢* ⟨3*p+2, 1, 0, 0, E+p⟩ := by
    have hs := superRound_chain p 0 1 (E+p)
    rw [show 1+2*p = 2*p+1 from by ring, show (0:ℕ)+3*p = 3*p from by ring] at hs
    have hr := oneR1 (3*p) (E+p)
    exact stepStar_trans hs hr
  have p5 : (⟨3*p+2, 1, 0, 0, E+p⟩ : Q) [fm]⊢* ⟨0, 6*p+5, 0, 0, E+p⟩ := by
    have h := drainA (3*p+2) 1 (E+p)
    rwa [show 1+2*(3*p+2) = 6*p+5 from by ring] at h
  exact stepStar_stepPlus_stepPlus (stepStar_trans p1 p2)
    (stepPlus_stepStar_stepPlus p3 (stepStar_trans p4 p5))

/-- Two canonical steps map the family `B = 3m+2` back to itself with `m ↦ 4m+7`. -/
theorem main_trans (m E : ℕ) :
    (⟨0, 3*m+2, 0, 0, E⟩ : Q) [fm]⊢⁺ ⟨0, 3*(4*m+7)+2, 0, 0, E+(3*m+3)⟩ := by
  have h1 := transM2 m E
  have h2 := transM1 (2*m+3) (E+m)
  rw [show 3*(2*m+3)+1 = 6*m+10 from by ring, show 6*(2*m+3)+5 = 3*(4*m+7)+2 from by ring,
    show (E+m)+(2*m+3) = E+(3*m+3) from by ring] at h2
  exact stepPlus_trans h1 h2

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨0, 2, 0, 0, 0⟩ : Q)) (by execute fm 1)
  apply progress_nonhalt_simple (fm := fm) (A := ℕ × ℕ)
    (fun p ↦ (⟨0, 3*p.1+2, 0, 0, p.2⟩ : Q)) (0, 0)
  intro p
  exact ⟨(4*p.1+7, p.2+(3*p.1+3)), main_trans p.1 p.2⟩

end Sz23_694_unofficial_313
