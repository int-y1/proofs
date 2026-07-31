import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #22: [1/15, 4/3, 9/14, 275/2, 98/55]

Vector representation:
```
 0 -1 -1  0  0
 2 -1  0  0  0
-1  2  0 -1  0
-1  0  2  0  1
 1  0 -1  2 -1
```

This Fractran program doesn't halt.

The orbit settles into canonical states `(a, 0, 0, 0, e)`. Register `a` runs
through values that are never a multiple of `3`, alternating between the classes
`a ≡ 2` and `a ≡ 1 (mod 3)`. From `a = 3m+2` the machine reaches `a = 6m+10`
(class `≡ 1`), and from `a = 3p+1` it reaches `a = 6p+5` (class `≡ 2`), so `a`
grows without bound and the machine never halts.

Author: Claude Opus 4.8
Tokens used: 88722
-/

namespace Sz23_694_unofficial_22

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d+1, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+2, d, e+1⟩
  | ⟨a, b, c+1, d, e+1⟩ => some ⟨a+1, b, c, d+2, e⟩
  | _ => none

/-- Phase A: rule R4 drains register `a` into `c` (doubled) and `e`. -/
theorem phaseA : ∀ n c e, (⟨n, 0, c, 0, e⟩ : Q) [fm]⊢* ⟨0, 0, c + 2*n, 0, e + n⟩ := by
  intro n; induction n with
  | zero => intro c e; simp only [Nat.mul_zero, Nat.add_zero]; finish
  | succ n ih =>
    intro c e
    step fm
    apply stepStar_trans (ih (c+2) (e+1))
    rw [show (c+2)+2*n = c+2*(n+1) from by ring, show (e+1)+n = e+(n+1) from by ring]; finish

/-- One drain round (R5,R3,R1,R1) removes 3 from `c` and 1 from `e`, adding 1 to `d`. -/
theorem roundB (c d e : ℕ) : (⟨0, 0, c+3, d, e+1⟩ : Q) [fm]⊢* ⟨0, 0, c, d+1, e⟩ := by
  step fm; step fm; step fm; step fm; finish

/-- Repeated drain rounds bring `c` and `e` down together while raising `d`. -/
theorem roundB_chain : ∀ m c d e, (⟨0, 0, c+3*m, d, e+m⟩ : Q) [fm]⊢* ⟨0, 0, c, d+m, e⟩ := by
  intro m; induction m with
  | zero => intro c d e; simp only [Nat.mul_zero, Nat.add_zero]; finish
  | succ m ih =>
    intro c d e
    rw [show c+3*(m+1) = (c+3*m)+3 from by ring, show e+(m+1) = (e+m)+1 from by ring]
    apply stepStar_trans (roundB (c+3*m) d (e+m))
    apply stepStar_trans (ih c (d+1) e)
    rw [show (d+1)+m = d+(m+1) from by ring]; finish

/-- Endgame for the `a ≡ 2 (mod 3)` case: `(0,0,1,d,e+1) → (1,0,0,d+2,e)`. -/
theorem endgame1 (d e : ℕ) : (⟨0, 0, 1, d, e+1⟩ : Q) [fm]⊢⁺ ⟨1, 0, 0, d+2, e⟩ := by
  execute fm 1

/-- Endgame for the `a ≡ 1 (mod 3)` case: `(0,0,2,d,e+1) → (2,0,0,d+1,e)`. -/
theorem endgame2 (d e : ℕ) : (⟨0, 0, 2, d, e+1⟩ : Q) [fm]⊢⁺ ⟨2, 0, 0, d+1, e⟩ := by
  execute fm 4

/-- One super-round (R3,R2,R2) adds 3 to `a` and removes 1 from `d`. -/
theorem subround (A D e : ℕ) : (⟨A+1, 0, 0, D+1, e⟩ : Q) [fm]⊢* ⟨A+4, 0, 0, D, e⟩ := by
  step fm; step fm; step fm; finish

/-- Repeated super-rounds drain `d` into `a`. -/
theorem subround_chain : ∀ D A e, (⟨A+1, 0, 0, D, e⟩ : Q) [fm]⊢* ⟨A+1+3*D, 0, 0, 0, e⟩ := by
  intro D; induction D with
  | zero => intro A e; simp only [Nat.mul_zero, Nat.add_zero]; finish
  | succ D ih =>
    intro A e
    apply stepStar_trans (subround A D e)
    rw [show A+4 = (A+3)+1 from by ring]
    apply stepStar_trans (ih (A+3) e)
    rw [show (A+3)+1+3*D = A+1+3*(D+1) from by ring]; finish

/-- Canonical step from `a = 3m+2`: reaches `a = 6m+10` (class `≡ 1`). -/
theorem transM2 (m e : ℕ) : (⟨3*m+2, 0, 0, 0, e⟩ : Q) [fm]⊢⁺ ⟨6*m+10, 0, 0, 0, m+e⟩ := by
  have p1 : (⟨3*m+2, 0, 0, 0, e⟩ : Q) [fm]⊢* ⟨0, 0, 6*m+4, 0, e+(3*m+2)⟩ := by
    have h := phaseA (3*m+2) 0 e
    rwa [show (0:ℕ)+2*(3*m+2) = 6*m+4 from by ring] at h
  have p2 : (⟨0, 0, 6*m+4, 0, e+(3*m+2)⟩ : Q) [fm]⊢* ⟨0, 0, 1, 2*m+1, m+1+e⟩ := by
    have h := roundB_chain (2*m+1) 1 0 (m+1+e)
    rwa [show 1+3*(2*m+1) = 6*m+4 from by ring, show (m+1+e)+(2*m+1) = e+(3*m+2) from by ring,
      show (0:ℕ)+(2*m+1) = 2*m+1 from by ring] at h
  have p3 : (⟨0, 0, 1, 2*m+1, m+1+e⟩ : Q) [fm]⊢⁺ ⟨1, 0, 0, 2*m+3, m+e⟩ := by
    have h := endgame1 (2*m+1) (m+e)
    rwa [show (m+e)+1 = m+1+e from by ring, show (2*m+1)+2 = 2*m+3 from by ring] at h
  have p4 : (⟨1, 0, 0, 2*m+3, m+e⟩ : Q) [fm]⊢* ⟨6*m+10, 0, 0, 0, m+e⟩ := by
    have h := subround_chain (2*m+3) 0 (m+e)
    rwa [show (0:ℕ)+1 = 1 from rfl, show (0:ℕ)+1+3*(2*m+3) = 6*m+10 from by ring] at h
  exact stepStar_stepPlus_stepPlus (stepStar_trans p1 p2) (stepPlus_stepStar_stepPlus p3 p4)

/-- Canonical step from `a = 3p+1`: reaches `a = 6p+5` (class `≡ 2`). -/
theorem transM1 (p e : ℕ) : (⟨3*p+1, 0, 0, 0, e⟩ : Q) [fm]⊢⁺ ⟨6*p+5, 0, 0, 0, p+e⟩ := by
  have p1 : (⟨3*p+1, 0, 0, 0, e⟩ : Q) [fm]⊢* ⟨0, 0, 6*p+2, 0, e+(3*p+1)⟩ := by
    have h := phaseA (3*p+1) 0 e
    rwa [show (0:ℕ)+2*(3*p+1) = 6*p+2 from by ring] at h
  have p2 : (⟨0, 0, 6*p+2, 0, e+(3*p+1)⟩ : Q) [fm]⊢* ⟨0, 0, 2, 2*p, p+1+e⟩ := by
    have h := roundB_chain (2*p) 2 0 (p+1+e)
    rwa [show 2+3*(2*p) = 6*p+2 from by ring, show (p+1+e)+(2*p) = e+(3*p+1) from by ring,
      show (0:ℕ)+(2*p) = 2*p from by ring] at h
  have p3 : (⟨0, 0, 2, 2*p, p+1+e⟩ : Q) [fm]⊢⁺ ⟨2, 0, 0, 2*p+1, p+e⟩ := by
    have h := endgame2 (2*p) (p+e)
    rwa [show (p+e)+1 = p+1+e from by ring, show (2*p)+1 = 2*p+1 from by ring] at h
  have p4 : (⟨2, 0, 0, 2*p+1, p+e⟩ : Q) [fm]⊢* ⟨6*p+5, 0, 0, 0, p+e⟩ := by
    have h := subround_chain (2*p+1) 1 (p+e)
    rwa [show (1:ℕ)+1 = 2 from rfl, show (1:ℕ)+1+3*(2*p+1) = 6*p+5 from by ring] at h
  exact stepStar_stepPlus_stepPlus (stepStar_trans p1 p2) (stepPlus_stepStar_stepPlus p3 p4)

/-- Two canonical steps map the family `a = 3m+2` back to itself with `m ↦ 4m+7`. -/
theorem main_trans (m e : ℕ) :
    (⟨3*m+2, 0, 0, 0, e⟩ : Q) [fm]⊢⁺ ⟨3*(4*m+7)+2, 0, 0, 0, e+(3*m+3)⟩ := by
  have h1 := transM2 m e
  have h2 := transM1 (2*m+3) (m+e)
  rw [show 3*(2*m+3)+1 = 6*m+10 from by ring, show 6*(2*m+3)+5 = 3*(4*m+7)+2 from by ring,
    show (2*m+3)+(m+e) = e+(3*m+3) from by ring] at h2
  exact stepPlus_trans h1 h2

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨5, 0, 0, 0, 0⟩ : Q)) (by execute fm 8)
  apply progress_nonhalt_simple (fm := fm) (A := ℕ × ℕ)
    (fun p ↦ (⟨3*p.1+2, 0, 0, 0, p.2⟩ : Q)) (1, 0)
  intro p
  exact ⟨(4*p.1+7, p.2+(3*p.1+3)), main_trans p.1 p.2⟩

end Sz23_694_unofficial_22
