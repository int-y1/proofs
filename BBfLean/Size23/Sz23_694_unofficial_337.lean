import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #337: [4/15, 7/3, 1/22, 9/2, 605/7, 3/11]

Vector representation:
```
 2 -1 -1  0  0
 0 -1  0  1  0
-1  0  0  0 -1
-1  2  0  0  0
 0  0  1 -1  2
 0  1  0  0 -1
```

This Fractran program doesn't halt.

The orbit settles into canonical "peak" states `(0, 0, 0, D, 0)`. From a peak, rule
R5 drains `D` into `(c, e) = (D, 2D)`; a chain of `R6,R1,R3,R3` rounds drains `(c, e)`
together (each round removes `1` from `c` and `3` from `e`); a short residue-specific
entry converts the last of `e` into register `a`; then a chain of `R4,R1,R1` rounds
converts `c` into `a` (each round `+3` to `a`, `-2` to `c`), and finally `R4,R2,R2`
rounds convert `a` back into `d` (each `a` yields `+2` to `d`) — the conserved quantity
`2a + 3c` of the drain becomes the new `D`. Net, `D` runs through the non-multiples of
3, `2, 4, 5, 7, 8, 10, 11, ...`: from `D = 3k+1` the machine reaches `D = 3k+2`, and
from `D = 3k+2` it reaches `D = 3(k+1)+1`, so `D` grows without bound.

Author: Claude
Tokens used: 94188
-/

namespace Sz23_694_unofficial_337

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e+1⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+1, d, e+2⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b+1, c, d, e⟩
  | _ => none

/-- Phase A: `R4,R2,R2` rounds convert register `a` into `d` (each `a` yields `+2`). -/
theorem phaseA : ∀ n d, (⟨n, 0, 0, d, 0⟩ : Q) [fm]⊢* ⟨0, 0, 0, d + 2*n, 0⟩ := by
  intro n; induction n with
  | zero => intro d; simp only [Nat.mul_zero, Nat.add_zero]; finish
  | succ n ih =>
    intro d
    step fm; step fm; step fm
    apply stepStar_trans (ih (d+2))
    rw [show (d+2)+2*n = d+2*(n+1) from by ring]; finish

/-- Phase B: rule R5 drains `d` into `c` (by `1`) and `e` (by `2`). -/
theorem phaseB : ∀ d c e, (⟨0, 0, c, d, e⟩ : Q) [fm]⊢* ⟨0, 0, c + d, 0, e + 2*d⟩ := by
  intro d; induction d with
  | zero => intro c e; simp only [Nat.add_zero, Nat.mul_zero]; finish
  | succ d ih =>
    intro c e
    step fm
    apply stepStar_trans (ih (c+1) (e+2))
    rw [show (c+1)+d = c+(d+1) from by ring, show (e+2)+2*d = e+2*(d+1) from by ring]; finish

/-- One drain round `R6,R1,R3,R3` removes `1` from `c` and `3` from `e`. -/
theorem uniformDrain : ∀ n c e, (⟨0, 0, c + n, 0, e + 3*n⟩ : Q) [fm]⊢* ⟨0, 0, c, 0, e⟩ := by
  intro n; induction n with
  | zero => intro c e; simp only [Nat.add_zero, Nat.mul_zero]; finish
  | succ n ih =>
    intro c e
    rw [show c+(n+1) = (c+n)+1 from by ring, show e+3*(n+1) = (e+3*n)+3 from by ring]
    step fm; step fm; step fm; step fm
    exact ih c e

/-- Entry (from `e = 2`) converts the last of `e` into `a`. -/
theorem entryA : ∀ c, (⟨0, 0, c + 1, 0, 2⟩ : Q) [fm]⊢⁺ ⟨1, 0, c, 0, 0⟩ := by
  intro c; execute fm 3

/-- Entry (from `e = 1`) converts the last of `e` into `a`. -/
theorem entryB : ∀ c, (⟨0, 0, c + 1, 0, 1⟩ : Q) [fm]⊢⁺ ⟨2, 0, c, 0, 0⟩ := by
  intro c; execute fm 2

/-- The `R4,R1,R1` drain of `c` into `a`, then `R4,R2,R2` back into `d`: net `d = 2a+2+3c`. -/
theorem cdrain : ∀ c a, (⟨a + 1, 0, c, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, 0, 2*a + 2 + 3*c, 0⟩ := by
  intro c
  induction' c using Nat.strongRecOn with c ih
  intro a
  match c with
  | 0 =>
    have h := phaseA (a+1) 0
    rw [show (0:ℕ)+2*(a+1) = 2*a+2+3*0 from by ring] at h
    exact h
  | 1 =>
    step fm; step fm; step fm
    have h := phaseA (a+2) 1
    rw [show (1:ℕ)+2*(a+2) = 2*a+2+3*1 from by ring] at h
    exact h
  | (n+2) =>
    step fm; step fm; step fm
    rw [show (2*a+2+3*(n+2) : ℕ) = 2*(a+3)+2+3*n from by ring]
    exact ih n (by omega) (a+3)

/-- Canonical step from `D = 3k+1` to `D = 3k+2`. -/
theorem transA (k : ℕ) : (⟨0, 0, 0, 3*k+1, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 3*k+2, 0⟩ := by
  have p1 : (⟨0, 0, 0, 3*k+1, 0⟩ : Q) [fm]⊢* ⟨0, 0, 3*k+1, 0, 6*k+2⟩ := by
    have h := phaseB (3*k+1) 0 0
    rw [show (0:ℕ)+(3*k+1) = 3*k+1 from by ring, show (0:ℕ)+2*(3*k+1) = 6*k+2 from by ring] at h
    exact h
  have p2 : (⟨0, 0, 3*k+1, 0, 6*k+2⟩ : Q) [fm]⊢* ⟨0, 0, k+1, 0, 2⟩ := by
    have h := uniformDrain (2*k) (k+1) 2
    rw [show (k+1)+2*k = 3*k+1 from by ring, show 2+3*(2*k) = 6*k+2 from by ring] at h
    exact h
  have p3 : (⟨0, 0, k+1, 0, 2⟩ : Q) [fm]⊢⁺ ⟨1, 0, k, 0, 0⟩ := entryA k
  have p4 : (⟨1, 0, k, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, 0, 3*k+2, 0⟩ := by
    have h := cdrain k 0
    rw [show 2*0+2+3*k = 3*k+2 from by ring] at h
    exact h
  exact stepStar_stepPlus_stepPlus (stepStar_trans p1 p2) (stepPlus_stepStar_stepPlus p3 p4)

/-- Canonical step from `D = 3k+2` to `D = 3k+4`. -/
theorem transB (k : ℕ) : (⟨0, 0, 0, 3*k+2, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 3*k+4, 0⟩ := by
  have p1 : (⟨0, 0, 0, 3*k+2, 0⟩ : Q) [fm]⊢* ⟨0, 0, 3*k+2, 0, 6*k+4⟩ := by
    have h := phaseB (3*k+2) 0 0
    rw [show (0:ℕ)+(3*k+2) = 3*k+2 from by ring, show (0:ℕ)+2*(3*k+2) = 6*k+4 from by ring] at h
    exact h
  have p2 : (⟨0, 0, 3*k+2, 0, 6*k+4⟩ : Q) [fm]⊢* ⟨0, 0, k+1, 0, 1⟩ := by
    have h := uniformDrain (2*k+1) (k+1) 1
    rw [show (k+1)+(2*k+1) = 3*k+2 from by ring, show 1+3*(2*k+1) = 6*k+4 from by ring] at h
    exact h
  have p3 : (⟨0, 0, k+1, 0, 1⟩ : Q) [fm]⊢⁺ ⟨2, 0, k, 0, 0⟩ := entryB k
  have p4 : (⟨2, 0, k, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, 0, 3*k+4, 0⟩ := by
    have h := cdrain k 1
    rw [show 2*1+2+3*k = 3*k+4 from by ring] at h
    exact h
  exact stepStar_stepPlus_stepPlus (stepStar_trans p1 p2) (stepPlus_stepStar_stepPlus p3 p4)

/-- Two canonical steps map `D = 3k+2` to `D = 3(k+1)+2`. -/
theorem main_trans (k : ℕ) :
    (⟨0, 0, 0, 3*k+2, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 3*(k+1)+2, 0⟩ := by
  have hA : (⟨0, 0, 0, 3*(k+1)+1, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 3*(k+1)+2, 0⟩ := transA (k+1)
  rw [show 3*(k+1)+1 = 3*k+4 from by ring] at hA
  exact stepPlus_trans (transB k) hA

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨0, 0, 0, 2, 0⟩ : Q)) (by execute fm 3)
  apply progress_nonhalt_simple (fm := fm) (A := ℕ)
    (fun k ↦ (⟨0, 0, 0, 3*k+2, 0⟩ : Q)) 0
  intro k
  exact ⟨k+1, main_trans k⟩

end Sz23_694_unofficial_337
