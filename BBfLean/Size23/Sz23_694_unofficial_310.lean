import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #310: [4/15, 1/14, 9/2, 11/3, 245/11, 3/7]

Vector representation:
```
 2 -1 -1  0  0
-1  0  0 -1  0
-1  2  0  0  0
 0 -1  0  0  1
 0  0  1  2 -1
 0  1  0 -1  0
```

This Fractran program doesn't halt.

The orbit settles into canonical "peak" states `(0, 0, 0, 0, E)`. From a peak, rule R5
drains `e` into `(c, d) = (E, 2E)`; a chain of `R6,R1,R2,R2` rounds drains `(c, d)`
together (each round removes `1` from `c` and `3` from `d`); a short residue-specific
entry converts the last of `d` into register `a`; and a final endgame converts
`(a, 0, c, 0, 0)` (with `a ≥ 1`) back into `e`. In that endgame `R3,R1,R1` rounds
turn each pair of `c` into `+3` of `a` (preserving `2a+3c`), and once `c ∈ {0,1}` the
survivors drain to `e` via `R3` (each `a` yields `+2`, through `b`) and `R4`
(each residual `b` yields `+1`), landing on the peak `E = 2a+3c`. This machine differs
from #307 only in the R3/R4 fraction order, which flips the priority of `a→b+2` over
`b→e+1`, changing the endgame path but not the net map. Net, `E` runs through the
non-multiples of 3, `2, 4, 5, 7, 8, 10, 11, ...`: from `E = 3k+1` the machine reaches
`E = 3k+2`, and from `E = 3k+2` it reaches `E = 3(k+1)+1`, so `E` grows without bound.

Author: Claude
Tokens used: 66651
-/

namespace Sz23_694_unofficial_310

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d+1, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+1, d+2, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+1, c, d, e⟩
  | _ => none

/-- Drain register `a` into `b` via R3 (each `a` yields `+2` to `b`). -/
theorem drainA : ∀ n b e, (⟨n, b, 0, 0, e⟩ : Q) [fm]⊢* ⟨0, b + 2*n, 0, 0, e⟩ := by
  intro n; induction n with
  | zero => intro b e; simp only [Nat.mul_zero, Nat.add_zero]; finish
  | succ n ih =>
    intro b e
    step fm
    apply stepStar_trans (ih (b+2) e)
    rw [show (b+2)+2*n = b+2*(n+1) from by ring]; finish

/-- Drain register `b` into `e` via R4 (each `b` yields `+1` to `e`). -/
theorem drainB : ∀ b e, (⟨0, b, 0, 0, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, 0, e + b⟩ := by
  intro b; induction b with
  | zero => intro e; simp only [Nat.add_zero]; finish
  | succ b ih =>
    intro e
    step fm
    apply stepStar_trans (ih (e+1))
    rw [show (e+1)+b = e+(b+1) from by ring]; finish

/-- Combined: `(n, b, 0, 0, e)` drains to peak `e + b + 2n`. -/
theorem phaseAB : ∀ n b e, (⟨n, b, 0, 0, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, 0, e + b + 2*n⟩ := by
  intro n b e
  apply stepStar_trans (drainA n b e)
  have h := drainB (b + 2*n) e
  rw [show e+(b+2*n) = e+b+2*n from by ring] at h
  exact h

/-- Phase B: rule R5 drains `e` into `c` (by `1`) and `d` (by `2`). -/
theorem phaseB : ∀ e c d, (⟨0, 0, c, d, e⟩ : Q) [fm]⊢* ⟨0, 0, c + e, d + 2*e, 0⟩ := by
  intro e; induction e with
  | zero => intro c d; simp only [Nat.add_zero, Nat.mul_zero]; finish
  | succ e ih =>
    intro c d
    step fm
    apply stepStar_trans (ih (c+1) (d+2))
    rw [show (c+1)+e = c+(e+1) from by ring, show (d+2)+2*e = d+2*(e+1) from by ring]; finish

/-- One drain round `R6,R1,R2,R2` removes `1` from `c` and `3` from `d`. -/
theorem uniformDrain : ∀ n c d, (⟨0, 0, c + n, d + 3*n, 0⟩ : Q) [fm]⊢* ⟨0, 0, c, d, 0⟩ := by
  intro n; induction n with
  | zero => intro c d; simp only [Nat.add_zero, Nat.mul_zero]; finish
  | succ n ih =>
    intro c d
    rw [show c+(n+1) = (c+n)+1 from by ring, show d+3*(n+1) = (d+3*n)+3 from by ring]
    step fm; step fm; step fm; step fm
    exact ih c d

/-- Entry (from `d = 2`) converts the last of `d` into `a`. -/
theorem entry1 : ∀ c, (⟨0, 0, c + 1, 2, 0⟩ : Q) [fm]⊢⁺ ⟨1, 0, c, 0, 0⟩ := by
  intro c; execute fm 3

/-- Entry (from `d = 1`) converts the last of `d` into `a`. -/
theorem entry2 : ∀ c, (⟨0, 0, c + 1, 1, 0⟩ : Q) [fm]⊢⁺ ⟨2, 0, c, 0, 0⟩ := by
  intro c; execute fm 2

/-- Endgame: `R3,R1,R1` rounds turn `2` of `c` into `+3` of `a`, then drain to `e`;
net `e = 2a+2+3c`. -/
theorem cdrain : ∀ c a, (⟨a + 1, 0, c, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, 0, 0, 2*a + 2 + 3*c⟩ := by
  intro c
  induction' c using Nat.strongRecOn with c ih
  intro a
  match c with
  | 0 =>
    have h := phaseAB (a+1) 0 0
    rw [show (0:ℕ)+0+2*(a+1) = 2*a+2+3*0 from by ring] at h
    exact h
  | 1 =>
    step fm; step fm
    have h := phaseAB (a+2) 1 0
    rw [show (0:ℕ)+1+2*(a+2) = 2*a+2+3*1 from by ring] at h
    exact h
  | (n+2) =>
    step fm; step fm; step fm
    rw [show (2*a+2+3*(n+2) : ℕ) = 2*(a+3)+2+3*n from by ring]
    exact ih n (by omega) (a+3)

/-- Canonical step from `E = 3k+1` to `E = 3k+2`. -/
theorem transA (k : ℕ) : (⟨0, 0, 0, 0, 3*k+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 0, 3*k+2⟩ := by
  have p1 : (⟨0, 0, 0, 0, 3*k+1⟩ : Q) [fm]⊢* ⟨0, 0, 3*k+1, 6*k+2, 0⟩ := by
    have h := phaseB (3*k+1) 0 0
    rw [show (0:ℕ)+(3*k+1) = 3*k+1 from by ring, show (0:ℕ)+2*(3*k+1) = 6*k+2 from by ring] at h
    exact h
  have p2 : (⟨0, 0, 3*k+1, 6*k+2, 0⟩ : Q) [fm]⊢* ⟨0, 0, k+1, 2, 0⟩ := by
    have h := uniformDrain (2*k) (k+1) 2
    rw [show (k+1)+2*k = 3*k+1 from by ring, show 2+3*(2*k) = 6*k+2 from by ring] at h
    exact h
  have p3 : (⟨0, 0, k+1, 2, 0⟩ : Q) [fm]⊢⁺ ⟨1, 0, k, 0, 0⟩ := entry1 k
  have p4 : (⟨1, 0, k, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, 0, 0, 3*k+2⟩ := by
    have h := cdrain k 0
    rw [show 2*0+2+3*k = 3*k+2 from by ring] at h
    exact h
  exact stepStar_stepPlus_stepPlus (stepStar_trans p1 p2) (stepPlus_stepStar_stepPlus p3 p4)

/-- Canonical step from `E = 3k+2` to `E = 3k+4`. -/
theorem transB (k : ℕ) : (⟨0, 0, 0, 0, 3*k+2⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 0, 3*k+4⟩ := by
  have p1 : (⟨0, 0, 0, 0, 3*k+2⟩ : Q) [fm]⊢* ⟨0, 0, 3*k+2, 6*k+4, 0⟩ := by
    have h := phaseB (3*k+2) 0 0
    rw [show (0:ℕ)+(3*k+2) = 3*k+2 from by ring, show (0:ℕ)+2*(3*k+2) = 6*k+4 from by ring] at h
    exact h
  have p2 : (⟨0, 0, 3*k+2, 6*k+4, 0⟩ : Q) [fm]⊢* ⟨0, 0, k+1, 1, 0⟩ := by
    have h := uniformDrain (2*k+1) (k+1) 1
    rw [show (k+1)+(2*k+1) = 3*k+2 from by ring, show 1+3*(2*k+1) = 6*k+4 from by ring] at h
    exact h
  have p3 : (⟨0, 0, k+1, 1, 0⟩ : Q) [fm]⊢⁺ ⟨2, 0, k, 0, 0⟩ := entry2 k
  have p4 : (⟨2, 0, k, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, 0, 0, 3*k+4⟩ := by
    have h := cdrain k 1
    rw [show 2*1+2+3*k = 3*k+4 from by ring] at h
    exact h
  exact stepStar_stepPlus_stepPlus (stepStar_trans p1 p2) (stepPlus_stepStar_stepPlus p3 p4)

/-- Two canonical steps map `E = 3k+2` to `E = 3(k+1)+2`. -/
theorem main_trans (k : ℕ) :
    (⟨0, 0, 0, 0, 3*k+2⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 0, 3*(k+1)+2⟩ := by
  have hA : (⟨0, 0, 0, 0, 3*(k+1)+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 0, 3*(k+1)+2⟩ := transA (k+1)
  rw [show 3*(k+1)+1 = 3*k+4 from by ring] at hA
  exact stepPlus_trans (transB k) hA

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨0, 0, 0, 0, 2⟩ : Q)) (by execute fm 3)
  apply progress_nonhalt_simple (fm := fm) (A := ℕ)
    (fun k ↦ (⟨0, 0, 0, 0, 3*k+2⟩ : Q)) 0
  intro k
  exact ⟨k+1, main_trans k⟩

end Sz23_694_unofficial_310
