import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #39: [1/15, 9/77, 2/7, 49/3, 275/2, 7/5]

Vector representation:
```
 0 -1 -1  0  0
 0  2  0 -1 -1
 1  0  0 -1  0
 0 -1  0  2  0
-1  0  2  0  1
 0  0 -1  1  0
```

This Fractran program doesn't halt.

The reachable orbit passes through canonical states `(a, 0, 0, 0, 0)`. From such a
state the machine returns to another canonical state, with `a ↦ a+1` when `a ≡ 1 (mod 3)`
and `a ↦ a+2` when `a ≡ 2 (mod 3)` (a canonical state with `a ≡ 0 (mod 3)` would halt,
but that class is never reached). Starting from `a = 1`, the orbit visits `1, 2, 4, 5, 7, 8, …`,
always avoiding multiples of 3, so it grows without bound and never halts. The canonical
family `a = 3k+1` maps to itself over two canonical steps (`3k+1 ↦ 3k+2 ↦ 3(k+1)+1`).

Author: Claude Opus 4.8
Tokens used: 101956
-/

namespace Sz23_694_unofficial_39

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b, c, d+1, e+1⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a+1, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d+2, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+2, d, e+1⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | _ => none

/-- Phase A: drain `a` into `c` (doubled) and `e` using rule R5. -/
theorem phaseA : ∀ k c e, (⟨k, 0, c, 0, e⟩ : Q) [fm]⊢* ⟨0, 0, c+2*k, 0, e+k⟩ := by
  intro k; induction k with
  | zero => intro c e; exists 0
  | succ k ih =>
    intro c e
    step fm
    apply stepStar_trans (ih (c+2) (e+1))
    rw [show c+2+2*k = c+2*(k+1) from by ring, show e+1+k = e+(k+1) from by ring]; finish

/-- Phase B: each round (R6,R2,R1,R1) removes 3 from `c` and 1 from `e`. -/
theorem drainB : ∀ j C E, (⟨0, 0, C+3*j, 0, E+j⟩ : Q) [fm]⊢* ⟨0, 0, C, 0, E⟩ := by
  intro j; induction j with
  | zero => intro C E; exists 0
  | succ j ih =>
    intro C E
    rw [show C+3*(j+1) = (C+3*j)+3 from by ring, show E+(j+1) = (E+j)+1 from by ring]
    step fm; step fm; step fm; step fm
    exact ih C E

/-- Rebuild: each round (R4,R3,R3) turns one unit of `b` into two units of `a`. -/
theorem rebuild : ∀ B A, (⟨A, B, 0, 0, 0⟩ : Q) [fm]⊢* ⟨A+2*B, 0, 0, 0, 0⟩ := by
  intro B; induction B with
  | zero => intro A; exists 0
  | succ B ih =>
    intro A
    step fm; step fm; step fm
    apply stepStar_trans (ih (A+2))
    rw [show A+2+2*B = A+2*(B+1) from by ring]; finish

/-- Master drain: `(0, B, 0, 2, E)` reaches the canonical state `2B+3E+2`. -/
theorem L1gen : ∀ E B, (⟨0, B, 0, 2, E⟩ : Q) [fm]⊢* ⟨2*B+3*E+2, 0, 0, 0, 0⟩ := by
  intro E
  induction' E using Nat.strongRecOn with E ih
  rcases E with _ | _ | E
  · intro B
    step fm; step fm
    apply stepStar_trans (rebuild B 2)
    rw [show 2*B+3*0+2 = 2+2*B from by ring]; finish
  · intro B
    step fm; step fm
    apply stepStar_trans (rebuild (B+2) 1)
    rw [show 2*B+3*1+2 = 1+2*(B+2) from by ring]; finish
  · intro B
    step fm; step fm; step fm
    apply stepStar_trans (ih E (by omega) (B+3))
    rw [show 2*(B+3)+3*E+2 = 2*B+3*(E+2)+2 from by ring]; finish

/-- One canonical step from an `a ≡ 1 (mod 3)` state: `3k+1 ↦ 3k+2`. -/
theorem trans1 (k : ℕ) : (⟨3*k+1, 0, 0, 0, 0⟩ : Q) [fm]⊢⁺ ⟨3*k+2, 0, 0, 0, 0⟩ := by
  have pA : (⟨3*k+1, 0, 0, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, 6*k+2, 0, 3*k+1⟩ := by
    have h := phaseA (3*k+1) 0 0
    rw [show 0+2*(3*k+1) = 6*k+2 from by ring, show 0+(3*k+1) = 3*k+1 from by ring] at h
    exact h
  have pB : (⟨0, 0, 6*k+2, 0, 3*k+1⟩ : Q) [fm]⊢* ⟨0, 0, 2, 0, k+1⟩ := by
    have h := drainB (2*k) 2 (k+1)
    rw [show 2+3*(2*k) = 6*k+2 from by ring, show (k+1)+2*k = 3*k+1 from by ring] at h
    exact h
  have pT : (⟨0, 0, 2, 0, k+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 2, k⟩ := by
    step fm; step fm; step fm; step fm; finish
  have pL : (⟨0, 0, 0, 2, k⟩ : Q) [fm]⊢* ⟨3*k+2, 0, 0, 0, 0⟩ := by
    have h := L1gen k 0
    rw [show 2*0+3*k+2 = 3*k+2 from by ring] at h
    exact h
  exact stepStar_stepPlus_stepPlus (stepStar_trans pA pB) (stepPlus_stepStar_stepPlus pT pL)

/-- One canonical step from an `a ≡ 2 (mod 3)` state: `3k+2 ↦ 3k+4`. -/
theorem trans2 (k : ℕ) : (⟨3*k+2, 0, 0, 0, 0⟩ : Q) [fm]⊢⁺ ⟨3*k+4, 0, 0, 0, 0⟩ := by
  have pA : (⟨3*k+2, 0, 0, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, 6*k+4, 0, 3*k+2⟩ := by
    have h := phaseA (3*k+2) 0 0
    rw [show 0+2*(3*k+2) = 6*k+4 from by ring, show 0+(3*k+2) = 3*k+2 from by ring] at h
    exact h
  have pB : (⟨0, 0, 6*k+4, 0, 3*k+2⟩ : Q) [fm]⊢* ⟨0, 0, 1, 0, k+1⟩ := by
    have h := drainB (2*k+1) 1 (k+1)
    rw [show 1+3*(2*k+1) = 6*k+4 from by ring, show (k+1)+(2*k+1) = 3*k+2 from by ring] at h
    exact h
  have pT : (⟨0, 0, 1, 0, k+1⟩ : Q) [fm]⊢⁺ ⟨0, 1, 0, 2, k⟩ := by
    step fm; step fm; step fm; finish
  have pL : (⟨0, 1, 0, 2, k⟩ : Q) [fm]⊢* ⟨3*k+4, 0, 0, 0, 0⟩ := by
    have h := L1gen k 1
    rw [show 2*1+3*k+2 = 3*k+4 from by ring] at h
    exact h
  exact stepStar_stepPlus_stepPlus (stepStar_trans pA pB) (stepPlus_stepStar_stepPlus pT pL)

/-- Two canonical steps map the family `a = 3k+1` to itself. -/
theorem main_trans (k : ℕ) :
    (⟨3*k+1, 0, 0, 0, 0⟩ : Q) [fm]⊢⁺ ⟨3*(k+1)+1, 0, 0, 0, 0⟩ := by
  have h := stepPlus_trans (trans1 k) (trans2 k)
  rw [show 3*(k+1)+1 = 3*k+4 from by ring]
  exact h

theorem nonhalt : ¬halts fm c₀ := by
  apply progress_nonhalt_simple (fm := fm) (A := ℕ)
    (fun k ↦ (⟨3*k+1, 0, 0, 0, 0⟩ : Q)) 0
  intro k
  exact ⟨k+1, main_trans k⟩

end Sz23_694_unofficial_39
