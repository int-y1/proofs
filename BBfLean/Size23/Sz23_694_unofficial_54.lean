import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #54: [1/270, 7/15, 18/7, 125/2, 3/5]

Vector representation:
```
-1 -3 -1  0
 0 -1 -1  1
 1  2  0 -1
-1  0  3  0
 0  1 -1  0
```

This Fractran program doesn't halt.

The orbit settles into canonical states `(0, 0, C, 0)`. From such a state the
machine first reaches the peak `(C-1, C, 0, 0)`, then drains it down: a cascade
subtracting `(4, 9)` from `(a, b)` per round, followed by a fixed-shape remainder
tail ending at `(a*, 0, 2, 0)`, and finally an `R4`-cascade back to `(0, 0, C', 0)`.
Restricted to the family `C ≡ 2 (mod 3)`, the next value `C'` is determined by
`C mod 9`: `C = 9k+2 ↦ 15k+5`, `C = 9k+5 ↦ 15k+8`, `C = 9k+8 ↦ 15k+11`. In every
case `C' > C` and `C' ≡ 2 (mod 3)`, so the family is closed and `C` grows without
bound; the machine never halts.

Author: Claude Opus 4.8
Tokens used: 125227
-/

namespace Sz23_694_unofficial_54

def Q := ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+3, c+1, d⟩ => some ⟨a, b, c, d⟩
  | ⟨a, b+1, c+1, d⟩ => some ⟨a, b, c, d+1⟩
  | ⟨a, b, c, d+1⟩ => some ⟨a+1, b+2, c, d⟩
  | ⟨a+1, b, c, d⟩ => some ⟨a, b, c+3, d⟩
  | ⟨a, b, c+1, d⟩ => some ⟨a, b+1, c, d⟩
  | _ => none

/-- Opening: `R5, R2, R3` turn `(0,0,c+2,0)` into `(1,2,c,0)`. -/
theorem opening (c : ℕ) : (⟨0,0,c+2,0⟩ : Q) [fm]⊢⁺ ⟨1,2,c,0⟩ := by
  execute fm 3

/-- `R3` drains `d` into `a` and `b`. -/
theorem drainD : ∀ D a b, (⟨a, b, 0, D⟩ : Q) [fm]⊢* ⟨a+D, b+2*D, 0, 0⟩ := by
  intro D; induction D with
  | zero => intro a b; simp only [Nat.add_zero, Nat.mul_zero]; finish
  | succ D ih =>
    intro a b
    step fm
    apply stepStar_trans (ih (a+1) (b+2))
    rw [show (a+1)+D = a+(D+1) from by ring, show (b+2)+2*D = b+2*(D+1) from by ring]; finish

/-- Chain of `R2,R2,R3` rounds followed by the `d`-drain reaches the peak. -/
theorem peak : ∀ c d, (⟨d+1, 2, c, d⟩ : Q) [fm]⊢* ⟨2*d+c+1, 2*d+c+2, 0, 0⟩ := by
  intro c
  induction c using Nat.strongRecOn with
  | _ c ih =>
  intro d
  match c with
  | 0 =>
    have h := drainD d (d+1) 2
    rw [show (d+1)+d = 2*d+0+1 from by ring, show 2+2*d = 2*d+0+2 from by ring] at h
    exact h
  | 1 =>
    step fm; step fm
    have h := drainD d (d+2) 3
    apply stepStar_trans h
    rw [show (d+2)+d = 2*d+1+1 from by ring, show 3+2*d = 2*d+1+2 from by ring]; finish
  | k+2 =>
    step fm; step fm; step fm
    have h := ih k (by omega) (d+1)
    apply stepStar_trans h
    rw [show 2*(d+1)+k+1 = 2*d+(k+2)+1 from by ring, show 2*(d+1)+k+2 = 2*d+(k+2)+2 from by ring]
    finish

/-- One cascade round `R4,R1,R1,R1` subtracts `(4, 9)` from `(a, b)`. -/
theorem cascade_unit (x y : ℕ) : (⟨x+4, y+9, 0, 0⟩ : Q) [fm]⊢* ⟨x, y, 0, 0⟩ := by
  step fm; step fm; step fm; step fm; finish

/-- `k` cascade rounds subtract `(4k, 9k)` from `(a, b)`. -/
theorem cascade : ∀ k x y, (⟨x+4*k, y+9*k, 0, 0⟩ : Q) [fm]⊢* ⟨x, y, 0, 0⟩ := by
  intro k; induction k with
  | zero => intro x y; simp only [Nat.mul_zero, Nat.add_zero]; finish
  | succ k ih =>
    intro x y
    rw [show x+4*(k+1) = (x+4*k)+4 from by ring, show y+9*(k+1) = (y+9*k)+9 from by ring]
    apply stepStar_trans (cascade_unit (x+4*k) (y+9*k))
    exact ih x y

/-- Final `R4`-cascade: `(n,0,c,0)` reaches the canonical `(0,0,c+3n,0)`. -/
theorem finalcasc : ∀ n c, (⟨n, 0, c, 0⟩ : Q) [fm]⊢* ⟨0, 0, c+3*n, 0⟩ := by
  intro n; induction n with
  | zero => intro c; simp only [Nat.mul_zero, Nat.add_zero]; finish
  | succ n ih =>
    intro c
    step fm
    apply stepStar_trans (ih (c+3))
    rw [show (c+3)+3*n = c+3*(n+1) from by ring]; finish

/-- Remainder tail for `C ≡ 2 (mod 9)`: leftover `b = 2` is processed into `c = 2`. -/
theorem rem2 (a : ℕ) : (⟨a+1, 2, 0, 0⟩ : Q) [fm]⊢* ⟨a+1, 0, 2, 0⟩ := by
  execute fm 21

/-- Remainder tail for `C ≡ 5 (mod 9)`: leftover `b = 5` is processed into `c = 2`. -/
theorem rem5 (a : ℕ) : (⟨a+4, 5, 0, 0⟩ : Q) [fm]⊢* ⟨a+2, 0, 2, 0⟩ := by
  execute fm 14

/-- Remainder tail for `C ≡ 8 (mod 9)`: leftover `b = 8` is processed into `c = 2`. -/
theorem rem8 (a : ℕ) : (⟨a+7, 8, 0, 0⟩ : Q) [fm]⊢* ⟨a+3, 0, 2, 0⟩ := by
  execute fm 7

/-- Macro-transition for `C = 9k+2`: `(0,0,9k+2,0) ⊢⁺ (0,0,15k+5,0)`. -/
theorem transR2 (k : ℕ) : (⟨0,0,9*k+2,0⟩ : Q) [fm]⊢⁺ ⟨0,0,15*k+5,0⟩ := by
  have hop := opening (9*k)
  have hpk := peak (9*k) 0
  rw [show 2*0+9*k+1 = (5*k+1)+4*k from by ring, show 2*0+9*k+2 = 2+9*k from by ring] at hpk
  have hc := cascade k (5*k+1) 2
  have hr := rem2 (5*k)
  have hf := finalcasc (5*k+1) 2
  rw [show 2+3*(5*k+1) = 15*k+5 from by ring] at hf
  exact stepPlus_stepStar_stepPlus hop (stepStar_trans hpk (stepStar_trans hc (stepStar_trans hr hf)))

/-- Macro-transition for `C = 9k+5`: `(0,0,9k+5,0) ⊢⁺ (0,0,15k+8,0)`. -/
theorem transR5 (k : ℕ) : (⟨0,0,9*k+5,0⟩ : Q) [fm]⊢⁺ ⟨0,0,15*k+8,0⟩ := by
  have hop := opening (9*k+3)
  rw [show (9*k+3)+2 = 9*k+5 from by ring] at hop
  have hpk := peak (9*k+3) 0
  rw [show 2*0+(9*k+3)+1 = (5*k+4)+4*k from by ring, show 2*0+(9*k+3)+2 = 5+9*k from by ring] at hpk
  have hc := cascade k (5*k+4) 5
  have hr := rem5 (5*k)
  have hf := finalcasc (5*k+2) 2
  rw [show 2+3*(5*k+2) = 15*k+8 from by ring] at hf
  exact stepPlus_stepStar_stepPlus hop (stepStar_trans hpk (stepStar_trans hc (stepStar_trans hr hf)))

/-- Macro-transition for `C = 9k+8`: `(0,0,9k+8,0) ⊢⁺ (0,0,15k+11,0)`. -/
theorem transR8 (k : ℕ) : (⟨0,0,9*k+8,0⟩ : Q) [fm]⊢⁺ ⟨0,0,15*k+11,0⟩ := by
  have hop := opening (9*k+6)
  rw [show (9*k+6)+2 = 9*k+8 from by ring] at hop
  have hpk := peak (9*k+6) 0
  rw [show 2*0+(9*k+6)+1 = (5*k+7)+4*k from by ring, show 2*0+(9*k+6)+2 = 8+9*k from by ring] at hpk
  have hc := cascade k (5*k+7) 8
  have hr := rem8 (5*k)
  have hf := finalcasc (5*k+3) 2
  rw [show 2+3*(5*k+3) = 15*k+11 from by ring] at hf
  exact stepPlus_stepStar_stepPlus hop (stepStar_trans hpk (stepStar_trans hc (stepStar_trans hr hf)))

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨0,0,2,0⟩ : Q)) (by execute fm 8)
  apply progress_nonhalt_simple (fm := fm) (A := ℕ)
    (fun m ↦ (⟨0,0,3*m+2,0⟩ : Q)) 0
  intro m
  obtain ⟨k, rfl | rfl | rfl⟩ : ∃ k, m = 3 * k ∨ m = 3 * k + 1 ∨ m = 3 * k + 2 :=
    ⟨m / 3, by omega⟩
  · refine ⟨5*k+1, ?_⟩
    rw [show 3*(3*k)+2 = 9*k+2 from by ring, show 3*(5*k+1)+2 = 15*k+5 from by ring]
    exact transR2 k
  · refine ⟨5*k+2, ?_⟩
    rw [show 3*(3*k+1)+2 = 9*k+5 from by ring, show 3*(5*k+2)+2 = 15*k+8 from by ring]
    exact transR5 k
  · refine ⟨5*k+3, ?_⟩
    rw [show 3*(3*k+2)+2 = 9*k+8 from by ring, show 3*(5*k+3)+2 = 15*k+11 from by ring]
    exact transR8 k

end Sz23_694_unofficial_54
