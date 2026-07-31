import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #488: [7/15, 3/14, 275/7, 4/55, 343/2]

Vector representation:
```
 0 -1 -1  1  0
-1  1  0 -1  0
 0  0  2 -1  1
 2  0 -1  0 -1
-1  0  0  3  0
```

This Fractran program doesn't halt.

The orbit settles into canonical states `⟨0, 0, e+g, 0, e⟩` with a small "carry" `g ∈ {1, 3}`
(the induced map on `e` is Collatz-like with ratio `3/2`, but becomes a clean base-2 odometer
once `g = c - e` is tracked). One canonical step drains `e` into `a` via `R4` (`c ↦ g`,
`a ↦ 2e`), grinds `a` against `g` and `d` with `R5`/`R2`/`R1` cycles landing at a state
`⟨0, B, 0, D, 0⟩`, then rebuilds `c` and `e` via `R3,R1,R1` rounds and an `R3` tail so that
`(B, D) ↦ (c, e) = (2D+B, D+B)`. The induced map on `(g, e)` is exactly
`(1,e even) ↦ (1, 3e/2)`, `(1,e odd) ↦ (3, 3(e+1)/2)`, `(3,e even) ↦ (3, 3e/2)`,
`(3,e odd) ↦ (1, 3(e-1)/2)`, so `e` always stays `≥ 2` and every canonical state has a
canonical successor. Hence the machine runs forever.

Author: Claude
Tokens used: 155249
-/

namespace Sz23_694_unofficial_488

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a+1, b, c, d+1, e⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+2, d, e+1⟩
  | ⟨a, b, c+1, d, e+1⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+3, e⟩
  | _ => none

/-- Phase A: drain `e` into `a` via `R4` (each round `c -= 1`, `e -= 1`, `a += 2`). -/
theorem LR4 : ∀ e a c, ((a, 0, c+e, 0, e):Q) [fm]⊢* (a+2*e, 0, c, 0, 0) := by
  intro e; induction e with
  | zero => intro a c; ring_nf; finish
  | succ e ih =>
    intro a c
    rw [show c+(e+1) = (c+e)+1 from by ring]
    step fm
    apply stepStar_trans (ih (a+2) c); ring_nf; finish

/-- Consume the carry `c = k` via `(R2,R1)` pairs (`a -= 1`, `c -= 1` per pair, `d` fixed). -/
theorem Lpair : ∀ k a d, ((a+k, 0, k, d+1, 0):Q) [fm]⊢* (a, 0, 0, d+1, 0) := by
  intro k; induction k with
  | zero => intro a d; ring_nf; finish
  | succ k ih =>
    intro a d
    rw [show a+(k+1) = (a+k)+1 from by ring]
    step fm; step fm
    apply stepStar_trans (ih a d); ring_nf; finish

/-- Drain `a` into `b`: each `R2,R2,R2,R5` cycle consumes 4 from `a`, adds 3 to `b`. -/
theorem Lchunk : ∀ k a b, ((4*k+a, b, 0, 3, 0):Q) [fm]⊢* (a, b+3*k, 0, 3, 0) := by
  intro k; induction k with
  | zero => intro a b; ring_nf; finish
  | succ k ih =>
    intro a b
    rw [show 4*(k+1)+a = (4*k+a)+4 from by ring]
    step fm; step fm; step fm; step fm
    apply stepStar_trans (ih a (b+3)); ring_nf; finish

/-- Pure `R3` tail: `(0,0,c,n,e) ⊢* (0,0,c+2n,0,e+n)`. -/
theorem LR3tail : ∀ n c e, ((0, 0, c, n, e):Q) [fm]⊢* (0, 0, c+2*n, 0, e+n) := by
  intro n; induction n with
  | zero => intro c e; ring_nf; finish
  | succ n ih =>
    intro c e
    step fm
    apply stepStar_trans (ih (c+2) (e+1)); ring_nf; finish

/-- Two `R2` steps draining `a = 2` into `b`, generic over the symbolic `b`. -/
theorem Lr2tail : ∀ B, ((2, B, 0, 3, 0):Q) [fm]⊢* (0, B+2, 0, 1, 0) := by
  intro B
  have h1 : ((2, B, 0, 3, 0):Q) [fm]⊢ (1, B+1, 0, 2, 0) := by
    rcases B with _ | B' <;> rfl
  have h2 : ((1, B+1, 0, 2, 0):Q) [fm]⊢ (0, B+2, 0, 1, 0) := by
    rcases B with _ | B' <;> rfl
  exact stepStar_trans (step_stepStar h1) (step_stepStar h2)

/-- Rebuild rounds `R3,R1,R1`: each round `b -= 2`, `d += 1`, `e += 1`. -/
theorem Lround : ∀ j r d e, ((0, 2*j+r, 0, d+1, e):Q) [fm]⊢* (0, r, 0, (d+1)+j, e+j) := by
  intro j; induction j with
  | zero => intro r d e; ring_nf; finish
  | succ j ih =>
    intro r d e
    rw [show 2*(j+1)+r = (2*j+r)+2 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih r (d+1) (e+1)); ring_nf; finish

/-- Phase C: `⟨0, B, 0, D+1, e⟩ ⊢* ⟨0, 0, 2(D+1)+B, 0, e+(D+1)+B⟩`. -/
theorem LC : ∀ B d e, ((0, B, 0, d+1, e):Q) [fm]⊢* (0, 0, 2*(d+1)+B, 0, e+(d+1)+B) := by
  intro B d e
  rcases Nat.even_or_odd' B with ⟨j, rfl | rfl⟩
  · apply stepStar_trans (Lround j 0 d e)
    apply stepStar_trans (LR3tail ((d+1)+j) 0 (e+j)); ring_nf; finish
  · apply stepStar_trans (Lround j 1 d e)
    rw [show (d+1)+j = (d+j)+1 from by ring]
    step fm; step fm
    apply stepStar_trans (LR3tail ((d+j)+1) 1 ((e+j)+1)); ring_nf; finish

/-- Macro A: `g = 1`, `e` even. `e = 2m+2`. -/
theorem mA (m : ℕ) : ((0,0,1+(2*m+2),0,2*m+2):Q) [fm]⊢⁺ (0,0,3*m+4,0,3*m+3) := by
  apply stepStar_stepPlus_stepPlus (LR4 (2*m+2) 0 1)
  rw [show (0+2*(2*m+2):ℕ) = 4*m+4 from by ring]
  step fm
  apply stepStar_trans (Lpair 1 (4*m+2) 2)
  apply stepStar_trans (Lchunk m 2 0)
  apply stepStar_trans (Lr2tail (0+3*m))
  apply stepStar_trans (LC ((0+3*m)+2) 0 0)
  ring_nf; finish

/-- Macro B: `g = 1`, `e` odd. `e = 2m+3`. -/
theorem mB (m : ℕ) : ((0,0,1+(2*m+3),0,2*m+3):Q) [fm]⊢⁺ (0,0,3*m+9,0,3*m+6) := by
  apply stepStar_stepPlus_stepPlus (LR4 (2*m+3) 0 1)
  rw [show (0+2*(2*m+3):ℕ) = 4*m+6 from by ring]
  step fm
  apply stepStar_trans (Lpair 1 (4*m+4) 2)
  rw [show (4*m+4:ℕ) = 4*(m+1) from by ring]
  apply stepStar_trans (Lchunk (m+1) 0 0)
  apply stepStar_trans (LC (0+3*(m+1)) 2 0)
  ring_nf; finish

/-- Macro C: `g = 3`, `e` even. `e = 2m+2`. -/
theorem mC (m : ℕ) : ((0,0,3+(2*m+2),0,2*m+2):Q) [fm]⊢⁺ (0,0,3*m+6,0,3*m+3) := by
  apply stepStar_stepPlus_stepPlus (LR4 (2*m+2) 0 3)
  rw [show (0+2*(2*m+2):ℕ) = 4*m+4 from by ring]
  step fm
  apply stepStar_trans (Lpair 3 (4*m) 2)
  apply stepStar_trans (Lchunk m 0 0)
  apply stepStar_trans (LC (0+3*m) 2 0)
  ring_nf; finish

/-- Macro D: `g = 3`, `e` odd. `e = 2m+3`. -/
theorem mD (m : ℕ) : ((0,0,3+(2*m+3),0,2*m+3):Q) [fm]⊢⁺ (0,0,3*m+4,0,3*m+3) := by
  apply stepStar_stepPlus_stepPlus (LR4 (2*m+3) 0 3)
  rw [show (0+2*(2*m+3):ℕ) = 4*m+6 from by ring]
  step fm
  apply stepStar_trans (Lpair 3 (4*m+2) 2)
  apply stepStar_trans (Lchunk m 2 0)
  apply stepStar_trans (Lr2tail (0+3*m))
  apply stepStar_trans (LC ((0+3*m)+2) 0 0)
  ring_nf; finish

/-- Canonical family: `⟨0,0,e+1,0,e⟩` (carry 1) or `⟨0,0,e+3,0,e⟩` (carry 3), `e ≥ 2`. -/
def P (q : Q) : Prop := ∃ e, e ≥ 2 ∧ (q = (0,0,e+1,0,e) ∨ q = (0,0,e+3,0,e))

theorem progress : ∀ q, P q → ∃ q', P q' ∧ q [fm]⊢⁺ q' := by
  rintro q ⟨e, he, rfl | rfl⟩
  · rcases Nat.even_or_odd' e with ⟨k, rfl | rfl⟩
    · obtain ⟨m, rfl⟩ : ∃ m, k = m+1 := ⟨k-1, by omega⟩
      refine ⟨(0,0,3*m+4,0,3*m+3), ⟨3*m+3, by omega, Or.inl rfl⟩, ?_⟩
      rw [show ((0,0,2*(m+1)+1,0,2*(m+1)):Q) = (0,0,1+(2*m+2),0,2*m+2) from by
        simp only [Prod.mk.injEq, true_and]; omega]
      exact mA m
    · obtain ⟨m, rfl⟩ : ∃ m, k = m+1 := ⟨k-1, by omega⟩
      refine ⟨(0,0,3*m+9,0,3*m+6), ⟨3*m+6, by omega, Or.inr rfl⟩, ?_⟩
      rw [show ((0,0,(2*(m+1)+1)+1,0,2*(m+1)+1):Q) = (0,0,1+(2*m+3),0,2*m+3) from by
        simp only [Prod.mk.injEq, true_and]; omega]
      exact mB m
  · rcases Nat.even_or_odd' e with ⟨k, rfl | rfl⟩
    · obtain ⟨m, rfl⟩ : ∃ m, k = m+1 := ⟨k-1, by omega⟩
      refine ⟨(0,0,3*m+6,0,3*m+3), ⟨3*m+3, by omega, Or.inr rfl⟩, ?_⟩
      rw [show ((0,0,2*(m+1)+3,0,2*(m+1)):Q) = (0,0,3+(2*m+2),0,2*m+2) from by
        simp only [Prod.mk.injEq, true_and]; omega]
      exact mC m
    · obtain ⟨m, rfl⟩ : ∃ m, k = m+1 := ⟨k-1, by omega⟩
      refine ⟨(0,0,3*m+4,0,3*m+3), ⟨3*m+3, by omega, Or.inl rfl⟩, ?_⟩
      rw [show ((0,0,(2*(m+1)+1)+3,0,2*(m+1)+1):Q) = (0,0,3+(2*m+3),0,2*m+3) from by
        simp only [Prod.mk.injEq, true_and]; omega]
      exact mD m

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (0,0,6,0,3)) (by execute fm 4)
  exact progress_nonhalt P progress ⟨3, by omega, Or.inr rfl⟩
