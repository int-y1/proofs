import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #224: [2/15, 3/14, 275/2, 49/55, 8/7]

Vector representation:
```
 1 -1 -1  0  0
-1  1  0 -1  0
-1  0  2  0  1
 0  0 -1  2 -1
 3  0  0 -1  0
```

This Fractran program doesn't halt.

The orbit settles into canonical states `⟨0, 0, e+g, 0, e⟩` with a small "carry" `g ∈ {1, 3}`
(the machine looks Collatz-like with ratio `3/2` on `c` alone, but becomes a clean base-2
odometer once `g = c - e` is tracked). One canonical step drains `e` into `d` via `R4`
(`c ↦ g`, `d ↦ 2e`), grinds `c = g` against `d` via `R5` and `R2,R1` pairs, drains `d` into
`b` via `R2,R5` cycles governed by the invariant `a + 4b + 3d`, and finally rebuilds `c` and
`e` via `R3,R1,R1` rounds and an `R3` tail. The induced map on `(g, e)` is
`(1,e even) ↦ (1, 3e/2)`, `(1,e odd) ↦ (3, 3(e+1)/2)`, `(3,e even) ↦ (3, 3e/2)`,
`(3,e odd) ↦ (1, 3(e-1)/2)`, so `e` always stays `≥ 2` and every canonical state has a
canonical successor. Hence the machine runs forever.

Author: Claude Opus 4.8
Tokens used: 172394
-/

namespace Sz23_694_unofficial_224

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+1, b, c, d, e⟩
  | ⟨a+1, b, c, d+1, e⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+2, d, e+1⟩
  | ⟨a, b, c+1, d, e+1⟩ => some ⟨a, b, c, d+2, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a+3, b, c, d, e⟩
  | _ => none

/-- Phase A: drain `e` into `d` via `R4` (each round `c -= 1`, `e -= 1`, `d += 2`). -/
theorem LA : ∀ g e d, ((0,0,g+e,d,e):Q) [fm]⊢* (0,0,g,2*e+d,0) := by
  intro g e; induction e with
  | zero => intro d; ring_nf; finish
  | succ e ih =>
    intro d
    rw [show g+(e+1) = (g+e)+1 from by ring]
    step fm
    apply stepStar_trans (ih (d+2)); ring_nf; finish

/-- Drain `d` (a multiple of 4) into `b`: each `R2,R2,R2,R5` cycle consumes 4 from `d`,
adds 3 to `b`, and leaves `a = 3`. -/
theorem LB2a : ∀ k b, ((3,b,0,4*k,0):Q) [fm]⊢* (3, b+3*k, 0,0,0) := by
  intro k; induction k with
  | zero => intro b; ring_nf; finish
  | succ k ih =>
    intro b
    rw [show 4*(k+1) = 4*k+4 from by ring]
    step fm; step fm; step fm; step fm
    apply stepStar_trans (ih (b+3)); ring_nf; finish

/-- Drain `d ≡ 2 (mod 4)` into `b`: ends at `a = 1`. -/
theorem LB2b : ∀ k b, ((3,b,0,4*k+2,0):Q) [fm]⊢* (1, b+3*k+2, 0,0,0) := by
  intro k; induction k with
  | zero => intro b; step fm; step fm; ring_nf; finish
  | succ k ih =>
    intro b
    rw [show 4*(k+1)+2 = 4*k+6 from by ring]
    step fm; step fm; step fm; step fm
    apply stepStar_trans (ih (b+3)); ring_nf; finish

/-- `R3` drain: convert `a` into `c` and `e` (`c += 2a`, `e += a`). -/
theorem LB3drain : ∀ A c e, ((A,0,c,0,e):Q) [fm]⊢* (0,0,c+2*A,0,e+A) := by
  intro A; induction A with
  | zero => intro c e; ring_nf; finish
  | succ A ih =>
    intro c e
    step fm
    apply stepStar_trans (ih (c+2) (e+1)); ring_nf; finish

/-- Rebuild rounds `R3,R1,R1`: each round `a += 1`, `b -= 2`, `e += 1`. -/
theorem LB3round : ∀ k a B e, ((a+1, 2*k+B, 0,0,e):Q) [fm]⊢* (a+k+1, B, 0,0, e+k) := by
  intro k; induction k with
  | zero => intro a B e; ring_nf; finish
  | succ k ih =>
    intro a B e
    rw [show 2*(k+1)+B = (2*k+B)+2 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (a+1) B (e+1)); ring_nf; finish

/-- Odd-leftover tail: from `⟨A+1, 1, 0, 0, e⟩` finish with `R3,R1` then a full `R3` drain. -/
theorem oddTail : ∀ A e, ((A+1, 1, 0,0,e):Q) [fm]⊢* (0,0, 2*(A+1)+1, 0, e+(A+1)+1) := by
  intro A e
  step fm; step fm
  apply stepStar_trans (LB3drain (A+1) 1 (e+1)); ring_nf; finish

/-- The full rebuild tail: `⟨A+1, B, 0, 0, 0⟩ ↦ ⟨0, 0, 2(A+1)+B, 0, (A+1)+B⟩`. -/
theorem LB3 : ∀ a B, ((a+1,B,0,0,0):Q) [fm]⊢* (0,0, 2*(a+1)+B, 0, (a+1)+B) := by
  intro a B
  rcases Nat.even_or_odd' B with ⟨k, rfl | rfl⟩
  · apply stepStar_trans (LB3round k a 0 0)
    apply stepStar_trans (LB3drain (a+k+1) 0 (0+k))
    ring_nf; finish
  · apply stepStar_trans (LB3round k a 1 0)
    apply stepStar_trans (oddTail (a+k) (0+k))
    ring_nf; finish

/-- Macro A: `g = 1`, `e` even. `(0,0,e+1,0,e) ⊢⁺ (0,0,3m+4,0,3m+3)` for `e = 2m+2`. -/
theorem mA (m : ℕ) : ((0,0,1+(2*m+2),0,2*m+2):Q) [fm]⊢⁺ (0,0,3*m+4,0,3*m+3) := by
  apply stepStar_stepPlus_stepPlus (LA 1 (2*m+2) 0)
  rw [show 2*(2*m+2)+0 = 4*m+4 from by ring]
  step fm; step fm; step fm
  apply stepStar_trans (LB2b m 0)
  apply stepStar_trans (LB3 0 (0+3*m+2))
  ring_nf; finish

/-- Macro B: `g = 1`, `e` odd. `e = 2m+3`. -/
theorem mB (m : ℕ) : ((0,0,1+(2*m+3),0,2*m+3):Q) [fm]⊢⁺ (0,0,3*m+9,0,3*m+6) := by
  apply stepStar_stepPlus_stepPlus (LA 1 (2*m+3) 0)
  rw [show 2*(2*m+3)+0 = 4*m+6 from by ring]
  step fm; step fm; step fm
  rw [show (4*m+4:ℕ) = 4*(m+1) from by ring]
  apply stepStar_trans (LB2a (m+1) 0)
  apply stepStar_trans (LB3 2 (0+3*(m+1)))
  ring_nf; finish

/-- Macro C: `g = 3`, `e` even. `e = 2m+2`. -/
theorem mC (m : ℕ) : ((0,0,3+(2*m+2),0,2*m+2):Q) [fm]⊢⁺ (0,0,3*m+6,0,3*m+3) := by
  apply stepStar_stepPlus_stepPlus (LA 3 (2*m+2) 0)
  rw [show 2*(2*m+2)+0 = 4*m+4 from by ring]
  step fm; step fm; step fm; step fm; step fm; step fm; step fm
  apply stepStar_trans (LB2a m 0)
  apply stepStar_trans (LB3 2 (0+3*m))
  ring_nf; finish

/-- Macro D: `g = 3`, `e` odd. `e = 2m+3`. -/
theorem mD (m : ℕ) : ((0,0,3+(2*m+3),0,2*m+3):Q) [fm]⊢⁺ (0,0,3*m+4,0,3*m+3) := by
  apply stepStar_stepPlus_stepPlus (LA 3 (2*m+3) 0)
  rw [show 2*(2*m+3)+0 = 4*m+6 from by ring]
  step fm; step fm; step fm; step fm; step fm; step fm; step fm
  apply stepStar_trans (LB2b m 0)
  apply stepStar_trans (LB3 0 (0+3*m+2))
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
  apply stepStar_not_halts_not_halts (c₂ := (0,0,6,0,3)) (by execute fm 8)
  exact progress_nonhalt P progress ⟨3, by omega, Or.inr rfl⟩
