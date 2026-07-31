import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #374: [5/6, 2/35, 539/2, 9/77, 8/3]

Vector representation:
```
-1 -1  1  0  0
 1  0 -1 -1  0
-1  0  0  2  1
 0  2  0 -1 -1
 3 -1  0  0  0
```

This Fractran program doesn't halt.

The orbit settles into canonical states `⟨0, 0, 0, e+g, e⟩` with a small "carry" `g ∈ {1, 3}`
(the induced map looks Collatz-like with ratio `3/2` on `e` alone, but becomes a clean base-2
odometer once `g = d - e` is tracked). One canonical step drains `e` into `b` via `R4`
(`d ↦ g`, `b ↦ 2e`), grinds the small `d = g` against `b` while pumping `b` into `c` via
`R5,R1,R1,R1` blocks and `R2` cycles, and finally rebuilds `d` and `e` via `R3,R2,R2` rounds
plus an `R3` tail. The induced map on `(g, e)` is
`(1,e even) ↦ (1, 3e/2)`, `(1,e odd) ↦ (3, 3(e+1)/2)`, `(3,e even) ↦ (3, 3e/2)`,
`(3,e odd) ↦ (1, 3(e-1)/2)`, so `e` always stays `≥ 2` and every canonical state has a
canonical successor. Hence the machine runs forever.

Author: Claude
Tokens used: 152798
-/

namespace Sz23_694_unofficial_374

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a+1, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+2, e+1⟩
  | ⟨a, b, c, d+1, e+1⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+3, b, c, d, e⟩
  | _ => none

/-- Phase A: drain `e` into `b` via `R4` (each round `d -= 1`, `e -= 1`, `b += 2`). -/
theorem L_R4 : ∀ e b g, ((0,b,0,e+g,e):Q) [fm]⊢* (0,b+2*e,0,g,0) := by
  intro e; induction e with
  | zero => intro b g; ring_nf; finish
  | succ e ih =>
    intro b g
    rw [show (e+1)+g = (e+g)+1 from by ring]
    step fm
    apply stepStar_trans (ih (b+2) g); ring_nf; finish

/-- `b`-to-`c` pump preserving a leading `a = 1`: each `R1,R5,R1,R1` block moves 4 from `b`
to 3 new `c`. -/
theorem L_pump1 : ∀ m c, ((1,4*m,c,0,0):Q) [fm]⊢* (1,0,c+3*m,0,0) := by
  intro m; induction m with
  | zero => intro c; ring_nf; finish
  | succ m ih =>
    intro c
    rw [show 4*(m+1) = 4*m+4 from by ring]
    step fm; step fm; step fm; step fm
    apply stepStar_trans (ih (c+3)); ring_nf; finish

/-- `b`-to-`c` pump on `b ≡ 1 (mod 4)`, ending with `a = 3`. -/
theorem L_pump_1r : ∀ k c, ((0,4*k+1,c,0,0):Q) [fm]⊢* (3,0,c+3*k,0,0) := by
  intro k; induction k with
  | zero => intro c; step fm; ring_nf; finish
  | succ k ih =>
    intro c
    rw [show 4*(k+1)+1 = 4*k+5 from by ring]
    step fm; step fm; step fm; step fm
    apply stepStar_trans (ih (c+3)); ring_nf; finish

/-- Rebuild rounds `R3,R2,R2`: each round `a += 1`, `c -= 2`, `e += 1`. -/
theorem L_R3round : ∀ k a c e, ((a+1,0,2*k+c,0,e):Q) [fm]⊢* (a+k+1,0,c,0,e+k) := by
  intro k; induction k with
  | zero => intro a c e; ring_nf; finish
  | succ k ih =>
    intro a c e
    rw [show 2*(k+1)+c = (2*k+c)+2 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (a+1) c (e+1)); ring_nf; finish

/-- `R3` drain: convert `a` into `d` and `e` (`d += 2a`, `e += a`). -/
theorem L_R3drain : ∀ A d E, ((A,0,0,d,E):Q) [fm]⊢* (0,0,0,d+2*A,E+A) := by
  intro A; induction A with
  | zero => intro d E; ring_nf; finish
  | succ A ih =>
    intro d E
    step fm
    apply stepStar_trans (ih (d+2) (E+1)); ring_nf; finish

/-- Odd-leftover tail: from `⟨A+1, 0, 1, 0, e⟩` finish with `R3,R2` then a full `R3` drain. -/
theorem L_R3tail1 : ∀ A e, ((A+1,0,1,0,e):Q) [fm]⊢* (0,0,0,2*A+3,e+A+2) := by
  intro A e
  step fm; step fm
  apply stepStar_trans (L_R3drain (A+1) 1 (e+1)); ring_nf; finish

/-- The full rebuild tail: `⟨a+1, 0, c, 0, 0⟩ ↦ ⟨0, 0, 0, 2(a+1)+c, (a+1)+c⟩`. -/
theorem L_R3 : ∀ a c, ((a+1,0,c,0,0):Q) [fm]⊢* (0,0,0, 2*(a+1)+c, (a+1)+c) := by
  intro a c
  rcases Nat.even_or_odd' c with ⟨k, rfl | rfl⟩
  · apply stepStar_trans (L_R3round k a 0 0)
    apply stepStar_trans (L_R3drain (a+k+1) 0 (0+k))
    ring_nf; finish
  · apply stepStar_trans (L_R3round k a 1 0)
    apply stepStar_trans (L_R3tail1 (a+k) (0+k))
    ring_nf; finish

/-- `d`-drain for `g = 1`: `⟨0, b+4, 0, 1, 0⟩ ↦ ⟨1, b, 2, 0, 0⟩` (one `R5,R1,R1,R1,R2`). -/
theorem dg1 : ∀ b, ((0,b+4,0,1,0):Q) [fm]⊢* (1,b,2,0,0) := by
  intro b
  step fm; step fm; step fm; step fm; step fm; finish

/-- `d`-drain for `g = 3` (general): `⟨0, b+6, 0, 3, 0⟩ ↦ ⟨1, b, 2, 0, 0⟩`. -/
theorem dg3 : ∀ b, ((0,b+6,0,3,0):Q) [fm]⊢* (1,b,2,0,0) := by
  intro b
  step fm; step fm; step fm; step fm; step fm
  step fm; step fm; step fm; step fm; finish

/-- `d`-drain for `g = 3`, `e = 2` special case: `⟨0, 4, 0, 3, 0⟩ ↦ ⟨3, 0, 0, 0, 0⟩`. -/
theorem dg3sp : ((0,4,0,3,0):Q) [fm]⊢* (3,0,0,0,0) := by
  step fm; step fm; step fm; step fm; step fm; step fm; step fm; finish

/-- Macro A: `g = 1`, `e` even. `e = 2m+2`. -/
theorem mA (m : ℕ) : ((0,0,0,(2*m+2)+1,2*m+2):Q) [fm]⊢⁺ (0,0,0,3*m+4,3*m+3) := by
  apply stepStar_stepPlus_stepPlus (L_R4 (2*m+2) 0 1)
  rw [show (0:ℕ)+2*(2*m+2) = 4*m+4 from by ring]
  step fm; step fm; step fm; step fm; step fm
  apply stepStar_trans (L_pump1 m 2)
  apply stepStar_trans (L_R3 0 (2+3*m))
  ring_nf; finish

/-- Macro B: `g = 1`, `e` odd. `e = 2m+3`. -/
theorem mB (m : ℕ) : ((0,0,0,(2*m+3)+1,2*m+3):Q) [fm]⊢⁺ (0,0,0,3*m+9,3*m+6) := by
  apply stepStar_stepPlus_stepPlus (L_R4 (2*m+3) 0 1)
  rw [show (0:ℕ)+2*(2*m+3) = 4*m+6 from by ring]
  step fm; step fm; step fm; step fm; step fm
  step fm
  apply stepStar_trans (L_pump_1r m 3)
  apply stepStar_trans (L_R3 2 (3+3*m))
  ring_nf; finish

/-- Macro C: `g = 3`, `e` even. `e = 2m+2`. -/
theorem mC (m : ℕ) : ((0,0,0,(2*m+2)+3,2*m+2):Q) [fm]⊢⁺ (0,0,0,3*m+6,3*m+3) := by
  rcases m with _ | m
  · apply stepStar_stepPlus_stepPlus (L_R4 (2*0+2) 0 3)
    rw [show (0:ℕ)+2*(2*0+2) = 4 from by ring]
    step fm; step fm; step fm; step fm; step fm; step fm; step fm
    apply stepStar_trans (L_R3 2 0)
    ring_nf; finish
  · apply stepStar_stepPlus_stepPlus (L_R4 (2*(m+1)+2) 0 3)
    rw [show (0:ℕ)+2*(2*(m+1)+2) = 4*m+8 from by ring]
    step fm; step fm; step fm; step fm; step fm
    step fm; step fm; step fm; step fm
    step fm
    apply stepStar_trans (L_pump_1r m 3)
    apply stepStar_trans (L_R3 2 (3+3*m))
    ring_nf; finish

/-- Macro D: `g = 3`, `e` odd. `e = 2m+3`. -/
theorem mD (m : ℕ) : ((0,0,0,(2*m+3)+3,2*m+3):Q) [fm]⊢⁺ (0,0,0,3*m+4,3*m+3) := by
  apply stepStar_stepPlus_stepPlus (L_R4 (2*m+3) 0 3)
  rw [show (0:ℕ)+2*(2*m+3) = 4*m+6 from by ring]
  step fm; step fm; step fm; step fm; step fm
  step fm; step fm; step fm; step fm
  apply stepStar_trans (L_pump1 m 2)
  apply stepStar_trans (L_R3 0 (2+3*m))
  ring_nf; finish

/-- Canonical family: `⟨0,0,0,e+1,e⟩` (carry 1) or `⟨0,0,0,e+3,e⟩` (carry 3), `e ≥ 2`. -/
def P (q : Q) : Prop := ∃ e, e ≥ 2 ∧ (q = (0,0,0,e+1,e) ∨ q = (0,0,0,e+3,e))

theorem progress : ∀ q, P q → ∃ q', P q' ∧ q [fm]⊢⁺ q' := by
  rintro q ⟨e, he, rfl | rfl⟩
  · rcases Nat.even_or_odd' e with ⟨k, rfl | rfl⟩
    · obtain ⟨m, rfl⟩ : ∃ m, k = m+1 := ⟨k-1, by omega⟩
      refine ⟨(0,0,0,3*m+4,3*m+3), ⟨3*m+3, by omega, Or.inl rfl⟩, ?_⟩
      rw [show ((0,0,0,2*(m+1)+1,2*(m+1)):Q) = (0,0,0,(2*m+2)+1,2*m+2) from by
        simp only [Prod.mk.injEq, true_and]; omega]
      exact mA m
    · obtain ⟨m, rfl⟩ : ∃ m, k = m+1 := ⟨k-1, by omega⟩
      refine ⟨(0,0,0,3*m+9,3*m+6), ⟨3*m+6, by omega, Or.inr rfl⟩, ?_⟩
      rw [show ((0,0,0,(2*(m+1)+1)+1,2*(m+1)+1):Q) = (0,0,0,(2*m+3)+1,2*m+3) from by
        simp only [Prod.mk.injEq, true_and]; omega]
      exact mB m
  · rcases Nat.even_or_odd' e with ⟨k, rfl | rfl⟩
    · obtain ⟨m, rfl⟩ : ∃ m, k = m+1 := ⟨k-1, by omega⟩
      refine ⟨(0,0,0,3*m+6,3*m+3), ⟨3*m+3, by omega, Or.inr rfl⟩, ?_⟩
      rw [show ((0,0,0,2*(m+1)+3,2*(m+1)):Q) = (0,0,0,(2*m+2)+3,2*m+2) from by
        simp only [Prod.mk.injEq, true_and]; omega]
      exact mC m
    · obtain ⟨m, rfl⟩ : ∃ m, k = m+1 := ⟨k-1, by omega⟩
      refine ⟨(0,0,0,3*m+4,3*m+3), ⟨3*m+3, by omega, Or.inl rfl⟩, ?_⟩
      rw [show ((0,0,0,(2*(m+1)+1)+3,2*(m+1)+1):Q) = (0,0,0,(2*m+3)+3,2*m+3) from by
        simp only [Prod.mk.injEq, true_and]; omega]
      exact mD m

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (0,0,0,6,3)) (by execute fm 8)
  exact progress_nonhalt P progress ⟨3, by omega, Or.inr rfl⟩

end Sz23_694_unofficial_374
