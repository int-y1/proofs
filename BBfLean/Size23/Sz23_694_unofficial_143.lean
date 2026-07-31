import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #143: [11/105, 45/22, 2/3, 49/2, 66/7]

Vector representation:
```
 0 -1 -1 -1  1
-1  2  1  0 -1
 1 -1  0  0  0
-1  0  0  2  0
 1  1  0 -1  1
```

This Fractran program doesn't halt.

The reachable orbit passes through canonical states `(C+g, 0, C, 0, 0)` where the
"size" register `C ≥ 1` and a small gap `g ∈ {1,2}` (`g = a - C`). One macro cycle
maps such a state to `(C'+g', 0, C', 0, 0)` with `C' = (3C+1)/2, g' = 1` when `C` is
odd and `C' = 3C/2+1, g' = 2` when `C` is even. Both branches strictly increase `C`
(and the macro is total, independent of the incoming gap), so the size register grows
without bound and the machine never halts. The macro decomposes into five phases:
an `R4` chain draining `a` into `d`, a `(c-2, d-4, e+3)` block chain, a parity-specific
`d`-drain tail, an `R3/R2` growth loop draining `e`, and a final `R3` chain refilling
`a` for the next cycle.

Author: Claude (Opus 4.8)
Tokens used: 136100
-/

namespace Sz23_694_unofficial_143

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d+1, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a+1, b, c, d, e+1⟩ => some ⟨a, b+2, c+1, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+1, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+2, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a+1, b+1, c, d, e+1⟩
  | _ => none

/-- Phase 1: `R4` chain draining `a` into `d` (2 per unit). -/
theorem p1 : ∀ a c d, (⟨a, 0, c, d, 0⟩ : Q) [fm]⊢* ⟨0, 0, c, d + 2*a, 0⟩ := by
  intro a
  induction' a with a ih <;> intro c d
  · simp only [Nat.mul_zero, Nat.add_zero]; finish
  · step fm
    apply stepStar_trans (ih c (d+2))
    rw [show d + 2*(a+1) = (d+2) + 2*a from by ring]
    finish

/-- A single phase-2 block: `(c+2, d+4, e) → (c, d, e+3)`. -/
theorem blockLem : ∀ c d e, (⟨0, 0, c+2, d+4, e⟩ : Q) [fm]⊢* ⟨0, 0, c, d, e+3⟩ := by
  intro c d e
  step fm; step fm; step fm; step fm; step fm; finish

/-- Phase 2: repeated blocks `(0,0,c+2k, d+4k, e) → (0,0,c,d,e+3k)`. -/
theorem p2 : ∀ k c d e, (⟨0, 0, c+2*k, d+4*k, e⟩ : Q) [fm]⊢* ⟨0, 0, c, d, e+3*k⟩ := by
  intro k
  induction' k with k ih <;> intro c d e
  · simp only [Nat.mul_zero, Nat.add_zero]; finish
  · rw [show c+2*(k+1) = (c+2*k)+2 from by ring,
        show d+4*(k+1) = (d+4*k)+4 from by ring,
        show e+3*(k+1) = (e+3)+3*k from by ring]
    exact stepStar_trans (blockLem (c+2*k) (d+4*k) e) (ih c d (e+3))

/-- Phase 3 sub-loop (odd tail): `(1,0,0,d,e+1) → (1,0,0,0,e+1)`. -/
theorem sub_odd : ∀ d e, (⟨1, 0, 0, d, e+1⟩ : Q) [fm]⊢* ⟨1, 0, 0, 0, e+1⟩ := by
  intro d
  induction' d with d ih <;> intro e
  · finish
  · step fm; step fm; step fm
    exact ih e

/-- Phase 3 sub-loop (even tail): `(1,1,0,d,e+1) → (1,1,0,0,e+1)`. -/
theorem sub_even : ∀ d e, (⟨1, 1, 0, d, e+1⟩ : Q) [fm]⊢* ⟨1, 1, 0, 0, e+1⟩ := by
  intro d
  induction' d with d ih <;> intro e
  · finish
  · step fm; step fm; step fm
    exact ih e

/-- Phase 4: `R3/R2` growth loop `(0,b+1,c,0,e+k) → (0,b+1+k,c+k,0,e)`. -/
theorem p4 : ∀ k b c e, (⟨0, b+1, c, 0, e+k⟩ : Q) [fm]⊢* ⟨0, b+1+k, c+k, 0, e⟩ := by
  intro k
  induction' k with k ih <;> intro b c e
  · simp only [Nat.add_zero]; finish
  · rw [show e+(k+1) = (e+k)+1 from by ring]
    step fm; step fm
    have t := ih (b+1) (c+1) e
    rw [show b+1+1+k = b+1+(k+1) from by ring, show c+1+k = c+(k+1) from by ring] at t
    exact t

/-- Phase 5: `R3` chain refilling `a` from `b`. -/
theorem p5 : ∀ b a c, (⟨a, b, c, 0, 0⟩ : Q) [fm]⊢* ⟨a+b, 0, c, 0, 0⟩ := by
  intro b
  induction' b with b ih <;> intro a c
  · simp only [Nat.add_zero]; finish
  · step fm
    have t := ih (a+1) c
    rw [show a+1+b = a+(b+1) from by ring] at t
    exact t

/-- Macro for odd size `C = 2m+1` (gap `g = h+1`): `C ↦ 3m+2`, new gap `1`. -/
theorem macroOdd : ∀ m h,
    (⟨2*m+h+2, 0, 2*m+1, 0, 0⟩ : Q) [fm]⊢⁺ ⟨3*m+3, 0, 3*m+2, 0, 0⟩ := by
  intro m h
  have h1 : (⟨2*m+h+2, 0, 2*m+1, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, 2*m+1, 4*m+2*h+4, 0⟩ := by
    have t := p1 (2*m+h+2) (2*m+1) 0
    rw [show (0:ℕ) + 2*(2*m+h+2) = 4*m+2*h+4 from by ring] at t
    exact t
  have h2 : (⟨0, 0, 2*m+1, 4*m+2*h+4, 0⟩ : Q) [fm]⊢* ⟨0, 0, 1, 2*h+4, 3*m⟩ := by
    have t := p2 m 1 (2*h+4) 0
    rw [show 1+2*m = 2*m+1 from by ring, show 2*h+4+4*m = 4*m+2*h+4 from by ring,
        show (0:ℕ)+3*m = 3*m from by ring] at t
    exact t
  have h3 : (⟨0, 0, 1, 2*h+4, 3*m⟩ : Q) [fm]⊢* ⟨1, 0, 0, 0, 3*m+2⟩ := by
    have s : (⟨0, 0, 1, 2*h+4, 3*m⟩ : Q) [fm]⊢* ⟨1, 0, 0, 2*h+2, 3*m+2⟩ := by
      step fm; step fm; finish
    have t := sub_odd (2*h+2) (3*m+1)
    rw [show 3*m+1+1 = 3*m+2 from by ring] at t
    exact stepStar_trans s t
  have h4 : (⟨1, 0, 0, 0, 3*m+2⟩ : Q) [fm]⊢* ⟨0, 3*m+3, 3*m+2, 0, 0⟩ := by
    have s : (⟨1, 0, 0, 0, 3*m+2⟩ : Q) [fm]⊢* ⟨0, 2, 1, 0, 3*m+1⟩ := by
      step fm; finish
    have t := p4 (3*m+1) 1 1 0
    rw [show 0+(3*m+1) = 3*m+1 from by ring, show 1+1+(3*m+1) = 3*m+3 from by ring,
        show 1+(3*m+1) = 3*m+2 from by ring] at t
    exact stepStar_trans s t
  have h5 : (⟨0, 3*m+3, 3*m+2, 0, 0⟩ : Q) [fm]⊢* ⟨3*m+3, 0, 3*m+2, 0, 0⟩ := by
    have t := p5 (3*m+3) 0 (3*m+2)
    rw [show 0+(3*m+3) = 3*m+3 from by ring] at t
    exact t
  have hstar := stepStar_trans h1 (stepStar_trans h2 (stepStar_trans h3 (stepStar_trans h4 h5)))
  exact stepStar_stepPlus hstar (by intro heq; simp only [Prod.mk.injEq] at heq; omega)

/-- Macro for even size `C = 2m+2` (gap `g = h+1`): `C ↦ 3m+4`, new gap `2`. -/
theorem macroEven : ∀ m h,
    (⟨2*m+h+3, 0, 2*m+2, 0, 0⟩ : Q) [fm]⊢⁺ ⟨3*m+6, 0, 3*m+4, 0, 0⟩ := by
  intro m h
  have h1 : (⟨2*m+h+3, 0, 2*m+2, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, 2*m+2, 4*m+2*h+6, 0⟩ := by
    have t := p1 (2*m+h+3) (2*m+2) 0
    rw [show (0:ℕ) + 2*(2*m+h+3) = 4*m+2*h+6 from by ring] at t
    exact t
  have h2 : (⟨0, 0, 2*m+2, 4*m+2*h+6, 0⟩ : Q) [fm]⊢* ⟨0, 0, 0, 2*h+2, 3*m+3⟩ := by
    have t := p2 (m+1) 0 (2*h+2) 0
    rw [show 0+2*(m+1) = 2*m+2 from by ring, show 2*h+2+4*(m+1) = 4*m+2*h+6 from by ring,
        show (0:ℕ)+3*(m+1) = 3*m+3 from by ring] at t
    exact t
  have h3 : (⟨0, 0, 0, 2*h+2, 3*m+3⟩ : Q) [fm]⊢* ⟨1, 1, 0, 0, 3*m+4⟩ := by
    have s : (⟨0, 0, 0, 2*h+2, 3*m+3⟩ : Q) [fm]⊢* ⟨1, 1, 0, 2*h+1, 3*m+4⟩ := by
      step fm; finish
    have t := sub_even (2*h+1) (3*m+3)
    rw [show 3*m+3+1 = 3*m+4 from by ring] at t
    exact stepStar_trans s t
  have h4 : (⟨1, 1, 0, 0, 3*m+4⟩ : Q) [fm]⊢* ⟨0, 3*m+6, 3*m+4, 0, 0⟩ := by
    have s : (⟨1, 1, 0, 0, 3*m+4⟩ : Q) [fm]⊢* ⟨0, 3, 1, 0, 3*m+3⟩ := by
      step fm; finish
    have t := p4 (3*m+3) 2 1 0
    rw [show 0+(3*m+3) = 3*m+3 from by ring, show 2+1+(3*m+3) = 3*m+6 from by ring,
        show 1+(3*m+3) = 3*m+4 from by ring] at t
    exact stepStar_trans s t
  have h5 : (⟨0, 3*m+6, 3*m+4, 0, 0⟩ : Q) [fm]⊢* ⟨3*m+6, 0, 3*m+4, 0, 0⟩ := by
    have t := p5 (3*m+6) 0 (3*m+4)
    rw [show 0+(3*m+6) = 3*m+6 from by ring] at t
    exact t
  have hstar := stepStar_trans h1 (stepStar_trans h2 (stepStar_trans h3 (stepStar_trans h4 h5)))
  exact stepStar_stepPlus hstar (by intro heq; simp only [Prod.mk.injEq] at heq; omega)

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨3, 0, 1, 0, 0⟩) (by execute fm 9)
  apply progress_nonhalt (fun q ↦ ∃ C g, 1 ≤ C ∧ 1 ≤ g ∧ q = ⟨C+g, 0, C, 0, 0⟩)
  · rintro q ⟨C, g, hC, hg, rfl⟩
    obtain ⟨h, rfl⟩ := Nat.exists_eq_add_of_le hg
    rcases Nat.even_or_odd C with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · obtain ⟨m, rfl⟩ : ∃ m', m = m'+1 := ⟨m-1, by omega⟩
      refine ⟨⟨3*m+6, 0, 3*m+4, 0, 0⟩, ⟨3*m+4, 2, by omega, by omega, rfl⟩, ?_⟩
      rw [show (m+1+(m+1))+(1+h) = 2*m+h+3 from by ring,
          show (m+1)+(m+1) = 2*m+2 from by ring]
      exact macroEven m h
    · refine ⟨⟨3*m+3, 0, 3*m+2, 0, 0⟩, ⟨3*m+2, 1, by omega, by omega, rfl⟩, ?_⟩
      rw [show (2*m+1)+(1+h) = 2*m+h+2 from by ring]
      exact macroOdd m h
  · exact ⟨1, 2, by omega, by omega, rfl⟩
