import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #113: [1/6, 4/385, 25/2, 63/5, 44/3]

Vector representation:
```
-1 -1  0  0  0
 2  0 -1 -1 -1
-1  0  2  0  0
 0  2 -1  1  0
 2 -1  0  0  1
```

This Fractran program doesn't halt.

The orbit settles into the canonical family `(0, 0, c, d, 0)`. Writing the "gap"
`g = c - 3*d`, one full round doubles the size register via a clean piecewise-affine
odometer: if `g ≡ 1 (mod 3)` then `c ↦ 2*c+3`, and if `g ≡ 2 (mod 3)` then
`c ↦ 2*c+6`, with `d ↦ 2*d + g/3` in both cases. The gap alternates
`g ↦ g+4` / `g ↦ g+8`, so `g mod 3` cycles `1, 2, 1, 2, …` and never becomes `0`.
Hence the family splits into two forms (`c = 3*d+3*m+1` and `c = 3*d+3*m+2`) that map
into each other forever, and the machine never halts.

Author: Claude (Opus 4.8)
Tokens used: 139600
-/

namespace Sz23_694_unofficial_113

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b, c+1, d+1, e+1⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+2, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b+2, c, d+1, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+2, b, c, d, e+1⟩
  | _ => none

/-- Phase 1: drain register `c` into `b` and `d` (rule R4 repeated). -/
theorem cdrain : ∀ (C b0 d0 : ℕ),
    ((0:ℕ), b0, C, d0, (0:ℕ)) [fm]⊢* (0, b0+2*C, 0, d0+C, 0) := by
  intro C
  induction' C with C ih <;> intro b0 d0
  · finish
  · step fm
    rw [show b0+2*(C+1) = b0+2+2*C from by ring,
        show d0+(C+1) = d0+1+C from by ring]
    exact ih (b0+2) (d0+1)

/-- Phase 2: drain register `b` in triples (rules R5,R1,R1), producing `e`. -/
theorem bdrain : ∀ (k b0 d0 e0 : ℕ),
    ((0:ℕ), b0+3*k, (0:ℕ), d0, e0) [fm]⊢* (0, b0, 0, d0, e0+k) := by
  intro k
  induction' k with k ih <;> intro b0 d0 e0
  · finish
  · rw [show b0+3*(k+1) = b0+3*k+1+1+1 from by ring]
    step fm
    step fm
    step fm
    rw [show e0+(k+1) = e0+1+k from by ring]
    exact ih b0 d0 (e0+1)

/-- Conversion unit: one `R2,R2,R3` cycle (drains 2 from `d` and `e`, grows `a` by 3). -/
theorem uconv_unit : ∀ (a0 d0 e0 : ℕ),
    (a0, (0:ℕ), (2:ℕ), d0+2, e0+2) [fm]⊢* (a0+3, 0, 2, d0, e0) := by
  intro a0 d0 e0
  step fm
  step fm
  step fm
  finish

/-- Conversion phase: `j` cycles of `uconv_unit`. -/
theorem uconv : ∀ (j a0 d0 e0 : ℕ),
    (a0, (0:ℕ), (2:ℕ), d0+2*j, e0+2*j) [fm]⊢* (a0+3*j, 0, 2, d0, e0) := by
  intro j
  induction' j with j ih <;> intro a0 d0 e0
  · finish
  · rw [show d0+2*(j+1) = d0+2*j+2 from by ring,
        show e0+2*(j+1) = e0+2*j+2 from by ring]
    refine stepStar_trans (uconv_unit a0 (d0+2*j) (e0+2*j)) ?_
    rw [show a0+3*(j+1) = a0+3+3*j from by ring]
    exact ih (a0+3) d0 e0

/-- Phase 4: drain leftover `a` into `c` (rule R3 repeated). -/
theorem adrain : ∀ (a0 c0 d0 : ℕ),
    (a0, (0:ℕ), c0, d0, (0:ℕ)) [fm]⊢* (0, 0, c0+2*a0, d0, 0) := by
  intro a0
  induction' a0 with a0 ih <;> intro c0 d0
  · finish
  · step fm
    rw [show c0+2*(a0+1) = c0+2+2*a0 from by ring]
    exact ih (c0+2) d0

/-- Form-A tail: `R5,R1` after the `b`-drain. -/
theorem tailA_b : ∀ (d K : ℕ),
    ((0:ℕ), (2:ℕ), (0:ℕ), d, K) [fm]⊢* (1, 0, 0, d, K+1) := by
  intro d K; step fm; step fm; finish

/-- Form-A: turn the single leftover `a` into `c` (rule R3). -/
theorem tailA_R3 : ∀ (d e : ℕ),
    ((1:ℕ), (0:ℕ), (0:ℕ), d, e) [fm]⊢* (0, 0, 2, d, e) := by
  intro d e; step fm; finish

/-- Form-A tail of the conversion: one `R2` with `e = 1`. -/
theorem uconv_tail_A : ∀ (a d : ℕ),
    (a, (0:ℕ), (2:ℕ), d+1, (1:ℕ)) [fm]⊢* (a+2, 0, 1, d, 0) := by
  intro a d; step fm; finish

/-- Form-B tail: `R5` after the `b`-drain. -/
theorem tailB_b : ∀ (d K : ℕ),
    ((0:ℕ), (1:ℕ), (0:ℕ), d, K) [fm]⊢* (2, 0, 0, d, K+1) := by
  intro d K; step fm; finish

/-- Form-B: turn a leftover `a` into `c` (rule R3). -/
theorem tailB_R3 : ∀ (d e : ℕ),
    ((2:ℕ), (0:ℕ), (0:ℕ), d, e) [fm]⊢* (1, 0, 2, d, e) := by
  intro d e; step fm; finish

/-- Form-B tail of the conversion: two `R2` with `e = 2`. -/
theorem uconv_tail_B : ∀ (a d : ℕ),
    (a, (0:ℕ), (2:ℕ), d+2, (2:ℕ)) [fm]⊢* (a+4, 0, 0, d, 0) := by
  intro a d; step fm; step fm; finish

/-- Macro for form A (`c = 3*d+3*m+1`), mapping to form B. -/
theorem macroA (D m : ℕ) :
    ((0:ℕ), (0:ℕ), 3*D+3*m+1, D, (0:ℕ)) [fm]⊢⁺
    (0, 0, 3*(2*D+m)+3*(m+1)+2, 2*D+m, 0) := by
  have h : ((0:ℕ), (0:ℕ), 3*D+3*m+1, D, (0:ℕ)) [fm]⊢*
      (0, 0, 3*(2*D+m)+3*(m+1)+2, 2*D+m, 0) := by
    refine stepStar_trans (cdrain (3*D+3*m+1) 0 D) ?_
    rw [show (0:ℕ)+2*(3*D+3*m+1) = 2+3*(2*D+2*m) from by ring,
        show D+(3*D+3*m+1) = 4*D+3*m+1 from by ring]
    refine stepStar_trans (bdrain (2*D+2*m) 2 (4*D+3*m+1) 0) ?_
    rw [show (0:ℕ)+(2*D+2*m) = 2*D+2*m from by ring]
    refine stepStar_trans (tailA_b (4*D+3*m+1) (2*D+2*m)) ?_
    refine stepStar_trans (tailA_R3 (4*D+3*m+1) (2*D+2*m+1)) ?_
    rw [show (4*D+3*m+1:ℕ) = (2*D+m+1)+2*(D+m) from by ring,
        show (2*D+2*m+1:ℕ) = 1+2*(D+m) from by ring]
    refine stepStar_trans (uconv (D+m) 0 (2*D+m+1) 1) ?_
    rw [show (0:ℕ)+3*(D+m) = 3*(D+m) from by ring,
        show (2*D+m+1:ℕ) = (2*D+m)+1 from by ring]
    refine stepStar_trans (uconv_tail_A (3*(D+m)) (2*D+m)) ?_
    have hd := adrain (3*(D+m)+2) 1 (2*D+m)
    rw [show 1+2*(3*(D+m)+2) = 3*(2*D+m)+3*(m+1)+2 from by ring] at hd
    exact hd
  exact stepStar_stepPlus h (by intro hh; simp only [Prod.mk.injEq] at hh; omega)

/-- Macro for form B (`c = 3*d+3*m+2`), mapping to form A. -/
theorem macroB (D m : ℕ) :
    ((0:ℕ), (0:ℕ), 3*D+3*m+2, D, (0:ℕ)) [fm]⊢⁺
    (0, 0, 3*(2*D+m)+3*(m+3)+1, 2*D+m, 0) := by
  have h : ((0:ℕ), (0:ℕ), 3*D+3*m+2, D, (0:ℕ)) [fm]⊢*
      (0, 0, 3*(2*D+m)+3*(m+3)+1, 2*D+m, 0) := by
    refine stepStar_trans (cdrain (3*D+3*m+2) 0 D) ?_
    rw [show (0:ℕ)+2*(3*D+3*m+2) = 1+3*(2*D+2*m+1) from by ring,
        show D+(3*D+3*m+2) = 4*D+3*m+2 from by ring]
    refine stepStar_trans (bdrain (2*D+2*m+1) 1 (4*D+3*m+2) 0) ?_
    rw [show (0:ℕ)+(2*D+2*m+1) = 2*D+2*m+1 from by ring]
    refine stepStar_trans (tailB_b (4*D+3*m+2) (2*D+2*m+1)) ?_
    refine stepStar_trans (tailB_R3 (4*D+3*m+2) (2*D+2*m+2)) ?_
    rw [show (4*D+3*m+2:ℕ) = (2*D+m+2)+2*(D+m) from by ring,
        show (2*D+2*m+2:ℕ) = 2+2*(D+m) from by ring]
    refine stepStar_trans (uconv (D+m) 1 (2*D+m+2) 2) ?_
    rw [show (2*D+m+2:ℕ) = (2*D+m)+2 from by ring]
    refine stepStar_trans (uconv_tail_B (1+3*(D+m)) (2*D+m)) ?_
    have hd := adrain (1+3*(D+m)+4) 0 (2*D+m)
    rw [show 0+2*(1+3*(D+m)+4) = 3*(2*D+m)+3*(m+3)+1 from by ring] at hd
    exact hd
  exact stepStar_stepPlus h (by intro hh; simp only [Prod.mk.injEq] at hh; omega)

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (0, 0, 2, 0, 0)) (by execute fm 1)
  refine progress_nonhalt
    (P := fun q => ∃ D m : ℕ,
      q = (0, 0, 3*D+3*m+1, D, 0) ∨ q = (0, 0, 3*D+3*m+2, D, 0)) ?_ ?_
  · intro c hc
    obtain ⟨D, m, hc⟩ := hc
    rcases hc with hc | hc
    · subst hc
      exact ⟨_, ⟨2*D+m, m+1, Or.inr rfl⟩, macroA D m⟩
    · subst hc
      exact ⟨_, ⟨2*D+m, m+3, Or.inl rfl⟩, macroB D m⟩
  · exact ⟨0, 0, Or.inr rfl⟩

end Sz23_694_unofficial_113
