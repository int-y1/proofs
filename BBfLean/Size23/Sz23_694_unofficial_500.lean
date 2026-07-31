import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #500: [7/15, 54/77, 22/3, 25/2, 9/5]

Vector representation:
```
 0 -1 -1  1  0
 1  3  0 -1 -1
 1 -1  0  0  1
-1  0  2  0  0
 0  2 -1  0  0
```

This Fractran program doesn't halt.

## Orbit structure

This machine is the fraction-order variant of #483: rules R2 (`d,e ↦ a+1,b+3`) and
R3 (`b ↦ a+1,e+1`) trade priority, but the reachable orbit is identical.  From
`c₀ = (1,0,0,0,0)` the orbit reaches the sparse state `(29,0,0,0,14)` and then settles
into the canonical family `(a,0,0,0,e)`, which multiplies its "size" register `e` by
roughly `8` each macro-step.  Writing the two affine forms

* type A `(2m+9, 0,0,0, m+5)   ⊢⁺ (16m+74, 0,0,0, 8m+38)`  (a type-B state)
* type B `(2m+12,0,0,0, m+7)   ⊢⁺ (16m+101,0,0,0, 8m+51)`  (a type-A state)

the orbit is a clean 2-cycle: every reachable canonical state is either type A or
type B, and each macro lands on the other type.  Each macro drains `a` into `c`
(rule R4), lifts `c` into `d`/`e` through interleaved `R2/R1` and `R5/R1` super-rounds,
redrains, and finishes with an `R3/R2` "d–e" pair-phase and an `R3` `b`-drain that
rebuild `a` and `e`.  Because the priority swap only affects the last phase, this
finish differs from #483's (`pFinalPairs` + `pBdrain` here vs a single `pDE` there),
yet produces the same next canonical state.  Since the family is closed under these
two macros and no canonical state is ever a dead `(0,0,c,0,0)` state, the machine
never halts.

## What is proven

`macroA` and `macroB` are the two canonical→next-canonical macro-steps; `entry`
bootstraps `(29,0,0,0,14)` into the family at the type-A state `(229,0,0,0,115)`.
They are assembled from the reusable phase lemmas `pA`, `pRound0`, `pSuper`,
`pDrainA`, `pCdrain`, `pFinalPairs`, `pBdrain`.  `progress_nonhalt` closes the
argument on the union of the type-A and type-B families.

Author: Claude Opus 4.8
Tokens used: 83286
-/

namespace Sz23_694_unofficial_500

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b, c, d+1, e+1⟩ => some ⟨a+1, b+3, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+1, b, c, d, e+1⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+2, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b+2, c, d, e⟩
  | _ => none

/-! ## Single-step lemmas for symbolic registers. -/

/-- R4 with `d = 0`, `c`/`e` symbolic. -/
theorem sR4d0 (a c e : ℕ) : (⟨a+1, 0, c, 0, e⟩ : Q) [fm]⊢ ⟨a, 0, c+2, 0, e⟩ := by
  rcases c with _ | c <;> rcases e with _ | e <;> rfl

/-- R4 with `e = 0`, `c`/`d` symbolic. -/
theorem sR4e0 (a c d : ℕ) : (⟨a+1, 0, c, d, 0⟩ : Q) [fm]⊢ ⟨a, 0, c+2, d, 0⟩ := by
  rcases d with _ | d <;> rcases c with _ | c <;> rfl

/-- R5 with `d = 0`, `e` symbolic. -/
theorem sR5d0 (c e : ℕ) : (⟨0, 0, c+1, 0, e⟩ : Q) [fm]⊢ ⟨0, 2, c, 0, e⟩ := by
  rcases e with _ | e <;> rfl

/-- R5 with `e = 0`, `d` symbolic. -/
theorem sR5e0 (c d : ℕ) : (⟨0, 0, c+1, d, 0⟩ : Q) [fm]⊢ ⟨0, 2, c, d, 0⟩ := by
  rcases d with _ | d <;> rfl

/-! ## Phase lemmas. -/

/-- Phase 1: R4 drains register `a` into `c` (with `d = 0`). -/
theorem pA : ∀ a c e, (⟨a, 0, c, 0, e⟩ : Q) [fm]⊢* ⟨0, 0, c+2*a, 0, e⟩ := by
  intro a; induction a with
  | zero => intro c e; rw [show c+2*0 = c from by ring]; finish
  | succ a ih =>
    intro c e
    apply stepStar_trans (step_stepStar (sR4d0 a c e))
    apply stepStar_trans (ih (c+2) e)
    rw [show (c+2)+2*a = c+2*(a+1) from by ring]; finish

/-- Round 0: an `R5,R1,R1` round (with `d = 0`). -/
theorem pRound0 (c e : ℕ) : (⟨0, 0, c+3, 0, e⟩ : Q) [fm]⊢* ⟨0, 0, c, 2, e⟩ := by
  apply stepStar_trans (step_stepStar (sR5d0 (c+2) e))
  step fm; step fm; finish

/-- Up-phase: `R2,R1,R1,R1` super-rounds moving `c` into `d`/`a`, draining `e`. -/
theorem pSuper : ∀ e a c d, (⟨a, 0, c+3*e, d+1, e⟩ : Q) [fm]⊢* ⟨a+e, 0, c, d+1+2*e, 0⟩ := by
  intro e; induction e with
  | zero => intro a c d
            rw [show c+3*0 = c from by ring, show a+0 = a from by ring,
                show d+1+2*0 = d+1 from by ring]; finish
  | succ e ih =>
    intro a c d
    rw [show c+3*(e+1) = (c+3*e)+3 from by ring]
    step fm; step fm; step fm; step fm
    apply stepStar_trans (ih (a+1) c (d+2))
    rw [show (a+1)+e = a+(e+1) from by ring, show (d+2)+1+2*e = d+1+2*(e+1) from by ring]
    finish

/-- R4 redrain of register `a` into `c` (with `e = 0`). -/
theorem pDrainA : ∀ a c d, (⟨a, 0, c, d, 0⟩ : Q) [fm]⊢* ⟨0, 0, c+2*a, d, 0⟩ := by
  intro a; induction a with
  | zero => intro c d; rw [show c+2*0 = c from by ring]; finish
  | succ a ih =>
    intro c d
    apply stepStar_trans (step_stepStar (sR4e0 a c d))
    apply stepStar_trans (ih (c+2) d)
    rw [show (c+2)+2*a = c+2*(a+1) from by ring]; finish

/-- c-drain: `R5,R1,R1` rounds moving `c` into `d` (with `e = 0`). -/
theorem pCdrain : ∀ k c d, (⟨0, 0, c+3*k, d, 0⟩ : Q) [fm]⊢* ⟨0, 0, c, d+2*k, 0⟩ := by
  intro k; induction k with
  | zero => intro c d; rw [show c+3*0 = c from by ring, show d+2*0 = d from by ring]; finish
  | succ k ih =>
    intro c d
    rw [show c+3*(k+1) = (c+3*k)+3 from by ring]
    apply stepStar_trans (step_stepStar (sR5e0 ((c+3*k)+2) d))
    step fm; step fm
    apply stepStar_trans (ih c (d+2))
    rw [show (d+2)+2*k = d+2*(k+1) from by ring]; finish

/-- d–e pair-phase: `R3,R2` pairs draining `d`, growing `a` and `b` (with `e = 0`). -/
theorem pFinalPairs : ∀ D a b, (⟨a, b+1, 0, D, 0⟩ : Q) [fm]⊢* ⟨a+2*D, b+1+2*D, 0, 0, 0⟩ := by
  intro D; induction D with
  | zero => intro a b; rw [show a+2*0 = a from by ring, show b+1+2*0 = b+1 from by ring]; finish
  | succ D ih =>
    intro a b
    step fm; step fm
    apply stepStar_trans (ih (a+2) (b+2))
    rw [show (a+2)+2*D = a+2*(D+1) from by ring, show (b+2)+1+2*D = b+1+2*(D+1) from by ring]
    finish

/-- b-drain: `R3` rounds moving `b` into `a` and `e` (with `c = d = 0`). -/
theorem pBdrain : ∀ b a e, (⟨a, b, 0, 0, e⟩ : Q) [fm]⊢* ⟨a+b, 0, 0, 0, e+b⟩ := by
  intro b; induction b with
  | zero => intro a e; rw [show a+0 = a from by ring, show e+0 = e from by ring]; finish
  | succ b ih =>
    intro a e
    step fm
    apply stepStar_trans (ih (a+1) (e+1))
    rw [show (a+1)+b = a+(b+1) from by ring, show (e+1)+b = e+(b+1) from by ring]; finish

/-! ## Macro-steps. -/

/-- Type-A macro: `(2m+9,0,0,0,m+5) ⊢⁺ (16m+74,0,0,0,8m+38)` (a type-B state). -/
theorem macroA (m : ℕ) :
    (⟨2*m+9, 0, 0, 0, m+5⟩ : Q) [fm]⊢⁺ ⟨16*m+74, 0, 0, 0, 8*m+38⟩ := by
  have h : (⟨2*m+9, 0, 0, 0, m+5⟩ : Q) [fm]⊢* ⟨16*m+74, 0, 0, 0, 8*m+38⟩ := by
    apply stepStar_trans (pA (2*m+9) 0 (m+5))
    rw [show (0:ℕ)+2*(2*m+9) = (4*m+15)+3 from by ring]
    apply stepStar_trans (pRound0 (4*m+15) (m+5))
    rw [show 4*m+15 = m+3*(m+5) from by ring]
    apply stepStar_trans (pSuper (m+5) 0 m 1)
    rw [show (0:ℕ)+(m+5) = m+5 from by ring, show 1+1+2*(m+5) = 2*m+12 from by ring]
    apply stepStar_trans (pDrainA (m+5) m (2*m+12))
    rw [show m+2*(m+5) = 1+3*(m+3) from by ring]
    apply stepStar_trans (pCdrain (m+3) 1 (2*m+12))
    rw [show (2*m+12)+2*(m+3) = 4*m+18 from by ring]
    apply stepStar_trans (step_stepStar (sR5e0 0 (4*m+18)))
    apply stepStar_trans (pFinalPairs (4*m+18) 0 1)
    rw [show (0:ℕ)+2*(4*m+18) = 8*m+36 from by ring, show 1+1+2*(4*m+18) = 8*m+38 from by ring]
    apply stepStar_trans (pBdrain (8*m+38) (8*m+36) 0)
    rw [show (8*m+36)+(8*m+38) = 16*m+74 from by ring, show (0:ℕ)+(8*m+38) = 8*m+38 from by ring]
    finish
  exact stepStar_stepPlus h (by intro heq; simp only [Prod.mk.injEq] at heq; omega)

/-- Type-B macro: `(2m+12,0,0,0,m+7) ⊢⁺ (16m+101,0,0,0,8m+51)` (a type-A state). -/
theorem macroB (m : ℕ) :
    (⟨2*m+12, 0, 0, 0, m+7⟩ : Q) [fm]⊢⁺ ⟨16*m+101, 0, 0, 0, 8*m+51⟩ := by
  have h : (⟨2*m+12, 0, 0, 0, m+7⟩ : Q) [fm]⊢* ⟨16*m+101, 0, 0, 0, 8*m+51⟩ := by
    apply stepStar_trans (pA (2*m+12) 0 (m+7))
    rw [show (0:ℕ)+2*(2*m+12) = (4*m+21)+3 from by ring]
    apply stepStar_trans (pRound0 (4*m+21) (m+7))
    rw [show 4*m+21 = m+3*(m+7) from by ring]
    apply stepStar_trans (pSuper (m+7) 0 m 1)
    rw [show (0:ℕ)+(m+7) = m+7 from by ring, show 1+1+2*(m+7) = 2*m+16 from by ring]
    apply stepStar_trans (pDrainA (m+7) m (2*m+16))
    rw [show m+2*(m+7) = 2+3*(m+4) from by ring]
    apply stepStar_trans (pCdrain (m+4) 2 (2*m+16))
    rw [show (2*m+16)+2*(m+4) = 4*m+24 from by ring]
    apply stepStar_trans (step_stepStar (sR5e0 1 (4*m+24)))
    step fm
    apply stepStar_trans (pFinalPairs (4*m+25) 0 0)
    rw [show (0:ℕ)+2*(4*m+25) = 8*m+50 from by ring, show 0+1+2*(4*m+25) = 8*m+51 from by ring]
    apply stepStar_trans (pBdrain (8*m+51) (8*m+50) 0)
    rw [show (8*m+50)+(8*m+51) = 16*m+101 from by ring, show (0:ℕ)+(8*m+51) = 8*m+51 from by ring]
    finish
  exact stepStar_stepPlus h (by intro heq; simp only [Prod.mk.injEq] at heq; omega)

/-- Entry macro: `(29,0,0,0,14) ⊢⁺ (229,0,0,0,115)` (a type-A state, `m = 110`). -/
theorem entry : (⟨29, 0, 0, 0, 14⟩ : Q) [fm]⊢⁺ ⟨229, 0, 0, 0, 115⟩ := by
  have h : (⟨29, 0, 0, 0, 14⟩ : Q) [fm]⊢* ⟨229, 0, 0, 0, 115⟩ := by
    apply stepStar_trans (pA 29 0 14)
    rw [show (0:ℕ)+2*29 = 55+3 from by norm_num]
    apply stepStar_trans (pRound0 55 14)
    rw [show (55:ℕ) = 13+3*14 from by norm_num]
    apply stepStar_trans (pSuper 14 0 13 1)
    rw [show (0:ℕ)+14 = 14 from by norm_num, show 1+1+2*14 = 30 from by norm_num]
    apply stepStar_trans (pDrainA 14 13 30)
    rw [show 13+2*14 = 2+3*13 from by norm_num]
    apply stepStar_trans (pCdrain 13 2 30)
    rw [show (30:ℕ)+2*13 = 56 from by norm_num]
    apply stepStar_trans (step_stepStar (sR5e0 1 56))
    step fm
    apply stepStar_trans (pFinalPairs 57 0 0)
    rw [show (0:ℕ)+2*57 = 114 from by norm_num, show 0+1+2*57 = 115 from by norm_num]
    apply stepStar_trans (pBdrain 115 114 0)
    rw [show (114:ℕ)+115 = 229 from by norm_num, show (0:ℕ)+115 = 115 from by norm_num]
    finish
  exact stepStar_stepPlus h (by intro heq; simp only [Prod.mk.injEq] at heq; omega)

/-! ## Non-halting. -/

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨29, 0, 0, 0, 14⟩ : Q)) (by execute fm 52)
  apply stepStar_not_halts_not_halts (c₂ := (⟨229, 0, 0, 0, 115⟩ : Q)) (stepPlus_stepStar entry)
  apply progress_nonhalt (P := fun q ↦ (∃ m, q = (⟨2*m+9, 0, 0, 0, m+5⟩ : Q)) ∨
      (∃ m, q = (⟨2*m+12, 0, 0, 0, m+7⟩ : Q)))
  · rintro c (⟨m, rfl⟩ | ⟨m, rfl⟩)
    · exact ⟨⟨16*m+74, 0, 0, 0, 8*m+38⟩,
        Or.inr ⟨8*m+31, by simp only [Prod.mk.injEq, and_true]; omega⟩, macroA m⟩
    · exact ⟨⟨16*m+101, 0, 0, 0, 8*m+51⟩,
        Or.inl ⟨8*m+46, by simp only [Prod.mk.injEq, and_true]; omega⟩, macroB m⟩
  · exact Or.inl ⟨110, rfl⟩

end Sz23_694_unofficial_500
