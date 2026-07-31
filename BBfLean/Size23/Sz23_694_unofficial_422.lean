import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #422: [5/6, 77/3, 297/35, 4/11, 9/2]

Vector representation:
```
-1 -1  1  0  0
 0 -1  0  1  1
 0  3 -1 -1  1
 2  0  0  0 -1
-1  2  0  0  0
```

This Fractran program doesn't halt.

## Orbit structure

This machine shares the canonical `(d,e)`-map of cluster 379/421/422/430/435/436:
the orbit runs through the canonical family `(0,0,0,D,E)`, settling into a clean
2-cycle between two affine families with `E = 2D-2` (type B) and `E = 2D-1`
(type A):

* type A `(0,0,0,m+5, 2m+9)   ⊢⁺ (0,0,0, 8m+38, 16m+74)`  (a type-B state)
* type B `(0,0,0,m+7, 2m+12)  ⊢⁺ (0,0,0, 8m+51, 16m+101)` (a type-A state)

#422 has the same register wiring as #379 (`R4: e→a+2`, `R5: a→b+2`) but with the
priority of the `b→d,e` rule (`R2`) and the `c,d→b+3,e` rule (`R3`) swapped, so the
internal path of every macro differs from #379. Because canonical states have
`a=b=c=0`, the induced canonical→canonical map is nonetheless identical. Each macro
first drains `E` into `a` (rule `R4`), then interleaved `[R3,R1,R1,R1]` rounds move
`d` into `c`, a second `R4` drain and `[R5,R1,R1]` rounds convert `a` into `c`, and
finally `[R3,R2,R2,R2]` rounds rebuild `(D,E)` from `c`. Because every reachable
canonical state has `E ∈ {2D-2, 2D-1}` it always satisfies `E < 2D`, whereas halting
requires draining `c` and `d` to a dead state; the type-A/type-B 2-cycle never
reaches such a state, so the orbit provably never halts.

## What is proven

`macroA` and `macroB` are the two canonical→next-canonical macro-steps of the
2-cycle; `macro30` bootstraps `(0,0,0,30,65)` into the family at `(0,0,0,254,506)`.
They are assembled from the reusable phase lemmas `r4d`, `open5`, `p3`, `r4c`,
`chain5`, `chain7`. From `c₀` the orbit reaches `(0,0,0,30,65)` in 118 steps, and
`progress_nonhalt` closes the argument on the union of the type-A and type-B
families.

Author: Claude
Tokens used: 107438
-/

namespace Sz23_694_unofficial_422

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d+1, e+1⟩
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a, b+3, c, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+2, c, d, e⟩
  | _ => none

/-! ## Single-step lemmas. -/

/-- R1: `a,b → c`. -/
theorem sR1 (a b c d e : ℕ) : (⟨a+1, b+1, c, d, e⟩ : Q) [fm]⊢ ⟨a, b, c+1, d, e⟩ := by rfl

/-- R2 with `a = 0` (so R1 cannot fire): `b → d,e`. -/
theorem sR2 (b c d e : ℕ) : (⟨0, b+1, c, d, e⟩ : Q) [fm]⊢ ⟨0, b, c, d+1, e+1⟩ := by rfl

/-- R3 with `b = 0` (so R1, R2 cannot fire), `a` symbolic: `c,d → b+3, e`. -/
theorem sR3 (a c d e : ℕ) : (⟨a, 0, c+1, d+1, e⟩ : Q) [fm]⊢ ⟨a, 3, c, d, e+1⟩ := by
  rcases a with _ | a <;> rfl

/-- R4 with `b = d = 0`, `c` symbolic: `e → a+2`. -/
theorem sR4c (a c e : ℕ) : (⟨a, 0, c, 0, e+1⟩ : Q) [fm]⊢ ⟨a+2, 0, c, 0, e⟩ := by
  rcases a with _ | a <;> rcases c with _ | c <;> rfl

/-- R5 with `b = c = e = 0`, `d` symbolic: `a → b+2`. -/
theorem sR5d (a d : ℕ) : (⟨a+1, 0, 0, d, 0⟩ : Q) [fm]⊢ ⟨a, 2, 0, d, 0⟩ := by rfl

/-- R5 with `b = d = e = 0`, `c` symbolic: `a → b+2`. -/
theorem sR5c (a c : ℕ) : (⟨a+1, 0, c, 0, 0⟩ : Q) [fm]⊢ ⟨a, 2, c, 0, 0⟩ := by
  rcases c with _ | c <;> rfl

/-! ## Phase lemmas. -/

/-- Phase 1: drain register `e` by R4 (with `b = c = 0`). -/
theorem r4d : ∀ n a d, (⟨a, 0, 0, d, n⟩ : Q) [fm]⊢* ⟨a+2*n, 0, 0, d, 0⟩ := by
  intro n; induction n with
  | zero => intro a d; rw [show a+2*0 = a from by ring]; finish
  | succ n ih =>
    intro a d
    step fm
    apply stepStar_trans (ih (a+2) d)
    rw [show (a+2)+2*n = a+2*(n+1) from by ring]; finish

/-- Phase 4: drain register `e` by R4 (with `b = d = 0`, `c` symbolic). -/
theorem r4c : ∀ n a c, (⟨a, 0, c, 0, n⟩ : Q) [fm]⊢* ⟨a+2*n, 0, c, 0, 0⟩ := by
  intro n; induction n with
  | zero => intro a c; rw [show a+2*0 = a from by ring]; finish
  | succ n ih =>
    intro a c
    apply stepStar_trans (step_stepStar (sR4c a c n))
    apply stepStar_trans (ih (a+2) c)
    rw [show (a+2)+2*n = a+2*(n+1) from by ring]; finish

/-- Opening: R5 then `[R1,R1]` transform `(a+3,0,0,D,0)` into `(a,0,2,D,0)`. -/
theorem open5 (a D : ℕ) : (⟨a+3, 0, 0, D, 0⟩ : Q) [fm]⊢* ⟨a, 0, 2, D, 0⟩ := by
  apply stepStar_trans (step_stepStar (sR5d (a+2) D))
  apply stepStar_trans (step_stepStar (sR1 (a+1) 1 0 D 0))
  apply stepStar_trans (step_stepStar (sR1 a 0 1 D 0))
  finish

/-- Phase 3: `[R3,R1,R1,R1]` rounds drain register `d` into `c` (each round
`a -= 3`, `c += 2`, `d -= 1`, `e += 1`; kept at `b = 0`). -/
theorem p3 : ∀ k a c E, (⟨a+3*k, 0, c+1, k, E⟩ : Q) [fm]⊢* ⟨a, 0, c+1+2*k, 0, E+k⟩ := by
  intro k; induction k with
  | zero => intro a c E
            rw [show a+3*0 = a from by ring, show c+1+2*0 = c+1 from by ring,
                show E+0 = E from by ring]; finish
  | succ k ih =>
    intro a c E
    rw [show a+3*(k+1) = ((a+3*k)+2)+1 from by ring]
    apply stepStar_trans (step_stepStar (sR3 (((a+3*k)+2)+1) c k E))
    apply stepStar_trans (step_stepStar (sR1 ((a+3*k)+2) 2 c k (E+1)))
    apply stepStar_trans (step_stepStar (sR1 ((a+3*k)+1) 1 (c+1) k (E+1)))
    apply stepStar_trans (step_stepStar (sR1 (a+3*k) 0 (c+2) k (E+1)))
    apply stepStar_trans (ih a (c+2) (E+1))
    rw [show (c+2)+1+2*k = c+1+2*(k+1) from by ring, show (E+1)+k = E+(k+1) from by ring]; finish

/-- Phase 5: `[R5,R1,R1]` rounds convert register `a` into `c` (`a -= 3`, `c += 2`). -/
theorem chain5 : ∀ k a c, (⟨a+3*k, 0, c, 0, 0⟩ : Q) [fm]⊢* ⟨a, 0, c+2*k, 0, 0⟩ := by
  intro k; induction k with
  | zero => intro a c; rw [show a+3*0 = a from by ring, show c+2*0 = c from by ring]; finish
  | succ k ih =>
    intro a c
    rw [show a+3*(k+1) = ((a+3*k)+2)+1 from by ring]
    apply stepStar_trans (step_stepStar (sR5c ((a+3*k)+2) c))
    apply stepStar_trans (step_stepStar (sR1 ((a+3*k)+1) 1 c 0 0))
    apply stepStar_trans (step_stepStar (sR1 (a+3*k) 0 (c+1) 0 0))
    apply stepStar_trans (ih a (c+2))
    rw [show (c+2)+2*k = c+2*(k+1) from by ring]; finish

/-- Phase 7: `[R3,R2,R2,R2]` rounds drain register `c` into `d` and `e`
(each round `c -= 1`, `d += 2`, `e += 4`; kept at `a = b = 0`). -/
theorem chain7 : ∀ k D E, (⟨0, 0, k, D+1, E⟩ : Q) [fm]⊢* ⟨0, 0, 0, D+1+2*k, E+4*k⟩ := by
  intro k; induction k with
  | zero => intro D E
            rw [show D+1+2*0 = D+1 from by ring, show E+4*0 = E from by ring]; finish
  | succ k ih =>
    intro D E
    apply stepStar_trans (step_stepStar (sR3 0 k D E))
    apply stepStar_trans (step_stepStar (sR2 2 k D (E+1)))
    apply stepStar_trans (step_stepStar (sR2 1 k (D+1) (E+2)))
    apply stepStar_trans (step_stepStar (sR2 0 k (D+2) (E+3)))
    apply stepStar_trans (ih (D+2) (E+4))
    rw [show (D+2)+1+2*k = D+1+2*(k+1) from by ring, show (E+4)+4*k = E+4*(k+1) from by ring]; finish

/-! ## Macro-steps. -/

/-- Type-A macro: `(0,0,0,m+5,2m+9) ⊢⁺ (0,0,0,8m+38,16m+74)` (lands on a type-B state). -/
theorem macroA (m : ℕ) :
    (⟨0, 0, 0, m+5, 2*m+9⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 8*m+38, 16*m+74⟩ := by
  have h : (⟨0, 0, 0, m+5, 2*m+9⟩ : Q) [fm]⊢* ⟨0, 0, 0, 8*m+38, 16*m+74⟩ := by
    apply stepStar_trans (r4d (2*m+9) 0 (m+5))
    rw [show (0:ℕ)+2*(2*m+9) = (4*m+15)+3 from by ring]
    apply stepStar_trans (open5 (4*m+15) (m+5))
    rw [show 4*m+15 = m+3*(m+5) from by ring]
    apply stepStar_trans (p3 (m+5) m 1 0)
    rw [show (1:ℕ)+1+2*(m+5) = 2*m+12 from by ring, show (0:ℕ)+(m+5) = m+5 from by ring]
    apply stepStar_trans (r4c (m+5) m (2*m+12))
    rw [show m+2*(m+5) = 1+3*(m+3) from by ring]
    apply stepStar_trans (chain5 (m+3) 1 (2*m+12))
    rw [show (2*m+12)+2*(m+3) = 4*m+18 from by ring]
    apply stepStar_trans (step_stepStar (sR5c 0 (4*m+18)))
    apply stepStar_trans (step_stepStar (sR2 1 (4*m+18) 0 0))
    apply stepStar_trans (step_stepStar (sR2 0 (4*m+18) 1 1))
    apply stepStar_trans (chain7 (4*m+18) 1 2)
    rw [show (1:ℕ)+1+2*(4*m+18) = 8*m+38 from by ring, show (2:ℕ)+4*(4*m+18) = 16*m+74 from by ring]
    finish
  exact stepStar_stepPlus h (by intro heq; simp only [Prod.mk.injEq] at heq; omega)

/-- Type-B macro: `(0,0,0,m+7,2m+12) ⊢⁺ (0,0,0,8m+51,16m+101)` (lands on a type-A state). -/
theorem macroB (m : ℕ) :
    (⟨0, 0, 0, m+7, 2*m+12⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 8*m+51, 16*m+101⟩ := by
  have h : (⟨0, 0, 0, m+7, 2*m+12⟩ : Q) [fm]⊢* ⟨0, 0, 0, 8*m+51, 16*m+101⟩ := by
    apply stepStar_trans (r4d (2*m+12) 0 (m+7))
    rw [show (0:ℕ)+2*(2*m+12) = (4*m+21)+3 from by ring]
    apply stepStar_trans (open5 (4*m+21) (m+7))
    rw [show 4*m+21 = m+3*(m+7) from by ring]
    apply stepStar_trans (p3 (m+7) m 1 0)
    rw [show (1:ℕ)+1+2*(m+7) = 2*m+16 from by ring, show (0:ℕ)+(m+7) = m+7 from by ring]
    apply stepStar_trans (r4c (m+7) m (2*m+16))
    rw [show m+2*(m+7) = 2+3*(m+4) from by ring]
    apply stepStar_trans (chain5 (m+4) 2 (2*m+16))
    rw [show (2*m+16)+2*(m+4) = 4*m+24 from by ring]
    apply stepStar_trans (step_stepStar (sR5c 1 (4*m+24)))
    apply stepStar_trans (step_stepStar (sR1 0 1 (4*m+24) 0 0))
    apply stepStar_trans (step_stepStar (sR2 0 (4*m+25) 0 0))
    apply stepStar_trans (chain7 (4*m+25) 0 1)
    rw [show (0:ℕ)+1+2*(4*m+25) = 8*m+51 from by ring, show (1:ℕ)+4*(4*m+25) = 16*m+101 from by ring]
    finish
  exact stepStar_stepPlus h (by intro heq; simp only [Prod.mk.injEq] at heq; omega)

/-- Entry macro: `(0,0,0,30,65) ⊢⁺ (0,0,0,254,506)` (a type-B state, `m = 247`). -/
theorem macro30 : (⟨0, 0, 0, 30, 65⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 254, 506⟩ := by
  have h : (⟨0, 0, 0, 30, 65⟩ : Q) [fm]⊢* ⟨0, 0, 0, 254, 506⟩ := by
    apply stepStar_trans (r4d 65 0 30)
    rw [show (0:ℕ)+2*65 = 127+3 from by ring]
    apply stepStar_trans (open5 127 30)
    rw [show (127:ℕ) = 37+3*30 from by ring]
    apply stepStar_trans (p3 30 37 1 0)
    rw [show (1:ℕ)+1+2*30 = 62 from by ring, show (0:ℕ)+30 = 30 from by ring]
    apply stepStar_trans (r4c 30 37 62)
    rw [show 37+2*30 = 1+3*32 from by ring]
    apply stepStar_trans (chain5 32 1 62)
    rw [show (62:ℕ)+2*32 = 126 from by ring]
    apply stepStar_trans (step_stepStar (sR5c 0 126))
    apply stepStar_trans (step_stepStar (sR2 1 126 0 0))
    apply stepStar_trans (step_stepStar (sR2 0 126 1 1))
    apply stepStar_trans (chain7 126 1 2)
    rw [show (1:ℕ)+1+2*126 = 254 from by ring, show (2:ℕ)+4*126 = 506 from by ring]
    finish
  exact stepStar_stepPlus h (by intro heq; simp only [Prod.mk.injEq] at heq; omega)

/-! ## Non-halting. -/

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨0, 0, 0, 30, 65⟩ : Q)) (by execute fm 118)
  apply stepStar_not_halts_not_halts (c₂ := (⟨0, 0, 0, 254, 506⟩ : Q)) (stepPlus_stepStar macro30)
  apply progress_nonhalt (P := fun q ↦ (∃ m, q = (⟨0, 0, 0, m+7, 2*m+12⟩ : Q)) ∨
      (∃ m, q = (⟨0, 0, 0, m+5, 2*m+9⟩ : Q)))
  · rintro c (⟨m, rfl⟩ | ⟨m, rfl⟩)
    · exact ⟨⟨0, 0, 0, 8*m+51, 16*m+101⟩,
        Or.inr ⟨8*m+46, by simp only [Prod.mk.injEq, true_and]; omega⟩, macroB m⟩
    · exact ⟨⟨0, 0, 0, 8*m+38, 16*m+74⟩,
        Or.inl ⟨8*m+31, by simp only [Prod.mk.injEq, true_and]; omega⟩, macroA m⟩
  · exact Or.inl ⟨247, by norm_num⟩

end Sz23_694_unofficial_422
