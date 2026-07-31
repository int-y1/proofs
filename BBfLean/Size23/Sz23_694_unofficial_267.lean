import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #267: [297/35, 5/6, 77/3, 4/11, 9/2]

Vector representation:
```
 0  3 -1 -1  1
-1 -1  1  0  0
 0 -1  0  1  1
 2  0  0  0 -1
-1  2  0  0  0
```

This Fractran program doesn't halt.

## Orbit structure

Halting configurations of this machine are the dead states `(0,0,c,0,0)`, so the
machine *can* halt from suitable inputs. From `c₀ = (1,0,0,0,0)` it does not.

The orbit runs through the canonical family `(0,0,0,D,E)`. Each canonical state
(when `2E ≥ 3D+3`) maps to the next by a macro-step that multiplies the "size"
`D` by roughly `8`: writing `a₄ = 2E - D - 3` for the register count that reaches
the final growth phase, the macro produces `D' = b_f + 2 c_f`, `E' = 2 D' - b_f`,
where `b_f ∈ {1,2}` is `2 - (a₄ mod 3)`. After the transient
`(2,2) ⊢⁺ (7,11) ⊢⁺ (30,65) ⊢⁺ (254,506)` the orbit settles into a clean 2-cycle
between two affine families with `E = 2D-2` (type B) and `E = 2D-1` (type A):

* type B `(0,0,0,m+7, 2m+12)   ⊢⁺ (0,0,0, 8m+51, 16m+101)`  (a type-A state)
* type A `(0,0,0,m+5, 2m+9)    ⊢⁺ (0,0,0, 8m+38, 16m+74)`   (a type-B state)

Because every reachable canonical state has `E ∈ {2D-2, 2D-1}` it always satisfies
`E < 2D`, whereas halting from `(0,0,0,D,E)` requires `E ≥ 2D` with `D+E ≡ 0`
(mod 3). Neither type-A nor type-B states ever meet `D+E ≡ 0 (mod 3)` and both keep
`E < 2D`, so the orbit provably never reaches a halting configuration.

## What is proven

`macroB` and `macroA` are the two canonical→next-canonical macro-steps of the
2-cycle; `macro30` bootstraps `(0,0,0,30,65)` into the family at `(0,0,0,254,506)`.
They are assembled from the reusable phase lemmas `r4d`, `chain2`, `chain3`, `r4c`,
`chain5`, `chain6`, `chain7`. `progress_nonhalt` closes the argument on the union
of the type-A and type-B families.

Author: Claude Opus 4.8
Tokens used: 180889
-/

namespace Sz23_694_unofficial_267

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a, b+3, c, d, e+1⟩
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d+1, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+2, c, d, e⟩
  | _ => none

/-! ## Single-step lemmas for symbolic `c` (the match discriminates on `c` first). -/

/-- R2 with symbolic `c`, `d = 0`. -/
theorem sR2 (a b c e : ℕ) : (⟨a+1, b+1, c, 0, e⟩ : Q) [fm]⊢ ⟨a, b, c+1, 0, e⟩ := by
  rcases c with _ | c <;> rfl

/-- R4 with symbolic `c`, `d = 0`. -/
theorem sR4c (a c e : ℕ) : (⟨a, 0, c, 0, e+1⟩ : Q) [fm]⊢ ⟨a+2, 0, c, 0, e⟩ := by
  rcases c with _ | c <;> rfl

/-- R5 with symbolic `c`, `b = d = e = 0`. -/
theorem sR5c (a c : ℕ) : (⟨a+1, 0, c, 0, 0⟩ : Q) [fm]⊢ ⟨a, 2, c, 0, 0⟩ := by
  rcases c with _ | c <;> rfl

/-- R5 with `c = 0`, symbolic `d`. -/
theorem sR5d (a d : ℕ) : (⟨a+1, 0, 0, d, 0⟩ : Q) [fm]⊢ ⟨a, 2, 0, d, 0⟩ := by rfl

/-! ## Phase lemmas. -/

/-- Phase 1 / 4a: drain register `e` by R4 (with `c = 0`). -/
theorem r4d : ∀ n a d, (⟨a, 0, 0, d, n⟩ : Q) [fm]⊢* ⟨a+2*n, 0, 0, d, 0⟩ := by
  intro n; induction n with
  | zero => intro a d; rw [show a+2*0 = a from by ring]; finish
  | succ n ih =>
    intro a d
    step fm
    apply stepStar_trans (ih (a+2) d)
    rw [show (a+2)+2*n = a+2*(n+1) from by ring]; finish

/-- Phase 4b: drain register `e` by R4 (with `d = 0`, `c` symbolic). -/
theorem r4c : ∀ n a c, (⟨a, 0, c, 0, n⟩ : Q) [fm]⊢* ⟨a+2*n, 0, c, 0, 0⟩ := by
  intro n; induction n with
  | zero => intro a c; rw [show a+2*0 = a from by ring]; finish
  | succ n ih =>
    intro a c
    apply stepStar_trans (step_stepStar (sR4c a c n))
    apply stepStar_trans (ih (a+2) c)
    rw [show (a+2)+2*n = a+2*(n+1) from by ring]; finish

/-- Phase 2: R5 then `[R2,R1]` rounds move register `d` into `b` and `e`. -/
theorem chain2 : ∀ k a b e, (⟨a+k, b+1, 0, k, e⟩ : Q) [fm]⊢* ⟨a, b+1+2*k, 0, 0, e+k⟩ := by
  intro k; induction k with
  | zero => intro a b e
            rw [show a+0 = a from by ring, show b+1+2*0 = b+1 from by ring,
                show e+0 = e from by ring]; finish
  | succ k ih =>
    intro a b e
    rw [show a+(k+1) = (a+k)+1 from by ring]
    step fm; step fm
    apply stepStar_trans (ih a (b+2) (e+1))
    rw [show (b+2)+1+2*k = b+1+2*(k+1) from by ring, show (e+1)+k = e+(k+1) from by ring]
    finish

/-- Phase 3: R2 chain draining register `b` into `c` (with `d = 0`). -/
theorem chain3 : ∀ k a c e, (⟨a+k, k, c, 0, e⟩ : Q) [fm]⊢* ⟨a, 0, c+k, 0, e⟩ := by
  intro k; induction k with
  | zero => intro a c e; rw [show a+0 = a from by ring, show c+0 = c from by ring]; finish
  | succ k ih =>
    intro a c e
    rw [show a+(k+1) = (a+k)+1 from by ring]
    apply stepStar_trans (step_stepStar (sR2 (a+k) k c e))
    apply stepStar_trans (ih a (c+1) e)
    rw [show (c+1)+k = c+(k+1) from by ring]; finish

/-- Phase 5: `[R5,R2,R2]` rounds convert register `a` into `c` (`a -= 3`, `c += 2`). -/
theorem chain5 : ∀ k a c, (⟨a+3*k, 0, c, 0, 0⟩ : Q) [fm]⊢* ⟨a, 0, c+2*k, 0, 0⟩ := by
  intro k; induction k with
  | zero => intro a c; rw [show a+3*0 = a from by ring, show c+2*0 = c from by ring]; finish
  | succ k ih =>
    intro a c
    rw [show a+3*(k+1) = ((a+3*k)+2)+1 from by ring]
    apply stepStar_trans (step_stepStar (sR5c ((a+3*k)+2) c))
    apply stepStar_trans (step_stepStar (sR2 ((a+3*k)+1) 1 c 0))
    apply stepStar_trans (step_stepStar (sR2 (a+3*k) 0 (c+1) 0))
    apply stepStar_trans (ih a (c+2))
    rw [show (c+2)+2*k = c+2*(k+1) from by ring]; finish

/-- Phase 6: `[R3,R1]` rounds move register `c` into `b` and `e`. -/
theorem chain6 : ∀ k b e, (⟨0, b+1, k, 0, e⟩ : Q) [fm]⊢* ⟨0, b+1+2*k, 0, 0, e+2*k⟩ := by
  intro k; induction k with
  | zero => intro b e
            rw [show b+1+2*0 = b+1 from by ring, show e+2*0 = e from by ring]; finish
  | succ k ih =>
    intro b e
    step fm; step fm
    apply stepStar_trans (ih (b+2) (e+2))
    rw [show (b+2)+1+2*k = b+1+2*(k+1) from by ring, show (e+2)+2*k = e+2*(k+1) from by ring]
    finish

/-- Phase 7: R3 chain draining register `b` into `d` and `e` (with `c = 0`). -/
theorem chain7 : ∀ k d e, (⟨0, k, 0, d, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, d+k, e+k⟩ := by
  intro k; induction k with
  | zero => intro d e; rw [show d+0 = d from by ring, show e+0 = e from by ring]; finish
  | succ k ih =>
    intro d e
    step fm
    apply stepStar_trans (ih (d+1) (e+1))
    rw [show (d+1)+k = d+(k+1) from by ring, show (e+1)+k = e+(k+1) from by ring]; finish

/-! ## Macro-steps. -/

/-- Type-B macro: `(0,0,0,m+7,2m+12) ⊢⁺ (0,0,0,8m+51,16m+101)` (lands on a type-A state). -/
theorem macroB (m : ℕ) :
    (⟨0, 0, 0, m+7, 2*m+12⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 8*m+51, 16*m+101⟩ := by
  have h : (⟨0, 0, 0, m+7, 2*m+12⟩ : Q) [fm]⊢* ⟨0, 0, 0, 8*m+51, 16*m+101⟩ := by
    apply stepStar_trans (r4d (2*m+12) 0 (m+7))
    rw [show (0:ℕ)+2*(2*m+12) = (4*m+23)+1 from by ring]
    apply stepStar_trans (step_stepStar (sR5d (4*m+23) (m+7)))
    rw [show 4*m+23 = (3*m+16)+(m+7) from by ring]
    apply stepStar_trans (chain2 (m+7) (3*m+16) 1 0)
    rw [show (3*m+16) = m+(2*m+16) from by ring, show 1+1+2*(m+7) = 2*m+16 from by ring,
        show (0:ℕ)+(m+7) = m+7 from by ring]
    apply stepStar_trans (chain3 (2*m+16) m 0 (m+7))
    rw [show (0:ℕ)+(2*m+16) = 2*m+16 from by ring]
    apply stepStar_trans (r4c (m+7) m (2*m+16))
    rw [show m+2*(m+7) = 2+3*(m+4) from by ring]
    apply stepStar_trans (chain5 (m+4) 2 (2*m+16))
    rw [show (2*m+16)+2*(m+4) = 4*m+24 from by ring]
    apply stepStar_trans (step_stepStar (sR5c 1 (4*m+24)))
    apply stepStar_trans (step_stepStar (sR2 0 1 (4*m+24) 0))
    rw [show 4*m+24+1 = 4*m+25 from by ring]
    apply stepStar_trans (chain6 (4*m+25) 0 0)
    rw [show (0:ℕ)+1+2*(4*m+25) = 8*m+51 from by ring, show (0:ℕ)+2*(4*m+25) = 8*m+50 from by ring]
    apply stepStar_trans (chain7 (8*m+51) 0 (8*m+50))
    rw [show (0:ℕ)+(8*m+51) = 8*m+51 from by ring, show (8*m+50)+(8*m+51) = 16*m+101 from by ring]
    finish
  exact stepStar_stepPlus h (by intro heq; simp only [Prod.mk.injEq] at heq; omega)

/-- Type-A macro: `(0,0,0,m+5,2m+9) ⊢⁺ (0,0,0,8m+38,16m+74)` (lands on a type-B state). -/
theorem macroA (m : ℕ) :
    (⟨0, 0, 0, m+5, 2*m+9⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 8*m+38, 16*m+74⟩ := by
  have h : (⟨0, 0, 0, m+5, 2*m+9⟩ : Q) [fm]⊢* ⟨0, 0, 0, 8*m+38, 16*m+74⟩ := by
    apply stepStar_trans (r4d (2*m+9) 0 (m+5))
    rw [show (0:ℕ)+2*(2*m+9) = (4*m+17)+1 from by ring]
    apply stepStar_trans (step_stepStar (sR5d (4*m+17) (m+5)))
    rw [show 4*m+17 = (3*m+12)+(m+5) from by ring]
    apply stepStar_trans (chain2 (m+5) (3*m+12) 1 0)
    rw [show (3*m+12) = m+(2*m+12) from by ring, show 1+1+2*(m+5) = 2*m+12 from by ring,
        show (0:ℕ)+(m+5) = m+5 from by ring]
    apply stepStar_trans (chain3 (2*m+12) m 0 (m+5))
    rw [show (0:ℕ)+(2*m+12) = 2*m+12 from by ring]
    apply stepStar_trans (r4c (m+5) m (2*m+12))
    rw [show m+2*(m+5) = 1+3*(m+3) from by ring]
    apply stepStar_trans (chain5 (m+3) 1 (2*m+12))
    rw [show (2*m+12)+2*(m+3) = 4*m+18 from by ring]
    apply stepStar_trans (step_stepStar (sR5c 0 (4*m+18)))
    apply stepStar_trans (chain6 (4*m+18) 1 0)
    rw [show 1+1+2*(4*m+18) = 8*m+38 from by ring, show (0:ℕ)+2*(4*m+18) = 8*m+36 from by ring]
    apply stepStar_trans (chain7 (8*m+38) 0 (8*m+36))
    rw [show (0:ℕ)+(8*m+38) = 8*m+38 from by ring, show (8*m+36)+(8*m+38) = 16*m+74 from by ring]
    finish
  exact stepStar_stepPlus h (by intro heq; simp only [Prod.mk.injEq] at heq; omega)

/-- Entry macro: `(0,0,0,30,65) ⊢⁺ (0,0,0,254,506)` (a type-B state, `m = 247`). -/
theorem macro30 : (⟨0, 0, 0, 30, 65⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 254, 506⟩ := by
  have h : (⟨0, 0, 0, 30, 65⟩ : Q) [fm]⊢* ⟨0, 0, 0, 254, 506⟩ := by
    apply stepStar_trans (r4d 65 0 30)
    rw [show (0:ℕ)+2*65 = 129+1 from by ring]
    apply stepStar_trans (step_stepStar (sR5d 129 30))
    rw [show (129:ℕ) = 99+30 from by ring]
    apply stepStar_trans (chain2 30 99 1 0)
    rw [show (99:ℕ) = 37+62 from by ring, show 1+1+2*30 = 62 from by ring,
        show (0:ℕ)+30 = 30 from by ring]
    apply stepStar_trans (chain3 62 37 0 30)
    rw [show (0:ℕ)+62 = 62 from by ring]
    apply stepStar_trans (r4c 30 37 62)
    rw [show 37+2*30 = 1+3*32 from by ring]
    apply stepStar_trans (chain5 32 1 62)
    rw [show (62:ℕ)+2*32 = 126 from by ring]
    apply stepStar_trans (step_stepStar (sR5c 0 126))
    apply stepStar_trans (chain6 126 1 0)
    rw [show 1+1+2*126 = 254 from by ring, show (0:ℕ)+2*126 = 252 from by ring]
    apply stepStar_trans (chain7 254 0 252)
    rw [show (0:ℕ)+254 = 254 from by ring, show (252:ℕ)+254 = 506 from by ring]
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

end Sz23_694_unofficial_267
