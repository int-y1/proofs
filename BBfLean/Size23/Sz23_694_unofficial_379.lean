import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #379: [5/6, 297/35, 77/3, 4/11, 9/2]

Vector representation:
```
-1 -1  1  0  0
 0  3 -1 -1  1
 0 -1  0  1  1
 2  0  0  0 -1
-1  2  0  0  0
```

This Fractran program doesn't halt.

## Orbit structure

This machine has the same five rules as #267 but with the first two fractions
(`5/6` and `297/35`) swapped, which flips the *priority* of the `a,b → c` rule
(now `R1`) over the `c,d → b,e` rule (now `R2`). The internal path of every macro
therefore differs from #267, yet — because canonical states `(0,0,0,D,E)` have
`a=b=c=0` and the priority swap only matters when both `a,b ≥ 1` and `c,d ≥ 1` —
the induced canonical→canonical map is identical to #267.

From `c₀ = (1,0,0,0,0)` the orbit runs through the canonical family `(0,0,0,D,E)`.
After the transient `(2,2) ⊢⁺ (7,11) ⊢⁺ (30,65) ⊢⁺ (254,506)` it settles into a
clean 2-cycle between two affine families with `E = 2D-2` (type B) and `E = 2D-1`
(type A):

* type B `(0,0,0,m+7, 2m+12)  ⊢⁺ (0,0,0, 8m+51, 16m+101)`  (a type-A state)
* type A `(0,0,0,m+5, 2m+9)   ⊢⁺ (0,0,0, 8m+38, 16m+74)`   (a type-B state)

Each macro drains `E` into `a` (rule `R4`), then interleaved `[R1,R1,R1,R2]`
rounds move `d` into `c` while `a` shrinks, an `[R5,R1,R1]` chain converts `a`
into `c`, and an `[R3,R2]` chain plus a final `R3` drain rebuild `(D,E)`. Because
every reachable canonical state has `E ∈ {2D-2, 2D-1}` it always satisfies
`E < 2D`, whereas halting from `(0,0,0,D,E)` requires `E ≥ 2D` with `D+E ≡ 0`
(mod 3). Neither type-A nor type-B states ever meet those conditions, so the orbit
provably never reaches a halting configuration.

## What is proven

`macroB` and `macroA` are the two canonical→next-canonical macro-steps of the
2-cycle; `macro30` bootstraps `(0,0,0,30,65)` into the family at `(0,0,0,254,506)`.
They are assembled from the reusable phase lemmas `r4d`, `open5`, `p3b`, `r4c`,
`chain5`, `chain6`, `chain7`. `progress_nonhalt` closes the argument on the union
of the type-A and type-B families.

Author: Claude
Tokens used: 131264
-/

namespace Sz23_694_unofficial_379

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a, b+3, c, d, e+1⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d+1, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+2, c, d, e⟩
  | _ => none

/-! ## Single-step lemmas (arms may discriminate on symbolic registers). -/

/-- R1: `a,b → c`. -/
theorem sR1 (a b c d e : ℕ) : (⟨a+1, b+1, c, d, e⟩ : Q) [fm]⊢ ⟨a, b, c+1, d, e⟩ := by rfl

/-- R2 with `b = 0` (so R1 cannot fire), symbolic `a`. -/
theorem sR2b0 (a c d e : ℕ) : (⟨a, 0, c+1, d+1, e⟩ : Q) [fm]⊢ ⟨a, 3, c, d, e+1⟩ := by
  rcases a with _ | a <;> rfl

/-- R2 with `a = 0` (so R1 cannot fire), symbolic `b`. -/
theorem sR2a0 (b c d e : ℕ) : (⟨0, b, c+1, d+1, e⟩ : Q) [fm]⊢ ⟨0, b+3, c, d, e+1⟩ := by rfl

/-- R3 with `a = 0`, `d = 0` (so R1, R2 cannot fire), symbolic `c`. -/
theorem sR3d0 (b c e : ℕ) : (⟨0, b+1, c, 0, e⟩ : Q) [fm]⊢ ⟨0, b, c, 1, e+1⟩ := by
  rcases c with _ | c <;> rfl

/-- R4 with `b = d = 0`, symbolic `c`. -/
theorem sR4c (a c e : ℕ) : (⟨a, 0, c, 0, e+1⟩ : Q) [fm]⊢ ⟨a+2, 0, c, 0, e⟩ := by
  rcases a with _ | a <;> rcases c with _ | c <;> rfl

/-- R5 with `b = d = e = 0`, symbolic `c`. -/
theorem sR5c (a c : ℕ) : (⟨a+1, 0, c, 0, 0⟩ : Q) [fm]⊢ ⟨a, 2, c, 0, 0⟩ := by
  rcases c with _ | c <;> rfl

/-- R5 with `c = e = 0`, symbolic `d`. -/
theorem sR5d (a d : ℕ) : (⟨a+1, 0, 0, d, 0⟩ : Q) [fm]⊢ ⟨a, 2, 0, d, 0⟩ := by rfl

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

/-- Phase 4b: drain register `e` by R4 (with `b = d = 0`, `c` symbolic). -/
theorem r4c : ∀ n a c, (⟨a, 0, c, 0, n⟩ : Q) [fm]⊢* ⟨a+2*n, 0, c, 0, 0⟩ := by
  intro n; induction n with
  | zero => intro a c; rw [show a+2*0 = a from by ring]; finish
  | succ n ih =>
    intro a c
    apply stepStar_trans (step_stepStar (sR4c a c n))
    apply stepStar_trans (ih (a+2) c)
    rw [show (a+2)+2*n = a+2*(n+1) from by ring]; finish

/-- Opening: R5 then `[R1,R1,R2]` transform `(a+3,0,0,D+1,0)` into `(a,3,1,D,1)`. -/
theorem open5 (a D : ℕ) : (⟨a+3, 0, 0, D+1, 0⟩ : Q) [fm]⊢* ⟨a, 3, 1, D, 1⟩ := by
  apply stepStar_trans (step_stepStar (sR5d (a+2) (D+1)))
  apply stepStar_trans (step_stepStar (sR1 (a+1) 1 0 (D+1) 0))
  apply stepStar_trans (step_stepStar (sR1 a 0 1 (D+1) 0))
  apply stepStar_trans (step_stepStar (sR2b0 a 1 D 0))
  finish

/-- Phase 3b: `[R1,R1,R1,R2]` rounds drain register `d` into `c` (each round
`a -= 3`, `c += 2`, `d -= 1`, `e += 1`). -/
theorem p3b : ∀ k a c e, (⟨a+3*k, 3, c, k, e⟩ : Q) [fm]⊢* ⟨a, 3, c+2*k, 0, e+k⟩ := by
  intro k; induction k with
  | zero => intro a c e
            rw [show a+3*0 = a from by ring, show c+2*0 = c from by ring,
                show e+0 = e from by ring]; finish
  | succ k ih =>
    intro a c e
    rw [show a+3*(k+1) = ((a+3*k)+2)+1 from by ring]
    apply stepStar_trans (step_stepStar (sR1 ((a+3*k)+2) 2 c (k+1) e))
    apply stepStar_trans (step_stepStar (sR1 ((a+3*k)+1) 1 (c+1) (k+1) e))
    apply stepStar_trans (step_stepStar (sR1 (a+3*k) 0 (c+2) (k+1) e))
    apply stepStar_trans (step_stepStar (sR2b0 (a+3*k) (c+2) k e))
    apply stepStar_trans (ih a (c+2) (e+1))
    rw [show (c+2)+2*k = c+2*(k+1) from by ring, show (e+1)+k = e+(k+1) from by ring]; finish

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

/-- Phase 6: `[R3,R2]` rounds move register `c` into `b` and `e` (with `a = 0`). -/
theorem chain6 : ∀ k b e, (⟨0, b+1, k, 0, e⟩ : Q) [fm]⊢* ⟨0, b+1+2*k, 0, 0, e+2*k⟩ := by
  intro k; induction k with
  | zero => intro b e
            rw [show b+1+2*0 = b+1 from by ring, show e+2*0 = e from by ring]; finish
  | succ k ih =>
    intro b e
    apply stepStar_trans (step_stepStar (sR3d0 b (k+1) e))
    apply stepStar_trans (step_stepStar (sR2a0 b k 0 (e+1)))
    apply stepStar_trans (ih (b+2) (e+2))
    rw [show (b+2)+1+2*k = b+1+2*(k+1) from by ring, show (e+2)+2*k = e+2*(k+1) from by ring]
    finish

/-- Phase 7: R3 chain draining register `b` into `d` and `e` (with `a = c = 0`). -/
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
    rw [show (0:ℕ)+2*(2*m+12) = (4*m+21)+3 from by ring]
    apply stepStar_trans (open5 (4*m+21) (m+6))
    rw [show (4*m+21) = (m+3)+3*(m+6) from by ring]
    apply stepStar_trans (p3b (m+6) (m+3) 1 1)
    rw [show 1+2*(m+6) = 2*m+13 from by ring, show 1+(m+6) = m+7 from by ring]
    apply stepStar_trans (step_stepStar (sR1 (m+2) 2 (2*m+13) 0 (m+7)))
    apply stepStar_trans (step_stepStar (sR1 (m+1) 1 (2*m+14) 0 (m+7)))
    apply stepStar_trans (step_stepStar (sR1 m 0 (2*m+15) 0 (m+7)))
    apply stepStar_trans (r4c (m+7) m (2*m+16))
    rw [show m+2*(m+7) = 2+3*(m+4) from by ring]
    apply stepStar_trans (chain5 (m+4) 2 (2*m+16))
    rw [show (2*m+16)+2*(m+4) = 4*m+24 from by ring]
    apply stepStar_trans (step_stepStar (sR5c 1 (4*m+24)))
    apply stepStar_trans (step_stepStar (sR1 0 1 (4*m+24) 0 0))
    apply stepStar_trans (step_stepStar (sR3d0 0 (4*m+25) 0))
    apply stepStar_trans (step_stepStar (sR2b0 0 (4*m+24) 0 1))
    apply stepStar_trans (chain6 (4*m+24) 2 2)
    rw [show 2+1+2*(4*m+24) = 8*m+51 from by ring, show 2+2*(4*m+24) = 8*m+50 from by ring]
    apply stepStar_trans (chain7 (8*m+51) 0 (8*m+50))
    rw [show (0:ℕ)+(8*m+51) = 8*m+51 from by ring, show (8*m+50)+(8*m+51) = 16*m+101 from by ring]
    finish
  exact stepStar_stepPlus h (by intro heq; simp only [Prod.mk.injEq] at heq; omega)

/-- Type-A macro: `(0,0,0,m+5,2m+9) ⊢⁺ (0,0,0,8m+38,16m+74)` (lands on a type-B state). -/
theorem macroA (m : ℕ) :
    (⟨0, 0, 0, m+5, 2*m+9⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 8*m+38, 16*m+74⟩ := by
  have h : (⟨0, 0, 0, m+5, 2*m+9⟩ : Q) [fm]⊢* ⟨0, 0, 0, 8*m+38, 16*m+74⟩ := by
    apply stepStar_trans (r4d (2*m+9) 0 (m+5))
    rw [show (0:ℕ)+2*(2*m+9) = (4*m+15)+3 from by ring]
    apply stepStar_trans (open5 (4*m+15) (m+4))
    rw [show (4*m+15) = (m+3)+3*(m+4) from by ring]
    apply stepStar_trans (p3b (m+4) (m+3) 1 1)
    rw [show 1+2*(m+4) = 2*m+9 from by ring, show 1+(m+4) = m+5 from by ring]
    apply stepStar_trans (step_stepStar (sR1 (m+2) 2 (2*m+9) 0 (m+5)))
    apply stepStar_trans (step_stepStar (sR1 (m+1) 1 (2*m+10) 0 (m+5)))
    apply stepStar_trans (step_stepStar (sR1 m 0 (2*m+11) 0 (m+5)))
    apply stepStar_trans (r4c (m+5) m (2*m+12))
    rw [show m+2*(m+5) = 1+3*(m+3) from by ring]
    apply stepStar_trans (chain5 (m+3) 1 (2*m+12))
    rw [show (2*m+12)+2*(m+3) = 4*m+18 from by ring]
    apply stepStar_trans (step_stepStar (sR5c 0 (4*m+18)))
    apply stepStar_trans (step_stepStar (sR3d0 1 (4*m+18) 0))
    apply stepStar_trans (step_stepStar (sR2a0 1 (4*m+17) 0 1))
    apply stepStar_trans (chain6 (4*m+17) 3 2)
    rw [show 3+1+2*(4*m+17) = 8*m+38 from by ring, show 2+2*(4*m+17) = 8*m+36 from by ring]
    apply stepStar_trans (chain7 (8*m+38) 0 (8*m+36))
    rw [show (0:ℕ)+(8*m+38) = 8*m+38 from by ring, show (8*m+36)+(8*m+38) = 16*m+74 from by ring]
    finish
  exact stepStar_stepPlus h (by intro heq; simp only [Prod.mk.injEq] at heq; omega)

/-- Entry macro: `(0,0,0,30,65) ⊢⁺ (0,0,0,254,506)` (a type-B state, `m = 247`). -/
theorem macro30 : (⟨0, 0, 0, 30, 65⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 254, 506⟩ := by
  have h : (⟨0, 0, 0, 30, 65⟩ : Q) [fm]⊢* ⟨0, 0, 0, 254, 506⟩ := by
    apply stepStar_trans (r4d 65 0 30)
    rw [show (0:ℕ)+2*65 = 127+3 from by ring]
    apply stepStar_trans (open5 127 29)
    rw [show (127:ℕ) = 40+3*29 from by ring]
    apply stepStar_trans (p3b 29 40 1 1)
    rw [show 1+2*29 = 59 from by ring, show 1+29 = 30 from by ring]
    apply stepStar_trans (step_stepStar (sR1 39 2 59 0 30))
    apply stepStar_trans (step_stepStar (sR1 38 1 60 0 30))
    apply stepStar_trans (step_stepStar (sR1 37 0 61 0 30))
    apply stepStar_trans (r4c 30 37 62)
    rw [show 37+2*30 = 1+3*32 from by ring]
    apply stepStar_trans (chain5 32 1 62)
    rw [show (62:ℕ)+2*32 = 126 from by ring]
    apply stepStar_trans (step_stepStar (sR5c 0 126))
    apply stepStar_trans (step_stepStar (sR3d0 1 126 0))
    apply stepStar_trans (step_stepStar (sR2a0 1 125 0 1))
    apply stepStar_trans (chain6 125 3 2)
    rw [show 3+1+2*125 = 254 from by ring, show 2+2*125 = 252 from by ring]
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

end Sz23_694_unofficial_379
