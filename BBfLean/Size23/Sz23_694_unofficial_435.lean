import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #435: [54/35, 5/33, 14/3, 121/2, 9/11]

Vector representation:
```
 1  3 -1 -1  0
 0 -1  1  0 -1
 1 -1  0  1  0
-1  0  0  0  2
 0  2  0  0 -1
```

This Fractran program doesn't halt.

## Orbit structure

Machine #435 is a fraction-order permutation of the cluster 379/421/422/430/435/436,
but the priority flip changes the induced canonical map: instead of the cluster's
`E = 2D` behaviour, #435 runs through the canonical family `(0,0,0,D,E)` with `E ≈ 4D`,
settling into a clean 2-cycle between two affine families with `E = 4D-2` (type A) and
`E = 4D-4` (type B):

* type A `(0,0,0,m+5, 4m+18)  ⊢⁺ (0,0,0, 8m+38, 32m+148)` (a type-B state)
* type B `(0,0,0,m+7, 4m+24)  ⊢⁺ (0,0,0, 8m+51, 32m+202)` (a type-A state)

Each macro drains `E` into `b` (`R5`), moves `d` into `c` via interleaved `[R2,R1]`
rounds, converts `b` into `c` with an `R2`-chain, drains `a` (`R4`), spins `c` upward
with `[R5,R2,R2]` rounds, rebuilds a large `(a,b)` pair with `[R3,R1]` rounds, and
finally drains `b` into `(a,d)` (`R3`) and `a` into `e` (`R4`) to land on the next
canonical state. Because every reachable canonical state has `E ∈ {4D-4, 4D-2}` it
always satisfies `E ≥ 1` and `D ≥ 1`; halting would require draining to a dead
`(0,0,0,D,0)` / `(0,0,c,0,0)`, which the type-A/type-B 2-cycle never reaches, so the
orbit provably never halts.

## What is proven

`macroA` and `macroB` are the two canonical→next-canonical macro-steps of the 2-cycle,
assembled from the reusable phase lemmas `p2`, `p3`, `r4c`, `p5`, `p6`, `r3drain`,
`r4d`. From `c₀` the orbit reaches the transient state `(0,0,0,14,58)` in 81 steps; the
one-off `macro14` maps it into the cycle at the type-A state `(0,0,0,115,458)`, and
`progress_nonhalt` closes the argument on the union of the type-A and type-B families.

Author: Claude
Tokens used: 157454
-/

namespace Sz23_694_unofficial_435

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a+1, b+3, c, d, e⟩
  | ⟨a, b+1, c, d, e+1⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+1, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d, e+2⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b+2, c, d, e⟩
  | _ => none

/-! ## Single-step lemmas. -/

/-- R1: `c,d → a+1,b+3`. -/
theorem sR1 (a b c d e : ℕ) : (⟨a, b, c+1, d+1, e⟩ : Q) [fm]⊢ ⟨a+1, b+3, c, d, e⟩ := by rfl

/-- R2 with `c = 0`: `b,e → c+1`. -/
theorem sR2c0 (a b d e : ℕ) : (⟨a, b+1, 0, d, e+1⟩ : Q) [fm]⊢ ⟨a, b, 1, d, e⟩ := by rfl

/-- R2 with `d = 0`, `c` symbolic: `b,e → c+1`. -/
theorem sR2d0 (a b c e : ℕ) : (⟨a, b+1, c, 0, e+1⟩ : Q) [fm]⊢ ⟨a, b, c+1, 0, e⟩ := by
  rcases c with _ | c <;> rfl

/-- R3 with `d = e = 0`, `c` symbolic: `b → a+1,d+1`. -/
theorem sR3 (a b c : ℕ) : (⟨a, b+1, c, 0, 0⟩ : Q) [fm]⊢ ⟨a+1, b, c, 1, 0⟩ := by
  rcases c with _ | c <;> rfl

/-- R3 with `c = e = 0`, `d` symbolic: `b → a+1,d+1`. -/
theorem sR3drain (a b d : ℕ) : (⟨a, b+1, 0, d, 0⟩ : Q) [fm]⊢ ⟨a+1, b, 0, d+1, 0⟩ := by rfl

/-- R4 with `b = d = 0`, `c` symbolic: `a → e+2`. -/
theorem sR4c (a c e : ℕ) : (⟨a+1, 0, c, 0, e⟩ : Q) [fm]⊢ ⟨a, 0, c, 0, e+2⟩ := by
  rcases c with _ | c <;> rcases e with _ | e <;> rfl

/-- R4 with `b = c = 0`, `d` symbolic: `a → e+2`. -/
theorem sR4d (a d e : ℕ) : (⟨a+1, 0, 0, d, e⟩ : Q) [fm]⊢ ⟨a, 0, 0, d, e+2⟩ := by
  rcases d with _ | d <;> rcases e with _ | e <;> rfl

/-- R5 with `a = b = c = 0`, `d` symbolic: `e → b+2`. -/
theorem sR5open (d e : ℕ) : (⟨0, 0, 0, d, e+1⟩ : Q) [fm]⊢ ⟨0, 2, 0, d, e⟩ := by rfl

/-- R5 with `a = b = d = 0`, `c` symbolic: `e → b+2`. -/
theorem sR5c (c e : ℕ) : (⟨0, 0, c, 0, e+1⟩ : Q) [fm]⊢ ⟨0, 2, c, 0, e⟩ := by
  rcases c with _ | c <;> rfl

/-! ## Phase lemmas. -/

/-- Phase 2: `[R2,R1]` rounds move `d` into `a` while growing `b` (each round
`a += 1`, `b += 2`, `d -= 1`, `e -= 1`; kept at `c = 0`). -/
theorem p2 : ∀ k a B e, (⟨a, B+2, 0, k, e+k⟩ : Q) [fm]⊢* ⟨a+k, B+2+2*k, 0, 0, e⟩ := by
  intro k; induction k with
  | zero => intro a B e
            rw [show e+0 = e from by ring, show a+0 = a from by ring,
                show B+2+2*0 = B+2 from by ring]; finish
  | succ k ih =>
    intro a B e
    rw [show e+(k+1) = (e+k)+1 from by ring]
    apply stepStar_trans (step_stepStar (sR2c0 a (B+1) (k+1) (e+k)))
    apply stepStar_trans (step_stepStar (sR1 a (B+1) 0 k (e+k)))
    apply stepStar_trans (ih (a+1) (B+2) e)
    rw [show (a+1)+k = a+(k+1) from by ring, show (B+2)+2+2*k = B+2+2*(k+1) from by ring]
    finish

/-- Phase 3: `R2`-chain converts register `b` into `c` (`b -= 1`, `c += 1`, `e -= 1`;
kept at `d = 0`). -/
theorem p3 : ∀ k a c e, (⟨a, k, c, 0, e+k⟩ : Q) [fm]⊢* ⟨a, 0, c+k, 0, e⟩ := by
  intro k; induction k with
  | zero => intro a c e; rw [show e+0 = e from by ring, show c+0 = c from by ring]; finish
  | succ k ih =>
    intro a c e
    rw [show e+(k+1) = (e+k)+1 from by ring]
    apply stepStar_trans (step_stepStar (sR2d0 a k c (e+k)))
    apply stepStar_trans (ih a (c+1) e)
    rw [show (c+1)+k = c+(k+1) from by ring]; finish

/-- Phase 4: `R4`-drain of register `a` (with `b = d = 0`, `c` symbolic). -/
theorem r4c : ∀ n c e, (⟨n, 0, c, 0, e⟩ : Q) [fm]⊢* ⟨0, 0, c, 0, e+2*n⟩ := by
  intro n; induction n with
  | zero => intro c e; rw [show e+2*0 = e from by ring]; finish
  | succ n ih =>
    intro c e
    apply stepStar_trans (step_stepStar (sR4c n c e))
    apply stepStar_trans (ih c (e+2))
    rw [show (e+2)+2*n = e+2*(n+1) from by ring]; finish

/-- Phase 5: `[R5,R2,R2]` rounds grow `c` while draining `e` (each round `c += 2`,
`e -= 3`; kept at `a = b = d = 0`). -/
theorem p5 : ∀ k c e, (⟨0, 0, c, 0, e+3*k⟩ : Q) [fm]⊢* ⟨0, 0, c+2*k, 0, e⟩ := by
  intro k; induction k with
  | zero => intro c e; rw [show e+3*0 = e from by ring, show c+2*0 = c from by ring]; finish
  | succ k ih =>
    intro c e
    rw [show e+3*(k+1) = ((e+3*k)+2)+1 from by ring]
    apply stepStar_trans (step_stepStar (sR5c c ((e+3*k)+2)))
    apply stepStar_trans (step_stepStar (sR2d0 0 1 c (e+3*k+1)))
    apply stepStar_trans (step_stepStar (sR2d0 0 0 (c+1) (e+3*k)))
    apply stepStar_trans (ih (c+2) e)
    rw [show (c+2)+2*k = c+2*(k+1) from by ring]; finish

/-- Phase 6: `[R3,R1]` rounds grow `a` and `b` while draining `c` (each round
`a += 2`, `b += 2`, `c -= 1`; kept at `d = e = 0`). -/
theorem p6 : ∀ k a B, (⟨a, B+1, k, 0, 0⟩ : Q) [fm]⊢* ⟨a+2*k, B+1+2*k, 0, 0, 0⟩ := by
  intro k; induction k with
  | zero => intro a B
            rw [show a+2*0 = a from by ring, show B+1+2*0 = B+1 from by ring]; finish
  | succ k ih =>
    intro a B
    apply stepStar_trans (step_stepStar (sR3 a B (k+1)))
    apply stepStar_trans (step_stepStar (sR1 (a+1) B k 0 0))
    apply stepStar_trans (ih (a+2) (B+2))
    rw [show (a+2)+2*k = a+2*(k+1) from by ring,
        show (B+2)+1+2*k = B+1+2*(k+1) from by ring]; finish

/-- Phase 7: `R3`-drain of register `b` into `a` and `d` (with `c = e = 0`). -/
theorem r3drain : ∀ n A d, (⟨A, n, 0, d, 0⟩ : Q) [fm]⊢* ⟨A+n, 0, 0, d+n, 0⟩ := by
  intro n; induction n with
  | zero => intro A d; rw [show A+0 = A from by ring, show d+0 = d from by ring]; finish
  | succ n ih =>
    intro A d
    apply stepStar_trans (step_stepStar (sR3drain A n d))
    apply stepStar_trans (ih (A+1) (d+1))
    rw [show (A+1)+n = A+(n+1) from by ring, show (d+1)+n = d+(n+1) from by ring]; finish

/-- Phase 8: `R4`-drain of register `a` into `e` (with `b = c = 0`, `d` symbolic). -/
theorem r4d : ∀ n d e, (⟨n, 0, 0, d, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, d, e+2*n⟩ := by
  intro n; induction n with
  | zero => intro d e; rw [show e+2*0 = e from by ring]; finish
  | succ n ih =>
    intro d e
    apply stepStar_trans (step_stepStar (sR4d n d e))
    apply stepStar_trans (ih d (e+2))
    rw [show (e+2)+2*n = e+2*(n+1) from by ring]; finish

/-! ## Macro-steps. -/

/-- Type-A macro: `(0,0,0,m+5,4m+18) ⊢⁺ (0,0,0,8m+38,32m+148)` (lands on a type-B state). -/
theorem macroA (m : ℕ) :
    (⟨0, 0, 0, m+5, 4*m+18⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 8*m+38, 32*m+148⟩ := by
  have h : (⟨0, 0, 0, m+5, 4*m+18⟩ : Q) [fm]⊢* ⟨0, 0, 0, 8*m+38, 32*m+148⟩ := by
    rw [show 4*m+18 = (4*m+17)+1 from by ring]
    apply stepStar_trans (step_stepStar (sR5open (m+5) (4*m+17)))
    rw [show 4*m+17 = (3*m+12)+(m+5) from by ring]
    apply stepStar_trans (p2 (m+5) 0 0 (3*m+12))
    rw [show (0:ℕ)+(m+5) = m+5 from by ring, show (0:ℕ)+2+2*(m+5) = 2*m+12 from by ring,
        show 3*m+12 = m+(2*m+12) from by ring]
    apply stepStar_trans (p3 (2*m+12) (m+5) 0 m)
    rw [show (0:ℕ)+(2*m+12) = 2*m+12 from by ring]
    apply stepStar_trans (r4c (m+5) (2*m+12) m)
    rw [show m+2*(m+5) = (3*m+10) from by ring, show 3*m+10 = 1+3*(m+3) from by ring]
    apply stepStar_trans (p5 (m+3) (2*m+12) 1)
    rw [show (2*m+12)+2*(m+3) = 4*m+18 from by ring]
    apply stepStar_trans (step_stepStar (sR5c (4*m+18) 0))
    apply stepStar_trans (p6 (4*m+18) 0 1)
    rw [show (0:ℕ)+2*(4*m+18) = 8*m+36 from by ring,
        show (1:ℕ)+1+2*(4*m+18) = 8*m+38 from by ring]
    apply stepStar_trans (r3drain (8*m+38) (8*m+36) 0)
    rw [show (8*m+36)+(8*m+38) = 16*m+74 from by ring, show (0:ℕ)+(8*m+38) = 8*m+38 from by ring]
    apply stepStar_trans (r4d (16*m+74) (8*m+38) 0)
    rw [show (0:ℕ)+2*(16*m+74) = 32*m+148 from by ring]; finish
  exact stepStar_stepPlus h (by intro heq; simp only [Prod.mk.injEq] at heq; omega)

/-- Type-B macro: `(0,0,0,m+7,4m+24) ⊢⁺ (0,0,0,8m+51,32m+202)` (lands on a type-A state). -/
theorem macroB (m : ℕ) :
    (⟨0, 0, 0, m+7, 4*m+24⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 8*m+51, 32*m+202⟩ := by
  have h : (⟨0, 0, 0, m+7, 4*m+24⟩ : Q) [fm]⊢* ⟨0, 0, 0, 8*m+51, 32*m+202⟩ := by
    rw [show 4*m+24 = (4*m+23)+1 from by ring]
    apply stepStar_trans (step_stepStar (sR5open (m+7) (4*m+23)))
    rw [show 4*m+23 = (3*m+16)+(m+7) from by ring]
    apply stepStar_trans (p2 (m+7) 0 0 (3*m+16))
    rw [show (0:ℕ)+(m+7) = m+7 from by ring, show (0:ℕ)+2+2*(m+7) = 2*m+16 from by ring,
        show 3*m+16 = m+(2*m+16) from by ring]
    apply stepStar_trans (p3 (2*m+16) (m+7) 0 m)
    rw [show (0:ℕ)+(2*m+16) = 2*m+16 from by ring]
    apply stepStar_trans (r4c (m+7) (2*m+16) m)
    rw [show m+2*(m+7) = (3*m+14) from by ring, show 3*m+14 = 2+3*(m+4) from by ring]
    apply stepStar_trans (p5 (m+4) (2*m+16) 2)
    rw [show (2*m+16)+2*(m+4) = 4*m+24 from by ring]
    apply stepStar_trans (step_stepStar (sR5c (4*m+24) 1))
    apply stepStar_trans (step_stepStar (sR2d0 0 1 (4*m+24) 0))
    rw [show (4*m+24)+1 = 4*m+25 from by ring]
    apply stepStar_trans (p6 (4*m+25) 0 0)
    rw [show (0:ℕ)+2*(4*m+25) = 8*m+50 from by ring,
        show (0:ℕ)+1+2*(4*m+25) = 8*m+51 from by ring]
    apply stepStar_trans (r3drain (8*m+51) (8*m+50) 0)
    rw [show (8*m+50)+(8*m+51) = 16*m+101 from by ring, show (0:ℕ)+(8*m+51) = 8*m+51 from by ring]
    apply stepStar_trans (r4d (16*m+101) (8*m+51) 0)
    rw [show (0:ℕ)+2*(16*m+101) = 32*m+202 from by ring]; finish
  exact stepStar_stepPlus h (by intro heq; simp only [Prod.mk.injEq] at heq; omega)

/-- Entry macro: `(0,0,0,14,58) ⊢⁺ (0,0,0,115,458)` (a type-A state, `m = 110`). -/
theorem macro14 : (⟨0, 0, 0, 14, 58⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 115, 458⟩ := by
  have h : (⟨0, 0, 0, 14, 58⟩ : Q) [fm]⊢* ⟨0, 0, 0, 115, 458⟩ := by
    apply stepStar_trans (step_stepStar (sR5open 14 57))
    rw [show (57:ℕ) = 43+14 from by ring]
    apply stepStar_trans (p2 14 0 0 43)
    rw [show (0:ℕ)+14 = 14 from by ring, show (0:ℕ)+2+2*14 = 30 from by ring,
        show (43:ℕ) = 13+30 from by ring]
    apply stepStar_trans (p3 30 14 0 13)
    rw [show (0:ℕ)+30 = 30 from by ring]
    apply stepStar_trans (r4c 14 30 13)
    rw [show (13:ℕ)+2*14 = 41 from by ring, show (41:ℕ) = 2+3*13 from by ring]
    apply stepStar_trans (p5 13 30 2)
    rw [show (30:ℕ)+2*13 = 56 from by ring]
    apply stepStar_trans (step_stepStar (sR5c 56 1))
    apply stepStar_trans (step_stepStar (sR2d0 0 1 56 0))
    rw [show (56:ℕ)+1 = 57 from by ring]
    apply stepStar_trans (p6 57 0 0)
    rw [show (0:ℕ)+2*57 = 114 from by ring, show (0:ℕ)+1+2*57 = 115 from by ring]
    apply stepStar_trans (r3drain 115 114 0)
    rw [show (114:ℕ)+115 = 229 from by ring, show (0:ℕ)+115 = 115 from by ring]
    apply stepStar_trans (r4d 229 115 0)
    rw [show (0:ℕ)+2*229 = 458 from by ring]; finish
  exact stepStar_stepPlus h (by intro heq; simp only [Prod.mk.injEq] at heq; omega)

/-! ## Non-halting. -/

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨0, 0, 0, 14, 58⟩ : Q)) (by execute fm 81)
  apply stepStar_not_halts_not_halts (c₂ := (⟨0, 0, 0, 115, 458⟩ : Q)) (stepPlus_stepStar macro14)
  apply progress_nonhalt (P := fun q ↦ (∃ m, q = (⟨0, 0, 0, m+7, 4*m+24⟩ : Q)) ∨
      (∃ m, q = (⟨0, 0, 0, m+5, 4*m+18⟩ : Q)))
  · rintro c (⟨m, rfl⟩ | ⟨m, rfl⟩)
    · exact ⟨⟨0, 0, 0, 8*m+51, 32*m+202⟩,
        Or.inr ⟨8*m+46, by simp only [Prod.mk.injEq, true_and]; omega⟩, macroB m⟩
    · exact ⟨⟨0, 0, 0, 8*m+38, 32*m+148⟩,
        Or.inl ⟨8*m+31, by simp only [Prod.mk.injEq, true_and]; omega⟩, macroA m⟩
  · exact Or.inr ⟨110, by norm_num⟩

end Sz23_694_unofficial_435
