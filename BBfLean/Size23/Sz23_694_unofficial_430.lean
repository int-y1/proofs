import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #430: [5/6, 88/35, 77/2, 9/11, 4/3]

Vector representation:
```
-1 -1  1  0  0
 3  0 -1 -1  1
-1  0  0  1  1
 0  2  0  0 -1
 2 -1  0  0  0
```

This Fractran program doesn't halt.

## Orbit structure

This machine belongs to cluster 379/421/422/430/435/436, all of which share the same
canonical `(d,e)`-map. The orbit runs through the canonical family `(0,0,0,D,E)` and
settles into a clean 2-cycle between two affine families with `E = 2D-1` (type A) and
`E = 2D-2` (type B):

* type A `(0,0,0,m+5, 2m+9)   ⊢⁺ (0,0,0, 8m+38, 16m+74)`  (a type-B state)
* type B `(0,0,0,m+7, 2m+12)  ⊢⁺ (0,0,0, 8m+51, 16m+101)` (a type-A state)

#430 differs from the already-proven #421 only by a fraction-order swap that flips the
priority of the `c,d→a+3,e` rule and the `a→d,e` rule. This leaves the induced
canonical→canonical map identical (canonical states have `a=b=c=0`), but the internal
path of each macro is genuinely different. Each macro first drains `E` into `b` (rule
`R4`), interleaved `[R2,R1,R1,R1]` rounds move `d` into `c` while draining `b`, a second
`R4` drain plus `[R5,R1,R1]` rounds convert `b` into `c`, then interleaved `[R3,R2]`
rounds (the `spin` phase) grow `a` while draining `c`, and finally a run of `R3` refills
`(D,E)` from `a`. Because every reachable canonical state has `E ∈ {2D-2, 2D-1}` it
always satisfies `E < 2D`, whereas halting would require draining to a dead
`(0,0,0,D,0)` / `(0,0,c,0,0)`; the type-A/type-B 2-cycle never reaches such a state, so
the orbit provably never halts.

## What is proven

`macroA` and `macroB` are the two canonical→next-canonical macro-steps of the 2-cycle,
assembled from the reusable phase lemmas `r4d`, `open5`, `p3`, `r4c`, `chain5`, `spin`,
`r3drain`. From `c₀` the orbit reaches the type-A state `(0,0,0,15,29)` in 53 steps, and
`progress_nonhalt` closes the argument on the union of the type-A and type-B families.

Author: Claude
Tokens used: 87152
-/

namespace Sz23_694_unofficial_430

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a+3, b, c, d, e+1⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+1, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | _ => none

/-! ## Single-step lemmas. -/

/-- R1: `a,b → c`. -/
theorem sR1 (a b c d e : ℕ) : (⟨a+1, b+1, c, d, e⟩ : Q) [fm]⊢ ⟨a, b, c+1, d, e⟩ := by rfl

/-- R2 (`c,d → a+3, e`) with `a = 0`. -/
theorem sR2a0 (b c d e : ℕ) : (⟨0, b, c+1, d+1, e⟩ : Q) [fm]⊢ ⟨3, b, c, d, e+1⟩ := by rfl

/-- R2 (`c,d → a+3, e`) with `b = 0`, `a` symbolic. -/
theorem sR2b0 (a c d e : ℕ) : (⟨a, 0, c+1, d+1, e⟩ : Q) [fm]⊢ ⟨a+3, 0, c, d, e+1⟩ := by
  rcases a with _ | a <;> rfl

/-- R3 (`a → d,e`) with `b = d = 0`, `c` symbolic. -/
theorem sR3d0 (a c e : ℕ) : (⟨a+1, 0, c, 0, e⟩ : Q) [fm]⊢ ⟨a, 0, c, 1, e+1⟩ := by
  rcases c with _ | c <;> rfl

/-- R3 (`a → d,e`) with `b = c = 0`, `d` symbolic. -/
theorem sR3c0 (a d e : ℕ) : (⟨a+1, 0, 0, d, e⟩ : Q) [fm]⊢ ⟨a, 0, 0, d+1, e+1⟩ := by rfl

/-- R4 with `a = c = 0`: `e → b+2`. -/
theorem sR4 (b d e : ℕ) : (⟨0, b, 0, d, e+1⟩ : Q) [fm]⊢ ⟨0, b+2, 0, d, e⟩ := by rfl

/-- R4 with `a = d = 0`, `c` symbolic: `e → b+2`. -/
theorem sR4c (b c e : ℕ) : (⟨0, b, c, 0, e+1⟩ : Q) [fm]⊢ ⟨0, b+2, c, 0, e⟩ := by
  rcases c with _ | c <;> rfl

/-- R5 with `a = c = e = 0`, `d` symbolic: `b → a+2`. -/
theorem sR5d (b d : ℕ) : (⟨0, b+1, 0, d, 0⟩ : Q) [fm]⊢ ⟨2, b, 0, d, 0⟩ := by rfl

/-- R5 with `a = d = e = 0`, `c` symbolic: `b → a+2`. -/
theorem sR5c (b c : ℕ) : (⟨0, b+1, c, 0, 0⟩ : Q) [fm]⊢ ⟨2, b, c, 0, 0⟩ := by
  rcases c with _ | c <;> rfl

/-! ## Phase lemmas. -/

/-- Phase 1: drain register `e` by R4 (with `a = c = 0`). -/
theorem r4d : ∀ n b d, (⟨0, b, 0, d, n⟩ : Q) [fm]⊢* ⟨0, b+2*n, 0, d, 0⟩ := by
  intro n; induction n with
  | zero => intro b d; rw [show b+2*0 = b from by ring]; finish
  | succ n ih =>
    intro b d
    apply stepStar_trans (step_stepStar (sR4 b d n))
    apply stepStar_trans (ih (b+2) d)
    rw [show (b+2)+2*n = b+2*(n+1) from by ring]; finish

/-- Phase 4: drain register `e` by R4 (with `a = d = 0`, `c` symbolic). -/
theorem r4c : ∀ n b c, (⟨0, b, c, 0, n⟩ : Q) [fm]⊢* ⟨0, b+2*n, c, 0, 0⟩ := by
  intro n; induction n with
  | zero => intro b c; rw [show b+2*0 = b from by ring]; finish
  | succ n ih =>
    intro b c
    apply stepStar_trans (step_stepStar (sR4c b c n))
    apply stepStar_trans (ih (b+2) c)
    rw [show (b+2)+2*n = b+2*(n+1) from by ring]; finish

/-- Opening: R5 then `[R1,R1]` transform `(0,B+3,0,d,0)` into `(0,B,2,d,0)`. -/
theorem open5 (B d : ℕ) : (⟨0, B+3, 0, d, 0⟩ : Q) [fm]⊢* ⟨0, B, 2, d, 0⟩ := by
  apply stepStar_trans (step_stepStar (sR5d (B+2) d))
  apply stepStar_trans (step_stepStar (sR1 1 (B+1) 0 d 0))
  apply stepStar_trans (step_stepStar (sR1 0 B 1 d 0))
  finish

/-- Phase 3: `[R2,R1,R1,R1]` rounds drain register `d` into `c` (each round
`b -= 3`, `c += 2`, `d -= 1`, `e += 1`; kept at `a = 0`). -/
theorem p3 : ∀ k B c E, (⟨0, B+3*k, c+1, k, E⟩ : Q) [fm]⊢* ⟨0, B, c+1+2*k, 0, E+k⟩ := by
  intro k; induction k with
  | zero => intro B c E
            rw [show B+3*0 = B from by ring, show c+1+2*0 = c+1 from by ring,
                show E+0 = E from by ring]; finish
  | succ k ih =>
    intro B c E
    rw [show B+3*(k+1) = ((B+3*k)+3) from by ring]
    apply stepStar_trans (step_stepStar (sR2a0 ((B+3*k)+3) c k E))
    apply stepStar_trans (step_stepStar (sR1 2 ((B+3*k)+2) c k (E+1)))
    apply stepStar_trans (step_stepStar (sR1 1 ((B+3*k)+1) (c+1) k (E+1)))
    apply stepStar_trans (step_stepStar (sR1 0 (B+3*k) (c+2) k (E+1)))
    apply stepStar_trans (ih B (c+2) (E+1))
    rw [show (c+2)+1+2*k = c+1+2*(k+1) from by ring, show (E+1)+k = E+(k+1) from by ring]; finish

/-- Phase 5: `[R5,R1,R1]` rounds convert register `b` into `c` (`b -= 3`, `c += 2`). -/
theorem chain5 : ∀ k b c, (⟨0, b+3*k, c, 0, 0⟩ : Q) [fm]⊢* ⟨0, b, c+2*k, 0, 0⟩ := by
  intro k; induction k with
  | zero => intro b c; rw [show b+3*0 = b from by ring, show c+2*0 = c from by ring]; finish
  | succ k ih =>
    intro b c
    rw [show b+3*(k+1) = ((b+3*k)+2)+1 from by ring]
    apply stepStar_trans (step_stepStar (sR5c ((b+3*k)+2) c))
    apply stepStar_trans (step_stepStar (sR1 1 ((b+3*k)+1) c 0 0))
    apply stepStar_trans (step_stepStar (sR1 0 (b+3*k) (c+1) 0 0))
    apply stepStar_trans (ih b (c+2))
    rw [show (c+2)+2*k = c+2*(k+1) from by ring]; finish

/-- Phase 6: `[R3,R2]` rounds grow `a` while draining `c` (each round `a += 2`,
`c -= 1`, `e += 2`; kept at `b = d = 0`). -/
theorem spin : ∀ k A E, (⟨A+1, 0, k, 0, E⟩ : Q) [fm]⊢* ⟨A+1+2*k, 0, 0, 0, E+2*k⟩ := by
  intro k; induction k with
  | zero => intro A E
            rw [show A+1+2*0 = A+1 from by ring, show E+2*0 = E from by ring]; finish
  | succ k ih =>
    intro A E
    apply stepStar_trans (step_stepStar (sR3d0 A (k+1) E))
    apply stepStar_trans (step_stepStar (sR2b0 A k 0 (E+1)))
    apply stepStar_trans (ih (A+2) (E+2))
    rw [show (A+2)+1+2*k = A+1+2*(k+1) from by ring, show (E+2)+2*k = E+2*(k+1) from by ring]
    finish

/-- Phase 7: drain register `a` by R3 (`a → d,e`, with `b = c = 0`). -/
theorem r3drain : ∀ n d e, (⟨n, 0, 0, d, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, d+n, e+n⟩ := by
  intro n; induction n with
  | zero => intro d e; rw [show d+0 = d from by ring, show e+0 = e from by ring]; finish
  | succ n ih =>
    intro d e
    apply stepStar_trans (step_stepStar (sR3c0 n d e))
    apply stepStar_trans (ih (d+1) (e+1))
    rw [show (d+1)+n = d+(n+1) from by ring, show (e+1)+n = e+(n+1) from by ring]; finish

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
    apply stepStar_trans (spin (4*m+18) 1 0)
    rw [show 1+1+2*(4*m+18) = 8*m+38 from by ring, show (0:ℕ)+2*(4*m+18) = 8*m+36 from by ring]
    apply stepStar_trans (r3drain (8*m+38) 0 (8*m+36))
    rw [show (0:ℕ)+(8*m+38) = 8*m+38 from by ring, show (8*m+36)+(8*m+38) = 16*m+74 from by ring]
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
    apply stepStar_trans (step_stepStar (sR1 1 0 (4*m+24) 0 0))
    rw [show (4*m+24)+1 = 4*m+25 from by ring]
    apply stepStar_trans (spin (4*m+25) 0 0)
    rw [show (0:ℕ)+1+2*(4*m+25) = 8*m+51 from by ring, show (0:ℕ)+2*(4*m+25) = 8*m+50 from by ring]
    apply stepStar_trans (r3drain (8*m+51) 0 (8*m+50))
    rw [show (0:ℕ)+(8*m+51) = 8*m+51 from by ring, show (8*m+50)+(8*m+51) = 16*m+101 from by ring]
    finish
  exact stepStar_stepPlus h (by intro heq; simp only [Prod.mk.injEq] at heq; omega)

/-! ## Non-halting. -/

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨0, 0, 0, 15, 29⟩ : Q)) (by execute fm 53)
  apply progress_nonhalt (P := fun q ↦ (∃ m, q = (⟨0, 0, 0, m+7, 2*m+12⟩ : Q)) ∨
      (∃ m, q = (⟨0, 0, 0, m+5, 2*m+9⟩ : Q)))
  · rintro c (⟨m, rfl⟩ | ⟨m, rfl⟩)
    · exact ⟨⟨0, 0, 0, 8*m+51, 16*m+101⟩,
        Or.inr ⟨8*m+46, by simp only [Prod.mk.injEq, true_and]; omega⟩, macroB m⟩
    · exact ⟨⟨0, 0, 0, 8*m+38, 16*m+74⟩,
        Or.inl ⟨8*m+31, by simp only [Prod.mk.injEq, true_and]; omega⟩, macroA m⟩
  · exact Or.inr ⟨10, by norm_num⟩

end Sz23_694_unofficial_430
