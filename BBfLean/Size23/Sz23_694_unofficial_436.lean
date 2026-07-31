import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #436: [56/15, 3/22, 35/2, 121/7, 4/11]

Vector representation:
```
 3 -1 -1  1  0
-1  1  0  0 -1
-1  0  1  1  0
 0  0  0 -1  2
 2  0  0  0 -1
```

This Fractran program doesn't halt.

## Orbit structure

This machine is a register-permuted member of cluster 379/421/422/430/435/436: its
canonical family is `(0,0,c,d,0)` (with the growing pair living in registers `c,d`
rather than `d,e`), and the induced canonical→canonical map is identical to #421's
`(d,e)`-map. The orbit settles into a clean 2-cycle between two affine families with
`d = 2c-1` (type A) and `d = 2c-2` (type B):

* type A `(0,0,m+5, 2m+9, 0)  ⊢⁺ (0,0,8m+38, 16m+74, 0)`  (a type-B state)
* type B `(0,0,m+7, 2m+12,0)  ⊢⁺ (0,0,8m+51,16m+101,0)`  (a type-A state)

Although #436 shares this map with #421, the two machines have different rule
priorities (a fraction-order swap), so the internal path of each macro is genuinely
different and the phase lemmas are re-derived from #436's own trajectory. Each macro
first drains `d` into `e` (rule `R4`), then interleaved `[R2,R1]` rounds move `c` into
`d` while spending `e`, an `R2` drain converts `a` into `b`, a second `R4` drain and
`[R5,R2,R2]` rounds rebuild `b`, and finally `[R3,R1]` rounds followed by an `R3`
drain rebuild `(c,d)`. Because every reachable canonical state has `d ∈ {2c-2, 2c-1}`
it always satisfies `d < 2c`, whereas halting would require reaching a dead state; the
type-A/type-B 2-cycle never does, so the orbit provably never halts.

## What is proven

`macroA` and `macroB` are the two canonical→next-canonical macro-steps of the
2-cycle, assembled from the reusable phase lemmas `drainDb`, `drainDc`, `p2chain`,
`drainA`, `p5chain`, `p6chain`, `drainAc`. From `c₀` the orbit reaches the type-A
state `(0,0,15,29,0)` in 53 steps, and `progress_nonhalt` closes the argument on the
union of the type-A and type-B families.

Author: Claude
Tokens used: 133717
-/

namespace Sz23_694_unofficial_436

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+3, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e+1⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+1, d+1, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c, d, e+2⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a+2, b, c, d, e⟩
  | _ => none

/-! ## Single-step lemmas. -/

/-- R1: `b,c → a+3, d`. -/
theorem sR1 (a b c d e : ℕ) : (⟨a, b+1, c+1, d, e⟩ : Q) [fm]⊢ ⟨a+3, b, c, d+1, e⟩ := by rfl

/-- R2 with `b = 0`: `a,e → b`. -/
theorem sR2b (a c d e : ℕ) : (⟨a+1, 0, c, d, e+1⟩ : Q) [fm]⊢ ⟨a, 1, c, d, e⟩ := by
  rcases c with _ | c <;> rfl

/-- R2 with `c = 0`: `a,e → b`. -/
theorem sR2c (a b d e : ℕ) : (⟨a+1, b, 0, d, e+1⟩ : Q) [fm]⊢ ⟨a, b+1, 0, d, e⟩ := by
  rcases b with _ | b <;> rfl

/-- R3 with `c = e = 0`, `b` symbolic: `a → c,d`. -/
theorem sR3 (a b d : ℕ) : (⟨a+1, b, 0, d, 0⟩ : Q) [fm]⊢ ⟨a, b, 1, d+1, 0⟩ := by
  rcases b with _ | b <;> rfl

/-- R3 with `b = e = 0`, `c` symbolic: `a → c,d`. -/
theorem sR3' (a c d : ℕ) : (⟨a+1, 0, c, d, 0⟩ : Q) [fm]⊢ ⟨a, 0, c+1, d+1, 0⟩ := by
  rcases c with _ | c <;> rfl

/-- R4 with `a = b = 0`, `c` symbolic: `d → e+2`. -/
theorem sR4b (c d e : ℕ) : (⟨0, 0, c, d+1, e⟩ : Q) [fm]⊢ ⟨0, 0, c, d, e+2⟩ := by
  rcases c with _ | c <;> rcases e with _ | e <;> rfl

/-- R4 with `a = c = 0`, `b` symbolic: `d → e+2`. -/
theorem sR4c (b d e : ℕ) : (⟨0, b, 0, d+1, e⟩ : Q) [fm]⊢ ⟨0, b, 0, d, e+2⟩ := by
  rcases b with _ | b <;> rcases e with _ | e <;> rfl

/-- R5 with `a = b = d = 0`, `c` symbolic: `e → a+2`. -/
theorem sR5b (c e : ℕ) : (⟨0, 0, c, 0, e+1⟩ : Q) [fm]⊢ ⟨2, 0, c, 0, e⟩ := by
  rcases c with _ | c <;> rfl

/-- R5 with `a = c = d = 0`, `b` symbolic: `e → a+2`. -/
theorem sR5c (b e : ℕ) : (⟨0, b, 0, 0, e+1⟩ : Q) [fm]⊢ ⟨2, b, 0, 0, e⟩ := by
  rcases b with _ | b <;> rfl

/-! ## Phase lemmas. -/

/-- Drain `d` into `e` by R4 (with `a = b = 0`, `c` symbolic). -/
theorem drainDb : ∀ n c e, (⟨0, 0, c, n, e⟩ : Q) [fm]⊢* ⟨0, 0, c, 0, e+2*n⟩ := by
  intro n; induction n with
  | zero => intro c e; rw [show e+2*0 = e from by ring]; finish
  | succ n ih =>
    intro c e
    apply stepStar_trans (step_stepStar (sR4b c n e))
    apply stepStar_trans (ih c (e+2))
    rw [show (e+2)+2*n = e+2*(n+1) from by ring]; finish

/-- Drain `d` into `e` by R4 (with `a = c = 0`, `b` symbolic). -/
theorem drainDc : ∀ n b e, (⟨0, b, 0, n, e⟩ : Q) [fm]⊢* ⟨0, b, 0, 0, e+2*n⟩ := by
  intro n; induction n with
  | zero => intro b e; rw [show e+2*0 = e from by ring]; finish
  | succ n ih =>
    intro b e
    apply stepStar_trans (step_stepStar (sR4c b n e))
    apply stepStar_trans (ih b (e+2))
    rw [show (e+2)+2*n = e+2*(n+1) from by ring]; finish

/-- `[R2,R1]` rounds move register `c` into `d` (each round `a += 2`, `c -= 1`,
`d += 1`, `e -= 1`). -/
theorem p2chain : ∀ k a d e, (⟨a+2, 0, k, d, e+k⟩ : Q) [fm]⊢* ⟨a+2+2*k, 0, 0, d+k, e⟩ := by
  intro k; induction k with
  | zero => intro a d e
            rw [show a+2+2*0 = a+2 from by ring, show d+0 = d from by ring,
                show e+0 = e from by ring]; finish
  | succ n ih =>
    intro a d e
    rw [show e+(n+1) = (e+n)+1 from by ring]
    apply stepStar_trans (step_stepStar (sR2b (a+1) (n+1) d (e+n)))
    apply stepStar_trans (step_stepStar (sR1 (a+1) 0 n d (e+n)))
    apply stepStar_trans (ih (a+2) (d+1) e)
    rw [show (a+2)+2+2*n = a+2+2*(n+1) from by ring, show (d+1)+n = d+(n+1) from by ring]; finish

/-- Drain register `a` into `b` by R2 (with `c = 0`). -/
theorem drainA : ∀ k b d e, (⟨k, b, 0, d, e+k⟩ : Q) [fm]⊢* ⟨0, b+k, 0, d, e⟩ := by
  intro k; induction k with
  | zero => intro b d e; rw [show b+0 = b from by ring, show e+0 = e from by ring]; finish
  | succ n ih =>
    intro b d e
    rw [show e+(n+1) = (e+n)+1 from by ring]
    apply stepStar_trans (step_stepStar (sR2c n b d (e+n)))
    apply stepStar_trans (ih (b+1) d e)
    rw [show (b+1)+n = b+(n+1) from by ring]; finish

/-- `[R5,R2,R2]` rounds rebuild register `b` (each round `b += 2`, `e -= 3`). -/
theorem p5chain : ∀ k b F, (⟨0, b, 0, 0, F+3*k⟩ : Q) [fm]⊢* ⟨0, b+2*k, 0, 0, F⟩ := by
  intro k; induction k with
  | zero => intro b F; rw [show F+3*0 = F from by ring, show b+2*0 = b from by ring]; finish
  | succ n ih =>
    intro b F
    rw [show F+3*(n+1) = ((F+3*n)+2)+1 from by ring]
    apply stepStar_trans (step_stepStar (sR5c b ((F+3*n)+2)))
    apply stepStar_trans (step_stepStar (sR2c 1 b 0 ((F+3*n)+1)))
    apply stepStar_trans (step_stepStar (sR2c 0 (b+1) 0 (F+3*n)))
    apply stepStar_trans (ih (b+2) F)
    rw [show (b+2)+2*n = b+2*(n+1) from by ring]; finish

/-- `[R3,R1]` rounds move register `b` into `d` (each round `a += 2`, `b -= 1`,
`d += 2`). -/
theorem p6chain : ∀ k a d, (⟨a+1, k, 0, d, 0⟩ : Q) [fm]⊢* ⟨a+1+2*k, 0, 0, d+2*k, 0⟩ := by
  intro k; induction k with
  | zero => intro a d; rw [show a+1+2*0 = a+1 from by ring, show d+2*0 = d from by ring]; finish
  | succ n ih =>
    intro a d
    apply stepStar_trans (step_stepStar (sR3 a (n+1) d))
    apply stepStar_trans (step_stepStar (sR1 a n 0 (d+1) 0))
    apply stepStar_trans (ih (a+2) (d+2))
    rw [show (a+2)+1+2*n = a+1+2*(n+1) from by ring, show (d+2)+2*n = d+2*(n+1) from by ring]; finish

/-- Drain register `a` into `c` and `d` by R3 (with `b = e = 0`). -/
theorem drainAc : ∀ k c d, (⟨k, 0, c, d, 0⟩ : Q) [fm]⊢* ⟨0, 0, c+k, d+k, 0⟩ := by
  intro k; induction k with
  | zero => intro c d; rw [show c+0 = c from by ring, show d+0 = d from by ring]; finish
  | succ n ih =>
    intro c d
    apply stepStar_trans (step_stepStar (sR3' n c d))
    apply stepStar_trans (ih (c+1) (d+1))
    rw [show (c+1)+n = c+(n+1) from by ring, show (d+1)+n = d+(n+1) from by ring]; finish

/-! ## Macro-steps. -/

/-- Type-A macro: `(0,0,m+5,2m+9,0) ⊢⁺ (0,0,8m+38,16m+74,0)` (lands on a type-B state). -/
theorem macroA (m : ℕ) :
    (⟨0, 0, m+5, 2*m+9, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 8*m+38, 16*m+74, 0⟩ := by
  have h : (⟨0, 0, m+5, 2*m+9, 0⟩ : Q) [fm]⊢* ⟨0, 0, 8*m+38, 16*m+74, 0⟩ := by
    apply stepStar_trans (drainDb (2*m+9) (m+5) 0)
    rw [show (0:ℕ)+2*(2*m+9) = (4*m+17)+1 from by ring]
    apply stepStar_trans (step_stepStar (sR5b (m+5) (4*m+17)))
    rw [show 4*m+17 = (3*m+12)+(m+5) from by ring]
    apply stepStar_trans (p2chain (m+5) 0 0 (3*m+12))
    rw [show (0:ℕ)+2+2*(m+5) = 2*m+12 from by ring, show (0:ℕ)+(m+5) = m+5 from by ring,
        show (3:ℕ)*m+12 = m+(2*m+12) from by ring]
    apply stepStar_trans (drainA (2*m+12) 0 (m+5) m)
    rw [show (0:ℕ)+(2*m+12) = 2*m+12 from by ring]
    apply stepStar_trans (drainDc (m+5) (2*m+12) m)
    rw [show m+2*(m+5) = 1+3*(m+3) from by ring]
    apply stepStar_trans (p5chain (m+3) (2*m+12) 1)
    rw [show (2*m+12)+2*(m+3) = 4*m+18 from by ring]
    apply stepStar_trans (step_stepStar (sR5c (4*m+18) 0))
    apply stepStar_trans (p6chain (4*m+18) 1 0)
    rw [show 1+1+2*(4*m+18) = 8*m+38 from by ring, show (0:ℕ)+2*(4*m+18) = 8*m+36 from by ring]
    apply stepStar_trans (drainAc (8*m+38) 0 (8*m+36))
    rw [show (0:ℕ)+(8*m+38) = 8*m+38 from by ring, show (8*m+36)+(8*m+38) = 16*m+74 from by ring]
    finish
  exact stepStar_stepPlus h (by intro heq; simp only [Prod.mk.injEq] at heq; omega)

/-- Type-B macro: `(0,0,m+7,2m+12,0) ⊢⁺ (0,0,8m+51,16m+101,0)` (lands on a type-A state). -/
theorem macroB (m : ℕ) :
    (⟨0, 0, m+7, 2*m+12, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 8*m+51, 16*m+101, 0⟩ := by
  have h : (⟨0, 0, m+7, 2*m+12, 0⟩ : Q) [fm]⊢* ⟨0, 0, 8*m+51, 16*m+101, 0⟩ := by
    apply stepStar_trans (drainDb (2*m+12) (m+7) 0)
    rw [show (0:ℕ)+2*(2*m+12) = (4*m+23)+1 from by ring]
    apply stepStar_trans (step_stepStar (sR5b (m+7) (4*m+23)))
    rw [show 4*m+23 = (3*m+16)+(m+7) from by ring]
    apply stepStar_trans (p2chain (m+7) 0 0 (3*m+16))
    rw [show (0:ℕ)+2+2*(m+7) = 2*m+16 from by ring, show (0:ℕ)+(m+7) = m+7 from by ring,
        show (3:ℕ)*m+16 = m+(2*m+16) from by ring]
    apply stepStar_trans (drainA (2*m+16) 0 (m+7) m)
    rw [show (0:ℕ)+(2*m+16) = 2*m+16 from by ring]
    apply stepStar_trans (drainDc (m+7) (2*m+16) m)
    rw [show m+2*(m+7) = 2+3*(m+4) from by ring]
    apply stepStar_trans (p5chain (m+4) (2*m+16) 2)
    rw [show (2*m+16)+2*(m+4) = 4*m+24 from by ring]
    apply stepStar_trans (step_stepStar (sR5c (4*m+24) 1))
    apply stepStar_trans (step_stepStar (sR2c 1 (4*m+24) 0 0))
    rw [show (4*m+24)+1 = 4*m+25 from by ring]
    apply stepStar_trans (p6chain (4*m+25) 0 0)
    rw [show (0:ℕ)+1+2*(4*m+25) = 8*m+51 from by ring, show (0:ℕ)+2*(4*m+25) = 8*m+50 from by ring]
    apply stepStar_trans (drainAc (8*m+51) 0 (8*m+50))
    rw [show (0:ℕ)+(8*m+51) = 8*m+51 from by ring, show (8*m+50)+(8*m+51) = 16*m+101 from by ring]
    finish
  exact stepStar_stepPlus h (by intro heq; simp only [Prod.mk.injEq] at heq; omega)

/-! ## Non-halting. -/

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨0, 0, 15, 29, 0⟩ : Q)) (by execute fm 53)
  apply progress_nonhalt (P := fun q ↦ (∃ m, q = (⟨0, 0, m+7, 2*m+12, 0⟩ : Q)) ∨
      (∃ m, q = (⟨0, 0, m+5, 2*m+9, 0⟩ : Q)))
  · rintro c (⟨m, rfl⟩ | ⟨m, rfl⟩)
    · exact ⟨⟨0, 0, 8*m+51, 16*m+101, 0⟩,
        Or.inr ⟨8*m+46, by simp only [Prod.mk.injEq, true_and, and_true]; omega⟩, macroB m⟩
    · exact ⟨⟨0, 0, 8*m+38, 16*m+74, 0⟩,
        Or.inl ⟨8*m+31, by simp only [Prod.mk.injEq, true_and, and_true]; omega⟩, macroA m⟩
  · exact Or.inr ⟨10, by norm_num⟩

end Sz23_694_unofficial_436
