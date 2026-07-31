import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #519: [7/30, 121/3, 225/77, 2/11, 21/2]

Vector representation:
```
-1 -1 -1  1  0
 0 -1  0  0  2
 0  2  2 -1 -1
 1  0  0  0 -1
-1  1  0  1  0
```

This Fractran program doesn't halt.

## Orbit structure

The reachable orbit runs through the canonical family `(2·p+1, 0, p+s, 0, 0)`
(registers `b`, `d`, `e` empty, `a` odd). Every canonical state advances by the clean
affine map `(p, s) ↦ (3·p+2, s+p)`, i.e. `a ↦ 3·a+2` and `c ↦ c + a`. Since `p` (hence
`a`) strictly grows on every macro-step and never collapses, the machine runs forever.

Each macro-step decomposes into four phases:
* **Phase A** (`phaseA`, `R5,R1` pairs): each pair moves one unit of `c` and two of `d`,
  draining `a` down to `1`; a final `R5,R2` yields `(0,0,s,2·p+1,2)`.
* **Phase B** (`phaseB`, `R3,R2,R2` super-rounds): each super-round spends one unit of `d`
  to grow `c` by 2 and `e` by 3, ending at `(0,0,s+4·p+2,0,6·p+5)`.
* **Phase C** (`phaseC`, `R4` repeated): drains `e` into `a`, returning to the next
  canonical state `(6·p+5, 0, 4·p+2+s, 0, 0)`.

Author: Claude
Tokens used: 79933
-/

namespace Sz23_694_unofficial_519

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c+1, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d, e+2⟩
  | ⟨a, b, c, d+1, e+1⟩ => some ⟨a, b+2, c+2, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a+1, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d+1, e⟩
  | _ => none

/-- `R1`: fires unconditionally when `a,b,c ≥ 1`. -/
theorem stepQ1 : ∀ a b c d e, (⟨a+1, b+1, c+1, d, e⟩ : Q) [fm]⊢ ⟨a, b, c, d+1, e⟩ := by
  intro a b c d e; rfl

/-- `R2`: with `a = 0`, moves one unit of `b` into two of `e`. -/
theorem stepQ2 : ∀ b c d e, (⟨0, b+1, c, d, e⟩ : Q) [fm]⊢ ⟨0, b, c, d, e+2⟩ := by
  intro b c d e; rfl

/-- `R3`: with `a = b = 0`, spends one `d` and one `e` to grow `b` and `c` by two. -/
theorem stepQ3 : ∀ c d e, (⟨0, 0, c, d+1, e+1⟩ : Q) [fm]⊢ ⟨0, 2, c+2, d, e⟩ := by
  intro c d e; rfl

/-- `R4`: with `b = d = 0`, moves one unit of `e` into `a`. -/
theorem stepQ4 : ∀ a c e, (⟨a, 0, c, 0, e+1⟩ : Q) [fm]⊢ ⟨a+1, 0, c, 0, e⟩ := by
  intro a c e; rcases a with _ | a <;> rfl

/-- `R5`: with `b = e = 0`, moves one unit of `a` into `b` and `d`. -/
theorem stepQ5 : ∀ a c d, (⟨a+1, 0, c, d, 0⟩ : Q) [fm]⊢ ⟨a, 1, c, d+1, 0⟩ := by
  intro a c d; rcases d with _ | d <;> rfl

/-- Phase A pairs (`R5,R1`): each pair moves one `c` and two `d`, draining `a` by two. -/
theorem phaseA1 : ∀ k s D, (⟨2*k+1, 0, s+k, D, 0⟩ : Q) [fm]⊢* ⟨1, 0, s, D+2*k, 0⟩ := by
  intro k; induction k with
  | zero =>
    intro s D
    rw [show 2*0+1 = 1 from by ring, show s+0 = s from by ring, show D+2*0 = D from by ring]
    finish
  | succ k ih =>
    intro s D
    rw [show 2*(k+1)+1 = (2*k+2)+1 from by ring, show s+(k+1) = (s+k)+1 from by ring,
        show D+2*(k+1) = (D+2)+2*k from by ring]
    refine stepStar_trans (step_stepStar (stepQ5 (2*k+2) ((s+k)+1) D)) ?_
    refine stepStar_trans (step_stepStar (stepQ1 (2*k+1) 0 (s+k) (D+1) 0)) ?_
    exact ih s (D+2)

/-- Phase A: `(2p+1, 0, p+s, 0, 0) ⊢* (0, 0, s, 2p+1, 2)`. -/
theorem phaseA : ∀ p s, (⟨2*p+1, 0, p+s, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, s, 2*p+1, 2⟩ := by
  intro p s
  rw [show p+s = s+p from by ring]
  refine stepStar_trans (phaseA1 p s 0) ?_
  rw [show (0:ℕ)+2*p = 2*p from by ring]
  refine stepStar_trans (step_stepStar (stepQ5 0 s (2*p))) ?_
  exact step_stepStar (stepQ2 0 s (2*p+1) 0)

/-- Phase B super-rounds (`R3,R2,R2`): each spends one `d`, growing `c` by 2, `e` by 3. -/
theorem phaseB : ∀ k c e, (⟨0, 0, c, k, e+1⟩ : Q) [fm]⊢* ⟨0, 0, c+2*k, 0, (e+1)+3*k⟩ := by
  intro k; induction k with
  | zero =>
    intro c e
    rw [show c+2*0 = c from by ring, show (e+1)+3*0 = e+1 from by ring]
    finish
  | succ k ih =>
    intro c e
    refine stepStar_trans (step_stepStar (stepQ3 c k e)) ?_
    refine stepStar_trans (step_stepStar (stepQ2 1 (c+2) k e)) ?_
    refine stepStar_trans (step_stepStar (stepQ2 0 (c+2) k (e+2))) ?_
    rw [show c+2*(k+1) = (c+2)+2*k from by ring,
        show (e+1)+3*(k+1) = ((e+3)+1)+3*k from by ring]
    exact ih (c+2) (e+3)

/-- Phase C (`R4` repeated): drains `e` into `a`, leaving one unit of `e`. -/
theorem phaseC : ∀ e a c, (⟨a, 0, c, 0, e+1⟩ : Q) [fm]⊢* ⟨a+e, 0, c, 0, 1⟩ := by
  intro e; induction e with
  | zero => intro a c; rw [show a+0 = a from by ring]; finish
  | succ e ih =>
    intro a c
    refine stepStar_trans (step_stepStar (stepQ4 a c (e+1))) ?_
    rw [show a+(e+1) = (a+1)+e from by ring]
    exact ih (a+1) c

/-- Canonical macro-step: `(2p+1, 0, p+s, 0, 0) ⊢⁺ (6p+5, 0, 4p+2+s, 0, 0)`. -/
theorem macroStep (p s : ℕ) :
    (⟨2*p+1, 0, p+s, 0, 0⟩ : Q) [fm]⊢⁺ ⟨6*p+5, 0, 4*p+2+s, 0, 0⟩ := by
  have hB := phaseB (2*p+1) s 1
  rw [show s+2*(2*p+1) = s+4*p+2 from by ring,
      show (1+1)+3*(2*p+1) = (6*p+4)+1 from by ring] at hB
  have hC := phaseC (6*p+4) 0 (s+4*p+2)
  rw [show (0:ℕ)+(6*p+4) = 6*p+4 from by ring] at hC
  apply stepStar_step_stepPlus (c₂ := (⟨6*p+4, 0, s+4*p+2, 0, 1⟩ : Q))
  · exact stepStar_trans (phaseA p s) (stepStar_trans hB hC)
  · rw [show 4*p+2+s = s+4*p+2 from by ring]
    exact stepQ4 (6*p+4) (s+4*p+2) 0

/-- Opening: `c₀` reaches the first canonical state `(5, 0, 2, 0, 0)`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨5, 0, 2, 0, 0⟩ : Q) := by
  execute fm 10

/-- The machine does not halt. -/
theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts bootstrap
  apply progress_nonhalt_simple (fm := fm) (A := ℕ × ℕ)
    (fun ps => (⟨2 * ps.1 + 1, 0, ps.1 + ps.2, 0, 0⟩ : Q)) (2, 0)
  rintro ⟨p, s⟩
  refine ⟨(3 * p + 2, s + p), ?_⟩
  show (⟨2 * p + 1, 0, p + s, 0, 0⟩ : Q) [fm]⊢⁺
    ⟨2 * (3 * p + 2) + 1, 0, (3 * p + 2) + (s + p), 0, 0⟩
  rw [show 2 * (3 * p + 2) + 1 = 6 * p + 5 from by ring,
    show (3 * p + 2) + (s + p) = 4 * p + 2 + s from by ring]
  exact macroStep p s

end Sz23_694_unofficial_519
