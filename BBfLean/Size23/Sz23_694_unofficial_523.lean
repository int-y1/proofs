import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #523: [7/30, 225/77, 121/3, 2/11, 21/2]

Vector representation:
```
-1 -1 -1  1  0
 0  2  2 -1 -1
 0 -1  0  0  2
 1  0  0  0 -1
-1  1  0  1  0
```

This Fractran program doesn't halt.

## Orbit structure

The reachable orbit runs through the canonical family `(2·p+1, 0, p+s, 0, 0)`
(registers `b`, `d`, `e` empty, `a` odd). Every canonical state advances by a clean
affine map `(p, s) ↦ (3·p+2, s+p)`, i.e. `a ↦ 3·a+2` and `c ↦ c + (3·a+1)/2`. Since
`p` (hence `a`) strictly grows on every macro-step and never collapses, the machine
runs forever.

Each macro-step decomposes into four phases:
* **Phase A** (`loop1`, `R5,R1` alternating): each pair drains one unit of `c` and two
  of `a` while feeding `d`, ending at `(1, 0, s, 2·p, 0)`; then `R5,R3` yields
  `(0, 0, s, 2·p+1, 2)`.
* **Phase B** (`superloop`, `R2,R2,R3` super-rounds): each super-round spends two units
  of `d`, growing `b` by 3 and `c` by 4 while restoring `e = 2`; a final `R2` leaves
  `(0, 3·p+2, s+4·p+2, 0, 1)`.
* **Phase C** (`phaseC`, `R3` repeated): drains `b` into `e`, giving
  `(0, 0, s+4·p+2, 0, 6·p+5)`.
* **Phase D** (`phaseD`, `R4` repeated): drains `e` into `a`, returning to the next
  canonical state `(6·p+5, 0, 4·p+2+s, 0, 0)`.

Author: Claude Opus 4.8
Tokens used: 107029
-/

namespace Sz23_694_unofficial_523

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c+1, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b, c, d+1, e+1⟩ => some ⟨a, b+2, c+2, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d, e+2⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a+1, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d+1, e⟩
  | _ => none

/-- `R5` single step (feeds `a` into `b`,`d`), generic over the symbolic `c`, `d`. -/
theorem stepR5 : ∀ a c d, (⟨a + 1, 0, c, d, 0⟩ : Q) [fm]⊢ ⟨a, 1, c, d + 1, 0⟩ := by
  intro a c d; rcases c with _ | c <;> rcases d with _ | d <;> rfl

/-- `R4` single step (drains `e` into `a`), generic over the symbolic `a`, `c`. -/
theorem stepR4 : ∀ a c e, (⟨a, 0, c, 0, e + 1⟩ : Q) [fm]⊢ ⟨a + 1, 0, c, 0, e⟩ := by
  intro a c e; rcases a with _ | a <;> rcases c with _ | c <;> rfl

/-- `R3` single step (drains one unit of `b` into `e`) with `d = 0`. -/
theorem stepR3 : ∀ b c e, (⟨0, b + 1, c, 0, e⟩ : Q) [fm]⊢ ⟨0, b, c, 0, e + 2⟩ := by
  intro b c e; rcases c with _ | c <;> rcases e with _ | e <;> rfl

/-- `R3` single step with `e = 0`, generic over the symbolic `c`, `d`. -/
theorem stepR3' : ∀ b c d, (⟨0, b + 1, c, d, 0⟩ : Q) [fm]⊢ ⟨0, b, c, d, 2⟩ := by
  intro b c d; rcases c with _ | c <;> rcases d with _ | d <;> rfl

/-- `R2` single step (spends `d`,`e`, grows `b`,`c`), generic over `b`, `c`. -/
theorem stepR2 : ∀ b c d e, (⟨0, b, c, d + 1, e + 1⟩ : Q) [fm]⊢ ⟨0, b + 2, c + 2, d, e⟩ := by
  intro b c d e; rcases b with _ | b <;> rcases c with _ | c <;> rfl

/-- Phase A (`R5,R1` pairs): each pair spends one unit of `c` and two of `a`, feeding
`d`; runs until `a` reaches `1`. -/
theorem loop1 : ∀ k c d, (⟨2 * k + 1, 0, c + k, d, 0⟩ : Q) [fm]⊢* ⟨1, 0, c, d + 2 * k, 0⟩ := by
  intro k; induction k with
  | zero =>
    intro c d
    rw [show 2 * 0 + 1 = 1 from by ring, show c + 0 = c from by ring,
      show d + 2 * 0 = d from by ring]; finish
  | succ k ih =>
    intro c d
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 from by ring,
      show c + (k + 1) = (c + k) + 1 from by ring]
    step fm; step fm
    rw [show d + 2 * (k + 1) = d + 1 + 1 + 2 * k from by ring]
    exact ih c (d + 1 + 1)

/-- Phase B super-round (`R2,R2,R3`): each round spends two units of `d`, growing `b`
by 3 and `c` by 4 while restoring `e = 2`. -/
theorem superloop : ∀ k b c d, (⟨0, b, c, d + 2 * k, 2⟩ : Q) [fm]⊢* ⟨0, b + 3 * k, c + 4 * k, d, 2⟩ := by
  intro k; induction k with
  | zero =>
    intro b c d
    rw [show d + 2 * 0 = d from by ring, show b + 3 * 0 = b from by ring,
      show c + 4 * 0 = c from by ring]; finish
  | succ k ih =>
    intro b c d
    rw [show d + 2 * (k + 1) = d + 2 * k + 1 + 1 from by ring]
    step fm; step fm
    apply stepStar_trans (step_stepStar (stepR3' (b + 3) (c + 4) (d + 2 * k)))
    rw [show b + 3 * (k + 1) = b + 3 + 3 * k from by ring,
      show c + 4 * (k + 1) = c + 4 + 4 * k from by ring]
    exact ih (b + 3) (c + 4) d

/-- Phase C (`R3` repeated): with `a = d = 0`, all of `b` moves into `e`. -/
theorem phaseC : ∀ k c e, (⟨0, k, c, 0, e⟩ : Q) [fm]⊢* ⟨0, 0, c, 0, e + 2 * k⟩ := by
  intro k; induction k with
  | zero => intro c e; rw [show e + 2 * 0 = e from by ring]; finish
  | succ k ih =>
    intro c e
    apply stepStar_trans (step_stepStar (stepR3 k c e))
    rw [show e + 2 * (k + 1) = e + 2 + 2 * k from by ring]
    exact ih c (e + 2)

/-- Phase D (`R4` repeated): with `b = d = 0`, all of `e` moves into `a`. -/
theorem phaseD : ∀ k a c, (⟨a, 0, c, 0, k⟩ : Q) [fm]⊢* ⟨a + k, 0, c, 0, 0⟩ := by
  intro k; induction k with
  | zero => intro a c; rw [show a + 0 = a from by ring]; finish
  | succ k ih =>
    intro a c
    apply stepStar_trans (step_stepStar (stepR4 a c k))
    rw [show a + (k + 1) = (a + 1) + k from by ring]
    exact ih (a + 1) c

/-- Canonical macro-step: `(2p+1, 0, p+s, 0, 0) ⊢⁺ (6p+5, 0, 4p+2+s, 0, 0)`. -/
theorem macroStep (p s : ℕ) :
    (⟨2 * p + 1, 0, p + s, 0, 0⟩ : Q) [fm]⊢⁺ ⟨6 * p + 5, 0, 4 * p + 2 + s, 0, 0⟩ := by
  apply stepStar_stepPlus_stepPlus (c₂ := (⟨1, 0, s, 2 * p, 0⟩ : Q))
  · rw [show p + s = s + p from by ring]
    have h := loop1 p s 0
    rw [show (0 : ℕ) + 2 * p = 2 * p from by ring] at h
    exact h
  · apply step_stepStar_stepPlus (stepR5 0 s (2 * p))
    apply stepStar_trans (step_stepStar (stepR3' 0 s (2 * p + 1)))
    rw [show 2 * p + 1 = 1 + 2 * p from by ring]
    apply stepStar_trans (superloop p 0 s 1)
    rw [show (0 : ℕ) + 3 * p = 3 * p from by ring]
    apply stepStar_trans (step_stepStar (stepR2 (3 * p) (s + 4 * p) 0 1))
    apply stepStar_trans (phaseC (3 * p + 2) (s + 4 * p + 2) 1)
    rw [show 1 + 2 * (3 * p + 2) = 6 * p + 5 from by ring]
    apply stepStar_trans (phaseD (6 * p + 5) 0 (s + 4 * p + 2))
    rw [show (0 : ℕ) + (6 * p + 5) = 6 * p + 5 from by ring,
      show s + 4 * p + 2 = 4 * p + 2 + s from by ring]; finish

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

end Sz23_694_unofficial_523
