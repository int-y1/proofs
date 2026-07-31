import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #231: [225/14, 7/165, 4/3, 11/2, 21/11]

Vector representation:
```
-1  2  2 -1  0
 0 -1 -1  1 -1
 2 -1  0  0  0
-1  0  0  0  1
 0  1  0  1 -1
```

This Fractran program doesn't halt.

## Orbit structure

This machine is matrix-similar to #136 (identical up to swapping registers `d` and
`e`). The reachable orbit runs through the canonical family `(2·p+1, 0, p+s, 0, 0)`
(registers `b`, `d`, `e` empty, `a` odd). Every canonical state advances by a clean
affine map `(p, s) ↦ (3·p+2, s+p)`, i.e. `a ↦ 3·a+2` and `c ↦ c + (3·a+1)/2`. Since
`p` (hence `a`) strictly grows on every macro-step and never collapses, the machine
runs forever.

Each macro-step decomposes into four phases:
* **Phase A** (`phaseA`, `R4` repeated): drains `a` into `e`, giving `(0,0,c,0,a)`.
* **Phase B** (`loop`, `R5,R2` alternating + `bridge`): each round moves one unit of
  `c` into `d` and grows `d`, ending at `(2,0,s,2·p+1,0)`.
* **Phase C** (`phase3`, `R1,R1,R3` super-rounds): each super-round spends two units of
  `d` to grow `b` by 3 and `c` by 4, landing at `(2,3·p,s+4·p,1,0)`.
* **Phase D** (`stepR1` then `phase4`, `R3` repeated): drains `b` into `a`, returning to
  canonical.

Author: Claude Opus 4.8
Tokens used: 74914
-/

namespace Sz23_694_unofficial_231

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b, c, d+1, e⟩ => some ⟨a, b+2, c+2, d, e⟩
  | ⟨a, b+1, c+1, d, e+1⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b+1, c, d+1, e⟩
  | _ => none

/-- Phase A (`R4` repeated): with `b = d = 0`, all of `a` moves into `e`. -/
theorem phaseA : ∀ A c e, (⟨A, 0, c, 0, e⟩ : Q) [fm]⊢* ⟨0, 0, c, 0, e + A⟩ := by
  intro A; induction A with
  | zero => intro c e; rw [show e + 0 = e from by ring]; finish
  | succ A ih =>
    intro c e
    step fm
    rw [show e + (A + 1) = (e + 1) + A from by ring]
    exact ih c (e + 1)

/-- Phase B round (`R5,R2`): each round pushes one unit of `c` and two of `e`
into `d`. -/
theorem loop : ∀ k c d e, (⟨0, 0, c + k, e, d + 2 * k⟩ : Q) [fm]⊢* ⟨0, 0, c, e + 2 * k, d⟩ := by
  intro k; induction k with
  | zero =>
    intro c d e
    rw [show c + 0 = c from by ring, show d + 2 * 0 = d from by ring,
      show e + 2 * 0 = e from by ring]; finish
  | succ k ih =>
    intro c d e
    rw [show c + (k + 1) = (c + k) + 1 from by ring,
      show d + 2 * (k + 1) = (d + 2 * k) + 1 + 1 from by ring]
    step fm; step fm
    rw [show e + 2 * (k + 1) = (e + 2) + 2 * k from by ring]
    exact ih c d (e + 2)

/-- Bridge (`R5,R3`): from `(0,0,c,d,1)` grow `d` and set `a = 2`. -/
theorem bridge : ∀ c d, (⟨0, 0, c, d, 1⟩ : Q) [fm]⊢* ⟨2, 0, c, d + 1, 0⟩ := by
  intro c d
  have h1 : (⟨0, 0, c, d, 1⟩ : Q) [fm]⊢ ⟨0, 1, c, d + 1, 0⟩ := by
    rcases c with _ | c <;> rcases d with _ | d <;> rfl
  have h2 : (⟨0, 1, c, d + 1, 0⟩ : Q) [fm]⊢ ⟨2, 0, c, d + 1, 0⟩ := by
    rcases c with _ | c <;> rcases d with _ | d <;> rfl
  exact stepStar_trans (step_stepStar h1) (step_stepStar h2)

/-- Phase C super-round (`R1,R1,R3`): each super-round spends two units of `d`,
growing `b` by 3 and `c` by 4. -/
theorem phase3 : ∀ k b c e, (⟨2, b, c, e + 2 * k, 0⟩ : Q) [fm]⊢* ⟨2, b + 3 * k, c + 4 * k, e, 0⟩ := by
  intro k; induction k with
  | zero =>
    intro b c e
    rw [show e + 2 * 0 = e from by ring, show b + 3 * 0 = b from by ring,
      show c + 4 * 0 = c from by ring]; finish
  | succ k ih =>
    intro b c e
    rw [show e + 2 * (k + 1) = (e + 2 * k) + 1 + 1 from by ring]
    step fm; step fm; step fm
    rw [show b + 3 * (k + 1) = (b + 3) + 3 * k from by ring,
      show c + 4 * (k + 1) = (c + 4) + 4 * k from by ring]
    exact ih (b + 3) (c + 4) e

/-- Phase D (`R3` repeated): with `d = e = 0`, all of `b` moves into `a`. -/
theorem phase4 : ∀ B a c, (⟨a, B, c, 0, 0⟩ : Q) [fm]⊢* ⟨a + 2 * B, 0, c, 0, 0⟩ := by
  have stepR3 : ∀ a b c, (⟨a, b + 1, c, 0, 0⟩ : Q) [fm]⊢ ⟨a + 2, b, c, 0, 0⟩ := by
    intro a b c; rcases a with _ | a <;> rcases c with _ | c <;> rfl
  intro B; induction B with
  | zero => intro a c; rw [show a + 2 * 0 = a from by ring]; finish
  | succ B ih =>
    intro a c
    apply stepStar_trans (step_stepStar (stepR3 a B c))
    rw [show a + 2 * (B + 1) = (a + 2) + 2 * B from by ring]
    exact ih (a + 2) c

/-- Canonical macro-step: `(2p+1, 0, p+s, 0, 0) ⊢⁺ (6p+5, 0, 4p+2+s, 0, 0)`. -/
theorem macroStep (p s : ℕ) :
    (⟨2 * p + 1, 0, p + s, 0, 0⟩ : Q) [fm]⊢⁺ ⟨6 * p + 5, 0, 4 * p + 2 + s, 0, 0⟩ := by
  have stepR1 : ∀ b c, (⟨2, b, c, 1, 0⟩ : Q) [fm]⊢ ⟨1, b + 2, c + 2, 0, 0⟩ := by
    intro b c; rcases b with _ | b <;> rcases c with _ | c <;> rfl
  apply stepStar_stepPlus_stepPlus (c₂ := (⟨2, 3 * p, s + 4 * p, 1, 0⟩ : Q))
  · apply stepStar_trans (phaseA (2 * p + 1) (p + s) 0)
    rw [show (0 : ℕ) + (2 * p + 1) = 1 + 2 * p from by ring, show p + s = s + p from by ring]
    apply stepStar_trans (loop p s 1 0)
    rw [show (0 : ℕ) + 2 * p = 2 * p from by ring]
    apply stepStar_trans (bridge s (2 * p))
    rw [show 2 * p + 1 = 1 + 2 * p from by ring]
    apply stepStar_trans (phase3 p 0 s 1)
    rw [show (0 : ℕ) + 3 * p = 3 * p from by ring]; finish
  · refine step_stepStar_stepPlus (stepR1 (3 * p) (s + 4 * p)) ?_
    apply stepStar_trans (phase4 (3 * p + 2) 1 (s + 4 * p + 2))
    rw [show 1 + 2 * (3 * p + 2) = 6 * p + 5 from by ring,
      show s + 4 * p + 2 = 4 * p + 2 + s from by ring]; finish

/-- Opening: `c₀` reaches the first canonical state `(5, 0, 2, 0, 0)`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨5, 0, 2, 0, 0⟩ : Q) := by
  execute fm 6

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

end Sz23_694_unofficial_231
