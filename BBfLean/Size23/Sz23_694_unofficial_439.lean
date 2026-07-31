import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #439: [63/10, 143/2, 28/33, 5/7, 15/13]

Vector representation:
```
-1  2 -1  1  0  0
-1  0  0  0  1  1
 2 -1  0  1 -1  0
 0  0  1 -1  0  0
 0  1  1  0  0 -1
```

This Fractran program doesn't halt.

## Orbit structure

The reachable orbit runs through the canonical family `(0, 0, 0, 2·E, E+1, F+1)`
(registers `a`, `b`, `c` empty, `d = 2·E` even, `e = E+1`, `f = F+1` positive).
Every canonical state advances by a clean affine odometer map `(E, F) ↦
(3·E+2, F+6·E+4)`, i.e. `e ↦ 3·e`, `d ↦ 3·d+4` and `f ↦ f + 6·E + 4`. Since `E`
(hence every register) strictly grows on each macro-step and never collapses, the
machine runs forever. Each macro-step decomposes into four phases: **phaseA**
(`R4` repeated) drains `d` into `c`; a single `R5` seeds `b = 1`; **phase3**
(`R1,R1,R3` rounds) trades the whole of `c` and `e` for growth in `b` and `d`;
**phase4** (`R2,R2,R3` rounds) drains `b`, refilling `e` and `f` and landing on the
next canonical state.

Author: Claude
Tokens used: 101055
-/

namespace Sz23_694_unofficial_439

def Q := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b, c+1, d, e, f⟩ => some ⟨a, b+2, c, d+1, e, f⟩
  | ⟨a+1, b, c, d, e, f⟩ => some ⟨a, b, c, d, e+1, f+1⟩
  | ⟨a, b+1, c, d, e+1, f⟩ => some ⟨a+2, b, c, d+1, e, f⟩
  | ⟨a, b, c, d+1, e, f⟩ => some ⟨a, b, c+1, d, e, f⟩
  | ⟨a, b, c, d, e, f+1⟩ => some ⟨a, b+1, c+1, d, e, f⟩
  | _ => none

/-- Phase A (`R4` repeated): with `a = b = 0`, all of `d` moves into `c`. -/
theorem phaseA : ∀ d c e f, (⟨0, 0, c, d, e, f⟩ : Q) [fm]⊢* ⟨0, 0, c + d, 0, e, f⟩ := by
  intro d; induction d with
  | zero => intro c e f; rw [show c + 0 = c from by ring]; finish
  | succ d ih =>
    intro c e f
    step fm
    apply stepStar_trans (ih (c + 1) e f)
    rw [show c + 1 + d = c + (d + 1) from by ring]; finish

/-- Phase 3 (`R1,R1,R3` rounds): with `a = 2`, `c = 2·m+1` and `e = m`, the `c` and
`e` registers drain together, growing `b` and `d` by `3·m+2` and `3·m+1`. -/
theorem phase3 : ∀ m P R F,
    (⟨2, P, 2 * m + 1, R, m, F⟩ : Q) [fm]⊢* ⟨1, P + 3 * m + 2, 0, R + 3 * m + 1, 0, F⟩ := by
  intro m; induction m with
  | zero =>
    intro P R F
    rw [show 2 * 0 + 1 = 1 from by ring]
    step fm
    rw [show P + 3 * 0 + 2 = P + 2 from by ring, show R + 3 * 0 + 1 = R + 1 from by ring]; finish
  | succ m ih =>
    intro P R F
    rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (P + 3) (R + 3) F)
    rw [show P + 3 + 3 * m + 2 = P + 3 * (m + 1) + 2 from by ring,
      show R + 3 + 3 * m + 1 = R + 3 * (m + 1) + 1 from by ring]; finish

/-- Phase 4 (`R2,R2,R3` rounds): with `a = 2` and `c = 0`, the `b` register drains,
growing `d` by `b`, `e` by `b+2` and `f` by `2·b+2`. -/
theorem phase4 : ∀ b d e f,
    (⟨2, b, 0, d, e, f⟩ : Q) [fm]⊢* ⟨0, 0, 0, d + b, e + b + 2, f + 2 * b + 2⟩ := by
  intro b; induction b with
  | zero =>
    intro d e f
    step fm; step fm
    rw [show d + 0 = d from by ring, show e + 0 + 2 = e + 2 from by ring,
      show f + 2 * 0 + 2 = f + 2 from by ring]; finish
  | succ b ih =>
    intro d e f
    step fm; step fm; step fm
    apply stepStar_trans (ih (d + 1) (e + 1) (f + 2))
    rw [show d + 1 + b = d + (b + 1) from by ring, show e + 1 + b + 2 = e + (b + 1) + 2 from by ring,
      show f + 2 + 2 * b + 2 = f + 2 * (b + 1) + 2 from by ring]; finish

/-- Canonical macro-step: `(0,0,0,2E,E+1,F+1) ⊢⁺ (0,0,0,6E+4,3E+3,F+6E+5)`. -/
theorem macroStep (E F : ℕ) :
    (⟨0, 0, 0, 2 * E, E + 1, F + 1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 6 * E + 4, 3 * E + 3, F + 6 * E + 5⟩ := by
  apply stepStar_stepPlus_stepPlus (phaseA (2 * E) 0 (E + 1) (F + 1))
  rw [show (0 : ℕ) + 2 * E = 2 * E from by ring]
  step fm; step fm
  apply stepStar_trans (phase3 E 0 1 F)
  rw [show (0 : ℕ) + 3 * E + 2 = 3 * E + 2 from by ring, show 1 + 3 * E + 1 = 3 * E + 2 from by ring]
  step fm; step fm
  apply stepStar_trans (phase4 (3 * E + 1) (3 * E + 3) 0 (F + 1))
  rw [show 3 * E + 3 + (3 * E + 1) = 6 * E + 4 from by ring,
    show (0 : ℕ) + (3 * E + 1) + 2 = 3 * E + 3 from by ring,
    show F + 1 + 2 * (3 * E + 1) + 2 = F + 6 * E + 5 from by ring]; finish

/-- Opening: `c₀` reaches the first canonical state `(0,0,0,0,1,1)`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 0, 0, 1, 1⟩ : Q) := by
  execute fm 1

/-- The machine does not halt. -/
theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts bootstrap
  apply progress_nonhalt_simple (fm := fm) (A := ℕ × ℕ)
    (fun p => (⟨0, 0, 0, 2 * p.1, p.1 + 1, p.2 + 1⟩ : Q)) (0, 0)
  rintro ⟨E, F⟩
  refine ⟨(3 * E + 2, F + 6 * E + 4), ?_⟩
  show (⟨0, 0, 0, 2 * E, E + 1, F + 1⟩ : Q) [fm]⊢⁺
    ⟨0, 0, 0, 2 * (3 * E + 2), (3 * E + 2) + 1, (F + 6 * E + 4) + 1⟩
  rw [show 2 * (3 * E + 2) = 6 * E + 4 from by ring, show (3 * E + 2) + 1 = 3 * E + 3 from by ring,
    show (F + 6 * E + 4) + 1 = F + 6 * E + 5 from by ring]
  exact macroStep E F

end Sz23_694_unofficial_439
