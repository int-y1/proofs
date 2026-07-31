import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #443: [63/10, 28/33, 143/2, 5/7, 15/13]

Vector representation:
```
-1  2 -1  1  0  0
 2 -1  0  1 -1  0
-1  0  0  0  1  1
 0  0  1 -1  0  0
 0  1  1  0  0 -1
```

This Fractran program doesn't halt.

## Orbit structure

The reachable orbit runs through the canonical family `(0, 0, 0, 2·E, E+1, F+1)`
(registers `a`, `b`, `c` empty, `d = 2·E` even, `e = E+1`, `f = F+1` positive), the
same family as machine #439; this machine only swaps the priority of the `143/2`
(`a ↦ e,f`) and `28/33` (`b,e ↦ a,d`) rules, so the intermediate phases differ but
the induced macro is identical: `(E, F) ↦ (3·E+2, F+6·E+4)`, i.e. `e ↦ 3·e`,
`d ↦ 3·d+4` and `f ↦ f + 6·E + 4`. Since `E` (hence every register) strictly grows on
each macro-step and never collapses, the machine runs forever. Each macro-step
decomposes into: **phaseA** (`R4` repeated) drains `d` into `c`; a single `R5` seeds
`b = 1`; **phaseB** (`R2,R1,R1` rounds) trades `c` and `e` for growth in `b` and `d`;
**phaseC** (`R3,R2` rounds) drains `b`, refilling `a`, `d` and `f`; and **phaseD**
(`R3` repeated) empties the leftover `a` into `e` and `f`, landing on the next
canonical state.

Author: Claude
Tokens used: 84421
-/

namespace Sz23_694_unofficial_443

def Q := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b, c+1, d, e, f⟩ => some ⟨a, b+2, c, d+1, e, f⟩
  | ⟨a, b+1, c, d, e+1, f⟩ => some ⟨a+2, b, c, d+1, e, f⟩
  | ⟨a+1, b, c, d, e, f⟩ => some ⟨a, b, c, d, e+1, f+1⟩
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

/-- Phase B (`R2,R1,R1` rounds): with `a = 0`, `b ≥ 1`, `c = 2·k+1` and `e = k+1`, the
`c` and `e` registers drain together, growing `b` and `d` by `3·k`. -/
theorem phaseB : ∀ k B d f,
    (⟨0, B + 1, 2 * k + 1, d, k + 1, f⟩ : Q) [fm]⊢* ⟨0, B + 1 + 3 * k, 1, d + 3 * k, 1, f⟩ := by
  intro k; induction k with
  | zero =>
    intro B d f
    rw [show B + 1 + 3 * 0 = B + 1 from by ring, show d + 3 * 0 = d from by ring,
      show 2 * 0 + 1 = 1 from by ring]; finish
  | succ k ih =>
    intro B d f
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (B + 3) (d + 3) f)
    rw [show B + 3 + 1 + 3 * k = B + 1 + 3 * (k + 1) from by ring,
      show d + 3 + 3 * k = d + 3 * (k + 1) from by ring]; finish

/-- Phase C (`R3,R2` rounds): with `c = e = 0`, the `b` register drains, growing `a`,
`d` and `f` each by `b`. -/
theorem phaseC : ∀ k a d f,
    (⟨a + 1, k, 0, d, 0, f⟩ : Q) [fm]⊢* ⟨a + 1 + k, 0, 0, d + k, 0, f + k⟩ := by
  intro k; induction k with
  | zero =>
    intro a d f
    rw [show a + 1 + 0 = a + 1 from by ring, show d + 0 = d from by ring,
      show f + 0 = f from by ring]; finish
  | succ k ih =>
    intro a d f
    step fm
    apply stepStar_trans (step_stepStar
      (show (⟨a, k + 1, 0, d, 1, f + 1⟩ : Q) [fm]⊢ ⟨a + 2, k, 0, d + 1, 0, f + 1⟩ from by
        cases a <;> rfl))
    apply stepStar_trans (ih (a + 1) (d + 1) (f + 1))
    rw [show a + 1 + 1 + k = a + 1 + (k + 1) from by ring,
      show d + 1 + k = d + (k + 1) from by ring, show f + 1 + k = f + (k + 1) from by ring]; finish

/-- Phase D (`R3` repeated): with `b = c = 0`, the whole of `a` moves into `e` and `f`. -/
theorem phaseD : ∀ a d e f, (⟨a, 0, 0, d, e, f⟩ : Q) [fm]⊢* ⟨0, 0, 0, d, e + a, f + a⟩ := by
  intro a; induction a with
  | zero => intro d e f; rw [show e + 0 = e from by ring, show f + 0 = f from by ring]; finish
  | succ a ih =>
    intro d e f
    step fm
    apply stepStar_trans (ih d (e + 1) (f + 1))
    rw [show e + 1 + a = e + (a + 1) from by ring, show f + 1 + a = f + (a + 1) from by ring]; finish

/-- Canonical macro-step: `(0,0,0,2E,E+1,F+1) ⊢⁺ (0,0,0,6E+4,3E+3,F+6E+5)`. -/
theorem macroStep (E F : ℕ) :
    (⟨0, 0, 0, 2 * E, E + 1, F + 1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 6 * E + 4, 3 * E + 3, F + 6 * E + 5⟩ := by
  apply stepStar_stepPlus_stepPlus (phaseA (2 * E) 0 (E + 1) (F + 1))
  rw [show (0 : ℕ) + 2 * E = 2 * E from by ring]
  step fm
  apply stepStar_trans (phaseB E 0 0 F)
  rw [show (0 : ℕ) + 1 + 3 * E = 3 * E + 1 from by ring, show (0 : ℕ) + 3 * E = 3 * E from by ring]
  step fm; step fm
  apply stepStar_trans (phaseC (3 * E + 2) 0 (3 * E + 2) F)
  rw [show (0 : ℕ) + 1 + (3 * E + 2) = 3 * E + 3 from by ring,
    show 3 * E + 2 + (3 * E + 2) = 6 * E + 4 from by ring]
  apply stepStar_trans (phaseD (3 * E + 3) (6 * E + 4) 0 (F + (3 * E + 2)))
  rw [show (0 : ℕ) + (3 * E + 3) = 3 * E + 3 from by ring,
    show F + (3 * E + 2) + (3 * E + 3) = F + 6 * E + 5 from by ring]; finish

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

end Sz23_694_unofficial_443
