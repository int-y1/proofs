import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #100: [1/6, 385/2, 2/65, 1/5, 507/7, 2/33]

Vector representation:
```
-1 -1  0  0  0  0
-1  0  1  1  1  0
 1  0 -1  0  0 -1
 0  0 -1  0  0  0
 0  1  0 -1  0  2
 1 -1  0  0 -1  0
```

This Fractran program doesn't halt.

## Orbit structure

The reachable orbit runs through the canonical family `(0, 0, 0, d, e, 0)` with
registers `a`, `b`, `c`, `f` empty. Writing `d = 2·k + 1` (the reachable `d` is
always odd) and `e = k + 1 + g`, every canonical state advances by a clean affine
map: `(k, g) ↦ (2·k + 1, 2·k + g + 1)`, i.e. `d ↦ 2·d + 1` and `e ↦ e + 3·k + 2`.
Since `k` (hence `d`) strictly grows on every macro-step and never collapses, the
machine runs forever.

Each macro-step decomposes into four phases:
* **Phase A** (`phaseA`, `R5` repeated): drains `d` into `b` and `f = 2·d`.
* **Phase B** (`drainB`, `R6,R1` alternating): drains the odd `b` register, spending
  half of it against `e` and firing `R2` once to seed `c = 1`.
* **Phase C** (`bounce`, `R3,R2` alternating): each unit of `f` grows both `d` and
  `e` by one while keeping `c = 1`.
* A final `R4` clears `c`, returning to the canonical family.

Author: Claude Opus 4.8
Tokens used: 113129
-/

namespace Sz23_694_unofficial_100

def Q := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e, f⟩ => some ⟨a, b, c, d, e, f⟩
  | ⟨a+1, b, c, d, e, f⟩ => some ⟨a, b, c+1, d+1, e+1, f⟩
  | ⟨a, b, c+1, d, e, f+1⟩ => some ⟨a+1, b, c, d, e, f⟩
  | ⟨a, b, c+1, d, e, f⟩ => some ⟨a, b, c, d, e, f⟩
  | ⟨a, b, c, d+1, e, f⟩ => some ⟨a, b+1, c, d, e, f+2⟩
  | ⟨a, b+1, c, d, e+1, f⟩ => some ⟨a+1, b, c, d, e, f⟩
  | _ => none

/-- Phase A (`R5` repeated): with `a = c = 0`, all of `d` moves into `b`, adding
`2·d` to `f`. -/
theorem phaseA : ∀ n b e f, (⟨0, b, 0, n, e, f⟩ : Q) [fm]⊢* ⟨0, b + n, 0, 0, e, f + 2 * n⟩ := by
  intro n; induction n with
  | zero => intro b e f; rw [show b + 0 = b from by ring, show f + 2 * 0 = f from by ring]; finish
  | succ n ih =>
    intro b e f
    step fm
    apply stepStar_trans (ih (b + 1) e (f + 2))
    rw [show b + 1 + n = b + (n + 1) from by ring,
      show f + 2 + 2 * n = f + 2 * (n + 1) from by ring]; finish

/-- Phase B (`R6,R1` alternating): with `a = c = d = 0` and an odd `b = 2·m+1`, the
`b` register drains, consuming `m+1` units of `e`, and `R2` fires once to seed
`c = d = 1`. -/
theorem drainB : ∀ m r f, (⟨0, 2 * m + 1, 0, 0, r + m + 1, f⟩ : Q) [fm]⊢* ⟨0, 0, 1, 1, r + 1, f⟩ := by
  intro m; induction m with
  | zero =>
    intro r f
    rw [show 2 * 0 + 1 = 1 from by ring, show r + 0 + 1 = r + 1 from by ring]
    step fm; step fm; finish
  | succ m ih =>
    intro r f
    rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 from by ring,
      show r + (m + 1) + 1 = r + m + 1 + 1 from by ring]
    step fm; step fm
    exact ih r f

/-- Phase C (`R3,R2` alternating): with `c = 1`, every unit of `f` grows both `d`
and `e` by one, leaving `c = 1` and `f = 0`. -/
theorem bounce : ∀ n D E, (⟨0, 0, 1, D, E, n⟩ : Q) [fm]⊢* ⟨0, 0, 1, D + n, E + n, 0⟩ := by
  intro n; induction n with
  | zero => intro D E; rw [show D + 0 = D from by ring, show E + 0 = E from by ring]; finish
  | succ n ih =>
    intro D E
    step fm; step fm
    apply stepStar_trans (ih (D + 1) (E + 1))
    rw [show D + 1 + n = D + (n + 1) from by ring,
      show E + 1 + n = E + (n + 1) from by ring]; finish

/-- Canonical macro-step: `(0,0,0,2k+1,k+1+g,0) ⊢⁺ (0,0,0,4k+3,4k+g+3,0)`. -/
theorem macroStep (k g : ℕ) :
    (⟨0, 0, 0, 2 * k + 1, k + 1 + g, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 4 * k + 3, 4 * k + g + 3, 0⟩ := by
  apply stepStar_step_stepPlus (c₂ := (⟨0, 0, 1, 4 * k + 3, 4 * k + g + 3, 0⟩ : Q))
  · apply stepStar_trans (phaseA (2 * k + 1) 0 (k + 1 + g) 0)
    rw [show (0 : ℕ) + (2 * k + 1) = 2 * k + 1 from by ring,
      show (0 : ℕ) + 2 * (2 * k + 1) = 4 * k + 2 from by ring,
      show k + 1 + g = g + k + 1 from by ring]
    apply stepStar_trans (drainB k g (4 * k + 2))
    apply stepStar_trans (bounce (4 * k + 2) 1 (g + 1))
    rw [show 1 + (4 * k + 2) = 4 * k + 3 from by ring,
      show g + 1 + (4 * k + 2) = 4 * k + g + 3 from by ring]; finish
  · rfl

/-- Opening: `c₀` reaches the first canonical state `(0,0,0,1,1,0)`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 0, 1, 1, 0⟩ : Q) := by
  execute fm 2

/-- The machine does not halt. -/
theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts bootstrap
  apply progress_nonhalt_simple (fm := fm) (A := ℕ × ℕ)
    (fun p => (⟨0, 0, 0, 2 * p.1 + 1, p.1 + 1 + p.2, 0⟩ : Q)) (0, 0)
  rintro ⟨k, g⟩
  refine ⟨(2 * k + 1, 2 * k + g + 1), ?_⟩
  show (⟨0, 0, 0, 2 * k + 1, k + 1 + g, 0⟩ : Q) [fm]⊢⁺
    ⟨0, 0, 0, 2 * (2 * k + 1) + 1, (2 * k + 1) + 1 + (2 * k + g + 1), 0⟩
  rw [show 2 * (2 * k + 1) + 1 = 4 * k + 3 from by ring,
    show (2 * k + 1) + 1 + (2 * k + g + 1) = 4 * k + g + 3 from by ring]
  exact macroStep k g

end Sz23_694_unofficial_100
