import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #296: [35/6, 715/2, 8/1001, 3/5, 7/3]

Vector representation:
```
-1 -1  1  1  0  0
-1  0  1  0  1  1
 3  0  0 -1 -1 -1
 0  1 -1  0  0  0
 0 -1  0  1  0  0
```

This Fractran program doesn't halt.

The registers `e` and `f` stay equal forever (both are only touched by `R2`, which
increments them together, and `R3`, which decrements them together). The canonical
family is `(0,0,c,0,e,e)` with `c = 3^n`. Parameterizing `c = 3·(m+1)` and `e = (m+1)+g`,
one macro-step maps `(m,g) ↦ (3m+2, m+g+2)`, i.e. `c ↦ 3c` and `e ↦ e+c+1`. Each
macro-step decomposes into: `phaseA` (`R4` drains `c` into `b`), an opening `R5,R3`,
`superRounds` (`m` rounds of `R1,R1,R1,R3` that consume `b` while pumping `c` and `d`),
a `R1,R1,R2` tail, and `escalator` (`R3,R2,R2,R2` rounds draining `d` back into `c`/`e`).
Since `c` (a power of three) strictly grows on every macro-step and the family is closed
with no side conditions, the machine runs forever.

Author: Claude Code (Opus 4.8)
Tokens used: 119765
-/

namespace Sz23_694_unofficial_296

def Q := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e, f⟩ => some ⟨a, b, c+1, d+1, e, f⟩
  | ⟨a+1, b, c, d, e, f⟩ => some ⟨a, b, c+1, d, e+1, f+1⟩
  | ⟨a, b, c, d+1, e+1, f+1⟩ => some ⟨a+3, b, c, d, e, f⟩
  | ⟨a, b, c+1, d, e, f⟩ => some ⟨a, b+1, c, d, e, f⟩
  | ⟨a, b+1, c, d, e, f⟩ => some ⟨a, b, c, d+1, e, f⟩
  | _ => none

/-- Phase A (`R4` repeated): with `a = d = 0`, all of `c` moves into `b`. -/
theorem phaseA : ∀ c b e f, (⟨0, b, c, 0, e, f⟩ : Q) [fm]⊢* ⟨0, b + c, 0, 0, e, f⟩ := by
  intro c; induction c with
  | zero => intro b e f; rw [show b + 0 = b from by ring]; finish
  | succ c ih =>
    intro b e f
    step fm
    apply stepStar_trans (ih (b + 1) e f)
    rw [show (b + 1) + c = b + (c + 1) from by ring]; finish

/-- Super-rounds (`R1,R1,R1,R3` repeated): with `a = 3`, each round removes 3 from `b`,
adds 3 to `c`, adds 2 to `d`, and removes 1 from `e` and `f`. -/
theorem superRounds :
    ∀ k b c d e f, (⟨3, b + 3 * k, c, d, e + k, f + k⟩ : Q) [fm]⊢* ⟨3, b, c + 3 * k, d + 2 * k, e, f⟩ := by
  intro k; induction k with
  | zero =>
    intro b c d e f
    rw [show b + 3 * 0 = b from by ring, show c + 3 * 0 = c from by ring,
        show d + 2 * 0 = d from by ring, show e + 0 = e from by ring, show f + 0 = f from by ring]
    finish
  | succ k ih =>
    intro b c d e f
    rw [show b + 3 * (k + 1) = (b + 3 * k) + 3 from by ring,
        show e + (k + 1) = (e + k) + 1 from by ring,
        show f + (k + 1) = (f + k) + 1 from by ring]
    step fm; step fm; step fm; step fm
    apply stepStar_trans (ih b (c + 1 + 1 + 1) (d + 1 + 1) e f)
    rw [show (c + 1 + 1 + 1) + 3 * k = c + 3 * (k + 1) from by ring,
        show (d + 1 + 1) + 2 * k = d + 2 * (k + 1) from by ring]
    finish

/-- Escalator (`R3,R2,R2,R2` repeated): with `a = b = 0`, each round drains one unit of
`d`, adding 3 to `c` and 2 to each of `e` and `f`. -/
theorem escalator :
    ∀ d c e f, (⟨0, 0, c, d, e + 1, f + 1⟩ : Q) [fm]⊢* ⟨0, 0, c + 3 * d, 0, e + 1 + 2 * d, f + 1 + 2 * d⟩ := by
  intro d; induction d with
  | zero =>
    intro c e f
    rw [show c + 3 * 0 = c from by ring, show e + 1 + 2 * 0 = e + 1 from by ring,
        show f + 1 + 2 * 0 = f + 1 from by ring]
    finish
  | succ d ih =>
    intro c e f
    step fm; step fm; step fm; step fm
    apply stepStar_trans (ih (c + 1 + 1 + 1) (e + 1 + 1) (f + 1 + 1))
    rw [show (c + 1 + 1 + 1) + 3 * d = c + 3 * (d + 1) from by ring,
        show (e + 1 + 1) + 1 + 2 * d = e + 1 + 2 * (d + 1) from by ring,
        show (f + 1 + 1) + 1 + 2 * d = f + 1 + 2 * (d + 1) from by ring]
    finish

/-- Canonical macro-step: `(0,0,3(m+1),0,(m+1)+g,(m+1)+g) ⊢⁺ (0,0,9m+9,0,4m+5+g,4m+5+g)`,
i.e. `c ↦ 3c` and `e ↦ e + c + 1`. -/
theorem macroStep (m g : ℕ) :
    (⟨0, 0, 3 * (m + 1), 0, (m + 1) + g, (m + 1) + g⟩ : Q) [fm]⊢⁺
      ⟨0, 0, 9 * m + 9, 0, 4 * m + 5 + g, 4 * m + 5 + g⟩ := by
  have hA : (⟨0, 0, 3 * (m + 1), 0, (m + 1) + g, (m + 1) + g⟩ : Q) [fm]⊢*
      ⟨0, 3 * (m + 1), 0, 0, (m + 1) + g, (m + 1) + g⟩ := by
    have h := phaseA (3 * (m + 1)) 0 ((m + 1) + g) ((m + 1) + g)
    rw [show (0 : ℕ) + 3 * (m + 1) = 3 * (m + 1) from by ring] at h
    exact h
  have hOpen : (⟨0, 3 * (m + 1), 0, 0, (m + 1) + g, (m + 1) + g⟩ : Q) [fm]⊢⁺
      ⟨3, 3 * m + 2, 0, 0, m + g, m + g⟩ := by
    rw [show 3 * (m + 1) = (3 * m + 2) + 1 from by ring]
    step fm
    rw [show (m + 1) + g = (m + g) + 1 from by ring]
    step fm
    finish
  have hSR : (⟨3, 3 * m + 2, 0, 0, m + g, m + g⟩ : Q) [fm]⊢* ⟨3, 2, 3 * m, 2 * m, g, g⟩ := by
    have h := superRounds m 2 0 0 g g
    rw [show (2 : ℕ) + 3 * m = 3 * m + 2 from by ring, show g + m = m + g from by ring,
        show (0 : ℕ) + 3 * m = 3 * m from by ring, show (0 : ℕ) + 2 * m = 2 * m from by ring] at h
    exact h
  have hTail : (⟨3, 2, 3 * m, 2 * m, g, g⟩ : Q) [fm]⊢* ⟨0, 0, 3 * m + 3, 2 * m + 2, g + 1, g + 1⟩ := by
    step fm; step fm; step fm
    rw [show 3 * m + 1 + 1 + 1 = 3 * m + 3 from by ring, show 2 * m + 1 + 1 = 2 * m + 2 from by ring]
    finish
  have hEsc : (⟨0, 0, 3 * m + 3, 2 * m + 2, g + 1, g + 1⟩ : Q) [fm]⊢*
      ⟨0, 0, 9 * m + 9, 0, 4 * m + 5 + g, 4 * m + 5 + g⟩ := by
    have h := escalator (2 * m + 2) (3 * m + 3) g g
    rw [show (3 * m + 3) + 3 * (2 * m + 2) = 9 * m + 9 from by ring,
        show g + 1 + 2 * (2 * m + 2) = 4 * m + 5 + g from by ring] at h
    exact h
  exact stepStar_stepPlus_stepPlus hA
    (stepPlus_stepStar_stepPlus hOpen (stepStar_trans hSR (stepStar_trans hTail hEsc)))

/-- Opening: `c₀` reaches the first canonical state `(0,0,3,0,3,3)`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 3, 0, 3, 3⟩ : Q) := by
  execute fm 7

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts bootstrap
  apply progress_nonhalt_simple (fm := fm) (A := ℕ × ℕ)
    (fun p => (⟨0, 0, 3 * (p.1 + 1), 0, (p.1 + 1) + p.2, (p.1 + 1) + p.2⟩ : Q)) (0, 2)
  rintro ⟨m, g⟩
  refine ⟨(3 * m + 2, m + g + 2), ?_⟩
  show (⟨0, 0, 3 * (m + 1), 0, (m + 1) + g, (m + 1) + g⟩ : Q) [fm]⊢⁺
    ⟨0, 0, 3 * ((3 * m + 2) + 1), 0, ((3 * m + 2) + 1) + (m + g + 2), ((3 * m + 2) + 1) + (m + g + 2)⟩
  rw [show 3 * ((3 * m + 2) + 1) = 9 * m + 9 from by ring,
      show ((3 * m + 2) + 1) + (m + g + 2) = 4 * m + 5 + g from by ring]
  exact macroStep m g

end Sz23_694_unofficial_296
