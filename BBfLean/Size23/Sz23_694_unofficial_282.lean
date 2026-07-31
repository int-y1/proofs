import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #282: [35/6, 16/55, 77/2, 9/7, 5/3]

Vector representation:
```
-1 -1  1  1  0
 4  0 -1  0 -1
-1  0  0  1  1
 0  2  0 -1  0
 0 -1  1  0  0
```

This Fractran program doesn't halt.

## Orbit structure

Starting from `c₀`, the orbit settles into the canonical family `(0, 0, 0, D, E)`
(only the registers `d` and `e` are nonzero). One macro-step maps
`(0, 0, 0, D, E) ⊢⁺ (0, 0, 0, 8D, E + 4D + 1)`, a clean affine "odometer": `D`
octuples every round while `E` picks up `4D + 1`. After the first canonical state
`(0,0,0,1,1)` the register `D` is always even, so the recurring family is
parameterized by an even `D = 2m`. The macro decomposes into reusable phases:
`phaseA` (`R4` repeated) doubles `d` into `b` (`D`→`2D`); one `R5` then one `R2`
prime the interleaved loop; `phaseD` is the `R1,R1,R1,R1,R2` super-round that drains
`b` while pushing into `(c, d)`; `phaseE` is the `R2` burst that drains the leftover
`e`; `phaseF` is the `R3,R2` alternation that drains `c` back into `(a, d)`; and
`phaseG` is the final `R3` drain of `a` into `(d, e)`, refilling the canonical
`(D, E)`.

## The proof

The invariant `P` is a canonical state `(0, 0, 0, 2m, m + f)` with `m ≥ 1` and
`f ≤ 3m - 1` (encoded by a slack `g` with `f + g = 3m - 1` after writing `m = M+1`).
These bounds are exactly `D/2 ≤ E ≤ 2D - 1`; they keep every drain long enough and
are preserved by `(D, E) ↦ (8D, E + 4D + 1)`, so `progress_nonhalt` closes the goal.
The orbit grows without bound (`D = 8^k`), so the machine never halts.

Author: Claude Opus 4.8
Tokens used: 97339
-/

namespace Sz23_694_unofficial_282

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c+1, d+1, e⟩
  | ⟨a, b, c+1, d, e+1⟩ => some ⟨a+4, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+1, e+1⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | _ => none

/-- Phase A (`R4` repeated): with `a = c = 0`, drain `d` into `b`, doubling. -/
theorem phaseA : ∀ n b e, (⟨0, b, 0, n, e⟩ : Q) [fm]⊢* ⟨0, b+2*n, 0, 0, e⟩ := by
  intro n; induction n with
  | zero => intro b e; rw [show b+2*0 = b from by ring]; finish
  | succ n ih =>
    intro b e
    step fm
    apply stepStar_trans (ih (b+2) e)
    rw [show (b+2)+2*n = b+2*(n+1) from by ring]; finish

/-- A single `R2` step, generic over the (symbolic) accumulator `a`. -/
theorem stepR2 : ∀ a c d e, (⟨a, 0, c+1, d, e+1⟩ : Q) [fm]⊢ ⟨a+4, 0, c, d, e⟩ := by
  intro a c d e
  rcases a with _ | a <;> rfl

/-- One `R1,R1,R1,R1,R2` super-round: with `a = 4`, move four units of `b` into
`(c, d)` and refill `a`, spending one unit of `e`. -/
theorem roundD : ∀ b c d e, (⟨4, b+4, c, d, e+1⟩ : Q) [fm]⊢* ⟨4, b, c+3, d+4, e⟩ := by
  intro b c d e
  step fm; step fm; step fm; step fm; step fm; finish

/-- Phase D (`(R1×4,R2)` super-rounds then `R1×3`): drain `b` fully. -/
theorem phaseD : ∀ k c d e,
    (⟨4, 4*k+3, c, d, e+k⟩ : Q) [fm]⊢* ⟨1, 0, c+3*k+3, d+4*k+3, e⟩ := by
  intro k; induction k with
  | zero =>
    intro c d e
    rw [show 4*0+3 = 3 from by ring, show e+0 = e from by ring,
        show c+3*0+3 = c+3 from by ring, show d+4*0+3 = d+3 from by ring]
    step fm; step fm; step fm; finish
  | succ k ih =>
    intro c d e
    rw [show 4*(k+1)+3 = (4*k+3)+4 from by ring, show e+(k+1) = (e+k)+1 from by ring]
    apply stepStar_trans (roundD (4*k+3) c d (e+k))
    apply stepStar_trans (ih (c+3) (d+4) e)
    rw [show (c+3)+3*k+3 = c+3*(k+1)+3 from by ring,
        show (d+4)+4*k+3 = d+4*(k+1)+3 from by ring]; finish

/-- Phase E (`R2` repeated): with `b = 0`, drain `e` while decrementing `c`. -/
theorem phaseE : ∀ j a c d, (⟨a, 0, c+j, d, j⟩ : Q) [fm]⊢* ⟨a+4*j, 0, c, d, 0⟩ := by
  intro j; induction j with
  | zero => intro a c d; rw [show a+4*0 = a from by ring, show c+0 = c from by ring]; finish
  | succ j ih =>
    intro a c d
    rw [show c+(j+1) = (c+j)+1 from by ring]
    apply stepStar_trans (step_stepStar (stepR2 a (c+j) d j))
    apply stepStar_trans (ih (a+4) c d)
    rw [show (a+4)+4*j = a+4*(j+1) from by ring]; finish

/-- Phase F (`R3,R2` super-round repeated): with `b = e = 0`, drain `c` back into
`(a, d)` — each round `a += 3`, `c -= 1`, `d += 1`. -/
theorem phaseF : ∀ n a d, (⟨a+1, 0, n, d, 0⟩ : Q) [fm]⊢* ⟨a+1+3*n, 0, 0, d+n, 0⟩ := by
  intro n; induction n with
  | zero => intro a d; rw [show a+1+3*0 = a+1 from by ring, show d+0 = d from by ring]; finish
  | succ n ih =>
    intro a d
    step fm
    apply stepStar_trans (step_stepStar (stepR2 a n (d+1) 0))
    apply stepStar_trans (ih (a+3) (d+1))
    rw [show (a+3)+1+3*n = a+1+3*(n+1) from by ring,
        show (d+1)+n = d+(n+1) from by ring]; finish

/-- Phase G (`R3` repeated): with `b = c = 0`, drain `a` into `d` and `e`. -/
theorem phaseG : ∀ n d e, (⟨n, 0, 0, d, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, d+n, e+n⟩ := by
  intro n; induction n with
  | zero => intro d e; rw [show d+0 = d from by ring, show e+0 = e from by ring]; finish
  | succ n ih =>
    intro d e
    step fm
    apply stepStar_trans (ih (d+1) (e+1))
    rw [show (d+1)+n = d+(n+1) from by ring, show (e+1)+n = e+(n+1) from by ring]; finish

/-- The canonical → canonical macro (even `D = 2M+2`):
`(0,0,0,2M+2,M+1+f) ⊢⁺ (0,0,0,16M+16,9M+f+10)`. The slack `g` with `f+g = 3M+2`
(i.e. `f ≤ 3M+2`) keeps every intermediate register non-negative. -/
theorem macroStep : ∀ M f g, f+g = 3*M+2 →
    (⟨0, 0, 0, 2*M+2, M+1+f⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 16*M+16, 9*M+f+10⟩ := by
  intro M f g hfg
  apply stepStar_stepPlus_stepPlus (phaseA (2*M+2) 0 (M+1+f))
  rw [show (0:ℕ)+2*(2*M+2) = 4*M+4 from by ring]
  step fm
  rw [show M+1+f = (M+f)+1 from by ring]
  step fm
  rw [show M+f = f+M from by ring]
  apply stepStar_trans (phaseD M 0 0 f)
  rw [show (0:ℕ)+3*M+3 = g+1+f from by omega, show (0:ℕ)+4*M+3 = 4*M+3 from by ring]
  apply stepStar_trans (phaseE f 1 (g+1) (4*M+3))
  rw [show (1:ℕ)+4*f = 4*f+1 from by ring]
  apply stepStar_trans (phaseF (g+1) (4*f) (4*M+3))
  apply stepStar_trans (phaseG (4*f+1+3*(g+1)) ((4*M+3)+(g+1)) 0)
  rw [show ((4*M+3)+(g+1))+(4*f+1+3*(g+1)) = 16*M+16 from by omega,
      show (0:ℕ)+(4*f+1+3*(g+1)) = 9*M+f+10 from by omega]
  finish

/-- Invariant: an even-`D` canonical state `(0,0,0,2M+2,M+1+f)` with slack `g`,
`f+g = 3M+2`. -/
def P (q : Q) : Prop :=
  ∃ M f g, q = (⟨0, 0, 0, 2*M+2, M+1+f⟩ : Q) ∧ f+g = 3*M+2

theorem progress : ∀ q, P q → ∃ q', P q' ∧ q [fm]⊢⁺ q' := by
  intro q hq
  obtain ⟨M, f, g, rfl, hfg⟩ := hq
  refine ⟨⟨0, 0, 0, 2*(8*M+7)+2, (8*M+7)+1+(M+f+2)⟩,
    ⟨8*M+7, M+f+2, 23*M+21-f, rfl, by omega⟩, ?_⟩
  rw [show 2*(8*M+7)+2 = 16*M+16 from by ring,
      show (8*M+7)+1+(M+f+2) = 9*M+f+10 from by ring]
  exact macroStep M f g hfg

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨0, 0, 0, 8, 6⟩ : Q)) (by execute fm 13)
  exact progress_nonhalt P progress ⟨3, 2, 9, rfl, by omega⟩

end Sz23_694_unofficial_282
