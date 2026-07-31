import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #504: [7/15, 9/14, 4/3, 275/2, 14/55]

Vector representation:
```
 0 -1 -1  1  0
-1  2  0 -1  0
 2 -1  0  0  0
-1  0  2  0  1
 1  0 -1  1 -1
```

This Fractran program doesn't halt.

The orbit funnels into canonical states of the form `(a,0,0,0,e)`. From such a
state the program dumps `a` into `(c,e)` via `R4` (reaching `(0,0,2a,0,e+a)`), runs
`R5,R2,R1,R1` super-rounds that trade `3` units of `c` for `2` units of `d` while
draining `e`, and finally drains `d` and `b` together through `R3,R2,R2` rounds that
preserve the linear quantity `a+2b+3d` and pour everything back into `a`, arriving at
the next canonical `(a',0,0,0,e')`. The induced map is `a ↦ 4a+1` when `a ≡ 1 (mod 3)`
and `a ↦ 4a+2` when `a ≡ 2 (mod 3)`, with `e ↦ e + ⌊a/3⌋`; a state with `a ≡ 0 (mod 3)`
would halt, but `a ≡ 1` maps to `a' ≡ 2` and `a ≡ 2` maps to `a' ≡ 1`, so starting from
`a = 5` the residue alternates `2,1,2,1,…` and never becomes `0 (mod 3)`. Hence `a`
grows roughly like `4ⁿ` forever and the machine never halts. (This machine is #493 with
`4/3` and `9/14` swapped, which flips the `R2`/`R3` priority and reshapes the drain.)

Author: Claude
Tokens used: 101164
-/

namespace Sz23_694_unofficial_504

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a+1, b, c, d+1, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+2, d, e+1⟩
  | ⟨a, b, c+1, d, e+1⟩ => some ⟨a+1, b, c, d+1, e⟩
  | _ => none

/-- Dump register `a` into `c,e` via `R4` (each step `a-1`, `c+2`, `e+1`). -/
theorem phaseA : ∀ a c e, (⟨a,0,c,0,e⟩:Q) [fm]⊢* ⟨0,0,c+2*a,0,e+a⟩ := by
  intro a
  induction' a with a ih <;> intro c e
  · finish
  · step fm
    rw [show c+2*(a+1) = (c+2)+2*a from by ring, show e+(a+1) = (e+1)+a from by ring]
    exact ih (c+2) (e+1)

/-- Super-round `R5,R2,R1,R1`: remove `3` from `c`, `1` from `e`, add `2` to `d`,
per round. -/
theorem phaseB : ∀ k c d e, (⟨0,0,c+3*k,d,e+k⟩:Q) [fm]⊢* ⟨0,0,c,d+2*k,e⟩ := by
  intro k
  induction' k with k ih <;> intro c d e
  · finish
  · rw [show c+3*(k+1) = (c+3*k)+3 from by ring, show e+(k+1) = (e+k)+1 from by ring]
    step fm; step fm; step fm; step fm
    rw [show d+2*(k+1) = (d+2)+2*k from by ring]
    exact ih c (d+2) e

/-- Pure `R3` drain of `b` into `a` (each step `b-1`, `a+2`). -/
theorem phaseE : ∀ b a e, (⟨a,b,0,0,e⟩:Q) [fm]⊢* ⟨a+2*b,0,0,0,e⟩ := by
  intro b
  induction' b with b ih <;> intro a e
  · rw [show a+2*0 = a from by ring]; finish
  · apply stepStar_trans (step_stepStar (show (⟨a,b+1,0,0,e⟩:Q) [fm]⊢ ⟨a+2,b,0,0,e⟩ from rfl))
    rw [show a+2*(b+1) = (a+2)+2*b from by ring]
    exact ih (a+2) e

/-- Interdependent drain of `d,b` (rounds of `R3,R2,R2`, preserving `a+2b+3d`),
finishing with the pure `R3` `b`-drain. -/
theorem phaseDrain : ∀ d a b e, (⟨a+1,b,0,d,e⟩:Q) [fm]⊢* ⟨a+1+2*b+3*d,0,0,0,e⟩ := by
  intro d
  induction' d with d ih <;> intro a b e
  · rw [show a+1+2*b+3*0 = (a+1)+2*b from by ring]
    exact phaseE b (a+1) e
  · apply stepStar_trans (step_stepStar (show (⟨a+1,b,0,d+1,e⟩:Q) [fm]⊢ ⟨a,b+2,0,d,e⟩ from by
      rcases b with _|b <;> rfl))
    rcases a with _ | a
    · apply stepStar_trans (step_stepStar (show (⟨0,b+2,0,d,e⟩:Q) [fm]⊢ ⟨2,b+1,0,d,e⟩ from by
        rcases d with _|d <;> rfl))
      rw [show (0:ℕ)+1+2*b+3*(d+1) = 1+1+2*(b+1)+3*d from by ring]
      exact ih 1 (b+1) e
    · rw [show (a+1)+1+2*b+3*(d+1) = a+1+2*(b+2)+3*d from by ring]
      exact ih a (b+2) e

/-- Single steps, robust to symbolic registers via `rfl`. -/
theorem hR5 (c d e : ℕ) : (⟨0,0,c+1,d,e+1⟩:Q) [fm]⊢ ⟨1,0,c,d+1,e⟩ := by
  rcases d with _|d <;> rfl
theorem hR2 (a c d e : ℕ) : (⟨a+1,0,c,d+1,e⟩:Q) [fm]⊢ ⟨a,2,c,d,e⟩ := by rfl
theorem hR1 (a b c d e : ℕ) : (⟨a,b+1,c+1,d,e⟩:Q) [fm]⊢ ⟨a,b,c,d+1,e⟩ := by rfl
theorem hR3 (b d e : ℕ) : (⟨0,b+1,0,d,e⟩:Q) [fm]⊢ ⟨2,b,0,d,e⟩ := by
  rcases d with _|d <;> rfl

/-- Macro for `a ≡ 2 (mod 3)`: `a = 3m+2 ↦ 4a+2 = 3(4m+3)+1`, `e ↦ e+m`. -/
theorem macroTrue (m e : ℕ) :
    (⟨3*m+2,0,0,0,e⟩:Q) [fm]⊢⁺ ⟨3*(4*m+3)+1,0,0,0,e+m⟩ := by
  rw [show 3*(4*m+3)+1 = 12*m+10 from by ring]
  apply step_stepStar_stepPlus (c₂ := ⟨3*m+1,0,2,0,e+1⟩) (by rfl)
  apply stepStar_trans (phaseA (3*m+1) 2 (e+1))
  rw [show 2+2*(3*m+1) = 1+3*(2*m+1) from by ring,
      show (e+1)+(3*m+1) = (e+m+1)+(2*m+1) from by ring]
  apply stepStar_trans (phaseB (2*m+1) 1 0 (e+m+1))
  apply stepStar_trans (step_stepStar (hR5 0 (0+2*(2*m+1)) (e+m)))
  apply stepStar_trans (step_stepStar (hR2 0 0 (0+2*(2*m+1)) (e+m)))
  rw [show (0:ℕ)+2*(2*m+1) = 4*m+2 from by ring]
  apply stepStar_trans (step_stepStar (hR3 1 (4*m+2) (e+m)))
  apply stepStar_trans (phaseDrain (4*m+2) 1 1 (e+m))
  rw [show 1+1+2*1+3*(4*m+2) = 12*m+10 from by ring]
  finish

/-- Macro for `a ≡ 1 (mod 3)`: `a = 3m+1 ↦ 4a+1 = 3(4m+1)+2`, `e ↦ e+m`. -/
theorem macroFalse (m e : ℕ) :
    (⟨3*m+1,0,0,0,e⟩:Q) [fm]⊢⁺ ⟨3*(4*m+1)+2,0,0,0,e+m⟩ := by
  rw [show 3*(4*m+1)+2 = 12*m+5 from by ring]
  apply step_stepStar_stepPlus (c₂ := ⟨3*m,0,2,0,e+1⟩) (by rfl)
  apply stepStar_trans (phaseA (3*m) 2 (e+1))
  rw [show 2+2*(3*m) = 2+3*(2*m) from by ring,
      show (e+1)+(3*m) = (e+m+1)+(2*m) from by ring]
  apply stepStar_trans (phaseB (2*m) 2 0 (e+m+1))
  apply stepStar_trans (step_stepStar (hR5 1 (0+2*(2*m)) (e+m)))
  apply stepStar_trans (step_stepStar (hR2 0 1 (0+2*(2*m)) (e+m)))
  apply stepStar_trans (step_stepStar (hR1 0 1 0 (0+2*(2*m)) (e+m)))
  rw [show (0:ℕ)+2*(2*m) = 4*m from by ring]
  apply stepStar_trans (step_stepStar (hR3 0 (4*m+1) (e+m)))
  apply stepStar_trans (phaseDrain (4*m+1) 1 0 (e+m))
  rw [show 1+1+2*0+3*(4*m+1) = 12*m+5 from by ring]
  finish

/-- Canonical family: `true` marks `a ≡ 2 (mod 3)`, `false` marks `a ≡ 1 (mod 3)`. -/
def C_fn : Bool × ℕ × ℕ → Q := fun x =>
  match x with
  | (true, m, e) => ⟨3*m+2, 0, 0, 0, e⟩
  | (false, m, e) => ⟨3*m+1, 0, 0, 0, e⟩

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨5,0,0,0,0⟩)
  · unfold c₀; execute fm 8
  · refine progress_nonhalt_simple C_fn (true, 1, 0) (fun i => ?_)
    obtain ⟨b, m, e⟩ := i
    cases b
    · exact ⟨(true, 4*m+1, e+m), macroFalse m e⟩
    · exact ⟨(false, 4*m+3, e+m), macroTrue m e⟩

end Sz23_694_unofficial_504
