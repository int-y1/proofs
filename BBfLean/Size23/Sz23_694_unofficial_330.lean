import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #330: [4/15, 3/14, 25/2, 539/5, 15/77]

Vector representation:
```
 2 -1 -1  0  0
-1  1  0 -1  0
-1  0  2  0  0
 0  0 -1  2  1
 0  1  1 -1 -1
```

This Fractran program doesn't halt.

The orbit funnels into canonical states of the form `(0,0,C,0,E)`. From such a
state the program dumps `C` into `(d,e)` via `R4`, drains `d` in `R5,R1,R2,R2`
rounds while accumulating `b`, converts `b` back into `a` via `R3,R1,R1` rounds and
finally pours `a` into `c` via `R3`, arriving at the next canonical `(0,0,C',0,E')`.
The induced map is `C ↦ 4C+1` when `C ≡ 1 (mod 3)` and `C ↦ 4C+2` when
`C ≡ 2 (mod 3)`, with `E ↦ E + ⌊C/3⌋`; a state with `C ≡ 0 (mod 3)` would halt,
but `C ≡ 1` maps to `C' ≡ 2` and `C ≡ 2` maps to `C' ≡ 1`, so starting from
`C = 2` the residue alternates `2,1,2,1,…` and never becomes `0 (mod 3)`. Hence `C`
grows roughly like `4ⁿ` forever and the machine never halts.

Author: Claude
Tokens used: 158614
-/

namespace Sz23_694_unofficial_330

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d+1, e⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+2, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b, c, d+2, e+1⟩
  | ⟨a, b, c, d+1, e+1⟩ => some ⟨a, b+1, c+1, d, e⟩
  | _ => none

/-- Dump register `c` into `d,e` via `R4`. -/
theorem phase1 : ∀ C d e, (⟨0,0,C,d,e⟩:Q) [fm]⊢* ⟨0,0,0,d+2*C,e+C⟩ := by
  intro C
  induction' C with C ih <;> intro d e
  · finish
  · step fm
    rw [show d+2*(C+1) = (d+2)+2*C from by ring, show e+(C+1) = (e+1)+C from by ring]
    exact ih (d+2) (e+1)

/-- Drain rounds `R5,R1,R2,R2`: remove 3 from `d`, 1 from `e`, add 2 to `b`, per round. -/
theorem phase2 : ∀ r B d e, (⟨0,B,0,d+3*r,e+r⟩:Q) [fm]⊢* ⟨0,B+2*r,0,d,e⟩ := by
  intro r
  induction' r with r ih <;> intro B d e
  · finish
  · rw [show d+3*(r+1) = (d+3*r)+3 from by ring, show e+(r+1) = (e+r)+1 from by ring]
    step fm; step fm; step fm; step fm
    rw [show B+2*(r+1) = (B+2)+2*r from by ring]
    exact ih (B+2) d e

/-- Convert `b` into `a` via `R3,R1,R1`: remove 2 from `b`, add 3 to `a`, per round. -/
theorem phase3 : ∀ r a b e, (⟨a+1,b+2*r,0,0,e⟩:Q) [fm]⊢* ⟨a+1+3*r,b,0,0,e⟩ := by
  intro r
  induction' r with r ih <;> intro a b e
  · finish
  · rw [show b+2*(r+1) = (b+2*r)+2 from by ring]
    step fm; step fm; step fm
    rw [show a+1+3*(r+1) = (a+3)+1+3*r from by ring]
    exact ih (a+3) b e

/-- Convert `a` into `c` via `R3` (each step `a-1`, `c+2`), down to `a = 0`. -/
theorem phase4 : ∀ a c e, (⟨a,0,c,0,e⟩:Q) [fm]⊢* ⟨0,0,c+2*a,0,e⟩ := by
  intro a
  induction' a with a ih <;> intro c e
  · finish
  · step fm
    rw [show c+2*(a+1) = (c+2)+2*a from by ring]
    exact ih (c+2) e

/-- Single steps, robust to symbolic (non-succ) registers via `rcases`. -/
theorem sR5 (b d e : ℕ) : (⟨0,b,0,d+1,e+1⟩:Q) [fm]⊢ ⟨0,b+1,1,d,e⟩ := by
  rcases b with _|b <;> rfl
theorem sR1 (a b c d e : ℕ) : (⟨a,b+1,c+1,d,e⟩:Q) [fm]⊢ ⟨a+2,b,c,d,e⟩ := by
  rcases a with _|a <;> rfl
theorem sR2 (a b d e : ℕ) : (⟨a+1,b,0,d+1,e⟩:Q) [fm]⊢ ⟨a,b+1,0,d,e⟩ := by
  rcases b with _|b <;> rfl
theorem sR3 (a b e : ℕ) : (⟨a+1,b,0,0,e⟩:Q) [fm]⊢ ⟨a,b,2,0,e⟩ := by
  rcases b with _|b <;> rfl

/-- Macro for `C ≡ 1 (mod 3)` canonical states: `C = 3k+1 ↦ 4C+1 = 3(4k+1)+2`. -/
theorem macroFalse (k E : ℕ) :
    (⟨0,0,3*k+1,0,E⟩:Q) [fm]⊢⁺ ⟨0,0,3*(4*k+1)+2,0,E+k⟩ := by
  rw [show 3*(4*k+1)+2 = 12*k+5 from by ring]
  apply step_stepStar_stepPlus (c₂ := ⟨0,0,3*k,2,E+1⟩) (by rfl)
  apply stepStar_trans (phase1 (3*k) 2 (E+1))
  rw [show (2:ℕ)+2*(3*k) = 2+3*(2*k) from by ring, show (E+1)+3*k = (E+k+1)+2*k from by ring]
  apply stepStar_trans (phase2 (2*k) 0 2 (E+k+1))
  apply stepStar_trans (step_stepStar (sR5 (0+2*(2*k)) 1 (E+k)))
  apply stepStar_trans (step_stepStar (sR1 0 (0+2*(2*k)) 0 1 (E+k)))
  apply stepStar_trans (step_stepStar (sR2 1 (0+2*(2*k)) 0 (E+k)))
  rw [show (0+2*(2*k))+1 = 1+2*(2*k) from by ring]
  apply stepStar_trans (phase3 (2*k) 0 1 (E+k))
  rw [show (0+1+3*(2*k)) = 6*k+1 from by ring]
  apply stepStar_trans (step_stepStar (sR3 (6*k) 1 (E+k)))
  apply stepStar_trans (step_stepStar (sR1 (6*k) 0 1 0 (E+k)))
  apply stepStar_trans (phase4 (6*k+2) 1 (E+k))
  rw [show 1+2*(6*k+2) = 12*k+5 from by ring]
  finish

/-- Macro for `C ≡ 2 (mod 3)` canonical states: `C = 3k+2 ↦ 4C+2 = 3(4k+3)+1`. -/
theorem macroTrue (k E : ℕ) :
    (⟨0,0,3*k+2,0,E⟩:Q) [fm]⊢⁺ ⟨0,0,3*(4*k+3)+1,0,E+k⟩ := by
  rw [show 3*(4*k+3)+1 = 12*k+10 from by ring]
  apply step_stepStar_stepPlus (c₂ := ⟨0,0,3*k+1,2,E+1⟩) (by rfl)
  apply stepStar_trans (phase1 (3*k+1) 2 (E+1))
  rw [show (2:ℕ)+2*(3*k+1) = 1+3*(2*k+1) from by ring,
      show (E+1)+(3*k+1) = (E+k+1)+(2*k+1) from by ring]
  apply stepStar_trans (phase2 (2*k+1) 0 1 (E+k+1))
  apply stepStar_trans (step_stepStar (sR5 (0+2*(2*k+1)) 0 (E+k)))
  apply stepStar_trans (step_stepStar (sR1 0 (0+2*(2*k+1)) 0 0 (E+k)))
  apply stepStar_trans (phase3 (2*k+1) 1 0 (E+k))
  rw [show (1+1+3*(2*k+1)) = 6*k+5 from by ring]
  apply stepStar_trans (phase4 (6*k+5) 0 (E+k))
  rw [show 0+2*(6*k+5) = 12*k+10 from by ring]
  finish

/-- Canonical family: `true` marks `C ≡ 2 (mod 3)`, `false` marks `C ≡ 1 (mod 3)`. -/
def C_fn : Bool × ℕ × ℕ → Q := fun x =>
  match x with
  | (true, k, E) => ⟨0, 0, 3*k+2, 0, E⟩
  | (false, k, E) => ⟨0, 0, 3*k+1, 0, E⟩

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨0,0,2,0,0⟩)
  · unfold c₀; execute fm 1
  · refine progress_nonhalt_simple C_fn (true, 0, 0) (fun i => ?_)
    obtain ⟨b, k, E⟩ := i
    cases b
    · exact ⟨(true, 4*k+1, E+k), macroFalse k E⟩
    · exact ⟨(false, 4*k+3, E+k), macroTrue k E⟩

end Sz23_694_unofficial_330
