import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #194: [16/15, 1/14, 33/2, 7/3, 50/77]

Vector representation:
```
 4 -1 -1  0  0
-1  0  0 -1  0
-1  1  0  0  1
 0 -1  0  1  0
 1  0  2 -1 -1
```

This Fractran program doesn't halt.

## Orbit structure

This machine is matrix-similar to #78: relabelling registers `(a,b,c,d,e)` of #78
as `(a,c,d,b,e)` maps #78's rules exactly onto #194's rules. The orbit runs through
the canonical family `(2*k+1, 0, 0, 0, e)`. From such a state the machine performs
four phases:

* `phaseA` (rule 3, `a` times): `(a,C,0,0,E) ⊢* (0,a+C,0,0,E+a)`.
* `phaseB` (rule 4, drain `b` into `d`): `(0,C,0,B,E) ⊢* (0,0,0,C+B,E)`.
* `phaseC` (rules 5/2 alternating, `b`-drain odd): `(0,0,D,2k+1,E+k+1) ⊢* (1,0,2k+2+D,0,E)`.
* `phaseD` (rules 3/1 alternating, drain `c`): `(A+1,0,D0,0,E) ⊢* (A+1+3D0,0,0,0,E+D0)`.

Composing them gives the macro-step

`(2k+1, 0, 0, 0, e) ⊢⁺ (2*(3k+3)+1, 0, 0, 0, e+3k+2)`,

i.e. `k ↦ 3k+3` and `e ↦ e+3k+2`. Since `a = 2k+1` stays odd forever and the
recurrence is a clean affine map, every canonical state reaches the next one, so
the machine never halts. (`a` grows like `3ⁿ`.)

Author: Claude
Tokens used: 46677
-/

namespace Sz23_694_unofficial_194

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+4, b, c, d, e⟩
  | ⟨a+1, b, c, d+1, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d, e+1⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b, c, d+1, e+1⟩ => some ⟨a+1, b, c+2, d, e⟩
  | _ => none

/-- Phase A: rule 3 fires `A` times, moving `a` into `b` and `e`. -/
theorem phaseA : ∀ A C E, (⟨A, C, 0, 0, E⟩ : Q) [fm]⊢* ⟨0, A+C, 0, 0, E+A⟩ := by
  intro A
  induction' A with A ih <;> intro C E
  · ring_nf; finish
  · step fm
    apply stepStar_trans (ih (C+1) (E+1))
    ring_nf; finish

/-- Phase B: rule 4 drains `b` into `d`. -/
theorem phaseB : ∀ C B E, (⟨0, C, 0, B, E⟩ : Q) [fm]⊢* ⟨0, 0, 0, C+B, E⟩ := by
  intro C
  induction' C with C ih <;> intro B E
  · ring_nf; finish
  · step fm
    apply stepStar_trans (ih (B+1) E)
    ring_nf; finish

/-- Phase C: rules 5/2 alternate, draining the odd register `d`. -/
theorem phaseC : ∀ k E D, (⟨0, 0, D, 2*k+1, E+k+1⟩ : Q) [fm]⊢* ⟨1, 0, 2*k+2+D, 0, E⟩ := by
  intro k
  induction' k with k ih <;> intro E D
  · step fm; ring_nf; finish
  · step fm; step fm
    apply stepStar_trans (ih E (D+2))
    ring_nf; finish

/-- Phase D: rules 3/1 alternate, draining `c` and growing `a`. -/
theorem phaseD : ∀ D0 A E, (⟨A+1, 0, D0, 0, E⟩ : Q) [fm]⊢* ⟨A+1+3*D0, 0, 0, 0, E+D0⟩ := by
  intro D0
  induction' D0 with D0 ih <;> intro A E
  · ring_nf; finish
  · step fm; step fm
    apply stepStar_trans (ih (A+3) (E+1))
    ring_nf; finish

/-- The canonical macro-step, as a `⊢*` chain. -/
theorem main_star (k e : ℕ) :
    (⟨2*k+1, 0, 0, 0, e⟩ : Q) [fm]⊢* ⟨2*(3*k+3)+1, 0, 0, 0, e+3*k+2⟩ := by
  apply stepStar_trans (phaseA (2*k+1) 0 e)
  apply stepStar_trans (phaseB (2*k+1) 0 (e+(2*k+1)))
  rw [show e+(2*k+1) = e+k+k+1 from by ring]
  apply stepStar_trans (phaseC k (e+k) 0)
  apply stepStar_trans (phaseD (2*k+2) 0 (e+k))
  ring_nf; finish

/-- The canonical macro-step as a `⊢⁺` (non-zero) transition. -/
theorem main_trans (k e : ℕ) :
    (⟨2*k+1, 0, 0, 0, e⟩ : Q) [fm]⊢⁺ ⟨2*(3*k+3)+1, 0, 0, 0, e+3*k+2⟩ := by
  refine stepStar_stepPlus (main_star k e) ?_
  intro h
  have h1 : (2*k+1 : ℕ) = 2*(3*k+3)+1 := congrArg (·.1) h
  omega

theorem nonhalt : ¬halts fm c₀ := by
  unfold c₀
  apply progress_nonhalt_simple (fm := fm) (A := ℕ × ℕ)
    (fun p ↦ (⟨2*p.1+1, 0, 0, 0, p.2⟩ : Q)) ⟨0, 0⟩
  intro p
  exact ⟨⟨3*p.1+3, p.2+3*p.1+2⟩, main_trans p.1 p.2⟩

end Sz23_694_unofficial_194
