import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #64: [1/30, 7/3, 45/77, 2/7, 11979/2]

Vector representation:
```
-1 -1 -1  0  0
 0 -1  0  1  0
 0  2  1 -1 -1
 1  0  0 -1  0
-1  2  0  0  3
```

This Fractran program doesn't halt.

## Orbit structure

The orbit passes repeatedly through "peak" states of the form `(a, 0, c, 0, 0)`
with `a` odd. Restricting to the odd-indexed peaks gives a clean deterministic
canonical family `C n = (6n+5, 0, 2n²+6n+3, 0, 0)`, and every canonical state maps
to the next by the macro-step `C n ⊢⁺ C (n+1)`, passing through the even peak
`(6n+7, 0, 2n²+8n+6, 0, 0)` in between.

Each peak-to-peak transition decomposes into four phases:
* `phaseA_rounds` : an `R5,R1,R1` chain draining register `a` (by 3) into `e` while
  reducing `c` (by 2) each round;
* `phaseA_tail_*` : the residual `a=1`/`a=2` tail that empties `a`;
* `phaseB` : an `R3,R2,R2` chain draining `e` into `c` and `d`;
* `phaseC` : an `R4` register-transfer ramp converting `d` back into `a`.

Growth is polynomial (`a` grows linearly, `c` quadratically), so the orbit never
halts.

Author: Claude Opus 4.8
Tokens used: 100276
-/

namespace Sz23_694_unofficial_64

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c+1, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b, c, d+1, e+1⟩ => some ⟨a, b+2, c+1, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a+1, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+2, c, d, e+3⟩
  | _ => none

/-- Canonical family: the odd-indexed peaks. -/
def C : ℕ → Q := fun n ↦ ⟨6*n+5, 0, 2*n^2+6*n+3, 0, 0⟩

/-- Phase A rounds (`R5,R1,R1` repeated): each round drains `a` by 3 and `c` by 2
while adding 3 to `e`. -/
theorem phaseA_rounds : ∀ k a c e,
    (⟨3*k+a, 0, 2*k+c, 0, e⟩ : Q) [fm]⊢* ⟨a, 0, c, 0, e+3*k⟩ := by
  intro k; induction k with
  | zero =>
    intro a c e
    rw [show 3*0+a = a from by ring, show 2*0+c = c from by ring,
      show e+3*0 = e from by ring]; finish
  | succ k ih =>
    intro a c e
    rw [show 3*(k+1)+a = (3*k+a)+3 from by ring,
      show 2*(k+1)+c = (2*k+c)+2 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih a c (e+3))
    rw [show (e+3)+3*k = e+3*(k+1) from by ring]; finish

/-- Phase A tail when the residual `a` is `2` (odd peaks). -/
theorem phaseA_tail_odd : ∀ c e,
    (⟨2, 0, c+1, 0, e⟩ : Q) [fm]⊢* ⟨0, 0, c, 1, e+3⟩ := by
  intro c e; step fm; step fm; step fm; finish

/-- Phase A tail when the residual `a` is `1` (even peaks). -/
theorem phaseA_tail_even : ∀ c e,
    (⟨1, 0, c, 0, e⟩ : Q) [fm]⊢* ⟨0, 0, c, 2, e+3⟩ := by
  intro c e; step fm; step fm; step fm; finish

/-- Phase B (`R3,R2,R2` repeated): drains `e` into `c` and `d`. -/
theorem phaseB : ∀ m c d,
    (⟨0, 0, c, d+1, m⟩ : Q) [fm]⊢* ⟨0, 0, c+m, d+1+m, 0⟩ := by
  intro m; induction m with
  | zero =>
    intro c d
    rw [show c+0 = c from by ring, show d+1+0 = d+1 from by ring]; finish
  | succ m ih =>
    intro c d
    step fm; step fm; step fm
    apply stepStar_trans (ih (c+1) (d+1))
    rw [show (c+1)+m = c+(m+1) from by ring,
      show (d+1)+1+m = d+1+(m+1) from by ring]; finish

/-- Phase C (`R4` ramp): move register `d` into `a`. -/
theorem phaseC : ∀ d a c,
    (⟨a, 0, c, d, 0⟩ : Q) [fm]⊢* ⟨a+d, 0, c, 0, 0⟩ := by
  intro d; induction d with
  | zero => intro a c; rw [show a+0 = a from by ring]; finish
  | succ d ih =>
    intro a c
    step fm
    apply stepStar_trans (ih (a+1) c)
    rw [show (a+1)+d = a+(d+1) from by ring]; finish

/-- Odd peak to even peak. -/
theorem sub1 : ∀ n,
    (⟨6*n+5, 0, 2*n^2+6*n+3, 0, 0⟩ : Q) [fm]⊢* ⟨6*n+7, 0, 2*n^2+8*n+6, 0, 0⟩ := by
  intro n
  rw [show 6*n+5 = 3*(2*n+1)+2 from by ring,
    show 2*n^2+6*n+3 = 2*(2*n+1)+(2*n^2+2*n+1) from by ring]
  apply stepStar_trans (phaseA_rounds (2*n+1) 2 (2*n^2+2*n+1) 0)
  rw [show 2*n^2+2*n+1 = (2*n^2+2*n)+1 from by ring,
    show 0+3*(2*n+1) = 6*n+3 from by ring]
  apply stepStar_trans (phaseA_tail_odd (2*n^2+2*n) (6*n+3))
  rw [show (6*n+3)+3 = 6*n+6 from by ring]
  apply stepStar_trans (phaseB (6*n+6) (2*n^2+2*n) 0)
  rw [show 2*n^2+2*n+(6*n+6) = 2*n^2+8*n+6 from by ring,
    show 0+1+(6*n+6) = 6*n+7 from by ring]
  apply stepStar_trans (phaseC (6*n+7) 0 (2*n^2+8*n+6))
  rw [show 0+(6*n+7) = 6*n+7 from by ring]; finish

/-- Even peak to next odd peak. -/
theorem sub2 : ∀ n,
    (⟨6*n+7, 0, 2*n^2+8*n+6, 0, 0⟩ : Q) [fm]⊢* ⟨6*(n+1)+5, 0, 2*(n+1)^2+6*(n+1)+3, 0, 0⟩ := by
  intro n
  rw [show 6*n+7 = 3*(2*n+2)+1 from by ring,
    show 2*n^2+8*n+6 = 2*(2*n+2)+(2*n^2+4*n+2) from by ring]
  apply stepStar_trans (phaseA_rounds (2*n+2) 1 (2*n^2+4*n+2) 0)
  rw [show 0+3*(2*n+2) = 6*n+6 from by ring]
  apply stepStar_trans (phaseA_tail_even (2*n^2+4*n+2) (6*n+6))
  rw [show (6*n+6)+3 = 6*n+9 from by ring]
  apply stepStar_trans (phaseB (6*n+9) (2*n^2+4*n+2) 1)
  rw [show 2*n^2+4*n+2+(6*n+9) = 2*(n+1)^2+6*(n+1)+3 from by ring,
    show 1+1+(6*n+9) = 6*n+11 from by ring]
  apply stepStar_trans (phaseC (6*n+11) 0 (2*(n+1)^2+6*(n+1)+3))
  rw [show 0+(6*n+11) = 6*(n+1)+5 from by ring]; finish

/-- The canonical macro-step. -/
theorem macroStep : ∀ n, (C n) [fm]⊢⁺ (C (n+1)) := by
  intro n
  refine stepStar_stepPlus (stepStar_trans (sub1 n) (sub2 n)) ?_
  intro h
  have h1 : (6*n+5 : ℕ) = 6*(n+1)+5 := congrArg (fun q : Q => q.1) h
  omega

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := C 0) ?_ ?_
  · execute fm 17
  · apply progress_nonhalt_simple (fm := fm) (A := ℕ) C 0
    intro n; exact ⟨n+1, macroStep n⟩

end Sz23_694_unofficial_64
