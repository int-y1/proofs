import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #664: [9/35, 11/5, 250/33, 343/2, 5/7]

Vector representation:
```
 0  2 -1 -1  0
 0  0 -1  0  1
 1 -1  3  0 -1
-1  0  0  3  0
 0  0  1 -1  0
```

This Fractran program doesn't halt.

## Orbit structure

The reachable orbit runs through the canonical family `(a, 0, 0, 0, e)` with the
invariant `e ≥ a` (which the macro preserves). Writing `a = n+1` and `e = n+1+g`
with `g ≥ 0`, every canonical state advances by the clean affine map
`(n, g) ↦ (6·n+3, 4·n+g+4)`, i.e. `a ↦ 6·a-2` and `e ↦ 9·a+e-2`. Since `a`
strictly grows on every macro-step and never collapses, the machine runs forever.

Each macro-step decomposes into three phases:
* **Phase A** (`phaseA`, `R4` repeated): drains `a` entirely into `d`, giving `d = 3·a`.
* **Phase B** (`phaseB`): an `R5,R1` opener seeds `b = 2`, then a super-round
  `R3,R1,R1,R1` (proved by induction in `loopB`) drains `d` by three per round while
  growing `b` by five, and an `R3,R1,R2,R2` tail lands on `(a, 5·a-2, 0, 0, e-a+2)`.
* **Phase C** (`phaseC`, `R3,R2,R2,R2` rounds): drains `b` one unit per round,
  moving each unit into `a` and adding two to `e`, returning to the canonical family.

Author: Claude
Tokens used: 89886
-/

namespace Sz23_694_unofficial_664

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b+1, c, d, e+1⟩ => some ⟨a+1, b, c+3, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+3, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+1, d, e⟩
  | _ => none

/-- Phase A (`R4` repeated): with `b = c = 0`, all of `a` moves into `d`, adding `3·a`. -/
theorem phaseA : ∀ a d e, (⟨a, 0, 0, d, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, d + 3 * a, e⟩ := by
  intro a; induction a with
  | zero => intro d e; rw [show d + 3 * 0 = d from by ring]; finish
  | succ a ih =>
    intro d e
    step fm
    apply stepStar_trans (ih (d + 3) e)
    rw [show d + 3 + 3 * a = d + 3 * (a + 1) from by ring]; finish

/-- Super-round loop (`R3,R1,R1,R1` per round): drains `d` by three per round while
growing `b` by five and `a` by one, consuming one unit of `e` per round. -/
theorem loopB : ∀ k A B e, (⟨A, B + 2, 0, 3 * k + 1, e + k⟩ : Q) [fm]⊢*
    ⟨A + k, B + 2 + 5 * k, 0, 1, e⟩ := by
  intro k; induction k with
  | zero =>
    intro A B e
    rw [show 3 * 0 + 1 = 1 from by ring, show e + 0 = e from by ring,
      show A + 0 = A from by ring, show B + 2 + 5 * 0 = B + 2 from by ring]
    finish
  | succ k ih =>
    intro A B e
    rw [show 3 * (k + 1) + 1 = 3 * k + 1 + 3 from by ring,
      show e + (k + 1) = e + k + 1 from by ring]
    step fm; step fm; step fm; step fm
    apply stepStar_trans (ih (A + 1) (B + 5) e)
    rw [show A + 1 + k = A + (k + 1) from by ring,
      show B + 5 + 2 + 5 * k = B + 2 + 5 * (k + 1) from by ring]; finish

/-- Phase B: opener `R5,R1` seeds `b = 2`, then the super-round loop and the
`R3,R1,R2,R2` tail land on `(a, 5·a-2, 0, 0, e-a+2)` (here `a = A+1`, `e = A+1+f`). -/
theorem phaseB : ∀ A f, (⟨0, 0, 0, 3 * A + 3, A + 1 + f⟩ : Q) [fm]⊢*
    ⟨A + 1, 5 * A + 3, 0, 0, f + 2⟩ := by
  intro A f
  step fm; step fm
  rw [show A + 1 + f = f + 1 + A from by ring]
  apply stepStar_trans (loopB A 0 0 (f + 1))
  rw [show (0 : ℕ) + A = A from by ring, show 0 + 2 + 5 * A = 5 * A + 2 from by ring]
  step fm; step fm; step fm; step fm; finish

/-- Phase C (`R3,R2,R2,R2` rounds): drains `b`, moving each unit into `a` and adding
two to `e`, returning to the canonical family. -/
theorem phaseC : ∀ b a e, (⟨a, b, 0, 0, e + 1⟩ : Q) [fm]⊢*
    ⟨a + b, 0, 0, 0, e + 1 + 2 * b⟩ := by
  intro b; induction b with
  | zero =>
    intro a e
    rw [show a + 0 = a from by ring, show e + 1 + 2 * 0 = e + 1 from by ring]; finish
  | succ b ih =>
    intro a e
    step fm; step fm; step fm; step fm
    apply stepStar_trans (ih (a + 1) (e + 2))
    rw [show a + 1 + b = a + (b + 1) from by ring,
      show e + 2 + 1 + 2 * b = e + 1 + 2 * (b + 1) from by ring]; finish

/-- Canonical macro-step: `(n+1,0,0,0,n+1+g) ⊢⁺ (6n+4,0,0,0,10n+g+8)`. -/
theorem main_trans (n g : ℕ) :
    (⟨n + 1, 0, 0, 0, n + 1 + g⟩ : Q) [fm]⊢⁺ ⟨6 * n + 4, 0, 0, 0, 10 * n + g + 8⟩ := by
  step fm
  apply stepStar_trans (phaseA n 3 (n + 1 + g))
  rw [show 3 + 3 * n = 3 * n + 3 from by ring]
  apply stepStar_trans (phaseB n g)
  apply stepStar_trans (phaseC (5 * n + 3) (n + 1) (g + 1))
  rw [show n + 1 + (5 * n + 3) = 6 * n + 4 from by ring,
    show g + 1 + 1 + 2 * (5 * n + 3) = 10 * n + g + 8 from by ring]; finish

/-- The machine does not halt. -/
theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨2, 0, 0, 0, 5⟩ : Q)) (by execute fm 13)
  apply progress_nonhalt_simple (fm := fm) (A := ℕ × ℕ)
    (fun p => (⟨p.1 + 1, 0, 0, 0, p.1 + 1 + p.2⟩ : Q)) (1, 3)
  rintro ⟨n, g⟩
  refine ⟨(6 * n + 3, 4 * n + g + 4), ?_⟩
  show (⟨n + 1, 0, 0, 0, n + 1 + g⟩ : Q) [fm]⊢⁺
    ⟨(6 * n + 3) + 1, 0, 0, 0, (6 * n + 3) + 1 + (4 * n + g + 4)⟩
  rw [show (6 * n + 3) + 1 = 6 * n + 4 from by ring,
    show (6 * n + 3) + 1 + (4 * n + g + 4) = 10 * n + g + 8 from by ring]
  exact main_trans n g

end Sz23_694_unofficial_664
