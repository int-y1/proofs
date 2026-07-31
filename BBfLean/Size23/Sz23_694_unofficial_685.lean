import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #685: [99/35, 22/5, 125/6, 7/11, 15/2]

Vector representation:
```
 0  2 -1 -1  1
 1  0 -1  0  1
-1 -1  3  0  0
 0  0  0  1 -1
-1  1  1  0  0
```

This Fractran program doesn't halt.

## Orbit structure

The reachable orbit runs through the canonical family `(a, 0, 0, d, 0)`, with the
start `(1,0,0,0,0)` already of this shape. Every reachable `d` is `≡ 1 (mod 3)`, so
writing `d = 3·m + 1` and `a = m + 2 + g` (the slack `g ≥ 0` records how far `a`
exceeds the minimum needed for the macro to run), each canonical state advances by a
clean affine odometer: `(m, g) ↦ (6·m + 3, g + 4·m + 2)`, i.e. `a ↦ a + 3·d + 2` and
`d ↦ 6·d + 4`. Since `m` (hence `d`) strictly grows on every macro-step and the slack
invariant is preserved (`g` only increases), the machine runs forever.

Each macro-step decomposes into four phases:
* **opener** (`R5,R1`): seeds `c = 1` and moves the first unit of `d` into `e`.
* **Phase A** (`superRound`, `R3,R1,R1,R1` rounds): drains the remaining `3·m` of `d`,
  spending one `a` and adding five `b` per round, while pushing `3·m` into `e`.
* **Phase B** (`phase2`, `R3,R2,R2,R2` rounds): drains all of `b`, rebuilding `a` by
  `2` and `e` by `3` per round.
* **Phase C** (`phase3`, `R4` repeated): moves all of `e` back into `d`, returning to
  the canonical family.

Author: Claude
Tokens used: 99804
-/

namespace Sz23_694_unofficial_685

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a, b+2, c, d, e+1⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+1, b, c, d, e+1⟩
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c+3, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c+1, d, e⟩
  | _ => none

/-- Phase A (`R3,R1,R1,R1` rounds): with `c = 0` and `3·m` in `d`, each round spends
one `a`, adds five `b`, and pushes three units of `d` into `e`. -/
theorem superRound : ∀ m A B E,
    (⟨A + m, B + 1, 0, 3 * m, E⟩ : Q) [fm]⊢* ⟨A, B + 1 + 5 * m, 0, 0, E + 3 * m⟩ := by
  intro m; induction m with
  | zero =>
    intro A B E
    rw [show A + 0 = A from by ring, show 3 * 0 = 0 from by ring,
      show B + 1 + 5 * 0 = B + 1 from by ring, show E + 3 * 0 = E from by ring]
    finish
  | succ m ih =>
    intro A B E
    rw [show 3 * (m + 1) = 3 * m + 3 from by ring]
    step fm; step fm; step fm; step fm
    apply stepStar_trans (ih A (B + 5) (E + 3))
    rw [show (B + 5) + 1 + 5 * m = B + 1 + 5 * (m + 1) from by ring,
      show (E + 3) + 3 * m = E + 3 * (m + 1) from by ring]
    finish

/-- Phase B (`R3,R2,R2,R2` rounds): with `c = d = 0`, all of `b` drains, rebuilding
`a` by `2` and `e` by `3` per unit of `b`. -/
theorem phase2 : ∀ b A E,
    (⟨A + 1, b, 0, 0, E⟩ : Q) [fm]⊢* ⟨A + 1 + 2 * b, 0, 0, 0, E + 3 * b⟩ := by
  intro b; induction b with
  | zero =>
    intro A E
    rw [show A + 1 + 2 * 0 = A + 1 from by ring, show E + 3 * 0 = E from by ring]
    finish
  | succ b ih =>
    intro A E
    step fm; step fm; step fm; step fm
    apply stepStar_trans (ih (A + 2) (E + 3))
    rw [show (A + 2) + 1 + 2 * b = A + 1 + 2 * (b + 1) from by ring,
      show (E + 3) + 3 * b = E + 3 * (b + 1) from by ring]
    finish

/-- Phase C (`R4` repeated): with `b = c = 0`, all of `e` moves back into `d`. -/
theorem phase3 : ∀ E A D, (⟨A, 0, 0, D, E⟩ : Q) [fm]⊢* ⟨A, 0, 0, D + E, 0⟩ := by
  intro E; induction E with
  | zero => intro A D; rw [show D + 0 = D from by ring]; finish
  | succ E ih =>
    intro A D
    step fm
    apply stepStar_trans (ih A (D + 1))
    rw [show (D + 1) + E = D + (E + 1) from by ring]
    finish

/-- Canonical macro-step: `(m+2+g, 0, 0, 3m+1, 0) ⊢⁺ (10m+7+g, 0, 0, 18m+10, 0)`. -/
theorem main_trans (m g : ℕ) :
    (⟨m + 2 + g, 0, 0, 3 * m + 1, 0⟩ : Q) [fm]⊢⁺ ⟨10 * m + 7 + g, 0, 0, 18 * m + 10, 0⟩ := by
  rw [show m + 2 + g = (m + 1 + g) + 1 from by ring]
  step fm; step fm
  rw [show m + 1 + g = g + 1 + m from by ring]
  apply stepStar_trans (superRound m (g + 1) 2 1)
  apply stepStar_trans (phase2 (2 + 1 + 5 * m) g (1 + 3 * m))
  apply stepStar_trans (phase3 ((1 + 3 * m) + 3 * (2 + 1 + 5 * m)) (g + 1 + 2 * (2 + 1 + 5 * m)) 0)
  rw [show g + 1 + 2 * (2 + 1 + 5 * m) = 10 * m + 7 + g from by ring,
    show (0 : ℕ) + ((1 + 3 * m) + 3 * (2 + 1 + 5 * m)) = 18 * m + 10 from by ring]
  finish

/-- The machine does not halt. -/
theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨3, 0, 0, 4, 0⟩ : Q)) (by execute fm 10)
  apply progress_nonhalt_simple (fm := fm) (A := ℕ × ℕ)
    (fun p => (⟨p.1 + 2 + p.2, 0, 0, 3 * p.1 + 1, 0⟩ : Q)) (1, 0)
  rintro ⟨m, g⟩
  refine ⟨(6 * m + 3, g + 4 * m + 2), ?_⟩
  show (⟨m + 2 + g, 0, 0, 3 * m + 1, 0⟩ : Q) [fm]⊢⁺
    ⟨(6 * m + 3) + 2 + (g + 4 * m + 2), 0, 0, 3 * (6 * m + 3) + 1, 0⟩
  rw [show (6 * m + 3) + 2 + (g + 4 * m + 2) = 10 * m + 7 + g from by ring,
    show 3 * (6 * m + 3) + 1 = 18 * m + 10 from by ring]
  exact main_trans m g

end Sz23_694_unofficial_685
