import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #508: [7/15, 9/14, 4/33, 605/2, 6/5]

Vector representation:
```
 0 -1 -1  1  0
-1  2  0 -1  0
 2 -1  0  0 -1
-1  0  1  0  2
 1  1 -1  0  0
```

This Fractran program doesn't halt.

This machine is the sibling of #506: its only difference is that rule `R4` now pumps
`e` by two (`605/2` instead of `55/2`), so the register `e` is carried along rather than
being fully drained back to zero. The orbit visits the canonical family `(A, 0, 0, 0, e)`
indexed by an always-odd register `A` (start `A = 1`, `e = 0`). From such a state the
machine empties `A` into `c` and `e` via `R4` (giving `(0,0,A,0,e+2A)`), runs a mod-4
halving phase (`R5,R1,RA,R1,R1` rounds) that turns `c ≈ A` into `d ≈ A/2` while leaving
`e` alone, and finally drains `d` back into `A` via interleaved `RB,RA,RA` super-rounds
(each consuming two `d` and one `e`), a short `d = 1` finisher, and an `RB` tail that
empties the residual `b` into `a` while consuming the same amount of `e`. The net effect
is a clean residue-dispatched affine map: `A ↦ (3A+3)/2` if `A ≡ 1 (mod 4)` and
`A ↦ (3A+1)/2` if `A ≡ 3 (mod 4)` (identical to #506), together with `e ↦ e + A`. Both
`A`-branches keep `A` odd and strictly increase it and always land back on a canonical
state, so the machine runs forever.

Author: Claude
Tokens used: 89731
-/

namespace Sz23_694_unofficial_508

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a+1, b, c, d+1, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b+1, c, d, e+1⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+1, d, e+2⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+1, b+1, c, d, e⟩
  | _ => none

/-! ## Robust single-step lemmas (symbolic registers may appear). -/

theorem r1gen (a b c d e : ℕ) : ((a, b+1, c+1, d, e) : Q) [fm]⊢ (a, b, c, d+1, e) := by
  rfl

theorem r5gen (c d e : ℕ) : ((0, 0, c+1, d, e) : Q) [fm]⊢ (1, 1, c, d, e) := by
  rcases d with _ | d <;> rcases e with _ | e <;> rfl

/-- `R4` pumps `e` by two. -/
theorem r4gen (a c e : ℕ) : ((a+1, 0, c, 0, e) : Q) [fm]⊢ (a, 0, c+1, 0, e+2) := by
  rcases c with _ | c <;> rfl

/-- `RA` when `b = 0`. -/
theorem rAb0 (a c d e : ℕ) : ((a+1, 0, c, d+1, e) : Q) [fm]⊢ (a, 2, c, d, e) := by
  rcases c with _ | c <;> rfl

/-- `RA` when `c = 0` (fires before `RB` by priority). -/
theorem rAc0 (a b d e : ℕ) : ((a+1, b, 0, d+1, e) : Q) [fm]⊢ (a, b+2, 0, d, e) := by
  rcases b with _ | b <;> rfl

/-- `RB` when `a = 0` (and `c = 0`). -/
theorem rBa0 (b d e : ℕ) : ((0, b+1, 0, d, e+1) : Q) [fm]⊢ (2, b, 0, d, e) := by
  rcases d with _ | d <;> rfl

/-- `RB` when `d = 0` (and `c = 0`); fires before `R4` by priority. -/
theorem rBd0 (a b e : ℕ) : ((a, b+1, 0, 0, e+1) : Q) [fm]⊢ (a+2, b, 0, 0, e) := by
  rcases a with _ | a <;> rfl

/-! ## Phase lemmas. -/

/-- Empty register `a` into `c` and `e` via repeated `R4` (each `R4` adds two to `e`). -/
theorem phaseA : ∀ a c e, ((a, 0, c, 0, e) : Q) [fm]⊢* (0, 0, c + a, 0, e + 2*a) := by
  intro a; induction' a with a ih <;> intro c e
  · simp only [Nat.add_zero, Nat.mul_zero]; finish
  · apply stepStar_trans (step_stepStar (r4gen a c e))
    rw [show c + (a+1) = (c+1) + a from by ring, show e + 2*(a+1) = (e+2) + 2*a from by ring]
    exact ih (c+1) (e+2)

/-- One halving round: `R5,R1,RA,R1,R1` consumes 4 from `c`, adds 2 to `d`. -/
theorem round (c d E : ℕ) : ((0, 0, c+4, d, E) : Q) [fm]⊢* (0, 0, c, d+2, E) := by
  apply stepStar_trans (step_stepStar (r5gen (c+3) d E))
  apply stepStar_trans (step_stepStar (r1gen 1 0 (c+2) d E))
  apply stepStar_trans (step_stepStar (rAb0 0 (c+2) d E))
  apply stepStar_trans (step_stepStar (r1gen 0 1 (c+1) d E))
  exact step_stepStar (r1gen 0 0 c (d+1) E)

/-- Iterated halving rounds. -/
theorem phase2iter : ∀ k r d E, ((0, 0, 4*k+r, d, E) : Q) [fm]⊢* (0, 0, r, d+2*k, E) := by
  intro k; induction' k with k ih <;> intro r d E
  · simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero]; finish
  · rw [show 4*(k+1)+r = (4*k+r)+4 from by ring, show d+2*(k+1) = (d+2)+2*k from by ring]
    exact stepStar_trans (round (4*k+r) d E) (ih r (d+2) E)

/-- Halving finish for `A ≡ 1 (mod 4)`: leftover `c = 1`, `d = D+1 ≥ 1`. -/
theorem finish1 (D E : ℕ) : ((0, 0, 1, D+1, E) : Q) [fm]⊢* (0, 3, 0, D, E) := by
  apply stepStar_trans (step_stepStar (r5gen 0 (D+1) E))
  exact step_stepStar (rAc0 0 1 D E)

/-- Halving finish for `A ≡ 3 (mod 4)`: leftover `c = 3`. -/
theorem finish3 (d E : ℕ) : ((0, 0, 3, d, E) : Q) [fm]⊢* (0, 1, 0, d+1, E) := by
  apply stepStar_trans (step_stepStar (r5gen 2 d E))
  apply stepStar_trans (step_stepStar (r1gen 1 0 1 d E))
  apply stepStar_trans (step_stepStar (rAb0 0 1 d E))
  exact step_stepStar (r1gen 0 1 0 d E)

/-- One drain super-round: `RB,RA,RA` consumes 2 from `d`, 1 from `e`, adds 3 to `b`. -/
theorem superRound (b d e : ℕ) :
    ((0, b+1, 0, d+2, e+1) : Q) [fm]⊢* (0, b+4, 0, d, e) := by
  apply stepStar_trans (step_stepStar (rBa0 b (d+2) e))
  apply stepStar_trans (step_stepStar (rAc0 1 b (d+1) e))
  exact step_stepStar (rAc0 0 (b+2) d e)

/-- Iterated super-rounds: reduce `d = 2j+1` to `1`. -/
theorem superIter : ∀ j b e,
    ((0, b+1, 0, 2*j+1, e+j) : Q) [fm]⊢* (0, (b+1)+3*j, 0, 1, e) := by
  intro j; induction' j with j ih <;> intro b e
  · simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero]; finish
  · rw [show 2*(j+1)+1 = (2*j+1)+2 from by ring, show e+(j+1) = (e+j)+1 from by ring,
      show (b+1)+3*(j+1) = ((b+3)+1)+3*j from by ring]
    apply stepStar_trans (superRound b (2*j+1) (e+j))
    rw [show b+4 = (b+3)+1 from by ring]
    exact ih (b+3) e

/-- The `d = 1` finisher: `RB,RA` empties the last `d`. -/
theorem d1step (b e : ℕ) : ((0, b+1, 0, 1, e+1) : Q) [fm]⊢* (1, b+2, 0, 0, e) := by
  apply stepStar_trans (step_stepStar (rBa0 b 1 e))
  exact step_stepStar (rAc0 1 b 0 e)

/-- The `d = 0` tail: repeated `RB` drains `b` and `e` together into `a`. -/
theorem tail : ∀ b a e, ((a, b, 0, 0, e+b) : Q) [fm]⊢* (a+2*b, 0, 0, 0, e) := by
  intro b; induction' b with b ih <;> intro a e
  · simp only [Nat.add_zero, Nat.mul_zero]; finish
  · apply stepStar_trans (step_stepStar (rBd0 a b (e+b)))
    rw [show a+2*(b+1) = (a+2)+2*b from by ring]
    exact ih (a+2) e

/-! ## Canonical → canonical macros. -/

/-- `A = 4k+1`: `(4k+1, 0, 0, 0, e) ⊢⁺ (6k+3, 0, 0, 0, e+4k+1)`. -/
theorem macroEven : ∀ k e, ((4*k+1, 0, 0, 0, e) : Q) [fm]⊢⁺ (6*k+3, 0, 0, 0, e+4*k+1) := by
  intro k e
  rcases k with _ | j
  · exact step_stepStar_stepPlus (r4gen 0 0 e)
      (stepStar_trans (step_stepStar (r5gen 0 0 (e+2)))
        (step_stepStar (rBd0 1 0 (e+1))))
  refine stepStar_stepPlus ?_ (by simp only [ne_eq, Prod.mk.injEq]; omega)
  apply stepStar_trans (phaseA (4*(j+1)+1) 0 e)
  rw [show (0:ℕ) + (4*(j+1)+1) = 4*(j+1)+1 from by ring,
      show e + 2*(4*(j+1)+1) = e+8*j+10 from by ring]
  apply stepStar_trans (phase2iter (j+1) 1 0 (e+8*j+10))
  rw [show (0:ℕ)+2*(j+1) = 2*j+2 from by ring, show (2*j+2 : ℕ) = (2*j+1)+1 from by ring]
  apply stepStar_trans (finish1 (2*j+1) (e+8*j+10))
  rw [show (e+8*j+10 : ℕ) = (e+7*j+10)+j from by ring]
  apply stepStar_trans (superIter j 2 (e+7*j+10))
  rw [show (2:ℕ)+1+3*j = (3*j+2)+1 from by ring, show (e+7*j+10 : ℕ) = (e+7*j+9)+1 from by ring]
  apply stepStar_trans (d1step (3*j+2) (e+7*j+9))
  rw [show (6*(j+1)+3 : ℕ) = 1+2*(3*j+4) from by ring,
      show e+4*(j+1)+1 = e+4*j+5 from by ring,
      show (3*j+2)+2 = 3*j+4 from by ring,
      show (e+7*j+9 : ℕ) = (e+4*j+5)+(3*j+4) from by ring]
  exact tail (3*j+4) 1 (e+4*j+5)

/-- `A = 4k+3`: `(4k+3, 0, 0, 0, e) ⊢⁺ (6k+5, 0, 0, 0, e+4k+3)`. -/
theorem macroOdd : ∀ k e, ((4*k+3, 0, 0, 0, e) : Q) [fm]⊢⁺ (6*k+5, 0, 0, 0, e+4*k+3) := by
  intro k e
  refine stepStar_stepPlus ?_ (by simp only [ne_eq, Prod.mk.injEq]; omega)
  apply stepStar_trans (phaseA (4*k+3) 0 e)
  rw [show (0:ℕ) + (4*k+3) = 4*k+3 from by ring, show e + 2*(4*k+3) = e+8*k+6 from by ring]
  apply stepStar_trans (phase2iter k 3 0 (e+8*k+6))
  rw [show (0:ℕ)+2*k = 2*k from by ring]
  apply stepStar_trans (finish3 (2*k) (e+8*k+6))
  rw [show (e+8*k+6 : ℕ) = (e+7*k+6)+k from by ring]
  apply stepStar_trans (superIter k 0 (e+7*k+6))
  rw [show (0:ℕ)+1+3*k = (3*k)+1 from by ring, show (e+7*k+6 : ℕ) = (e+7*k+5)+1 from by ring]
  apply stepStar_trans (d1step (3*k) (e+7*k+5))
  rw [show (6*k+5 : ℕ) = 1+2*(3*k+2) from by ring,
      show (e+7*k+5 : ℕ) = (e+4*k+3)+(3*k+2) from by ring]
  exact tail (3*k+2) 1 (e+4*k+3)

theorem nonhalt : ¬halts fm c₀ := by
  apply progress_nonhalt (P := fun q ↦ ∃ m e, q = ((2*m+1, 0, 0, 0, e) : Q))
  · rintro q ⟨m, e, rfl⟩
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' m
    · refine ⟨(6*k+3, 0, 0, 0, e+4*k+1), ⟨3*k+1, e+4*k+1, ?_⟩, ?_⟩
      · rw [show 2*(3*k+1)+1 = 6*k+3 from by ring]
      · rw [show 2*(2*k)+1 = 4*k+1 from by ring]; exact macroEven k e
    · refine ⟨(6*k+5, 0, 0, 0, e+4*k+3), ⟨3*k+2, e+4*k+3, ?_⟩, ?_⟩
      · rw [show 2*(3*k+2)+1 = 6*k+5 from by ring]
      · rw [show 2*(2*k+1)+1 = 4*k+3 from by ring]; exact macroOdd k e
  · exact ⟨0, 0, rfl⟩

end Sz23_694_unofficial_508
