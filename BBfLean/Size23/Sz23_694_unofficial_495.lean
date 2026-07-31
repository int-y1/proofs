import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #495: [7/15, 4/33, 9/14, 55/2, 6/5]

Vector representation:
```
 0 -1 -1  1  0
 2 -1  0  0 -1
-1  2  0 -1  0
-1  0  1  0  1
 1  1 -1  0  0
```

This Fractran program doesn't halt.

The orbit visits a canonical family `(A, 0, 0, 0, 0)` indexed by an always-odd register
`A` (start `A = 1`). From such a state the machine first empties `A` into `c` and `e`
via `R4` (giving `(0,0,A,0,A)`), then runs a mod-4 "halving" phase (`R5,R1,R3,R1,R1`
rounds) that turns `c ≈ A` into `d ≈ A/2` while leaving `e` alone, and finally drains
`d` back into `A` via `R3,R2,R2` rounds (each consuming one `d` and two `e`). The net
effect is a clean residue-dispatched affine map on `A`: if `A ≡ 1 (mod 4)` then
`A ↦ (3A+3)/2`, and if `A ≡ 3 (mod 4)` then `A ↦ (3A+1)/2`. Both branches keep `A`
odd and strictly increase it, and always land back on a canonical state, so the machine
runs forever.

Author: Claude
Tokens used: 106834
-/

namespace Sz23_694_unofficial_495

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b+1, c, d, e+1⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d+1, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+1, d, e+1⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+1, b+1, c, d, e⟩
  | _ => none

/-! ## Robust single-step lemmas (symbolic registers may appear). -/

theorem r1gen (a b c d e : ℕ) : ((a, b+1, c+1, d, e) : Q) [fm]⊢ (a, b, c, d+1, e) := by
  rfl

theorem r2gen (a b d e : ℕ) : ((a, b+1, 0, d, e+1) : Q) [fm]⊢ (a+2, b, 0, d, e) := by
  rcases d with _ | d <;> rfl

theorem r3gen (a c d e : ℕ) : ((a+1, 0, c, d+1, e) : Q) [fm]⊢ (a, 2, c, d, e) := by
  rcases c with _ | c <;> rfl

theorem r4gen (a c e : ℕ) : ((a+1, 0, c, 0, e) : Q) [fm]⊢ (a, 0, c+1, 0, e+1) := by
  rcases c with _ | c <;> rfl

theorem r5gen (c d e : ℕ) : ((0, 0, c+1, d, e) : Q) [fm]⊢ (1, 1, c, d, e) := by
  rcases d with _ | d <;> rcases e with _ | e <;> rfl

/-! ## Phase lemmas. -/

/-- Empty register `a` into `c` and `e` via repeated `R4`. -/
theorem phaseA : ∀ a c e, ((a, 0, c, 0, e) : Q) [fm]⊢* (0, 0, c + a, 0, e + a) := by
  intro a; induction' a with a ih <;> intro c e
  · finish
  · apply stepStar_trans (step_stepStar (r4gen a c e))
    rw [show c + (a+1) = (c+1) + a from by ring, show e + (a+1) = (e+1) + a from by ring]
    exact ih (c+1) (e+1)

/-- One halving round: `R5,R1,R3,R1,R1` consumes 4 from `c`, adds 2 to `d`. -/
theorem round (c d E : ℕ) : ((0, 0, c+4, d, E) : Q) [fm]⊢* (0, 0, c, d+2, E) := by
  apply stepStar_trans (step_stepStar (r5gen (c+3) d E))
  apply stepStar_trans (step_stepStar (r1gen 1 0 (c+2) d E))
  apply stepStar_trans (step_stepStar (r3gen 0 (c+2) d E))
  apply stepStar_trans (step_stepStar (r1gen 0 1 (c+1) d E))
  exact step_stepStar (r1gen 0 0 c (d+1) E)

/-- Iterated halving rounds. -/
theorem phase2iter : ∀ k r d E, ((0, 0, 4*k+r, d, E) : Q) [fm]⊢* (0, 0, r, d+2*k, E) := by
  intro k; induction' k with k ih <;> intro r d E
  · simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero]; finish
  · rw [show 4*(k+1)+r = (4*k+r)+4 from by ring, show d+2*(k+1) = (d+2)+2*k from by ring]
    exact stepStar_trans (round (4*k+r) d E) (ih r (d+2) E)

/-- Halving finish when the leftover is `c = 1` (i.e. `A ≡ 1 mod 4`). -/
theorem finish1 (k E : ℕ) : ((0, 0, 1, 2*k, E+1) : Q) [fm]⊢* (3, 0, 0, 2*k, E) := by
  apply stepStar_trans (step_stepStar (r5gen 0 (2*k) (E+1)))
  exact step_stepStar (r2gen 1 0 (2*k) E)

/-- Halving finish when the leftover is `c = 3` (i.e. `A ≡ 3 mod 4`). -/
theorem finish3 (k E : ℕ) : ((0, 0, 3, 2*k, E+1) : Q) [fm]⊢* (2, 0, 0, 2*k+1, E) := by
  apply stepStar_trans (step_stepStar (r5gen 2 (2*k) (E+1)))
  apply stepStar_trans (step_stepStar (r1gen 1 0 1 (2*k) (E+1)))
  apply stepStar_trans (step_stepStar (r3gen 0 1 (2*k) (E+1)))
  apply stepStar_trans (step_stepStar (r1gen 0 1 0 (2*k) (E+1)))
  exact step_stepStar (r2gen 0 0 (2*k+1) E)

/-- One drain round: `R3,R2,R2` consumes 1 from `d`, 2 from `e`, adds 3 to `a`. -/
theorem drainRound (a d e : ℕ) : ((a+1, 0, 0, d+1, e+2) : Q) [fm]⊢* (a+4, 0, 0, d, e) := by
  apply stepStar_trans (step_stepStar (r3gen a 0 d (e+2)))
  apply stepStar_trans (step_stepStar (r2gen a 1 d (e+1)))
  exact step_stepStar (r2gen (a+2) 0 d e)

/-- Full drain: `(a+1, 0, 0, d, 2d) ⊢* (a+1+3d, 0, 0, 0, 0)`. -/
theorem drainAll : ∀ d a, ((a+1, 0, 0, d, 2*d) : Q) [fm]⊢* (a+1+3*d, 0, 0, 0, 0) := by
  intro d; induction' d with d ih <;> intro a
  · simp only [Nat.mul_zero, Nat.add_zero]; finish
  · rw [show 2*(d+1) = 2*d+2 from by ring, show a+1+3*(d+1) = (a+3)+1+3*d from by ring]
    apply stepStar_trans (drainRound a d (2*d))
    rw [show a+4 = (a+3)+1 from by ring]
    exact ih (a+3)

/-! ## Canonical → canonical macros. -/

/-- `A = 4k+1`: `A ↦ 6k+3`. -/
theorem macroEven : ∀ k, ((4*k+1, 0, 0, 0, 0) : Q) [fm]⊢⁺ (6*k+3, 0, 0, 0, 0) := by
  intro k
  refine stepStar_stepPlus ?_ (by simp only [ne_eq, Prod.mk.injEq]; omega)
  apply stepStar_trans (phaseA (4*k+1) 0 0)
  simp only [Nat.zero_add]
  apply stepStar_trans (phase2iter k 1 0 (4*k+1))
  simp only [Nat.zero_add]
  apply stepStar_trans (finish1 k (4*k))
  rw [show (4*k : ℕ) = 2*(2*k) from by ring, show (6*k+3 : ℕ) = 2+1+3*(2*k) from by ring]
  exact drainAll (2*k) 2

/-- `A = 4k+3`: `A ↦ 6k+5`. -/
theorem macroOdd : ∀ k, ((4*k+3, 0, 0, 0, 0) : Q) [fm]⊢⁺ (6*k+5, 0, 0, 0, 0) := by
  intro k
  refine stepStar_stepPlus ?_ (by simp only [ne_eq, Prod.mk.injEq]; omega)
  apply stepStar_trans (phaseA (4*k+3) 0 0)
  simp only [Nat.zero_add]
  apply stepStar_trans (phase2iter k 3 0 (4*k+3))
  simp only [Nat.zero_add]
  apply stepStar_trans (finish3 k (4*k+2))
  rw [show (4*k+2 : ℕ) = 2*(2*k+1) from by ring, show (6*k+5 : ℕ) = 1+1+3*(2*k+1) from by ring]
  exact drainAll (2*k+1) 1

theorem nonhalt : ¬halts fm c₀ := by
  apply progress_nonhalt (P := fun q ↦ ∃ m, q = ((2*m+1, 0, 0, 0, 0) : Q))
  · rintro q ⟨m, rfl⟩
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' m
    · refine ⟨(6*k+3, 0, 0, 0, 0), ⟨3*k+1, ?_⟩, ?_⟩
      · rw [show 2*(3*k+1)+1 = 6*k+3 from by ring]
      · rw [show 2*(2*k)+1 = 4*k+1 from by ring]; exact macroEven k
    · refine ⟨(6*k+5, 0, 0, 0, 0), ⟨3*k+2, ?_⟩, ?_⟩
      · rw [show 2*(3*k+2)+1 = 6*k+5 from by ring]
      · rw [show 2*(2*k+1)+1 = 4*k+3 from by ring]; exact macroOdd k
  · exact ⟨0, rfl⟩

end Sz23_694_unofficial_495
