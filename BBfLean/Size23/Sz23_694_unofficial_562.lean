import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #562: [77/15, 4/21, 9/22, 35/2, 6/5]

Vector representation:
```
 0 -1 -1  1  1
 2 -1  0 -1  0
-1  2  0  0 -1
-1  0  1  1  0
 1  1 -1  0  0
```

This Fractran program doesn't halt.

The orbit visits a canonical family `(A, 0, 0, D, 0)` indexed by an always-odd size
register `A` (start `A = 1`) together with a slowly accumulating register `D`. From
such a state the machine first empties `A` into `c` and `D` via `R4` (giving
`(0,0,A,D+A,0)`), then runs a mod-4 "halving" phase (`R5,R1,R3,R1,R1` rounds) that
turns `c ≈ A` into `e ≈ A/2` while pushing 3 into `D` per round, and finally drains
`e` back into `A` via `R3,R2,R2` rounds (each consuming one `e` and two `D`). The net
effect is the same residue-dispatched affine map on `A` as cluster member #495: if
`A ≡ 1 (mod 4)` then `A ↦ (3A+3)/2`, and if `A ≡ 3 (mod 4)` then `A ↦ (3A+1)/2`,
while `D` grows by `3k` resp. `3k+2` (with `A = 4k+r`). Both branches keep `A` odd and
strictly increasing and always land back on a canonical state, so the machine runs
forever.

Author: Claude
Tokens used: 67862
-/

namespace Sz23_694_unofficial_562

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a, b, c, d+1, e+1⟩
  | ⟨a, b+1, c, d+1, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d, e+1⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+1, d+1, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+1, b+1, c, d, e⟩
  | _ => none

/-! ## Robust single-step lemmas (symbolic registers may appear). -/

theorem r1gen (a b c d e : ℕ) : ((a, b+1, c+1, d, e) : Q) [fm]⊢ (a, b, c, d+1, e+1) := by
  rfl

theorem r2gen (a b d e : ℕ) : ((a, b+1, 0, d+1, e) : Q) [fm]⊢ (a+2, b, 0, d, e) := by
  rfl

theorem r3gen (a c d e : ℕ) : ((a+1, 0, c, d, e+1) : Q) [fm]⊢ (a, 2, c, d, e) := by
  rcases c with _ | c <;> rcases d with _ | d <;> rfl

theorem r4gen (a c d : ℕ) : ((a+1, 0, c, d, 0) : Q) [fm]⊢ (a, 0, c+1, d+1, 0) := by
  rcases c with _ | c <;> rcases d with _ | d <;> rfl

theorem r5gen (c d e : ℕ) : ((0, 0, c+1, d, e) : Q) [fm]⊢ (1, 1, c, d, e) := by
  rcases d with _ | d <;> rcases e with _ | e <;> rfl

/-! ## Phase lemmas. -/

/-- Empty register `a` into `c` and `d` via repeated `R4`. -/
theorem phaseA : ∀ a c d, ((a, 0, c, d, 0) : Q) [fm]⊢* (0, 0, c + a, d + a, 0) := by
  intro a; induction' a with a ih <;> intro c d
  · finish
  · apply stepStar_trans (step_stepStar (r4gen a c d))
    rw [show c + (a+1) = (c+1) + a from by ring, show d + (a+1) = (d+1) + a from by ring]
    exact ih (c+1) (d+1)

/-- One halving round: `R5,R1,R3,R1,R1` consumes 4 from `c`, adds 3 to `d`, 2 to `e`. -/
theorem round (c d e : ℕ) : ((0, 0, c+4, d, e) : Q) [fm]⊢* (0, 0, c, d+3, e+2) := by
  apply stepStar_trans (step_stepStar (r5gen (c+3) d e))
  apply stepStar_trans (step_stepStar (r1gen 1 0 (c+2) d e))
  apply stepStar_trans (step_stepStar (r3gen 0 (c+2) (d+1) e))
  apply stepStar_trans (step_stepStar (r1gen 0 1 (c+1) (d+1) e))
  exact step_stepStar (r1gen 0 0 c (d+2) (e+1))

/-- Iterated halving rounds. -/
theorem phase2iter : ∀ k r d e, ((0, 0, 4*k+r, d, e) : Q) [fm]⊢* (0, 0, r, d+3*k, e+2*k) := by
  intro k; induction' k with k ih <;> intro r d e
  · simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero]; finish
  · rw [show 4*(k+1)+r = (4*k+r)+4 from by ring, show d+3*(k+1) = (d+3)+3*k from by ring,
        show e+2*(k+1) = (e+2)+2*k from by ring]
    exact stepStar_trans (round (4*k+r) d e) (ih r (d+3) (e+2))

/-- One drain round: `R3,R2,R2` consumes 2 from `d`, 1 from `e`, adds 3 to `a`. -/
theorem drainRound (a d e : ℕ) : ((a+1, 0, 0, d+2, e+1) : Q) [fm]⊢* (a+4, 0, 0, d, e) := by
  apply stepStar_trans (step_stepStar (r3gen a 0 (d+2) e))
  apply stepStar_trans (step_stepStar (r2gen a 1 (d+1) e))
  exact step_stepStar (r2gen (a+2) 0 d e)

/-- Full drain: `(a+1, 0, 0, d+2E, E) ⊢* (a+1+3E, 0, 0, d, 0)`. -/
theorem drainAll : ∀ E a d, ((a+1, 0, 0, d+2*E, E) : Q) [fm]⊢* (a+1+3*E, 0, 0, d, 0) := by
  intro E; induction' E with E ih <;> intro a d
  · simp only [Nat.mul_zero, Nat.add_zero]; finish
  · rw [show d+2*(E+1) = (d+2*E)+2 from by ring, show a+1+3*(E+1) = (a+3)+1+3*E from by ring]
    apply stepStar_trans (drainRound a (d+2*E) E)
    rw [show a+4 = (a+3)+1 from by ring]
    exact ih (a+3) d

/-! ## Canonical → canonical macros. -/

/-- `A = 4k+1`: `A ↦ 6k+3`, `D ↦ D+3k`. -/
theorem macroEven : ∀ k d, ((4*k+1, 0, 0, d, 0) : Q) [fm]⊢⁺ (6*k+3, 0, 0, d+3*k, 0) := by
  intro k d
  refine stepStar_stepPlus ?_ (by simp only [ne_eq, Prod.mk.injEq]; omega)
  apply stepStar_trans (phaseA (4*k+1) 0 d)
  simp only [Nat.zero_add]
  apply stepStar_trans (phase2iter k 1 (d+(4*k+1)) 0)
  simp only [Nat.zero_add]
  apply stepStar_trans (step_stepStar (r5gen 0 (d+(4*k+1)+3*k) (2*k)))
  rw [show d+(4*k+1)+3*k = (d+7*k)+1 from by ring]
  apply stepStar_trans (step_stepStar (r2gen 1 0 (d+7*k) (2*k)))
  rw [show d+7*k = (d+3*k)+2*(2*k) from by ring, show (6*k+3 : ℕ) = 2+1+3*(2*k) from by ring]
  exact drainAll (2*k) 2 (d+3*k)

/-- `A = 4k+3`: `A ↦ 6k+5`, `D ↦ D+3k+2`. -/
theorem macroOdd : ∀ k d, ((4*k+3, 0, 0, d, 0) : Q) [fm]⊢⁺ (6*k+5, 0, 0, d+3*k+2, 0) := by
  intro k d
  refine stepStar_stepPlus ?_ (by simp only [ne_eq, Prod.mk.injEq]; omega)
  apply stepStar_trans (phaseA (4*k+3) 0 d)
  simp only [Nat.zero_add]
  apply stepStar_trans (phase2iter k 3 (d+(4*k+3)) 0)
  simp only [Nat.zero_add]
  apply stepStar_trans (step_stepStar (r5gen 2 (d+(4*k+3)+3*k) (2*k)))
  apply stepStar_trans (step_stepStar (r1gen 1 0 1 (d+(4*k+3)+3*k) (2*k)))
  apply stepStar_trans (step_stepStar (r3gen 0 1 (d+(4*k+3)+3*k+1) (2*k)))
  apply stepStar_trans (step_stepStar (r1gen 0 1 0 (d+(4*k+3)+3*k+1) (2*k)))
  apply stepStar_trans (step_stepStar (r2gen 0 0 (d+(4*k+3)+3*k+1) (2*k+1)))
  rw [show d+(4*k+3)+3*k+1 = (d+3*k+2)+2*(2*k+1) from by ring,
      show (6*k+5 : ℕ) = 1+1+3*(2*k+1) from by ring]
  exact drainAll (2*k+1) 1 (d+3*k+2)

theorem nonhalt : ¬halts fm c₀ := by
  apply progress_nonhalt (P := fun q ↦ ∃ m d, q = ((2*m+1, 0, 0, d, 0) : Q))
  · rintro q ⟨m, d, rfl⟩
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' m
    · refine ⟨(6*k+3, 0, 0, d+3*k, 0), ⟨3*k+1, d+3*k, ?_⟩, ?_⟩
      · rw [show 2*(3*k+1)+1 = 6*k+3 from by ring]
      · rw [show 2*(2*k)+1 = 4*k+1 from by ring]; exact macroEven k d
    · refine ⟨(6*k+5, 0, 0, d+3*k+2, 0), ⟨3*k+2, d+3*k+2, ?_⟩, ?_⟩
      · rw [show 2*(3*k+2)+1 = 6*k+5 from by ring]
      · rw [show 2*(2*k+1)+1 = 4*k+3 from by ring]; exact macroOdd k d
  · exact ⟨0, 0, rfl⟩

end Sz23_694_unofficial_562
