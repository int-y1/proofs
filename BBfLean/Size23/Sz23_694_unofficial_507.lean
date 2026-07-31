import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #507: [7/15, 9/14, 4/33, 55/2, 66/5]

Vector representation:
```
 0 -1 -1  1  0
-1  2  0 -1  0
 2 -1  0  0 -1
-1  0  1  0  1
 1  1 -1  0  1
```

This Fractran program doesn't halt.

This machine shares its rule set with the sibling #496, but the fraction order swaps the
priority of the two "growth" rules (`a+d ↦ b+2` now outranks `b+e ↦ a+2`). The orbit still
visits the single-parameter canonical family `(2m+1, 0, 0, 0, m)` (start `m = 0`), where the
carry register `e = (A-1)/2` is threaded along. From such a state the machine empties `A`
into `c` and `e` via `R4` (giving `(0,0,A,0,e+A)`), runs a mod-4 halving phase (`R5,R1,R2,R1,R1`
rounds, each bumping `e` by one) that turns `c ≈ A` into `d ≈ A/2`, finishes the leftover
digit (`c = 1` or `c = 3`), and finally drains `d` back into `A` through an interleaved
`R2`/`R3` competition (`R2` moves `a→b` while consuming `d`, `R3` moves `b→a` while consuming
`e`), which is captured by a single conserved-quantity drain lemma. The net effect is the same
clean map on `m` as #496: if `m = 2k` then `m ↦ 3k+1`, and if `m = 2k+1` then `m ↦ 3k+2`.
Both branches strictly increase `m` and always land back on a canonical state, so the machine
runs forever.

Author: Claude
Tokens used: 133311
-/

namespace Sz23_694_unofficial_507

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a+1, b, c, d+1, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b+1, c, d, e+1⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+1, d, e+1⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+1, b+1, c, d, e+1⟩
  | _ => none

/-! ## Robust single-step lemmas (symbolic registers may appear). -/

theorem r1gen (a b c d e : ℕ) : ((a, b+1, c+1, d, e) : Q) [fm]⊢ (a, b, c, d+1, e) := by
  rfl

/-- `R5`: fires only when `a = b = 0`. -/
theorem r5gen (c d e : ℕ) : ((0, 0, c+1, d, e) : Q) [fm]⊢ (1, 1, c, d, e+1) := by
  rcases d with _ | d <;> rcases e with _ | e <;> rfl

/-- `R4`: empties `a` into `c` and `e`. -/
theorem r4gen (a c e : ℕ) : ((a+1, 0, c, 0, e) : Q) [fm]⊢ (a, 0, c+1, 0, e+1) := by
  rcases c with _ | c <;> rfl

/-- `R2` when `b = 0` (used in the halving/finish phases, `c` may be nonzero). -/
theorem r2b0 (a c d e : ℕ) : ((a+1, 0, c, d+1, e) : Q) [fm]⊢ (a, 2, c, d, e) := by
  rcases c with _ | c <;> rfl

/-- `R2` when `c = 0` (used in the drain, `b` may be nonzero). -/
theorem r2c0 (a b d e : ℕ) : ((a+1, b, 0, d+1, e) : Q) [fm]⊢ (a, b+2, 0, d, e) := by
  rcases b with _ | b <;> rfl

/-- `R3` when `c = 0` and `d = 0` (drain step, `a` may be nonzero). -/
theorem r3d0 (a b e : ℕ) : ((a, b+1, 0, 0, e+1) : Q) [fm]⊢ (a+2, b, 0, 0, e) := by
  rcases a with _ | a <;> rfl

/-- `R3` when `a = 0` and `c = 0` (drain step, `d` may be nonzero). -/
theorem r3a0 (b d e : ℕ) : ((0, b+1, 0, d, e+1) : Q) [fm]⊢ (2, b, 0, d, e) := by
  rcases d with _ | d <;> rfl

/-! ## Phase lemmas. -/

/-- Empty register `a` into `c` and `e` via repeated `R4`. -/
theorem phaseA : ∀ a c e, ((a, 0, c, 0, e) : Q) [fm]⊢* (0, 0, c + a, 0, e + a) := by
  intro a; induction' a with a ih <;> intro c e
  · finish
  · apply stepStar_trans (step_stepStar (r4gen a c e))
    rw [show c + (a+1) = (c+1) + a from by ring, show e + (a+1) = (e+1) + a from by ring]
    exact ih (c+1) (e+1)

/-- One halving round: `R5,R1,R2,R1,R1` consumes 4 from `c`, adds 2 to `d`, 1 to `e`. -/
theorem round (c d E : ℕ) : ((0, 0, c+4, d, E) : Q) [fm]⊢* (0, 0, c, d+2, E+1) := by
  apply stepStar_trans (step_stepStar (r5gen (c+3) d E))
  apply stepStar_trans (step_stepStar (r1gen 1 0 (c+2) d (E+1)))
  apply stepStar_trans (step_stepStar (r2b0 0 (c+2) d (E+1)))
  apply stepStar_trans (step_stepStar (r1gen 0 1 (c+1) d (E+1)))
  exact step_stepStar (r1gen 0 0 c (d+1) (E+1))

/-- Iterated halving rounds. -/
theorem phase2iter : ∀ k r d E, ((0, 0, 4*k+r, d, E) : Q) [fm]⊢* (0, 0, r, d+2*k, E+k) := by
  intro k; induction' k with k ih <;> intro r d E
  · simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero]; finish
  · rw [show 4*(k+1)+r = (4*k+r)+4 from by ring, show d+2*(k+1) = (d+2)+2*k from by ring,
      show E+(k+1) = (E+1)+k from by ring]
    exact stepStar_trans (round (4*k+r) d E) (ih r (d+2) (E+1))

/-- Halving finish when the leftover is `c = 3` (i.e. `A ≡ 3 mod 4`). -/
theorem finish3 (d E : ℕ) : ((0, 0, 3, d, E) : Q) [fm]⊢* (2, 0, 0, d+1, E) := by
  apply stepStar_trans (step_stepStar (r5gen 2 d E))
  apply stepStar_trans (step_stepStar (r1gen 1 0 1 d (E+1)))
  apply stepStar_trans (step_stepStar (r2b0 0 1 d (E+1)))
  apply stepStar_trans (step_stepStar (r1gen 0 1 0 d (E+1)))
  exact step_stepStar (r3a0 0 (d+1) E)

/-- The interleaved drain. `R2` (priority) moves `a → b` consuming one `d`; when it can't fire
(`a = 0` or `d = 0`) `R3` moves `b → a` consuming one `e`. Writing `e = 2*d + b + F` makes the
final carry `F` explicit; the measure `3*d + b` strictly decreases each step. -/
theorem drain : ∀ N a b d F, 1 ≤ a + b → 3*d + b ≤ N →
    ((a, b, 0, d, 2*d + b + F) : Q) [fm]⊢* (a + 2*b + 3*d, 0, 0, 0, F) := by
  intro N
  induction' N using Nat.strongRecOn with N ih
  intro a b d F hab hN
  rcases d with _ | d
  · -- d = 0
    rcases b with _ | b
    · -- b = 0: already drained
      rw [show 2*0 + 0 + F = F from by ring, show a + 2*0 + 3*0 = a from by ring]
      finish
    · -- b = b+1, d = 0: fire R3
      rw [show 2*0 + (b+1) + F = (b + F) + 1 from by ring]
      apply stepStar_trans (step_stepStar (r3d0 a b (b+F)))
      rw [show b + F = 2*0 + b + F from by ring,
        show a + 2*(b+1) + 3*0 = (a+2) + 2*b + 3*0 from by ring]
      exact ih b (by omega) (a+2) b 0 F (by omega) (by omega)
  · -- d = d+1
    rcases a with _ | a
    · -- a = 0: must fire R3, needs b ≥ 1
      rcases b with _ | b
      · exfalso; omega
      · rw [show 2*(d+1) + (b+1) + F = (2*(d+1) + b + F) + 1 from by ring]
        apply stepStar_trans (step_stepStar (r3a0 b (d+1) (2*(d+1) + b + F)))
        rw [show (0:ℕ) + 2*(b+1) + 3*(d+1) = 2 + 2*b + 3*(d+1) from by ring]
        exact ih (3*(d+1)+b) (by omega) 2 b (d+1) F (by omega) (by omega)
    · -- a = a+1: fire R2
      apply stepStar_trans (step_stepStar (r2c0 a b d (2*(d+1) + b + F)))
      rw [show 2*(d+1) + b + F = 2*d + (b+2) + F from by ring,
        show (a+1) + 2*b + 3*(d+1) = a + 2*(b+2) + 3*d from by ring]
      exact ih (3*d+(b+2)) (by omega) a (b+2) d F (by omega) (by omega)

/-! ## Canonical → canonical macros. -/

/-- `m = 2k` (even): `(4k+1, 0, 0, 0, 2k) ⊢⁺ (6k+3, 0, 0, 0, 3k+1)`. -/
theorem macroEven : ∀ k, ((4*k+1, 0, 0, 0, 2*k) : Q) [fm]⊢⁺ (6*k+3, 0, 0, 0, 3*k+1) := by
  intro k
  refine stepStar_stepPlus ?_ (by simp only [ne_eq, Prod.mk.injEq]; omega)
  apply stepStar_trans (phaseA (4*k+1) 0 (2*k))
  rw [show (0:ℕ) + (4*k+1) = 4*k+1 from by ring, show 2*k + (4*k+1) = 6*k+1 from by ring]
  apply stepStar_trans (phase2iter k 1 0 (6*k+1))
  rw [show (0:ℕ) + 2*k = 2*k from by ring, show (6*k+1) + k = 7*k+1 from by ring]
  apply stepStar_trans (step_stepStar (r5gen 0 (2*k) (7*k+1)))
  rw [show (7*k+1) + 1 = 2*(2*k) + 1 + (3*k+1) from by ring,
    show (6*k+3:ℕ) = 1 + 2*1 + 3*(2*k) from by ring]
  exact drain (3*(2*k)+1) 1 1 (2*k) (3*k+1) (by omega) (by omega)

/-- `m = 2k+1` (odd): `(4k+3, 0, 0, 0, 2k+1) ⊢⁺ (6k+5, 0, 0, 0, 3k+2)`. -/
theorem macroOdd : ∀ k, ((4*k+3, 0, 0, 0, 2*k+1) : Q) [fm]⊢⁺ (6*k+5, 0, 0, 0, 3*k+2) := by
  intro k
  refine stepStar_stepPlus ?_ (by simp only [ne_eq, Prod.mk.injEq]; omega)
  apply stepStar_trans (phaseA (4*k+3) 0 (2*k+1))
  rw [show (0:ℕ) + (4*k+3) = 4*k+3 from by ring, show (2*k+1) + (4*k+3) = 6*k+4 from by ring]
  apply stepStar_trans (phase2iter k 3 0 (6*k+4))
  rw [show (0:ℕ) + 2*k = 2*k from by ring, show (6*k+4) + k = 7*k+4 from by ring]
  apply stepStar_trans (finish3 (2*k) (7*k+4))
  rw [show (7*k+4:ℕ) = 2*(2*k+1) + 0 + (3*k+2) from by ring,
    show (6*k+5:ℕ) = 2 + 2*0 + 3*(2*k+1) from by ring]
  exact drain (3*(2*k+1)+0) 2 0 (2*k+1) (3*k+2) (by omega) (by omega)

theorem nonhalt : ¬halts fm c₀ := by
  apply progress_nonhalt (P := fun q ↦ ∃ m, q = ((2*m+1, 0, 0, 0, m) : Q))
  · rintro q ⟨m, rfl⟩
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' m
    · refine ⟨(6*k+3, 0, 0, 0, 3*k+1), ⟨3*k+1, ?_⟩, ?_⟩
      · rw [show 2*(3*k+1)+1 = 6*k+3 from by ring]
      · rw [show 2*(2*k)+1 = 4*k+1 from by ring]; exact macroEven k
    · refine ⟨(6*k+5, 0, 0, 0, 3*k+2), ⟨3*k+2, ?_⟩, ?_⟩
      · rw [show 2*(3*k+2)+1 = 6*k+5 from by ring]
      · rw [show 2*(2*k+1)+1 = 4*k+3 from by ring]; exact macroOdd k
  · exact ⟨0, rfl⟩

end Sz23_694_unofficial_507
