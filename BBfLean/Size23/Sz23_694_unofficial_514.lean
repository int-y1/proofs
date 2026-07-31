import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #514: [7/30, 11/3, 45/77, 4/11, 231/2]

Vector representation:
```
-1 -1 -1  1  0
 0 -1  0  0  1
 0  2  1 -1 -1
 2  0  0  0 -1
-1  1  0  1  1
```

This Fractran program doesn't halt.

The orbit visits canonical states `(a, 0, c, 0, 0)` with `a ≥ 2c + 1`, and the
"size" register `c` evolves by the deterministic, strictly increasing recurrence
`c ↦ ⌊3c/2⌋ + 1` (i.e. `c ↦ 3c/2 + 1` when `c` is even and `c ↦ (3c+1)/2` when `c`
is odd). Widening the canonical family to `(2c + 1 + s, 0, c, 0, 0)` with a small
slack `s ≥ 0` makes each macro step a clean, total canonical→canonical transition.
Each macro first runs the super-round `R5,R1,R3,R1,R1` `⌊c/2⌋` times, draining `a`
by 4 and `c` by 2 while growing `d` by 3 per round; a short residue-specific opening
(`R5,R2` for even `c`, `R5,R1` for odd `c`) followed by a period-3 drain cycle
`R3,R1,R2` empties the remaining `a` and lands on `(0,0,0,D,E)` with `D = ⌊3c/2⌋+1`
and `E ∈ {1,2}`. Then `D` rounds of the tail `R3,R2,R2` transfer `d` into `c`
(landing on `(0,0,D,0,D+E)`), and a final `R4` drain turns `e` into `a`, reaching
`(2(D+E),0,D,0,0)`, the next canonical state. Since every canonical state maps
totally to a strictly larger canonical state, the machine never halts.

Author: Claude (Opus 4.8)
Tokens used: 134260
-/

namespace Sz23_694_unofficial_514

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c+1, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b, c, d+1, e+1⟩ => some ⟨a, b+2, c+1, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d+1, e+1⟩
  | _ => none

/-- `R1` (first arm; fires for any successors). -/
theorem stR1 : ∀ a b c d e, (⟨a+1, b+1, c+1, d, e⟩ : Q) [fm]⊢ ⟨a, b, c, d+1, e⟩ := by
  intro a b c d e; rfl

/-- `R2` with `a=0` (robust to symbolic `c,d,e`). -/
theorem stR2a0 : ∀ b c d e, (⟨0, b+1, c, d, e⟩ : Q) [fm]⊢ ⟨0, b, c, d, e+1⟩ := by
  intro b c d e; rfl

/-- `R2` with `c=0` (robust to symbolic `a,d`). -/
theorem stR2 : ∀ a d e, (⟨a, 1, 0, d, e⟩ : Q) [fm]⊢ ⟨a, 0, 0, d, e+1⟩ := by
  intro a d e; rcases a with _ | a <;> rcases d with _ | d <;> rfl

/-- `R3` from a `b=0` state (robust to symbolic `a,c,d,e`). -/
theorem stR3 : ∀ a c d e, (⟨a, 0, c, d+1, e+1⟩ : Q) [fm]⊢ ⟨a, 2, c+1, d, e⟩ := by
  intro a c d e; rcases a with _ | a <;> rfl

/-- `R4` from a `b=d=0` state (robust to symbolic `a,c`). -/
theorem stR4 : ∀ a c e, (⟨a, 0, c, 0, e+1⟩ : Q) [fm]⊢ ⟨a+2, 0, c, 0, e⟩ := by
  intro a c e; rcases a with _ | a <;> rcases c with _ | c <;> rfl

/-- `R5` from a `b=e=0` state (robust to symbolic `c,d`). -/
theorem stR5 : ∀ a c d, (⟨a+1, 0, c, d, 0⟩ : Q) [fm]⊢ ⟨a, 1, c, d+1, 1⟩ := by
  intro a c d; rcases c with _ | c <;> rcases d with _ | d <;> rfl

/-- Phase A super-round `R5,R1,R3,R1,R1`: drains `a` by 4, `c` by 2, grows `d` by 3. -/
theorem srA : ∀ a c d, (⟨a+4, 0, c+2, d, 0⟩ : Q) [fm]⊢* ⟨a, 0, c, d+3, 0⟩ := by
  intro a c d
  refine stepStar_trans (step_stepStar (stR5 (a+3) (c+2) d)) ?_
  refine stepStar_trans (step_stepStar (stR1 (a+2) 0 (c+1) (d+1) 1)) ?_
  refine stepStar_trans (step_stepStar (stR3 (a+2) (c+1) (d+1) 0)) ?_
  refine stepStar_trans (step_stepStar (stR1 (a+1) 1 (c+1) (d+1) 0)) ?_
  exact step_stepStar (stR1 a 0 c (d+2) 0)

/-- Bulk Phase A: `n` super-rounds. -/
theorem bulkA : ∀ n a c d, (⟨a+4*n, 0, c+2*n, d, 0⟩ : Q) [fm]⊢* ⟨a, 0, c, d+3*n, 0⟩ := by
  intro n
  induction' n with n ih <;> intro a c d
  · simp only [Nat.mul_zero, Nat.add_zero]; finish
  · rw [show a+4*(n+1) = (a+4*n)+4 from by ring, show c+2*(n+1) = (c+2*n)+2 from by ring,
        show d+3*(n+1) = (d+3)+3*n from by ring]
    exact stepStar_trans (srA (a+4*n) (c+2*n) d) (ih a c (d+3))

/-- Even drain cycle `R3,R1,R2`: empties `a` keeping `(0,0,d+1,2)`. -/
theorem drainEven : ∀ k d, (⟨k, 0, 0, d+1, 2⟩ : Q) [fm]⊢* ⟨0, 0, 0, d+1, 2⟩ := by
  intro k
  induction' k with k ih <;> intro d
  · finish
  · refine stepStar_trans (step_stepStar (stR3 (k+1) 0 d 1)) ?_
    refine stepStar_trans (step_stepStar (stR1 k 1 0 d 1)) ?_
    refine stepStar_trans (step_stepStar (stR2 k (d+1) 1)) ?_
    exact ih d

/-- Odd drain cycle `R3,R1,R2`: empties `a` keeping `(0,0,d+2,1)`. -/
theorem drainOdd : ∀ k d, (⟨k, 0, 0, d+2, 1⟩ : Q) [fm]⊢* ⟨0, 0, 0, d+2, 1⟩ := by
  intro k
  induction' k with k ih <;> intro d
  · finish
  · refine stepStar_trans (step_stepStar (stR3 (k+1) 0 (d+1) 0)) ?_
    refine stepStar_trans (step_stepStar (stR1 k 1 0 (d+1) 0)) ?_
    refine stepStar_trans (step_stepStar (stR2 k (d+2) 0)) ?_
    exact ih d

/-- Tail round `R3,R2,R2`: transfers one unit of `d` into `c`. -/
theorem tailRound : ∀ c d e, (⟨0, 0, c, d+1, e+1⟩ : Q) [fm]⊢* ⟨0, 0, c+1, d, e+2⟩ := by
  intro c d e
  refine stepStar_trans (step_stepStar (stR3 0 c d e)) ?_
  refine stepStar_trans (step_stepStar (stR2a0 1 (c+1) d e)) ?_
  exact step_stepStar (stR2a0 0 (c+1) d (e+1))

/-- Bulk tail: `k` tail rounds transfer `k` units of `d` into `c`. -/
theorem tailBulk : ∀ k c d e, (⟨0, 0, c, d+k, e+1⟩ : Q) [fm]⊢* ⟨0, 0, c+k, d, e+1+k⟩ := by
  intro k
  induction' k with k ih <;> intro c d e
  · simp only [Nat.add_zero]; finish
  · rw [show d+(k+1) = (d+k)+1 from by ring, show c+(k+1) = (c+1)+k from by ring,
        show e+1+(k+1) = (e+1)+1+k from by ring]
    exact stepStar_trans (tailRound c (d+k) e) (ih (c+1) d (e+1))

/-- Phase D: drain `e` into `a` via `R4` (each unit of `e` adds 2 to `a`). -/
theorem drainR4 : ∀ e a c, (⟨a, 0, c, 0, e⟩ : Q) [fm]⊢* ⟨a+2*e, 0, c, 0, 0⟩ := by
  intro e
  induction' e with e ih <;> intro a c
  · simp only [Nat.mul_zero, Nat.add_zero]; finish
  · refine stepStar_trans (step_stepStar (stR4 a c e)) ?_
    rw [show a+2*(e+1) = (a+2)+2*e from by ring]
    exact ih (a+2) c

/-- Even-`c` macro: `(4n+1+s, 0, 2n, 0, 0) ⊢* (6n+6, 0, 3n+1, 0, 0)`. -/
theorem evenMacro : ∀ n s, (⟨4*n+1+s, 0, 2*n, 0, 0⟩ : Q) [fm]⊢* ⟨6*n+6, 0, 3*n+1, 0, 0⟩ := by
  intro n s
  have hA := bulkA n (s+1) 0 0
  rw [show (s+1)+4*n = 4*n+1+s from by ring, show 0+2*n = 2*n from by ring,
      show 0+3*n = 3*n from by ring] at hA
  have hB1 := stR5 s 0 (3*n)
  have hB2 := stR2 s (3*n+1) 1
  have hB3 := drainEven s (3*n)
  have hC := tailBulk (3*n+1) 0 0 1
  rw [show (0:ℕ)+(3*n+1) = 3*n+1 from by ring, show (1:ℕ)+1+(3*n+1) = 3*n+3 from by ring] at hC
  have hD := drainR4 (3*n+3) 0 (3*n+1)
  rw [show (0:ℕ)+2*(3*n+3) = 6*n+6 from by ring] at hD
  exact stepStar_trans hA (stepStar_trans (step_stepStar hB1)
    (stepStar_trans (step_stepStar hB2) (stepStar_trans hB3 (stepStar_trans hC hD))))

/-- Odd-`c` macro: `(4n+3+s, 0, 2n+1, 0, 0) ⊢* (6n+6, 0, 3n+2, 0, 0)`. -/
theorem oddMacro : ∀ n s, (⟨4*n+3+s, 0, 2*n+1, 0, 0⟩ : Q) [fm]⊢* ⟨6*n+6, 0, 3*n+2, 0, 0⟩ := by
  intro n s
  have hA := bulkA n (s+3) 1 0
  rw [show (s+3)+4*n = 4*n+3+s from by ring, show 1+2*n = 2*n+1 from by ring,
      show 0+3*n = 3*n from by ring] at hA
  have hB1 := stR5 (s+2) 1 (3*n)
  have hB2 := stR1 (s+1) 0 0 (3*n+1) 1
  have hB3 := drainOdd (s+1) (3*n)
  have hC := tailBulk (3*n+2) 0 0 0
  rw [show (0:ℕ)+(3*n+2) = 3*n+2 from by ring, show (0:ℕ)+1+(3*n+2) = 3*n+3 from by ring] at hC
  have hD := drainR4 (3*n+3) 0 (3*n+2)
  rw [show (0:ℕ)+2*(3*n+3) = 6*n+6 from by ring] at hD
  exact stepStar_trans hA (stepStar_trans (step_stepStar hB1)
    (stepStar_trans (step_stepStar hB2) (stepStar_trans hB3 (stepStar_trans hC hD))))

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨6, 0, 1, 0, 0⟩) (by execute fm 8)
  apply progress_nonhalt (fun q => ∃ c s, 1 ≤ c ∧ q = (⟨2*c+1+s, 0, c, 0, 0⟩ : Q))
  · rintro q ⟨c, s, hc, rfl⟩
    obtain ⟨n, hn | hn⟩ : ∃ n, c = 2*n ∨ c = 2*n + 1 := ⟨c/2, by omega⟩
    · subst hn
      refine ⟨⟨6*n+6, 0, 3*n+1, 0, 0⟩,
        ⟨3*n+1, 3, by omega, by simp only [Prod.mk.injEq, and_true]; omega⟩, ?_⟩
      refine stepStar_stepPlus ?_ (by intro h; simp only [Prod.mk.injEq] at h; omega)
      have h := evenMacro n s
      rwa [show 4*n+1+s = 2*(2*n)+1+s from by ring] at h
    · subst hn
      refine ⟨⟨6*n+6, 0, 3*n+2, 0, 0⟩,
        ⟨3*n+2, 1, by omega, by simp only [Prod.mk.injEq, and_true]; omega⟩, ?_⟩
      refine stepStar_stepPlus ?_ (by intro h; simp only [Prod.mk.injEq] at h; omega)
      have h := oddMacro n s
      rwa [show 4*n+3+s = 2*(2*n+1)+1+s from by ring] at h
  · exact ⟨1, 3, by omega, rfl⟩

end Sz23_694_unofficial_514
