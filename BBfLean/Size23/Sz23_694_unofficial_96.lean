import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #96: [1/6, 35/2, 4/33, 3/5, 121/7, 9/11]

Vector representation:
```
-1 -1  0  0  0
-1  0  1  1  0
 2 -1  0  0 -1
 0  1 -1  0  0
 0  0  0 -1  2
 0  2  0  0 -1
```

This Fractran program doesn't halt.

## Orbit structure

From `c₀` the orbit visits the canonical family `(0,0,0,0,E)` (only register `5`
nonzero), with `E` running through `7, 20, 73, 262, 955, 3496, 12813`. Each
canonical macro-step opens up register `4`/`3`, sweeps register `5` into a large
`d`, transfers `c` into `b`, drains `b` six-at-a-time against `d`, and finally
drains `d` back into `e` (each unit of `d` giving `+2` to `e`). The residue
`(E-1) mod 6` left over by the `b`-drain controls the tail: residues `0,1,3,5`
continue the sweep to the next canonical `E`, while residues `2` and `4` peel off
into the state `(0,1,0,d,1)`.

The seventh canonical value `E = 12813` has `(E-1) mod 6 = 2`, so the orbit exits
into `(0,1,0,23488,1)`, which is a genuine non-halting trap: `(0,1,0,d,1)` returns
to `(0,1,0,d+2,1)` in ten steps, growing `d` by `2` forever. Hence the program
does not halt.

Author: Claude Opus 4.8
Tokens used: 137937
-/

namespace Sz23_694_unofficial_96

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+1, d+1, e⟩
  | ⟨a, b+1, c, d, e+1⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c, d, e+2⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b+2, c, d, e⟩
  | _ => none

/-- Opening: consume three units of `e`, opening register `4`. -/
theorem opening : ∀ e, (⟨0,0,0,0,e+1+1+1⟩ : Q) [fm]⊢* ⟨2,0,0,1,e⟩ := by
  intro e
  step fm; step fm; step fm; step fm; step fm; step fm; finish

/-- Growth rounds: each round sweeps one unit of `e` into `c` (`+1`) and `d` (`+2`). -/
theorem growth : ∀ k, ∀ c d, (⟨2,0,c,d,k⟩ : Q) [fm]⊢* ⟨2,0,c+k,d+2*k,0⟩ := by
  intro k; induction' k with k ih <;> intro c d
  · exists 0
  · step fm; step fm; step fm; step fm
    apply stepStar_trans (ih (c+1) (d+1+1)); ring_nf; finish

/-- Finish growth once `e = 0`: two applications of the `a`-rule. -/
theorem postgrowth : ∀ c d, (⟨2,0,c,d,0⟩ : Q) [fm]⊢* ⟨0,0,c+1+1,d+1+1,0⟩ := by
  intro c d
  step fm; step fm; finish

/-- Transfer register `3` into register `2`. -/
theorem ctransfer : ∀ c, ∀ b d, (⟨0,b,c,d,0⟩ : Q) [fm]⊢* ⟨0,b+c,0,d,0⟩ := by
  intro c; induction' c with c ih <;> intro b d
  · exists 0
  · step fm
    apply stepStar_trans (ih (b+1) d); ring_nf; finish

/-- Drain register `2` six-at-a-time, each round consuming one unit of `d`. -/
theorem bdrain : ∀ k, ∀ b d, (⟨0, b+6*k, 0, d+k, 0⟩ : Q) [fm]⊢* ⟨0,b,0,d,0⟩ := by
  intro k; induction' k with k ih <;> intro b d
  · exists 0
  · rw [show b+6*(k+1) = b+6*k+1+1+1+1+1+1 from by ring,
        show d+(k+1) = d+k+1 from by ring]
    step fm; step fm; step fm; step fm; step fm; step fm; step fm
    exact ih b d

/-- Drain register `4` back into `5`, each unit of `d` giving `+2` to `e`. -/
theorem edrain : ∀ D, ∀ e, (⟨0,0,0,D,e⟩ : Q) [fm]⊢* ⟨0,0,0,0,e+2*D⟩ := by
  intro D; induction' D with D ih <;> intro e
  · exists 0
  · step fm
    apply stepStar_trans (ih (e+2)); ring_nf; finish

/-- The non-halting trap: `(0,1,0,d,1)` returns to `(0,1,0,d+2,1)`. -/
theorem trap : ∀ d, (⟨0,1,0,d,1⟩ : Q) [fm]⊢⁺ ⟨0,1,0,d+2,1⟩ := by
  intro d
  step fm; step fm; step fm; step fm; step fm
  step fm; step fm; step fm; step fm; step fm; finish

-- Canonical macro-steps E ↦ E' (or the exit into the trap).

theorem tr7 : (⟨0,0,0,0,7⟩ : Q) [fm]⊢* ⟨0,0,0,0,20⟩ := by
  refine stepStar_trans (opening 4) ?_
  refine stepStar_trans (growth 4 0 1) ?_
  refine stepStar_trans (postgrowth 4 9) ?_
  refine stepStar_trans (ctransfer 6 0 11) ?_
  refine stepStar_trans (bdrain 1 0 10) ?_
  exact edrain 10 0

theorem tr20 : (⟨0,0,0,0,20⟩ : Q) [fm]⊢* ⟨0,0,0,0,73⟩ := by
  refine stepStar_trans (opening 17) ?_
  refine stepStar_trans (growth 17 0 1) ?_
  refine stepStar_trans (postgrowth 17 35) ?_
  refine stepStar_trans (ctransfer 19 0 37) ?_
  refine stepStar_trans (bdrain 3 1 34) ?_
  refine stepStar_trans (show (⟨0,1,0,34,0⟩ : Q) [fm]⊢* ⟨0,0,0,36,1⟩ by
    step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm
    step fm; step fm; step fm; step fm; step fm; step fm; step fm; finish) ?_
  exact edrain 36 1

theorem tr73 : (⟨0,0,0,0,73⟩ : Q) [fm]⊢* ⟨0,0,0,0,262⟩ := by
  refine stepStar_trans (opening 70) ?_
  refine stepStar_trans (growth 70 0 1) ?_
  refine stepStar_trans (postgrowth 70 141) ?_
  refine stepStar_trans (ctransfer 72 0 143) ?_
  refine stepStar_trans (bdrain 12 0 131) ?_
  exact edrain 131 0

theorem tr262 : (⟨0,0,0,0,262⟩ : Q) [fm]⊢* ⟨0,0,0,0,955⟩ := by
  refine stepStar_trans (opening 259) ?_
  refine stepStar_trans (growth 259 0 1) ?_
  refine stepStar_trans (postgrowth 259 519) ?_
  refine stepStar_trans (ctransfer 261 0 521) ?_
  refine stepStar_trans (bdrain 43 3 478) ?_
  refine stepStar_trans (show (⟨0,3,0,478,0⟩ : Q) [fm]⊢* ⟨0,0,0,477,1⟩ by
    step fm; step fm; step fm; step fm; finish) ?_
  exact edrain 477 1

theorem tr955 : (⟨0,0,0,0,955⟩ : Q) [fm]⊢* ⟨0,0,0,0,3496⟩ := by
  refine stepStar_trans (opening 952) ?_
  refine stepStar_trans (growth 952 0 1) ?_
  refine stepStar_trans (postgrowth 952 1905) ?_
  refine stepStar_trans (ctransfer 954 0 1907) ?_
  refine stepStar_trans (bdrain 159 0 1748) ?_
  exact edrain 1748 0

theorem tr3496 : (⟨0,0,0,0,3496⟩ : Q) [fm]⊢* ⟨0,0,0,0,12813⟩ := by
  refine stepStar_trans (opening 3493) ?_
  refine stepStar_trans (growth 3493 0 1) ?_
  refine stepStar_trans (postgrowth 3493 6987) ?_
  refine stepStar_trans (ctransfer 3495 0 6989) ?_
  refine stepStar_trans (bdrain 582 3 6407) ?_
  refine stepStar_trans (show (⟨0,3,0,6407,0⟩ : Q) [fm]⊢* ⟨0,0,0,6406,1⟩ by
    step fm; step fm; step fm; step fm; finish) ?_
  exact edrain 6406 1

theorem exit12813 : (⟨0,0,0,0,12813⟩ : Q) [fm]⊢* ⟨0,1,0,23488,1⟩ := by
  refine stepStar_trans (opening 12810) ?_
  refine stepStar_trans (growth 12810 0 1) ?_
  refine stepStar_trans (postgrowth 12810 25621) ?_
  refine stepStar_trans (ctransfer 12812 0 25623) ?_
  refine stepStar_trans (bdrain 2135 2 23488) ?_
  show (⟨0,2,0,23488,0⟩ : Q) [fm]⊢* ⟨0,1,0,23488,1⟩
  step fm; step fm; step fm; step fm; step fm; finish

theorem bootstrap : c₀ [fm]⊢* (⟨0,1,0,23488,1⟩ : Q) := by
  refine stepStar_trans (show c₀ [fm]⊢* (⟨0,0,0,0,7⟩ : Q) by execute fm 20) ?_
  refine stepStar_trans tr7 ?_
  refine stepStar_trans tr20 ?_
  refine stepStar_trans tr73 ?_
  refine stepStar_trans tr262 ?_
  refine stepStar_trans tr955 ?_
  refine stepStar_trans tr3496 ?_
  exact exit12813

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨0,1,0,23488,1⟩ : Q)) bootstrap
  apply progress_nonhalt (fun q ↦ ∃ d, q = (⟨0,1,0,d,1⟩ : Q))
  · rintro q ⟨d, rfl⟩
    exact ⟨⟨0,1,0,d+2,1⟩, ⟨d+2, rfl⟩, trap d⟩
  · exact ⟨23488, rfl⟩
