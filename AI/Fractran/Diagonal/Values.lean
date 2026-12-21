import AI.Fractran.Bounded.Bounded
import AI.Fractran.Enumerate.Complete
import AI.Fractran.Enumerate.FastProof
import AI.Fractran.Small
import Mathlib.Tactic

/-!
# Fractran busy beavers: computed values by `p`

Concrete values `BBFractran p f` proved by computation, ordered by `p`
then `f`.  Most entries use the pruned fast enumerator via
`BBFractran_eq_of_computeFastPackedPruned_of_le` (grid suprema bounded
by the fold value, discharged from earlier entries in this file and
`Small.lean`).  Exceptions: The values `(5,4)`, `(6,5)`, `(7,5)` are omitted here, as they are
covered by the constancy theorems in `C1.lean`/`C2.lean`.  Auxiliary upper bounds
(`BBFractran_*_le`) are proved via
`BBFractran_le_of_computeFastPackedPruned_max` for use as grid entries
whose equality theorems live in the offset files `C2.lean`–`C4.lean`.
-/

namespace Fractran

/-- Attainment by an explicit program whose `primesUsed`, positivity and
halting run are all `native_decide`-checkable. -/
lemma attains_explicit {prog : List ℚ} {p f n : ℕ} {t : ℕ}
    (hlen : prog.length = f) (hp : primesUsed prog = p)
    (hpos : ∀ q ∈ prog, 0 < q)
    (hrun : run prog n 2 = some t) (hstep : step prog t = none) :
    Attains p f n :=
  ⟨prog, hlen, hp, hpos, t, hrun, hstep⟩

/-- No fractions: the empty program halts only in `0` steps, so every
length-`0` value is `0`. -/
theorem BBFractran_eq_zero_of_length_zero (p : ℕ) :
    BBFractran p 0 = 0 := by
  apply le_antisymm
  · apply BBFractran_le
    intro k hk
    obtain ⟨prog, hlen, -, -, hhalt⟩ := hk
    have hprog : prog = [] := List.length_eq_zero_iff.mp hlen
    subst hprog
    obtain ⟨t, hrun, -⟩ := hhalt
    cases k with
    | zero => exact le_refl _
    | succ k => simp [run, step] at hrun
  · exact bot_le

/-- Grid (B) for length-`2` entries: `f' = 0` and `f' = 1` are bounded
for every `p'`. -/
lemma gridB_f_lt_two {p v : ℕ} (hv : 1 ≤ v) :
    ∀ p' < p, ∀ f' < 2, BBFractran p' f' ≤ ((v : ℕ) : ℕ∞) := by
  intro p' _ f' hf'
  interval_cases f'
  · exact BBFractran_length_zero_le
  · exact le_trans BBFractran_length_one_le (by exact_mod_cast hv)

/-! ## `p = 3` -/

/-- `BBFractran 3 2 = 2` (the hand proof in `Small.lean`). -/
theorem BBFractran_three_two : BBFractran 3 2 = 2 :=
  BBFractran_3_2

/-! ## `p = 4` -/

/-- Grid (A) for `(4, 2)`. -/
lemma gridA_4_2 : ∀ p' < 4, BBFractran p' 2 ≤ ((3 : ℕ) : ℕ∞) := by
  intro p' hp'
  interval_cases p'
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact le_trans (BBFractran_self_le_one (by norm_num))
      (by exact_mod_cast (by omega : (1 : ℕ) ≤ 3))
  · exact BBFractran_le_of_eq_nat BBFractran_three_two (by norm_num)

/-- `BBFractran 4 2 = 3`, by the pruned fast enumerator. -/
theorem BBFractran_4_2 : BBFractran 4 2 = 3 := by
  have hcheck : (computeFastPackedPruned 1000 4 2).val = 3 ∧
      (computeFastPackedPruned 1000 4 2).undecCount = 0 := by
    native_decide
  apply BBFractran_eq_of_computeFastPackedPruned_of_le hcheck.1 hcheck.2
    (by norm_num) (by norm_num) (by norm_num) gridA_4_2
    (gridB_f_lt_two (by norm_num))
  apply attains_explicit (prog := [(9 / 2 : ℚ), (1 / 3 : ℚ)]) (t := 1) rfl
    (by native_decide) ?_ (by native_decide)
    (by native_decide)
  intro q hq
  simp at hq
  rcases hq with rfl | rfl <;> norm_num

/-- Grid (A) for `(4, 3)`. -/
lemma gridA_4_3 : ∀ p' < 4, BBFractran p' 3 ≤ ((2 : ℕ) : ℕ∞) := by
  intro p' hp'
  interval_cases p'
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact le_trans (BBFractran_self_le_one (by norm_num))
      (by exact_mod_cast (by omega : (1 : ℕ) ≤ 2))

/-- Grid (B) for `(4, 3)`. -/
lemma gridB_4_3 : ∀ p' < 4, ∀ f' < 3, BBFractran p' f' ≤ ((2 : ℕ) : ℕ∞) := by
  intro p' hp' f' hf'
  interval_cases f'
  · exact BBFractran_length_zero_le
  · exact le_trans BBFractran_length_one_le
      (by exact_mod_cast (by omega : (1 : ℕ) ≤ 2))
  · interval_cases p'
    · exact BBFractran_le_of_lt_length (by omega)
    · exact BBFractran_le_of_lt_length (by omega)
    · exact le_trans (BBFractran_self_le_one (by norm_num))
        (by exact_mod_cast (by omega : (1 : ℕ) ≤ 2))
    · exact BBFractran_le_of_eq_nat BBFractran_three_two (by norm_num)

/-- `BBFractran 4 3 = 2`, by the pruned fast enumerator. -/
theorem BBFractran_4_3 : BBFractran 4 3 = 2 := by
  have hcheck : (computeFastPackedPruned 1000 4 3).val = 2 ∧
      (computeFastPackedPruned 1000 4 3).undecCount = 0 := by
    native_decide
  apply BBFractran_eq_of_computeFastPackedPruned_of_le hcheck.1 hcheck.2
    (by norm_num) (by norm_num) (by norm_num) gridA_4_3 gridB_4_3
  apply attains_explicit (prog := [(3 / 2 : ℚ), (1 / 3 : ℚ), (1 / 2 : ℚ)]) (t := 1)
    rfl (by native_decide) ?_ (by native_decide) (by native_decide)
  intro q hq
  simp at hq
  rcases hq with rfl | rfl | rfl <;> norm_num

/-! ## `p = 5` -/

/-- `BBFractran 5 0 = 0`. -/
theorem BBFractran_five_zero : BBFractran 5 0 = 0 :=
  BBFractran_eq_zero_of_length_zero 5

/-- Grid (A) for `(5, 3)`. -/
lemma gridA_5_3 : ∀ p' < 5, BBFractran p' 3 ≤ ((3 : ℕ) : ℕ∞) := by
  intro p' hp'
  interval_cases p'
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact le_trans (BBFractran_self_le_one (by norm_num))
      (by exact_mod_cast (by omega : (1 : ℕ) ≤ 3))
  · exact BBFractran_le_of_eq_nat BBFractran_4_3 (by norm_num)

/-- Grid (B) for `(5, 3)`. -/
lemma gridB_5_3 : ∀ p' < 5, ∀ f' < 3, BBFractran p' f' ≤ ((3 : ℕ) : ℕ∞) := by
  intro p' hp' f' hf'
  interval_cases f'
  · exact BBFractran_length_zero_le
  · exact le_trans BBFractran_length_one_le
      (by exact_mod_cast (by omega : (1 : ℕ) ≤ 3))
  · interval_cases p'
    · exact BBFractran_le_of_lt_length (by omega)
    · exact BBFractran_le_of_lt_length (by omega)
    · exact le_trans (BBFractran_self_le_one (by norm_num))
        (by exact_mod_cast (by omega : (1 : ℕ) ≤ 3))
    · exact BBFractran_le_of_eq_nat BBFractran_three_two (by norm_num)
    · exact BBFractran_le_of_eq_nat BBFractran_4_2 (by norm_num)

/-- `BBFractran 5 3 = 3`, by the pruned fast enumerator. -/
theorem BBFractran_5_3 : BBFractran 5 3 = 3 := by
  have hcheck : (computeFastPackedPruned 1000 5 3).val = 3 ∧
      (computeFastPackedPruned 1000 5 3).undecCount = 0 := by
    native_decide
  apply BBFractran_eq_of_computeFastPackedPruned_of_le hcheck.1 hcheck.2
    (by norm_num) (by norm_num) (by norm_num) gridA_5_3 gridB_5_3
  apply attains_explicit (prog := [(9 / 2 : ℚ), (1 / 3 : ℚ), (1 / 2 : ℚ)]) (t := 1)
    rfl (by native_decide) ?_ (by native_decide) (by native_decide)
  intro q hq
  simp at hq
  rcases hq with rfl | rfl | rfl <;> norm_num

/-! ## `p = 6` -/

/-- `BBFractran 6 0 = 0`. -/
theorem BBFractran_six_zero : BBFractran 6 0 = 0 :=
  BBFractran_eq_zero_of_length_zero 6

/-- `BBFractran 6 1 = 1`, attained by `[243/2]`. -/
theorem BBFractran_six_one : BBFractran 6 1 = 1 := by
  have hatt : Attains 6 1 1 :=
    attains_explicit (prog := [(243 / 2 : ℚ)]) (t := 243) rfl (by native_decide)
      (by
        intro q hq
        simp at hq
        rw [hq]
        norm_num)
      (by native_decide) (by native_decide)
  exact le_antisymm BBFractran_length_one_le (le_BBFractran hatt)

/-! ## Auxiliary upper bounds (for grids)

Each is proved from `BBFractran_le_of_computeFastPackedPruned_max` by
bounding the fold value and both suprema. -/

/-- Grid (A) for `(5, 2)` at bound `4`. -/
lemma gridA_5_2_aux : ∀ p' < 5, BBFractran p' 2 ≤ ((4 : ℕ) : ℕ∞) := by
  intro p' hp'
  interval_cases p'
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact le_trans (BBFractran_self_le_one (by norm_num))
      (by exact_mod_cast (by omega : (1 : ℕ) ≤ 4))
  · exact BBFractran_le_of_eq_nat BBFractran_three_two (by norm_num)
  · exact BBFractran_le_of_eq_nat BBFractran_4_2 (by norm_num)

/-- `BBFractran 5 2 ≤ 4` (the equality is in `C3.lean`). -/
lemma BBFractran_five_two_le : BBFractran 5 2 ≤ ((4 : ℕ) : ℕ∞) := by
  have hcheck : (computeFastPackedPruned 1000 5 2).val = 4 ∧
      (computeFastPackedPruned 1000 5 2).undecCount = 0 := by
    native_decide
  refine le_trans (BBFractran_le_of_computeFastPackedPruned_max hcheck.2
    (by norm_num) (by norm_num) (by norm_num)) ?_
  rw [hcheck.1]
  apply max_le_iff.mpr
  refine ⟨le_refl _, max_le_iff.mpr ⟨?_, ?_⟩⟩
  · exact iSup_le fun p' => iSup_le fun hp' => gridA_5_2_aux p' hp'
  · exact iSup_le fun p' => iSup_le fun hp' =>
      iSup_le fun f' => iSup_le fun hf' =>
        gridB_f_lt_two (by norm_num) p' hp' f' hf'

/-- Grid (A) for `(6, 2)` at bound `5`. -/
lemma gridA_6_2_aux : ∀ p' < 6, BBFractran p' 2 ≤ ((5 : ℕ) : ℕ∞) := by
  intro p' hp'
  interval_cases p'
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact le_trans (BBFractran_self_le_one (by norm_num))
      (by exact_mod_cast (by omega : (1 : ℕ) ≤ 5))
  · exact BBFractran_le_of_eq_nat BBFractran_three_two (by norm_num)
  · exact BBFractran_le_of_eq_nat BBFractran_4_2 (by norm_num)
  · exact le_trans BBFractran_five_two_le
      (by exact_mod_cast (by omega : (4 : ℕ) ≤ 5))

/-- `BBFractran 6 2 ≤ 5` (the equality is in `C4.lean`). -/
lemma BBFractran_six_two_le : BBFractran 6 2 ≤ ((5 : ℕ) : ℕ∞) := by
  have hcheck : (computeFastPackedPruned 1000 6 2).val = 5 ∧
      (computeFastPackedPruned 1000 6 2).undecCount = 0 := by
    native_decide
  refine le_trans (BBFractran_le_of_computeFastPackedPruned_max hcheck.2
    (by norm_num) (by norm_num) (by norm_num)) ?_
  rw [hcheck.1]
  apply max_le_iff.mpr
  refine ⟨le_refl _, max_le_iff.mpr ⟨?_, ?_⟩⟩
  · exact iSup_le fun p' => iSup_le fun hp' => gridA_6_2_aux p' hp'
  · exact iSup_le fun p' => iSup_le fun hp' =>
      iSup_le fun f' => iSup_le fun hf' =>
        gridB_f_lt_two (by norm_num) p' hp' f' hf'

/-- Grid (A) for `(6, 3)` at bound `5`. -/
lemma gridA_6_3_aux : ∀ p' < 6, BBFractran p' 3 ≤ ((5 : ℕ) : ℕ∞) := by
  intro p' hp'
  interval_cases p'
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact le_trans (BBFractran_self_le_one (by norm_num))
      (by exact_mod_cast (by omega : (1 : ℕ) ≤ 5))
  · exact BBFractran_le_of_eq_nat BBFractran_4_3 (by norm_num)
  · exact BBFractran_le_of_eq_nat BBFractran_5_3 (by norm_num)

/-- Grid (B) for `(6, 3)` at bound `5`. -/
lemma gridB_6_3_aux : ∀ p' < 6, ∀ f' < 3, BBFractran p' f' ≤ ((5 : ℕ) : ℕ∞) := by
  intro p' hp' f' hf'
  interval_cases f'
  · exact BBFractran_length_zero_le
  · exact le_trans BBFractran_length_one_le
      (by exact_mod_cast (by omega : (1 : ℕ) ≤ 5))
  · interval_cases p'
    · exact BBFractran_le_of_lt_length (by omega)
    · exact BBFractran_le_of_lt_length (by omega)
    · exact le_trans (BBFractran_self_le_one (by norm_num))
        (by exact_mod_cast (by omega : (1 : ℕ) ≤ 5))
    · exact BBFractran_le_of_eq_nat BBFractran_three_two (by norm_num)
    · exact BBFractran_le_of_eq_nat BBFractran_4_2 (by norm_num)
    · exact le_trans BBFractran_five_two_le
        (by exact_mod_cast (by omega : (4 : ℕ) ≤ 5))

/-- `BBFractran 6 3 ≤ 5` (the equality is in `C3.lean`). -/
lemma BBFractran_six_three_le : BBFractran 6 3 ≤ ((5 : ℕ) : ℕ∞) := by
  have hcheck : (computeFastPackedPruned 1000 6 3).val = 5 ∧
      (computeFastPackedPruned 1000 6 3).undecCount = 0 := by
    native_decide
  refine le_trans (BBFractran_le_of_computeFastPackedPruned_max hcheck.2
    (by norm_num) (by norm_num) (by norm_num)) ?_
  rw [hcheck.1]
  apply max_le_iff.mpr
  refine ⟨le_refl _, max_le_iff.mpr ⟨?_, ?_⟩⟩
  · exact iSup_le fun p' => iSup_le fun hp' => gridA_6_3_aux p' hp'
  · exact iSup_le fun p' => iSup_le fun hp' =>
      iSup_le fun f' => iSup_le fun hf' => gridB_6_3_aux p' hp' f' hf'

/-- Grid (A) for `(7, 3)` at bound `7`. -/
lemma gridA_7_3_aux : ∀ p' < 7, BBFractran p' 3 ≤ ((7 : ℕ) : ℕ∞) := by
  intro p' hp'
  interval_cases p'
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact le_trans (BBFractran_self_le_one (by norm_num))
      (by exact_mod_cast (by omega : (1 : ℕ) ≤ 7))
  · exact BBFractran_le_of_eq_nat BBFractran_4_3 (by norm_num)
  · exact BBFractran_le_of_eq_nat BBFractran_5_3 (by norm_num)
  · exact le_trans BBFractran_six_three_le
      (by exact_mod_cast (by omega : (5 : ℕ) ≤ 7))

/-- Grid (B) for `(7, 3)` at bound `7`. -/
lemma gridB_7_3_aux : ∀ p' < 7, ∀ f' < 3, BBFractran p' f' ≤ ((7 : ℕ) : ℕ∞) := by
  intro p' hp' f' hf'
  interval_cases f'
  · exact BBFractran_length_zero_le
  · exact le_trans BBFractran_length_one_le
      (by exact_mod_cast (by omega : (1 : ℕ) ≤ 7))
  · interval_cases p'
    · exact BBFractran_le_of_lt_length (by omega)
    · exact BBFractran_le_of_lt_length (by omega)
    · exact le_trans (BBFractran_self_le_one (by norm_num))
        (by exact_mod_cast (by omega : (1 : ℕ) ≤ 7))
    · exact BBFractran_le_of_eq_nat BBFractran_three_two (by norm_num)
    · exact BBFractran_le_of_eq_nat BBFractran_4_2 (by norm_num)
    · exact le_trans BBFractran_five_two_le
        (by exact_mod_cast (by omega : (4 : ℕ) ≤ 7))
    · exact le_trans BBFractran_six_two_le
        (by exact_mod_cast (by omega : (5 : ℕ) ≤ 7))

/-- `BBFractran 7 3 ≤ 7` (the equality is in `C4.lean`). -/
lemma BBFractran_seven_three_le : BBFractran 7 3 ≤ ((7 : ℕ) : ℕ∞) := by
  have hcheck : (computeFastPackedPruned 1000 7 3).val = 7 ∧
      (computeFastPackedPruned 1000 7 3).undecCount = 0 := by
    native_decide
  refine le_trans (BBFractran_le_of_computeFastPackedPruned_max hcheck.2
    (by norm_num) (by norm_num) (by norm_num)) ?_
  rw [hcheck.1]
  apply max_le_iff.mpr
  refine ⟨le_refl _, max_le_iff.mpr ⟨?_, ?_⟩⟩
  · exact iSup_le fun p' => iSup_le fun hp' => gridA_7_3_aux p' hp'
  · exact iSup_le fun p' => iSup_le fun hp' =>
      iSup_le fun f' => iSup_le fun hf' => gridB_7_3_aux p' hp' f' hf'

/-- Grid (A) for `(5, 4)` at bound `3`. -/
lemma gridA_5_4_aux : ∀ p' < 5, BBFractran p' 4 ≤ ((3 : ℕ) : ℕ∞) := by
  intro p' hp'
  interval_cases p'
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact le_trans (BBFractran_self_le_one (by norm_num))
      (by exact_mod_cast (by omega : (1 : ℕ) ≤ 3))

/-- Grid (B') for `(5, 4)` at bound `3`: only length `3` occurs. -/
lemma gridB_5_4_aux : ∀ p' < 5, BBFractran p' 3 ≤ ((3 : ℕ) : ℕ∞) := by
  intro p' hp'
  interval_cases p'
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact le_trans (BBFractran_self_le_one (by norm_num))
      (by exact_mod_cast (by omega : (1 : ℕ) ≤ 3))
  · exact BBFractran_le_of_eq_nat BBFractran_4_3 (by norm_num)

/-- `BBFractran 5 4 ≤ 3` (its exact value `2` is in `C1.lean`'s
constancy range), via the refined max theorem. -/
lemma BBFractran_five_four_le : BBFractran 5 4 ≤ ((3 : ℕ) : ℕ∞) := by
  have hcheck : (computeFastPackedPruned 1000 5 4).val = 2 ∧
      (computeFastPackedPruned 1000 5 4).undecCount = 0 := by
    native_decide
  refine le_trans (BBFractran_le_of_computeFastPackedPruned_max_refined
    hcheck.2 (by norm_num) (by norm_num) (by norm_num)) ?_
  rw [hcheck.1]
  apply max_le_iff.mpr
  refine ⟨by exact_mod_cast (by norm_num : (2 : ℕ) ≤ 3), max_le_iff.mpr ⟨?_, ?_⟩⟩
  · exact iSup_le fun p' => iSup_le fun hp' => gridA_5_4_aux p' hp'
  · exact iSup_le fun p' => iSup_le fun hp' => gridB_5_4_aux p' hp'

/-- Grid (A) for `(6, 4)` at bound `3` (auxiliary). -/
lemma gridA_6_4_aux : ∀ p' < 6, BBFractran p' 4 ≤ ((3 : ℕ) : ℕ∞) := by
  intro p' hp'
  interval_cases p'
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact le_trans (BBFractran_self_le_one (by norm_num))
      (by exact_mod_cast (by omega : (1 : ℕ) ≤ 3))
  · exact BBFractran_five_four_le

/-- Grid (B') for `(6, 4)` at bound `3` (auxiliary). -/
lemma gridB_6_4_aux : ∀ p' < 6, BBFractran p' 3 ≤ ((3 : ℕ) : ℕ∞) := by
  intro p' hp'
  interval_cases p'
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact le_trans (BBFractran_self_le_one (by norm_num))
      (by exact_mod_cast (by omega : (1 : ℕ) ≤ 3))
  · exact BBFractran_le_of_eq_nat BBFractran_4_3 (by norm_num)
  · exact BBFractran_le_of_eq_nat BBFractran_5_3 (by norm_num)

/-- `BBFractran 6 4 ≤ 3` (auxiliary bound; the equality is below). -/
lemma BBFractran_six_four_le : BBFractran 6 4 ≤ ((3 : ℕ) : ℕ∞) := by
  have hcheck : (computeFastPackedPruned 1000 6 4).val = 3 ∧
      (computeFastPackedPruned 1000 6 4).undecCount = 0 := by
    native_decide
  refine le_trans (BBFractran_le_of_computeFastPackedPruned_max_refined
    hcheck.2 (by norm_num) (by norm_num) (by norm_num)) ?_
  rw [hcheck.1]
  apply max_le_iff.mpr
  refine ⟨le_refl _, max_le_iff.mpr ⟨?_, ?_⟩⟩
  · exact iSup_le fun p' => iSup_le fun hp' => gridA_6_4_aux p' hp'
  · exact iSup_le fun p' => iSup_le fun hp' => gridB_6_4_aux p' hp'

/-- Grid (A) for `(7, 4)` at bound `5`. -/
lemma gridA_7_4_aux : ∀ p' < 7, BBFractran p' 4 ≤ ((5 : ℕ) : ℕ∞) := by
  intro p' hp'
  interval_cases p'
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact le_trans (BBFractran_self_le_one (by norm_num))
      (by exact_mod_cast (by omega : (1 : ℕ) ≤ 5))
  · exact le_trans BBFractran_five_four_le
      (by exact_mod_cast (by omega : (3 : ℕ) ≤ 5))
  · exact le_trans BBFractran_six_four_le
      (by exact_mod_cast (by omega : (3 : ℕ) ≤ 5))

/-- Grid (B) for `(7, 4)` at bound `5`. -/
lemma gridB_7_4_aux : ∀ p' < 7, ∀ f' < 4, BBFractran p' f' ≤ ((5 : ℕ) : ℕ∞) := by
  intro p' hp' f' hf'
  interval_cases f'
  · exact BBFractran_length_zero_le
  · exact le_trans BBFractran_length_one_le
      (by exact_mod_cast (by omega : (1 : ℕ) ≤ 5))
  · interval_cases p'
    · exact BBFractran_le_of_lt_length (by omega)
    · exact BBFractran_le_of_lt_length (by omega)
    · exact le_trans (BBFractran_self_le_one (by norm_num))
        (by exact_mod_cast (by omega : (1 : ℕ) ≤ 5))
    · exact BBFractran_le_of_eq_nat BBFractran_three_two (by norm_num)
    · exact BBFractran_le_of_eq_nat BBFractran_4_2 (by norm_num)
    · exact le_trans BBFractran_five_two_le
        (by exact_mod_cast (by omega : (4 : ℕ) ≤ 5))
    · exact le_trans BBFractran_six_two_le
        (by exact_mod_cast (by omega : (5 : ℕ) ≤ 5))
  · interval_cases p'
    · exact BBFractran_le_of_lt_length (by omega)
    · exact BBFractran_le_of_lt_length (by omega)
    · exact BBFractran_le_of_lt_length (by omega)
    · exact le_trans (BBFractran_self_le_one (by norm_num))
        (by exact_mod_cast (by omega : (1 : ℕ) ≤ 5))
    · exact BBFractran_le_of_eq_nat BBFractran_4_3 (by norm_num)
    · exact BBFractran_le_of_eq_nat BBFractran_5_3 (by norm_num)
    · exact BBFractran_six_three_le

/-- `BBFractran 7 4 ≤ 5` (the equality is in `C3.lean`). -/
lemma BBFractran_seven_four_le : BBFractran 7 4 ≤ ((5 : ℕ) : ℕ∞) := by
  have hcheck : (computeFastPackedPruned 1000 7 4).val = 5 ∧
      (computeFastPackedPruned 1000 7 4).undecCount = 0 := by
    native_decide
  refine le_trans (BBFractran_le_of_computeFastPackedPruned_max hcheck.2
    (by norm_num) (by norm_num) (by norm_num)) ?_
  rw [hcheck.1]
  apply max_le_iff.mpr
  refine ⟨le_refl _, max_le_iff.mpr ⟨?_, ?_⟩⟩
  · exact iSup_le fun p' => iSup_le fun hp' => gridA_7_4_aux p' hp'
  · exact iSup_le fun p' => iSup_le fun hp' =>
      iSup_le fun f' => iSup_le fun hf' => gridB_7_4_aux p' hp' f' hf'

/-- Grid (A) for `(6, 4)` at the refined bound `3`. -/
lemma gridA_6_4 : ∀ p' < 6, BBFractran p' 4 ≤ ((3 : ℕ) : ℕ∞) := by
  intro p' hp'
  interval_cases p'
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact le_trans (BBFractran_self_le_one (by norm_num))
      (by exact_mod_cast (by omega : (1 : ℕ) ≤ 3))
  · exact BBFractran_five_four_le

/-- Grid (B') for `(6, 4)` at bound `3`: only length `3` occurs. -/
lemma gridB_6_4 : ∀ p' < 6, BBFractran p' 3 ≤ ((3 : ℕ) : ℕ∞) := by
  intro p' hp'
  interval_cases p'
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact le_trans (BBFractran_self_le_one (by norm_num))
      (by exact_mod_cast (by omega : (1 : ℕ) ≤ 3))
  · exact BBFractran_le_of_eq_nat BBFractran_4_3 (by norm_num)
  · exact BBFractran_le_of_eq_nat BBFractran_5_3 (by norm_num)

/-- `BBFractran 6 4 = 3`, by the pruned fast enumerator via the refined
corollary (only length `3` grids are needed, and those are `≤ 3`); the
unrefined grid-B hypothesis would need `BBFractran 5 2 = 4 ≤ 3`. -/
theorem BBFractran_6_4 : BBFractran 6 4 = 3 := by
  have hcheck : (computeFastPackedPruned 1000 6 4).val = 3 ∧
      (computeFastPackedPruned 1000 6 4).undecCount = 0 := by
    native_decide
  have hatt53 : Attains 5 3 3 :=
    attains_explicit (prog := [(9 / 2 : ℚ), (1 / 3 : ℚ), (1 / 2 : ℚ)])
      (t := 1) rfl (by native_decide) (by
        intro q hq
        simp at hq
        rcases hq with rfl | rfl | rfl <;> norm_num)
      (by native_decide) (by native_decide)
  have hatt64 : Attains 6 4 3 := attains_pad_recip_iter hatt53 1
  exact BBFractran_eq_of_computeFastPackedPruned_of_le_refined hcheck.1
    hcheck.2 (by norm_num) (by norm_num) (by norm_num) gridA_6_4 gridB_6_4
    hatt64

/-! ## `p = 7` -/

/-- `BBFractran 7 0 = 0`. -/
theorem BBFractran_seven_zero : BBFractran 7 0 = 0 :=
  BBFractran_eq_zero_of_length_zero 7

/-- `BBFractran 7 1 = 1`, attained by `[729/2]`. -/
theorem BBFractran_seven_one : BBFractran 7 1 = 1 := by
  have hatt : Attains 7 1 1 :=
    attains_explicit (prog := [(729 / 2 : ℚ)]) (t := 729) rfl (by native_decide)
      (by
        intro q hq
        simp at hq
        rw [hq]
        norm_num)
      (by native_decide) (by native_decide)
  exact le_antisymm BBFractran_length_one_le (le_BBFractran hatt)

/-- Grid (A) for `(7, 2)`. -/
lemma gridA_7_2 : ∀ p' < 7, BBFractran p' 2 ≤ ((6 : ℕ) : ℕ∞) := by
  intro p' hp'
  interval_cases p'
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact le_trans (BBFractran_self_le_one (by norm_num))
      (by exact_mod_cast (by omega : (1 : ℕ) ≤ 6))
  · exact BBFractran_le_of_eq_nat BBFractran_three_two (by norm_num)
  · exact BBFractran_le_of_eq_nat BBFractran_4_2 (by norm_num)
  · exact le_trans BBFractran_five_two_le
      (by exact_mod_cast (by omega : (4 : ℕ) ≤ 6))
  · exact le_trans BBFractran_six_two_le
      (by exact_mod_cast (by omega : (5 : ℕ) ≤ 6))

/-- `BBFractran 7 2 = 6`, by the pruned fast enumerator. -/
theorem BBFractran_7_2 : BBFractran 7 2 = 6 := by
  have hcheck : (computeFastPackedPruned 1000 7 2).val = 6 ∧
      (computeFastPackedPruned 1000 7 2).undecCount = 0 := by
    native_decide
  apply BBFractran_eq_of_computeFastPackedPruned_of_le hcheck.1 hcheck.2
    (by norm_num) (by norm_num) (by norm_num) gridA_7_2
    (gridB_f_lt_two (by norm_num))
  apply attains_explicit (prog := [(243 / 2 : ℚ), (1 / 3 : ℚ)]) (t := 1)
    rfl (by native_decide) ?_ (by native_decide) (by native_decide)
  intro q hq
  simp at hq
  rcases hq with rfl | rfl <;> norm_num

/-- Grid (A) for `(8, 4)` at bound `7` (auxiliary). -/
lemma gridA_8_4_aux : ∀ p' < 8, BBFractran p' 4 ≤ ((7 : ℕ) : ℕ∞) := by
  intro p' hp'
  interval_cases p'
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact le_trans (BBFractran_self_le_one (by norm_num))
      (by exact_mod_cast (by omega : (1 : ℕ) ≤ 7))
  · exact le_trans BBFractran_five_four_le
      (by exact_mod_cast (by omega : (3 : ℕ) ≤ 7))
  · exact le_trans BBFractran_six_four_le
      (by exact_mod_cast (by omega : (3 : ℕ) ≤ 7))
  · exact le_trans BBFractran_seven_four_le
      (by exact_mod_cast (by omega : (5 : ℕ) ≤ 7))

/-- Grid (B) for `(8, 4)` at bound `7` (auxiliary). -/
lemma gridB_8_4_aux : ∀ p' < 8, ∀ f' < 4, BBFractran p' f' ≤ ((7 : ℕ) : ℕ∞) := by
  intro p' hp' f' hf'
  interval_cases f'
  · exact BBFractran_length_zero_le
  · exact le_trans BBFractran_length_one_le
      (by exact_mod_cast (by omega : (1 : ℕ) ≤ 7))
  · interval_cases p'
    · exact BBFractran_le_of_lt_length (by omega)
    · exact BBFractran_le_of_lt_length (by omega)
    · exact le_trans (BBFractran_self_le_one (by norm_num))
        (by exact_mod_cast (by omega : (1 : ℕ) ≤ 7))
    · exact BBFractran_le_of_eq_nat BBFractran_three_two (by norm_num)
    · exact BBFractran_le_of_eq_nat BBFractran_4_2 (by norm_num)
    · exact le_trans BBFractran_five_two_le
        (by exact_mod_cast (by omega : (4 : ℕ) ≤ 7))
    · exact le_trans BBFractran_six_two_le
        (by exact_mod_cast (by omega : (5 : ℕ) ≤ 7))
    · exact BBFractran_le_of_eq_nat BBFractran_7_2 (by norm_num)
  · interval_cases p'
    · exact BBFractran_le_of_lt_length (by omega)
    · exact BBFractran_le_of_lt_length (by omega)
    · exact BBFractran_le_of_lt_length (by omega)
    · exact le_trans (BBFractran_self_le_one (by norm_num))
        (by exact_mod_cast (by omega : (1 : ℕ) ≤ 7))
    · exact BBFractran_le_of_eq_nat BBFractran_4_3 (by norm_num)
    · exact BBFractran_le_of_eq_nat BBFractran_5_3 (by norm_num)
    · exact le_trans BBFractran_six_three_le
        (by exact_mod_cast (by omega : (5 : ℕ) ≤ 7))
    · exact BBFractran_seven_three_le

/-- `BBFractran 8 4 ≤ 7` (the equality is in `C4.lean`). -/
lemma BBFractran_eight_four_le : BBFractran 8 4 ≤ ((7 : ℕ) : ℕ∞) := by
  have hcheck : (computeFastPackedPruned 1000 8 4).val = 7 ∧
      (computeFastPackedPruned 1000 8 4).undecCount = 0 := by
    native_decide
  refine le_trans (BBFractran_le_of_computeFastPackedPruned_max hcheck.2
    (by norm_num) (by norm_num) (by norm_num)) ?_
  rw [hcheck.1]
  apply max_le_iff.mpr
  refine ⟨le_refl _, max_le_iff.mpr ⟨?_, ?_⟩⟩
  · exact iSup_le fun p' => iSup_le fun hp' => gridA_8_4_aux p' hp'
  · exact iSup_le fun p' => iSup_le fun hp' =>
      iSup_le fun f' => iSup_le fun hf' => gridB_8_4_aux p' hp' f' hf'

/-- Grid (A) for `(6, 5)` at bound `5` (auxiliary). -/
lemma gridA_6_5_aux : ∀ p' < 6, BBFractran p' 5 ≤ ((5 : ℕ) : ℕ∞) := by
  intro p' hp'
  interval_cases p'
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact le_trans (BBFractran_self_le_one (by norm_num))
      (by exact_mod_cast (by omega : (1 : ℕ) ≤ 5))

/-- Grid (B') for `(6, 5)` at bound `5` (auxiliary). -/
lemma gridB_6_5_aux : ∀ p' < 6, BBFractran p' 4 ≤ ((5 : ℕ) : ℕ∞) := by
  intro p' hp'
  interval_cases p'
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact le_trans (BBFractran_self_le_one (by norm_num))
      (by exact_mod_cast (by omega : (1 : ℕ) ≤ 5))
  · exact le_trans BBFractran_five_four_le
      (by exact_mod_cast (by omega : (3 : ℕ) ≤ 5))

/-- `BBFractran 6 5 ≤ 5` (auxiliary bound). -/
lemma BBFractran_six_five_le : BBFractran 6 5 ≤ ((5 : ℕ) : ℕ∞) := by
  have hcheck : (computeFastPackedPruned 1000 6 5).val = 2 ∧
      (computeFastPackedPruned 1000 6 5).undecCount = 0 := by
    native_decide
  refine le_trans (BBFractran_le_of_computeFastPackedPruned_max_refined
    hcheck.2 (by norm_num) (by norm_num) (by norm_num)) ?_
  rw [hcheck.1]
  apply max_le_iff.mpr
  refine ⟨by exact_mod_cast (by norm_num : (2 : ℕ) ≤ 5), max_le_iff.mpr ⟨?_, ?_⟩⟩
  · exact iSup_le fun p' => iSup_le fun hp' => gridA_6_5_aux p' hp'
  · exact iSup_le fun p' => iSup_le fun hp' => gridB_6_5_aux p' hp'

/-- Grid (A) for `(7, 5)` at bound `5` (auxiliary). -/
lemma gridA_7_5_aux : ∀ p' < 7, BBFractran p' 5 ≤ ((5 : ℕ) : ℕ∞) := by
  intro p' hp'
  interval_cases p'
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact le_trans (BBFractran_self_le_one (by norm_num))
      (by exact_mod_cast (by omega : (1 : ℕ) ≤ 5))
  · exact BBFractran_six_five_le

/-- Grid (B') for `(7, 5)` at bound `5` (auxiliary). -/
lemma gridB_7_5_aux : ∀ p' < 7, BBFractran p' 4 ≤ ((5 : ℕ) : ℕ∞) := by
  intro p' hp'
  interval_cases p'
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact le_trans (BBFractran_self_le_one (by norm_num))
      (by exact_mod_cast (by omega : (1 : ℕ) ≤ 5))
  · exact le_trans BBFractran_five_four_le
      (by exact_mod_cast (by omega : (3 : ℕ) ≤ 5))
  · exact BBFractran_le_of_eq_nat BBFractran_6_4 (by norm_num)

/-- `BBFractran 7 5 ≤ 5` (auxiliary bound). -/
lemma BBFractran_seven_five_le : BBFractran 7 5 ≤ ((5 : ℕ) : ℕ∞) := by
  have hcheck : (computeFastPackedPruned 1000 7 5).val = 3 ∧
      (computeFastPackedPruned 1000 7 5).undecCount = 0 := by
    native_decide
  refine le_trans (BBFractran_le_of_computeFastPackedPruned_max_refined
    hcheck.2 (by norm_num) (by norm_num) (by norm_num)) ?_
  rw [hcheck.1]
  apply max_le_iff.mpr
  refine ⟨by exact_mod_cast (by norm_num : (3 : ℕ) ≤ 5), max_le_iff.mpr ⟨?_, ?_⟩⟩
  · exact iSup_le fun p' => iSup_le fun hp' => gridA_7_5_aux p' hp'
  · exact iSup_le fun p' => iSup_le fun hp' => gridB_7_5_aux p' hp'

/-- Grid (A) for `(7, 6)` at bound `5` (auxiliary). -/
lemma gridA_7_6_aux : ∀ p' < 7, BBFractran p' 6 ≤ ((5 : ℕ) : ℕ∞) := by
  intro p' hp'
  interval_cases p'
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact le_trans (BBFractran_self_le_one (by norm_num))
      (by exact_mod_cast (by omega : (1 : ℕ) ≤ 5))

/-- Grid (B') for `(7, 6)` at bound `5` (auxiliary). -/
lemma gridB_7_6_aux : ∀ p' < 7, BBFractran p' 5 ≤ ((5 : ℕ) : ℕ∞) := by
  intro p' hp'
  interval_cases p'
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact le_trans (BBFractran_self_le_one (by norm_num))
      (by exact_mod_cast (by omega : (1 : ℕ) ≤ 5))
  · exact BBFractran_six_five_le

/-- `BBFractran 7 6 ≤ 5` (auxiliary bound). -/
lemma BBFractran_seven_six_le : BBFractran 7 6 ≤ ((5 : ℕ) : ℕ∞) := by
  have hcheck : (computeFastPackedPruned 1000 7 6).val = 2 ∧
      (computeFastPackedPruned 1000 7 6).undecCount = 0 := by
    native_decide
  refine le_trans (BBFractran_le_of_computeFastPackedPruned_max_refined
    hcheck.2 (by norm_num) (by norm_num) (by norm_num)) ?_
  rw [hcheck.1]
  apply max_le_iff.mpr
  refine ⟨by exact_mod_cast (by norm_num : (2 : ℕ) ≤ 5), max_le_iff.mpr ⟨?_, ?_⟩⟩
  · exact iSup_le fun p' => iSup_le fun hp' => gridA_7_6_aux p' hp'
  · exact iSup_le fun p' => iSup_le fun hp' => gridB_7_6_aux p' hp'

/-- Grid (A) for `(8, 6)` at bound `5` (auxiliary). -/
lemma gridA_8_6_aux : ∀ p' < 8, BBFractran p' 6 ≤ ((5 : ℕ) : ℕ∞) := by
  intro p' hp'
  interval_cases p'
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact le_trans (BBFractran_self_le_one (by norm_num))
      (by exact_mod_cast (by omega : (1 : ℕ) ≤ 5))
  · exact BBFractran_seven_six_le

/-- Grid (B') for `(8, 6)` at bound `5` (auxiliary). -/
lemma gridB_8_6_aux : ∀ p' < 8, BBFractran p' 5 ≤ ((5 : ℕ) : ℕ∞) := by
  intro p' hp'
  interval_cases p'
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact le_trans (BBFractran_self_le_one (by norm_num))
      (by exact_mod_cast (by omega : (1 : ℕ) ≤ 5))
  · exact BBFractran_six_five_le
  · exact BBFractran_seven_five_le

/-- `BBFractran 8 6 ≤ 5` (auxiliary bound). -/
lemma BBFractran_eight_six_le : BBFractran 8 6 ≤ ((5 : ℕ) : ℕ∞) := by
  have hcheck : (computeFastPackedPruned 1000 8 6).val = 3 ∧
      (computeFastPackedPruned 1000 8 6).undecCount = 0 := by
    native_decide
  refine le_trans (BBFractran_le_of_computeFastPackedPruned_max_refined
    hcheck.2 (by norm_num) (by norm_num) (by norm_num)) ?_
  rw [hcheck.1]
  apply max_le_iff.mpr
  refine ⟨by exact_mod_cast (by norm_num : (3 : ℕ) ≤ 5), max_le_iff.mpr ⟨?_, ?_⟩⟩
  · exact iSup_le fun p' => iSup_le fun hp' => gridA_8_6_aux p' hp'
  · exact iSup_le fun p' => iSup_le fun hp' => gridB_8_6_aux p' hp'

/-- `BBFractran 5 2 = 4`, by the pruned fast enumerator (refined
corollary). -/
theorem BBFractran_5_2 : BBFractran 5 2 = 4 := by
  have hcheck : (computeFastPackedPruned 1000 5 2).val = 4 ∧
      (computeFastPackedPruned 1000 5 2).undecCount = 0 := by
    native_decide
  apply BBFractran_eq_of_computeFastPackedPruned_of_le_refined hcheck.1
    hcheck.2 (by norm_num) (by norm_num) (by norm_num) gridA_5_2_aux
    (fun p' _ => le_trans BBFractran_length_one_le
      (by exact_mod_cast (by norm_num : (1 : ℕ) ≤ 4)))
  apply attains_explicit (prog := [(27 / 2 : ℚ), (1 / 3 : ℚ)]) (t := 1)
    rfl (by native_decide) ?_ (by native_decide) (by native_decide)
  intro q hq
  simp at hq
  rcases hq with rfl | rfl <;> norm_num

/-- `BBFractran 6 3 = 5`, by the pruned fast enumerator (refined
corollary). -/
theorem BBFractran_6_3 : BBFractran 6 3 = 5 := by
  have hcheck : (computeFastPackedPruned 1000 6 3).val = 5 ∧
      (computeFastPackedPruned 1000 6 3).undecCount = 0 := by
    native_decide
  apply BBFractran_eq_of_computeFastPackedPruned_of_le_refined hcheck.1
    hcheck.2 (by norm_num) (by norm_num) (by norm_num) gridA_6_3_aux
    (fun p' hp' => gridB_6_3_aux p' hp' 2 (by norm_num))
  apply attains_explicit (prog := [(9 / 2 : ℚ), (5 / 3 : ℚ), (1 / 5 : ℚ)])
    (t := 1) rfl (by native_decide) ?_ (by native_decide) (by native_decide)
  intro q hq
  simp at hq
  rcases hq with rfl | rfl | rfl <;> norm_num

/-- `BBFractran 7 4 = 5`, by the pruned fast enumerator (refined
corollary); attained by padding the `(6, 3)` champion. -/
theorem BBFractran_7_4 : BBFractran 7 4 = 5 := by
  have hcheck : (computeFastPackedPruned 1000 7 4).val = 5 ∧
      (computeFastPackedPruned 1000 7 4).undecCount = 0 := by
    native_decide
  have hatt63 : Attains 6 3 5 :=
    attains_explicit (prog := [(9 / 2 : ℚ), (5 / 3 : ℚ), (1 / 5 : ℚ)])
      (t := 1) rfl (by native_decide) (by
        intro q hq
        simp at hq
        rcases hq with rfl | rfl | rfl <;> norm_num)
      (by native_decide) (by native_decide)
  have hatt74 : Attains 7 4 5 := attains_pad_recip_iter hatt63 1
  exact BBFractran_eq_of_computeFastPackedPruned_of_le_refined hcheck.1
    hcheck.2 (by norm_num) (by norm_num) (by norm_num) gridA_7_4_aux
    (fun p' hp' => gridB_7_4_aux p' hp' 3 (by norm_num)) hatt74

/-- Grid (A) for `(8, 5)`. -/
lemma gridA_8_5 : ∀ p' < 8, BBFractran p' 5 ≤ ((5 : ℕ) : ℕ∞) := by
  intro p' hp'
  interval_cases p'
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact le_trans (BBFractran_self_le_one (by norm_num))
      (by exact_mod_cast (by omega : (1 : ℕ) ≤ 5))
  · exact BBFractran_six_five_le
  · exact BBFractran_seven_five_le

/-- Grid (B') for `(8, 5)`: only length `4` occurs. -/
lemma gridB_8_5 : ∀ p' < 8, BBFractran p' 4 ≤ ((5 : ℕ) : ℕ∞) := by
  intro p' hp'
  interval_cases p'
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact le_trans (BBFractran_self_le_one (by norm_num))
      (by exact_mod_cast (by omega : (1 : ℕ) ≤ 5))
  · exact le_trans BBFractran_five_four_le
      (by exact_mod_cast (by omega : (3 : ℕ) ≤ 5))
  · exact BBFractran_le_of_eq_nat BBFractran_6_4 (by norm_num)
  · exact BBFractran_le_of_eq_nat BBFractran_7_4 (by norm_num)

/-- `BBFractran 8 5 = 5`, by the pruned fast enumerator (refined
corollary); attained by padding the `(6, 3)` champion. -/
theorem BBFractran_8_5 : BBFractran 8 5 = 5 := by
  have hcheck : (computeFastPackedPruned 1000 8 5).val = 5 ∧
      (computeFastPackedPruned 1000 8 5).undecCount = 0 := by
    native_decide
  have hatt63 : Attains 6 3 5 :=
    attains_explicit (prog := [(9 / 2 : ℚ), (5 / 3 : ℚ), (1 / 5 : ℚ)])
      (t := 1) rfl (by native_decide) (by
        intro q hq
        simp at hq
        rcases hq with rfl | rfl | rfl <;> norm_num)
      (by native_decide) (by native_decide)
  have hatt85 : Attains 8 5 5 := attains_pad_recip_iter hatt63 2
  exact BBFractran_eq_of_computeFastPackedPruned_of_le_refined hcheck.1
    hcheck.2 (by norm_num) (by norm_num) (by norm_num) gridA_8_5 gridB_8_5
    hatt85

/-- Grid (A) for `(9, 6)` (auxiliary form at bound `5`). -/
lemma gridA_9_6 : ∀ p' < 9, BBFractran p' 6 ≤ ((5 : ℕ) : ℕ∞) := by
  intro p' hp'
  interval_cases p'
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact le_trans (BBFractran_self_le_one (by norm_num))
      (by exact_mod_cast (by omega : (1 : ℕ) ≤ 5))
  · exact BBFractran_seven_six_le
  · exact BBFractran_eight_six_le

/-- Grid (B') for `(9, 6)` at bound `5`. -/
lemma gridB_9_6 : ∀ p' < 9, BBFractran p' 5 ≤ ((5 : ℕ) : ℕ∞) := by
  intro p' hp'
  interval_cases p'
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact le_trans (BBFractran_self_le_one (by norm_num))
      (by exact_mod_cast (by omega : (1 : ℕ) ≤ 5))
  · exact BBFractran_six_five_le
  · exact BBFractran_seven_five_le
  · exact BBFractran_le_of_eq_nat BBFractran_8_5 (by norm_num)

set_option maxHeartbeats 0 in
/-- `BBFractran 9 6 = 5`, by the pruned fast enumerator (refined
corollary; a ~1 minute `native_decide` check); attained by padding
the `(6, 3)` champion with three reciprocal fractions. -/
theorem BBFractran_9_6 : BBFractran 9 6 = 5 := by
  have hcheck : (computeFastPackedPruned 1000 9 6).val = 5 ∧
      (computeFastPackedPruned 1000 9 6).undecCount = 0 := by
    native_decide
  have hatt63 : Attains 6 3 5 :=
    attains_explicit (prog := [(9 / 2 : ℚ), (5 / 3 : ℚ), (1 / 5 : ℚ)])
      (t := 1) rfl (by native_decide) (by
        intro q hq
        simp at hq
        rcases hq with rfl | rfl | rfl <;> norm_num)
      (by native_decide) (by native_decide)
  have hatt96 : Attains 9 6 5 := attains_pad_recip_iter hatt63 3
  exact BBFractran_eq_of_computeFastPackedPruned_of_le_refined hcheck.1
    hcheck.2 (by norm_num) (by norm_num) (by norm_num) gridA_9_6 gridB_9_6
    hatt96

/-! ## `p = 8` -/

/-- `BBFractran 8 0 = 0`. -/
theorem BBFractran_eight_zero : BBFractran 8 0 = 0 :=
  BBFractran_eq_zero_of_length_zero 8

/-- `BBFractran 8 1 = 1`, attained by `[2187/2]`. -/
theorem BBFractran_eight_one : BBFractran 8 1 = 1 := by
  have hatt : Attains 8 1 1 :=
    attains_explicit (prog := [(2187 / 2 : ℚ)]) (t := 2187) rfl
      (by native_decide)
      (by
        intro q hq
        simp at hq
        rw [hq]
        norm_num)
      (by native_decide) (by native_decide)
  exact le_antisymm BBFractran_length_one_le (le_BBFractran hatt)

/-- Grid (A) for `(8, 2)`. -/
lemma gridA_8_2 : ∀ p' < 8, BBFractran p' 2 ≤ ((7 : ℕ) : ℕ∞) := by
  intro p' hp'
  interval_cases p'
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact le_trans (BBFractran_self_le_one (by norm_num))
      (by exact_mod_cast (by omega : (1 : ℕ) ≤ 7))
  · exact BBFractran_le_of_eq_nat BBFractran_three_two (by norm_num)
  · exact BBFractran_le_of_eq_nat BBFractran_4_2 (by norm_num)
  · exact le_trans BBFractran_five_two_le
      (by exact_mod_cast (by omega : (4 : ℕ) ≤ 7))
  · exact le_trans BBFractran_six_two_le
      (by exact_mod_cast (by omega : (5 : ℕ) ≤ 7))
  · exact BBFractran_le_of_eq_nat BBFractran_7_2 (by norm_num)

/-- `BBFractran 8 2 = 7`, by the pruned fast enumerator. -/
theorem BBFractran_8_2 : BBFractran 8 2 = 7 := by
  have hcheck : (computeFastPackedPruned 1000 8 2).val = 7 ∧
      (computeFastPackedPruned 1000 8 2).undecCount = 0 := by
    native_decide
  apply BBFractran_eq_of_computeFastPackedPruned_of_le hcheck.1 hcheck.2
    (by norm_num) (by norm_num) (by norm_num) gridA_8_2
    (gridB_f_lt_two (by norm_num))
  apply attains_explicit (prog := [(729 / 2 : ℚ), (1 / 3 : ℚ)]) (t := 1)
    rfl (by native_decide) ?_ (by native_decide) (by native_decide)
  intro q hq
  simp at hq
  rcases hq with rfl | rfl <;> norm_num

/-- Grid (A) for `(8, 3)`. -/
lemma gridA_8_3 : ∀ p' < 8, BBFractran p' 3 ≤ ((10 : ℕ) : ℕ∞) := by
  intro p' hp'
  interval_cases p'
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact le_trans (BBFractran_self_le_one (by norm_num))
      (by exact_mod_cast (by omega : (1 : ℕ) ≤ 10))
  · exact BBFractran_le_of_eq_nat BBFractran_4_3 (by norm_num)
  · exact BBFractran_le_of_eq_nat BBFractran_5_3 (by norm_num)
  · exact le_trans BBFractran_six_three_le
      (by exact_mod_cast (by omega : (5 : ℕ) ≤ 10))
  · exact le_trans BBFractran_seven_three_le
      (by exact_mod_cast (by omega : (7 : ℕ) ≤ 10))

/-- Grid (B) for `(8, 3)`. -/
lemma gridB_8_3 : ∀ p' < 8, ∀ f' < 3, BBFractran p' f' ≤ ((10 : ℕ) : ℕ∞) := by
  intro p' hp' f' hf'
  interval_cases f'
  · exact BBFractran_length_zero_le
  · exact le_trans BBFractran_length_one_le
      (by exact_mod_cast (by omega : (1 : ℕ) ≤ 10))
  · interval_cases p'
    · exact BBFractran_le_of_lt_length (by omega)
    · exact BBFractran_le_of_lt_length (by omega)
    · exact le_trans (BBFractran_self_le_one (by norm_num))
        (by exact_mod_cast (by omega : (1 : ℕ) ≤ 10))
    · exact BBFractran_le_of_eq_nat BBFractran_three_two (by norm_num)
    · exact BBFractran_le_of_eq_nat BBFractran_4_2 (by norm_num)
    · exact le_trans BBFractran_five_two_le
        (by exact_mod_cast (by omega : (4 : ℕ) ≤ 10))
    · exact le_trans BBFractran_six_two_le
        (by exact_mod_cast (by omega : (5 : ℕ) ≤ 10))
    · exact BBFractran_le_of_eq_nat BBFractran_7_2 (by norm_num)

/-- `BBFractran 8 3 = 10`, by the pruned fast enumerator. -/
theorem BBFractran_8_3 : BBFractran 8 3 = 10 := by
  have hcheck : (computeFastPackedPruned 1000 8 3).val = 10 ∧
      (computeFastPackedPruned 1000 8 3).undecCount = 0 := by
    native_decide
  apply BBFractran_eq_of_computeFastPackedPruned_of_le hcheck.1 hcheck.2
    (by norm_num) (by norm_num) (by norm_num) gridA_8_3 gridB_8_3
  apply attains_explicit (prog := [(1 / 3 : ℚ), (9 / 5 : ℚ), (125 / 2 : ℚ)])
    (t := 1) rfl (by native_decide) ?_ (by native_decide) (by native_decide)
  intro q hq
  simp at hq
  rcases hq with rfl | rfl | rfl <;> norm_num

/-! ## `p = 9` -/

/-- `BBFractran 9 0 = 0`. -/
theorem BBFractran_nine_zero : BBFractran 9 0 = 0 :=
  BBFractran_eq_zero_of_length_zero 9

/-- `BBFractran 9 1 = 1`, attained by `[6561/2]`. -/
theorem BBFractran_nine_one : BBFractran 9 1 = 1 := by
  have hatt : Attains 9 1 1 :=
    attains_explicit (prog := [(6561 / 2 : ℚ)]) (t := 6561) rfl
      (by native_decide)
      (by
        intro q hq
        simp at hq
        rw [hq]
        norm_num)
      (by native_decide) (by native_decide)
  exact le_antisymm BBFractran_length_one_le (le_BBFractran hatt)

/-- Grid (A) for `(9, 2)`. -/
lemma gridA_9_2 : ∀ p' < 9, BBFractran p' 2 ≤ ((8 : ℕ) : ℕ∞) := by
  intro p' hp'
  interval_cases p'
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact le_trans (BBFractran_self_le_one (by norm_num))
      (by exact_mod_cast (by omega : (1 : ℕ) ≤ 8))
  · exact BBFractran_le_of_eq_nat BBFractran_three_two (by norm_num)
  · exact BBFractran_le_of_eq_nat BBFractran_4_2 (by norm_num)
  · exact le_trans BBFractran_five_two_le
      (by exact_mod_cast (by omega : (4 : ℕ) ≤ 8))
  · exact le_trans BBFractran_six_two_le
      (by exact_mod_cast (by omega : (5 : ℕ) ≤ 8))
  · exact BBFractran_le_of_eq_nat BBFractran_7_2 (by norm_num)
  · exact BBFractran_le_of_eq_nat BBFractran_8_2 (by norm_num)

/-- `BBFractran 9 2 = 8`, by the pruned fast enumerator. -/
theorem BBFractran_9_2 : BBFractran 9 2 = 8 := by
  have hcheck : (computeFastPackedPruned 1000 9 2).val = 8 ∧
      (computeFastPackedPruned 1000 9 2).undecCount = 0 := by
    native_decide
  apply BBFractran_eq_of_computeFastPackedPruned_of_le hcheck.1 hcheck.2
    (by norm_num) (by norm_num) (by norm_num) gridA_9_2
    (gridB_f_lt_two (by norm_num))
  apply attains_explicit (prog := [(2187 / 2 : ℚ), (1 / 3 : ℚ)]) (t := 1)
    rfl (by native_decide) ?_ (by native_decide) (by native_decide)
  intro q hq
  simp at hq
  rcases hq with rfl | rfl <;> norm_num

/-- Grid (A) for `(9, 3)`. -/
lemma gridA_9_3 : ∀ p' < 9, BBFractran p' 3 ≤ ((13 : ℕ) : ℕ∞) := by
  intro p' hp'
  interval_cases p'
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact le_trans (BBFractran_self_le_one (by norm_num))
      (by exact_mod_cast (by omega : (1 : ℕ) ≤ 13))
  · exact BBFractran_le_of_eq_nat BBFractran_4_3 (by norm_num)
  · exact BBFractran_le_of_eq_nat BBFractran_5_3 (by norm_num)
  · exact le_trans BBFractran_six_three_le
      (by exact_mod_cast (by omega : (5 : ℕ) ≤ 13))
  · exact le_trans BBFractran_seven_three_le
      (by exact_mod_cast (by omega : (7 : ℕ) ≤ 13))
  · exact BBFractran_le_of_eq_nat BBFractran_8_3 (by norm_num)

/-- Grid (B) for `(9, 3)`. -/
lemma gridB_9_3 : ∀ p' < 9, ∀ f' < 3, BBFractran p' f' ≤ ((13 : ℕ) : ℕ∞) := by
  intro p' hp' f' hf'
  interval_cases f'
  · exact BBFractran_length_zero_le
  · exact le_trans BBFractran_length_one_le
      (by exact_mod_cast (by omega : (1 : ℕ) ≤ 13))
  · interval_cases p'
    · exact BBFractran_le_of_lt_length (by omega)
    · exact BBFractran_le_of_lt_length (by omega)
    · exact le_trans (BBFractran_self_le_one (by norm_num))
        (by exact_mod_cast (by omega : (1 : ℕ) ≤ 13))
    · exact BBFractran_le_of_eq_nat BBFractran_three_two (by norm_num)
    · exact BBFractran_le_of_eq_nat BBFractran_4_2 (by norm_num)
    · exact le_trans BBFractran_five_two_le
        (by exact_mod_cast (by omega : (4 : ℕ) ≤ 13))
    · exact le_trans BBFractran_six_two_le
        (by exact_mod_cast (by omega : (5 : ℕ) ≤ 13))
    · exact BBFractran_le_of_eq_nat BBFractran_7_2 (by norm_num)
    · exact BBFractran_le_of_eq_nat BBFractran_8_2 (by norm_num)

/-- `BBFractran 9 3 = 13`, by the pruned fast enumerator. -/
theorem BBFractran_9_3 : BBFractran 9 3 = 13 := by
  have hcheck : (computeFastPackedPruned 1000 9 3).val = 13 ∧
      (computeFastPackedPruned 1000 9 3).undecCount = 0 := by
    native_decide
  apply BBFractran_eq_of_computeFastPackedPruned_of_le hcheck.1 hcheck.2
    (by norm_num) (by norm_num) (by norm_num) gridA_9_3 gridB_9_3
  apply attains_explicit (prog := [(27 / 2 : ℚ), (125 / 3 : ℚ), (1 / 5 : ℚ)])
    (t := 1) rfl (by native_decide) ?_ (by native_decide) (by native_decide)
  intro q hq
  simp at hq
  rcases hq with rfl | rfl | rfl <;> norm_num

/-- Grid (A) for `(9, 4)`. -/
lemma gridA_9_4 : ∀ p' < 9, BBFractran p' 4 ≤ ((11 : ℕ) : ℕ∞) := by
  intro p' hp'
  interval_cases p'
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact le_trans (BBFractran_self_le_one (by norm_num))
      (by exact_mod_cast (by omega : (1 : ℕ) ≤ 11))
  · exact le_trans BBFractran_five_four_le
      (by exact_mod_cast (by omega : (3 : ℕ) ≤ 11))
  · exact BBFractran_le_of_eq_nat BBFractran_6_4 (by norm_num)
  · exact le_trans BBFractran_seven_four_le
      (by exact_mod_cast (by omega : (5 : ℕ) ≤ 11))
  · exact le_trans BBFractran_eight_four_le
      (by exact_mod_cast (by omega : (7 : ℕ) ≤ 11))

/-- Grid (B) for `(9, 4)`. -/
lemma gridB_9_4 : ∀ p' < 9, ∀ f' < 4, BBFractran p' f' ≤ ((11 : ℕ) : ℕ∞) := by
  intro p' hp' f' hf'
  interval_cases f'
  · exact BBFractran_length_zero_le
  · exact le_trans BBFractran_length_one_le
      (by exact_mod_cast (by omega : (1 : ℕ) ≤ 11))
  · interval_cases p'
    · exact BBFractran_le_of_lt_length (by omega)
    · exact BBFractran_le_of_lt_length (by omega)
    · exact le_trans (BBFractran_self_le_one (by norm_num))
        (by exact_mod_cast (by omega : (1 : ℕ) ≤ 11))
    · exact BBFractran_le_of_eq_nat BBFractran_three_two (by norm_num)
    · exact BBFractran_le_of_eq_nat BBFractran_4_2 (by norm_num)
    · exact le_trans BBFractran_five_two_le
        (by exact_mod_cast (by omega : (4 : ℕ) ≤ 11))
    · exact le_trans BBFractran_six_two_le
        (by exact_mod_cast (by omega : (5 : ℕ) ≤ 11))
    · exact BBFractran_le_of_eq_nat BBFractran_7_2 (by norm_num)
    · exact BBFractran_le_of_eq_nat BBFractran_8_2 (by norm_num)
  · interval_cases p'
    · exact BBFractran_le_of_lt_length (by omega)
    · exact BBFractran_le_of_lt_length (by omega)
    · exact BBFractran_le_of_lt_length (by omega)
    · exact le_trans (BBFractran_self_le_one (by norm_num))
        (by exact_mod_cast (by omega : (1 : ℕ) ≤ 11))
    · exact BBFractran_le_of_eq_nat BBFractran_4_3 (by norm_num)
    · exact BBFractran_le_of_eq_nat BBFractran_5_3 (by norm_num)
    · exact le_trans BBFractran_six_three_le
        (by exact_mod_cast (by omega : (5 : ℕ) ≤ 11))
    · exact le_trans BBFractran_seven_three_le
        (by exact_mod_cast (by omega : (7 : ℕ) ≤ 11))
    · exact BBFractran_le_of_eq_nat BBFractran_8_3 (by norm_num)

set_option maxHeartbeats 0 in
/-- `BBFractran 9 4 = 11`, by the pruned fast enumerator. -/
theorem BBFractran_9_4 : BBFractran 9 4 = 11 := by
  have hcheck : (computeFastPackedPruned 1000 9 4).val = 11 ∧
      (computeFastPackedPruned 1000 9 4).undecCount = 0 := by
    native_decide
  apply BBFractran_eq_of_computeFastPackedPruned_of_le hcheck.1 hcheck.2
    (by norm_num) (by norm_num) (by norm_num) gridA_9_4 gridB_9_4
  apply attains_explicit
    (prog := [(25 / 2 : ℚ), (7 / 3 : ℚ), (9 / 5 : ℚ), (1 / 7 : ℚ)])
    (t := 1) rfl (by native_decide) ?_ (by native_decide) (by native_decide)
  intro q hq
  simp at hq
  rcases hq with rfl | rfl | rfl | rfl <;> norm_num

/-! ## `p = 10` -/

/-- `BBFractran 10 0 = 0`. -/
theorem BBFractran_ten_zero : BBFractran 10 0 = 0 :=
  BBFractran_eq_zero_of_length_zero 10

/-- `BBFractran 10 1 = 1`, attained by `[19683/2]`. -/
theorem BBFractran_ten_one : BBFractran 10 1 = 1 := by
  have hatt : Attains 10 1 1 :=
    attains_explicit (prog := [(19683 / 2 : ℚ)]) (t := 19683) rfl
      (by native_decide)
      (by
        intro q hq
        simp at hq
        rw [hq]
        norm_num)
      (by native_decide) (by native_decide)
  exact le_antisymm BBFractran_length_one_le (le_BBFractran hatt)

/-- Grid (A) for `(10, 2)`. -/
lemma gridA_10_2 : ∀ p' < 10, BBFractran p' 2 ≤ ((9 : ℕ) : ℕ∞) := by
  intro p' hp'
  interval_cases p'
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact le_trans (BBFractran_self_le_one (by norm_num))
      (by exact_mod_cast (by omega : (1 : ℕ) ≤ 9))
  · exact BBFractran_le_of_eq_nat BBFractran_three_two (by norm_num)
  · exact BBFractran_le_of_eq_nat BBFractran_4_2 (by norm_num)
  · exact le_trans BBFractran_five_two_le
      (by exact_mod_cast (by omega : (4 : ℕ) ≤ 9))
  · exact le_trans BBFractran_six_two_le
      (by exact_mod_cast (by omega : (5 : ℕ) ≤ 9))
  · exact BBFractran_le_of_eq_nat BBFractran_7_2 (by norm_num)
  · exact BBFractran_le_of_eq_nat BBFractran_8_2 (by norm_num)
  · exact BBFractran_le_of_eq_nat BBFractran_9_2 (by norm_num)

/-- `BBFractran 10 2 = 9`, by the pruned fast enumerator. -/
theorem BBFractran_10_2 : BBFractran 10 2 = 9 := by
  have hcheck : (computeFastPackedPruned 1000 10 2).val = 9 ∧
      (computeFastPackedPruned 1000 10 2).undecCount = 0 := by
    native_decide
  apply BBFractran_eq_of_computeFastPackedPruned_of_le hcheck.1 hcheck.2
    (by norm_num) (by norm_num) (by norm_num) gridA_10_2
    (gridB_f_lt_two (by norm_num))
  apply attains_explicit (prog := [(6561 / 2 : ℚ), (1 / 3 : ℚ)]) (t := 1)
    rfl (by native_decide) ?_ (by native_decide) (by native_decide)
  intro q hq
  simp at hq
  rcases hq with rfl | rfl <;> norm_num

end Fractran
