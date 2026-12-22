import AI.Fractran.Bounded.Bounded
import AI.Fractran.Diagonal.Values
import Mathlib.Tactic

/-!
# Fractran busy beaver: offset `4` (`BBFractran (n + 4) n`)

The values `BBFractran 4 0 = 0`, `BBFractran 5 1 = 1`,
`BBFractran 6 2 = 5`, `BBFractran 7 3 = 7`, `BBFractran 8 4 = 7`,
`BBFractran 9 5 = 7` and `BBFractran 10 6 = 7`, all by computation
(pruned fast enumerator checks; `(9, 5)` and `(10, 6)` take several
minutes each).  No constancy theorem is included: certifying the
eventual value `7` at the threshold index `n ≥ 8` would require the
base cases `(11, 7)` and `(12, 8)`, whose checks are expected to
exceed ten minutes by extrapolation from `(10, 6)` (~9 minutes).
-/

namespace Fractran

/-! ## Values -/

/-- `BBFractran 4 0 = 0`: no fractions. -/
theorem BBFractran_four_zero : BBFractran 4 0 = 0 :=
  BBFractran_eq_zero_of_length_zero 4

/-- `BBFractran 5 1 = 1`: upper bound by `BBFractran_length_one_le`,
attained by `[81/2]`. -/
theorem BBFractran_five_one : BBFractran 5 1 = 1 := by
  have hatt : Attains 5 1 1 :=
    attains_explicit (prog := [(81 / 2 : ℚ)]) (t := 81) rfl (by native_decide)
      (by
        intro q hq
        simp at hq
        rw [hq]
        norm_num)
      (by native_decide) (by native_decide)
  exact le_antisymm BBFractran_length_one_le (le_BBFractran hatt)

/-- `BBFractran 6 2 = 5`, by the pruned fast enumerator (refined
corollary). -/
theorem BBFractran_6_2 : BBFractran 6 2 = 5 := by
  have hcheck : (computeFastPackedPruned 1000 6 2).val = 5 ∧
      (computeFastPackedPruned 1000 6 2).undecCount = 0 := by
    native_decide
  apply BBFractran_eq_of_computeFastPackedPruned_of_le_refined hcheck.1
    hcheck.2 (by norm_num) (by norm_num) (by norm_num) gridA_6_2_aux
    (fun p' _ => le_trans BBFractran_length_one_le
      (by exact_mod_cast (by norm_num : (1 : ℕ) ≤ 5)))
  apply attains_explicit (prog := [(81 / 2 : ℚ), (1 / 3 : ℚ)]) (t := 1)
    rfl (by native_decide) ?_ (by native_decide) (by native_decide)
  intro q hq
  simp at hq
  rcases hq with rfl | rfl <;> norm_num

/-- `BBFractran 7 3 = 7`, by the pruned fast enumerator (refined
corollary). -/
theorem BBFractran_7_3 : BBFractran 7 3 = 7 := by
  have hcheck : (computeFastPackedPruned 1000 7 3).val = 7 ∧
      (computeFastPackedPruned 1000 7 3).undecCount = 0 := by
    native_decide
  apply BBFractran_eq_of_computeFastPackedPruned_of_le_refined hcheck.1
    hcheck.2 (by norm_num) (by norm_num) (by norm_num) gridA_7_3_aux
    (fun p' hp' => gridB_7_3_aux p' hp' 2 (by norm_num))
  apply attains_explicit (prog := [(9 / 2 : ℚ), (25 / 3 : ℚ), (1 / 5 : ℚ)])
    (t := 1) rfl (by native_decide) ?_ (by native_decide) (by native_decide)
  intro q hq
  simp at hq
  rcases hq with rfl | rfl | rfl <;> norm_num

/-- `BBFractran 8 4 = 7`, by the pruned fast enumerator (refined
corollary); attained by padding the `(7, 3)` champion. -/
theorem BBFractran_8_4 : BBFractran 8 4 = 7 := by
  have hcheck : (computeFastPackedPruned 1000 8 4).val = 7 ∧
      (computeFastPackedPruned 1000 8 4).undecCount = 0 := by
    native_decide
  have hatt73 : Attains 7 3 7 :=
    attains_explicit (prog := [(9 / 2 : ℚ), (25 / 3 : ℚ), (1 / 5 : ℚ)])
      (t := 1) rfl (by native_decide) (by
        intro q hq
        simp at hq
        rcases hq with rfl | rfl | rfl <;> norm_num)
      (by native_decide) (by native_decide)
  have hatt84 : Attains 8 4 7 := attains_pad_recip_iter hatt73 1
  exact BBFractran_eq_of_computeFastPackedPruned_of_le_refined hcheck.1
    hcheck.2 (by norm_num) (by norm_num) (by norm_num) gridA_8_4_aux
    (fun p' hp' => gridB_8_4_aux p' hp' 3 (by norm_num)) hatt84

/-- Grid (A) for `(9, 5)`. -/
lemma gridA_9_5 : ∀ p' < 9, BBFractran p' 5 ≤ ((7 : ℕ) : ℕ∞) := by
  intro p' hp'
  interval_cases p'
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact le_trans (BBFractran_self_le_one (by norm_num))
      (by exact_mod_cast (by omega : (1 : ℕ) ≤ 7))
  · exact le_trans BBFractran_six_five_le
      (by exact_mod_cast (by omega : (5 : ℕ) ≤ 7))
  · exact le_trans BBFractran_seven_five_le
      (by exact_mod_cast (by omega : (5 : ℕ) ≤ 7))
  · exact BBFractran_le_of_eq_nat BBFractran_8_5 (by norm_num)

/-- Grid (B') for `(9, 5)`: only length `4` occurs. -/
lemma gridB_9_5 : ∀ p' < 9, BBFractran p' 4 ≤ ((7 : ℕ) : ℕ∞) := by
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
  · exact BBFractran_le_of_eq_nat BBFractran_6_4 (by norm_num)
  · exact le_trans BBFractran_seven_four_le
      (by exact_mod_cast (by omega : (5 : ℕ) ≤ 7))
  · exact BBFractran_le_of_eq_nat BBFractran_8_4 (by norm_num)

set_option maxHeartbeats 0 in
/-- `BBFractran 9 5 = 7`, by the pruned fold upper bound (refined max
theorem) and a padded champion. -/
theorem BBFractran_9_5 : BBFractran 9 5 = 7 := by
  have hcheck : (computeFastPackedPruned 1000 9 5).val ≤ 7 ∧
      (computeFastPackedPruned 1000 9 5).undecCount = 0 := by
    native_decide
  have hatt73 : Attains 7 3 7 :=
    attains_explicit (prog := [(9 / 2 : ℚ), (25 / 3 : ℚ), (1 / 5 : ℚ)])
      (t := 1) rfl (by native_decide) (by
        intro q hq
        simp at hq
        rcases hq with rfl | rfl | rfl <;> norm_num)
      (by native_decide) (by native_decide)
  have hatt95 : Attains 9 5 7 := attains_pad_recip_iter hatt73 2
  apply le_antisymm
  · refine le_trans (BBFractran_le_of_computeFastPackedPruned_max_refined
      hcheck.2 (by norm_num) (by norm_num) (by norm_num)) ?_
    apply max_le_iff.mpr
    refine ⟨by exact_mod_cast hcheck.1, max_le_iff.mpr ⟨?_, ?_⟩⟩
    · exact iSup_le fun p' => iSup_le fun hp' => gridA_9_5 p' hp'
    · exact iSup_le fun p' => iSup_le fun hp' => gridB_9_5 p' hp'
  · exact le_BBFractran hatt95

/-- Grid (A) for `(10, 6)`. -/
lemma gridA_10_6 : ∀ p' < 10, BBFractran p' 6 ≤ ((7 : ℕ) : ℕ∞) := by
  intro p' hp'
  interval_cases p'
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact le_trans (BBFractran_self_le_one (by norm_num))
      (by exact_mod_cast (by omega : (1 : ℕ) ≤ 7))
  · exact le_trans BBFractran_seven_six_le
      (by exact_mod_cast (by omega : (5 : ℕ) ≤ 7))
  · exact le_trans BBFractran_eight_six_le
      (by exact_mod_cast (by omega : (5 : ℕ) ≤ 7))
  · exact BBFractran_le_of_eq_nat BBFractran_9_6 (by norm_num)

/-- Grid (B') for `(10, 6)`: only length `5` occurs. -/
lemma gridB_10_6 : ∀ p' < 10, BBFractran p' 5 ≤ ((7 : ℕ) : ℕ∞) := by
  intro p' hp'
  interval_cases p'
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact BBFractran_le_of_lt_length (by omega)
  · exact le_trans (BBFractran_self_le_one (by norm_num))
      (by exact_mod_cast (by omega : (1 : ℕ) ≤ 7))
  · exact le_trans BBFractran_six_five_le
      (by exact_mod_cast (by omega : (5 : ℕ) ≤ 7))
  · exact le_trans BBFractran_seven_five_le
      (by exact_mod_cast (by omega : (5 : ℕ) ≤ 7))
  · exact BBFractran_le_of_eq_nat BBFractran_8_5 (by norm_num)
  · exact BBFractran_le_of_eq_nat BBFractran_9_5 (by norm_num)

set_option maxHeartbeats 0 in
/-- `BBFractran 10 6 = 7`, by the pruned fold upper bound (refined max
theorem, a ~9 minute `native_decide` check) and a padded champion. -/
theorem BBFractran_10_6 : BBFractran 10 6 = 7 := by
  have hcheck : (computeFastPackedPruned 1000 10 6).val ≤ 7 ∧
      (computeFastPackedPruned 1000 10 6).undecCount = 0 := by
    native_decide
  have hatt73 : Attains 7 3 7 :=
    attains_explicit (prog := [(9 / 2 : ℚ), (25 / 3 : ℚ), (1 / 5 : ℚ)])
      (t := 1) rfl (by native_decide) (by
        intro q hq
        simp at hq
        rcases hq with rfl | rfl | rfl <;> norm_num)
      (by native_decide) (by native_decide)
  have hatt106 : Attains 10 6 7 := attains_pad_recip_iter hatt73 3
  apply le_antisymm
  · refine le_trans (BBFractran_le_of_computeFastPackedPruned_max_refined
      hcheck.2 (by norm_num) (by norm_num) (by norm_num)) ?_
    apply max_le_iff.mpr
    refine ⟨by exact_mod_cast hcheck.1, max_le_iff.mpr ⟨?_, ?_⟩⟩
    · exact iSup_le fun p' => iSup_le fun hp' => gridA_10_6 p' hp'
    · exact iSup_le fun p' => iSup_le fun hp' => gridB_10_6 p' hp'
  · exact le_BBFractran hatt106

end Fractran
