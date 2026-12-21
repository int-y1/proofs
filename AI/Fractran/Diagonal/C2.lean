import AI.Fractran.Bounded.Bounded
import AI.Fractran.Diagonal.Values
import Mathlib.Tactic

/-!
# Fractran busy beaver: offset `2` constancy (`BBFractran (n + 2) n`)

`BBFractran (n + 2) n` is constant (`= 3`) for `n ≥ 2`: the values at
`n = 2, 3` are `BBFractran_4_2` and `BBFractran_5_3` in
`Diagonal/Values.lean`, and for `n ≥ 4` constancy from the threshold
index `2 * 2` (`BBFractran_eq_at_threshold`) applies with base value
`BBFractran_6_4`, also in `Values.lean`.
-/

namespace Fractran

/-! ## Values -/

/-- `BBFractran 2 0 = 0`: no fractions. -/
theorem BBFractran_two_zero : BBFractran 2 0 = 0 :=
  BBFractran_eq_zero_of_length_zero 2

/-- `BBFractran 3 1 = 1`: upper bound by `BBFractran_length_one_le`,
attained by `[9/2]`. -/
theorem BBFractran_three_one : BBFractran 3 1 = 1 := by
  have hatt : Attains 3 1 1 :=
    attains_explicit (prog := [(9 / 2 : ℚ)]) (t := 9) rfl (by native_decide)
      (by
        intro q hq
        simp at hq
        rw [hq]
        norm_num)
      (by native_decide) (by native_decide)
  exact le_antisymm BBFractran_length_one_le (le_BBFractran hatt)

/-- For `n ≥ 2`, `BBFractran (n + 2) n = 3`. -/
theorem BBFractran_add_two_eq_three {n : ℕ} (hn : 2 ≤ n) :
    BBFractran (n + 2) n = 3 := by
  rcases (show n = 2 ∨ n = 3 ∨ 4 ≤ n by omega) with rfl | rfl | hn4
  · exact BBFractran_4_2
  · exact BBFractran_5_3
  · have h := BBFractran_eq_at_threshold (c := 2) (by norm_num) hn4
    rwa [BBFractran_6_4] at h

end Fractran
