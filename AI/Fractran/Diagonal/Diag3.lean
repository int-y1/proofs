import AI.Fractran.Bounded.Bounded
import AI.Fractran.Diagonal.Values
import Mathlib.Tactic

/-!
# Fractran busy beaver: offset `3` constancy (`BBFractran (n + 3) n`)

All values: `BBFractran 3 0 = 0`, `BBFractran 4 1 = 1`, and
`BBFractran (n + 3) n = 5` for all `n ≥ 3` — constant from `n = 3` on:
the values at `n = 3, 4, 5` and the threshold base case `n = 6` are
computed in `Diagonal/Values.lean` (`BBFractran_6_3`, `BBFractran_7_4`,
`BBFractran_8_5`, `BBFractran_9_6`), and for `n ≥ 6` constancy from the
threshold index `2 * 3` (`BBFractran_eq_at_threshold`) applies.
-/

namespace Fractran

/-! ## Values -/

/-- `BBFractran 3 0 = 0`: no fractions. -/
theorem BBFractran_three_zero : BBFractran 3 0 = 0 :=
  BBFractran_eq_zero_of_length_zero 3

/-- `BBFractran 4 1 = 1`: upper bound by `BBFractran_length_one_le`,
attained by `[27/2]`. -/
theorem BBFractran_four_one : BBFractran 4 1 = 1 := by
  have hatt : Attains 4 1 1 :=
    attains_explicit (prog := [(27 / 2 : ℚ)]) (t := 27) rfl (by native_decide)
      (by
        intro q hq
        simp at hq
        rw [hq]
        norm_num)
      (by native_decide) (by native_decide)
  exact le_antisymm BBFractran_length_one_le (le_BBFractran hatt)

/-- For `n ≥ 3`, `BBFractran (n + 3) n = 5`. -/
theorem BBFractran_add_three_eq_five {n : ℕ} (hn : 3 ≤ n) :
    BBFractran (n + 3) n = 5 := by
  rcases (show n = 3 ∨ n = 4 ∨ n = 5 ∨ 6 ≤ n by omega) with
    rfl | rfl | rfl | hn6
  · exact BBFractran_6_3
  · exact BBFractran_7_4
  · exact BBFractran_8_5
  · have h := BBFractran_eq_at_threshold (c := 3) (by norm_num) hn6
    rwa [BBFractran_9_6] at h

end Fractran
