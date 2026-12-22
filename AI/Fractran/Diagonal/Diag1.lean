import AI.Fractran.Bounded.Bounded
import AI.Fractran.Diagonal.Values
import Mathlib.Tactic

/-!
# Fractran busy beaver: offset `1` (`BBFractran (n + 1) n`)

All values: `BBFractran 1 0 = 0` and `BBFractran 2 1 = 1`, and
`BBFractran (n + 1) n = 2` for all `n ≥ 2` — constant from the
threshold index `2 * 1` on (`BBFractran_eq_at_threshold`, base value
`BBFractran 3 2 = 2` in `Diagonal/Values.lean`).
-/

namespace Fractran

/-! ## Values -/

/-- `BBFractran 1 0 = 0`: no fractions. -/
theorem BBFractran_one_zero : BBFractran 1 0 = 0 :=
  BBFractran_eq_zero_of_length_zero 1

/-- `BBFractran 2 1 = 1`: upper bound by `BBFractran_length_one_le`,
attained by `[3/2]`. -/
theorem BBFractran_two_one : BBFractran 2 1 = 1 := by
  have hatt : Attains 2 1 1 :=
    attains_explicit (prog := [(3 / 2 : ℚ)]) (t := 3) rfl (by native_decide)
      (by
        intro q hq
        simp at hq
        rw [hq]
        norm_num)
      (by native_decide) (by native_decide)
  exact le_antisymm BBFractran_length_one_le (le_BBFractran hatt)

/-- For `n ≥ 2`, `BBFractran (n + 1) n = 2`. -/
theorem BBFractran_add_one_eq_two {n : ℕ} (hn : 2 ≤ n) :
    BBFractran (n + 1) n = 2 := by
  have h32 : BBFractran (3 * 1) (2 * 1) = 2 := BBFractran_three_two
  have h := BBFractran_eq_at_threshold (c := 1) (by norm_num) hn
  rwa [h32] at h

end Fractran
