import AI.Fractran.Diagonal.Values
import Mathlib.Tactic

/-!
# Fractran busy beaver: slice `f = 0`

All values with no fractions: `BBFractran p 0 = 0` for every `p`
(the empty program halts only in `0` steps).
-/

namespace Fractran

/-- For every `p`, `BBFractran p 0 = 0`. -/
theorem BBFractran_p_zero (p : ℕ) : BBFractran p 0 = 0 :=
  BBFractran_eq_zero_of_length_zero p

end Fractran
