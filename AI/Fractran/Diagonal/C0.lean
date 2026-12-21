import AI.Fractran.Bounded.Bounded
import AI.Fractran.Diagonal.Values
import Mathlib.Tactic

/-!
# Fractran busy beaver: offset `0` (`BBFractran n n`)

All values: `BBFractran 0 0 = 0`, and `BBFractran n n = 1` for all
`n ≥ 1` — constant from `n = 1` on (upper bound by
`haltsIn_le_one_c0`, attained by `n` copies of `1/2` via `attains_c0`).
-/

namespace Fractran

/-! ## Values -/

/-- `BBFractran 0 0 = 0`. -/
theorem BBFractran_zero_zero : BBFractran 0 0 = 0 :=
  BBFractran_eq_zero_of_length_zero 0

/-- For `n ≥ 1`, `BBFractran n n = 1`. -/
theorem BBFractran_self_eq_one {n : ℕ} (hn : 1 ≤ n) :
    BBFractran n n = 1 := by
  apply le_antisymm
  · apply BBFractran_le
    intro k hk
    obtain ⟨prog, hlen, hp, hpos, hhalt⟩ := hk
    have hp' : primesUsed prog = prog.length := by rw [hp, hlen]
    exact_mod_cast haltsIn_le_one_c0 hpos hp' hhalt
  · exact le_BBFractran (attains_c0 hn)

/-- `BBFractran 1 1 = 1`, as a special case of `BBFractran_self_eq_one`. -/
theorem BBFractran_one_one : BBFractran 1 1 = 1 :=
  BBFractran_self_eq_one (by norm_num)

end Fractran
