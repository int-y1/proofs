import AI.Fractran.Diagonal.Values
import Mathlib.Tactic

/-!
# Fractran busy beaver: slice `f = 1`

All values with one fraction: `BBFractran 0 1 = 0` (no attaining
programs, since `0 < 1`), and `BBFractran p 1 = 1` for every `p ≥ 1`
(upper bound by `BBFractran_length_one_le`; attained by `[3^(p-1)/2]`).
-/

namespace Fractran

lemma num_den_pow_three_half (k : ℕ) :
    ((3 ^ k : ℚ) / 2).den = 2 ∧ ((3 ^ k : ℚ) / 2).num.natAbs = 3 ^ k := by
  have hcop : Nat.Coprime (3 ^ k) 2 := (by norm_num : Nat.Coprime 3 2).pow_left k
  have heq : ((3 ^ k : ℚ) / 2) = (((3 ^ k : ℤ) : ℚ) / ((2 : ℤ) : ℚ)) := by
    push_cast
    ring
  refine ⟨?_, ?_⟩
  · rw [heq]
    have h := Rat.den_div_eq_of_coprime (a := (3 ^ k : ℤ)) (b := (2 : ℤ))
      (by norm_num) (by simpa using hcop)
    exact_mod_cast h
  · rw [heq]
    have h := Rat.num_div_eq_of_coprime (a := (3 ^ k : ℤ)) (b := (2 : ℤ))
      (by norm_num) (by simpa using hcop)
    rw [h]
    simp

/-- The one-fraction champion `[3^k/2]` attains `k+1` primes in
`1` step. -/
lemma attains_pow_three_half (k : ℕ) : Attains (k + 1) 1 1 := by
  obtain ⟨hden, hnum⟩ := num_den_pow_three_half k
  refine attains_explicit (prog := [(3 ^ k : ℚ) / 2]) (t := 3 ^ k) rfl ?_ ?_ ?_ ?_
  · simp [primesUsed, hden, hnum, omega_pow_prime Nat.prime_three,
      omega_prime Nat.prime_two]
  · intro q hq
    simp only [List.mem_singleton] at hq
    rw [hq]
    positivity
  · simp [run, step, hden, hnum]
  · have hodd : ¬ (2 ∣ 3 ^ k) := by
      intro hdvd
      cases k with
      | zero => norm_num at hdvd
      | succ k =>
        have h23 : (2 : ℕ) ∣ 3 := Nat.Prime.dvd_of_dvd_pow Nat.prime_two hdvd
        norm_num at h23
    simp [step, hden, hodd]

/-- For every `p`, `BBFractran p 1 = if p = 0 then 0 else 1`. -/
theorem BBFractran_p_one (p : ℕ) :
    BBFractran p 1 = if p = 0 then 0 else 1 := by
  by_cases hp : p = 0
  · subst hp
    rw [ite_eq_left rfl]
    exact le_antisymm (BBFractran_le_of_lt_length (by norm_num)) bot_le
  · rw [ite_eq_right hp]
    obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
    exact le_antisymm BBFractran_length_one_le
      (le_BBFractran (attains_pow_three_half k))

end Fractran
