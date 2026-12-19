import AI.Fractran.Basic
import AI.Fractran.Lemmas
import Mathlib.Tactic

/-!
# Small values of `BBFractran`

This file proves the first nontrivial table entry: programs with
3 primes used and 2 fractions have maximum runtime 2, attained by
`[3/2, 1/3]`.
-/

namespace Fractran

/-- The program `[3/2, 1/3]` halts in 2 steps: `2 → 3 → 1`. -/
lemma haltsIn_example : HaltsIn [(3 / 2 : ℚ), (1 / 3 : ℚ)] 2 := by
  refine ⟨1, ?_, ?_⟩
  · show run _ 2 2 = some 1
    rw [run_two, step_pair_of_dvd_left (s := 2) (by norm_num)]
    norm_num [step_pair_of_dvd_right (show ¬(3 / 2 : ℚ).den ∣ 3 by norm_num)
      (show (1 / 3 : ℚ).den ∣ 3 by norm_num)]
  · rw [step_pair_none (by norm_num) (by norm_num)]

lemma attains_3_2_two : Attains 3 2 2 := by
  refine ⟨[(3 / 2 : ℚ), (1 / 3 : ℚ)], rfl, ?_, ?_, haltsIn_example⟩
  · have h2 : omega 2 = 1 := omega_prime (by norm_num)
    have h3 : omega 3 = 1 := omega_prime (by norm_num)
    norm_num [primesUsed, h2, h3, omega_one]
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl <;> norm_num

/-- Any halting program `[q1, q2]` with 3 primes used halts in at most
2 steps. The proof splits on how the 3 prime factors are distributed
between the numerators and denominators of the two fractions. -/
lemma haltsIn_le_two {q1 q2 : ℚ} (hpos1 : 0 < q1) (hpos2 : 0 < q2)
    (hp : omega q1.num.natAbs + omega q1.den + (omega q2.num.natAbs + omega q2.den) = 3)
    {n : ℕ} (hhalt : HaltsIn [q1, q2] n) : n ≤ 2 := by
  set α1 := omega q1.num.natAbs with hα1def
  set β1 := omega q1.den with hβ1def
  set α2 := omega q2.num.natAbs with hα2def
  set β2 := omega q2.den with hβ2def
  have ha1pos : 0 < q1.num.natAbs :=
    Int.natAbs_pos.mpr (Rat.num_pos.mpr hpos1).ne'
  have ha2pos : 0 < q2.num.natAbs :=
    Int.natAbs_pos.mpr (Rat.num_pos.mpr hpos2).ne'
  have hb1pos : 0 < q1.den := q1.den_pos
  have hb2pos : 0 < q2.den := q2.den_pos
  -- No denominator can be 1, else that (integer) fraction applies everywhere.
  have hβ1ge : 1 ≤ β1 := by
    by_contra hlt
    have h0 : β1 = 0 := by omega
    have hb1eq : q1.den = 1 := (omega_eq_zero hb1pos.ne').mp (by rw [← hβ1def]; exact h0)
    exact not_haltsIn_of_den_eq_one (by simp) hb1eq n hhalt
  have hβ2ge : 1 ≤ β2 := by
    by_contra hlt
    have h0 : β2 = 0 := by omega
    have hb2eq : q2.den = 1 := (omega_eq_zero hb2pos.ne').mp (by rw [← hβ2def]; exact h0)
    exact not_haltsIn_of_den_eq_one (by simp) hb2eq n hhalt
  have hb1ne1 : q1.den ≠ 1 := by
    intro hb
    have h0 : β1 = 0 := by rw [hβ1def, hb]; exact omega_one
    omega
  have hb2ne1 : q2.den ≠ 1 := by
    intro hb
    have h0 : β2 = 0 := by rw [hβ2def, hb]; exact omega_one
    omega
  -- Helper: from a halting time `k ≤ 2` for this program, conclude `n ≤ 2`.
  have finish : ∀ k : ℕ, k ≤ 2 → HaltsIn [q1, q2] k → n ≤ 2 := by
    intro k hk hH
    have hnk : n = k := haltsIn_unique hhalt hH
    omega
  by_cases hαsum : α1 + α2 = 0
  · -- Both fractions are of the form `1 / den`: the state only decreases,
    -- and the first step (if any) already reaches 1.
    have hα1z : α1 = 0 := by omega
    have hα2z : α2 = 0 := by omega
    have ha1eq : q1.num.natAbs = 1 :=
      (omega_eq_zero ha1pos.ne').mp (by rw [← hα1def]; exact hα1z)
    have ha2eq : q2.num.natAbs = 1 :=
      (omega_eq_zero ha2pos.ne').mp (by rw [← hα2def]; exact hα2z)
    have hstate1 : ∀ b : ℕ, b ∣ 2 → b ≠ 1 → 2 * (1 : ℕ) / b = 1 := by
      intro b hb hb1
      rcases (Nat.dvd_prime Nat.prime_two).mp hb with h | h
      · exact absurd h hb1
      · rw [h]
    by_cases h1 : q1.den ∣ 2
    · have step1 : step [q1, q2] 2 = some 1 := by
        rw [step_pair_of_dvd_left h1, ha1eq, hstate1 q1.den h1 hb1ne1]
      have stepnone : step [q1, q2] 1 = none :=
        step_pair_none (fun h => hb1ne1 (Nat.dvd_one.mp h)) (fun h => hb2ne1 (Nat.dvd_one.mp h))
      exact finish 1 (by norm_num) ⟨1, by rw [run_one, step1], stepnone⟩
    · by_cases h2 : q2.den ∣ 2
      · have step1 : step [q1, q2] 2 = some 1 := by
          rw [step_pair_of_dvd_right h1 h2, ha2eq, hstate1 q2.den h2 hb2ne1]
        have stepnone : step [q1, q2] 1 = none :=
          step_pair_none (fun h => hb1ne1 (Nat.dvd_one.mp h)) (fun h => hb2ne1 (Nat.dvd_one.mp h))
        exact finish 1 (by norm_num) ⟨1, by rw [run_one, step1], stepnone⟩
      · have stepnone : step [q1, q2] 2 = none := step_pair_none h1 h2
        exact finish 0 (by norm_num) ⟨2, rfl, stepnone⟩
  · -- One numerator is prime, the other fraction is a reciprocal, and
    -- both denominators are prime.
    have hαsum1 : α1 + α2 = 1 := by omega
    have hβ1eq : β1 = 1 := by omega
    have hβ2eq : β2 = 1 := by omega
    have hb1prime : q1.den.Prime :=
      prime_of_omega_eq_one (by rw [← hβ1def]; exact hβ1eq)
    have hb2prime : q2.den.Prime :=
      prime_of_omega_eq_one (by rw [← hβ2def]; exact hβ2eq)
    have hnotdvd1_1 : ¬q1.den ∣ 1 := fun h => hb1prime.ne_one (Nat.dvd_one.mp h)
    have hnotdvd2_1 : ¬q2.den ∣ 1 := fun h => hb2prime.ne_one (Nat.dvd_one.mp h)
    by_cases hα1 : α1 = 1
    · -- Case `q1 = ℓ / b1`, `q2 = 1 / b2` with `ℓ, b1, b2` prime.
      have hα2z : α2 = 0 := by omega
      have ha1prime : q1.num.natAbs.Prime :=
        prime_of_omega_eq_one (by rw [← hα1def]; exact hα1)
      have ha2eq : q2.num.natAbs = 1 :=
        (omega_eq_zero ha2pos.ne').mp (by rw [← hα2def]; exact hα2z)
      have ha1neb1 : q1.num.natAbs ≠ q1.den := by
        intro heq
        have hcop := q1.reduced
        rw [heq] at hcop
        have hgcd : Nat.gcd q1.den q1.den = 1 := hcop
        rw [Nat.gcd_self] at hgcd
        exact hb1prime.ne_one hgcd
      by_cases hb1 : q1.den = 2
      · have ha1ne2 : q1.num.natAbs ≠ 2 := fun h => ha1neb1 (by rw [h, hb1])
        have hnot1 : ¬q1.den ∣ q1.num.natAbs := by
          rw [hb1]
          intro hdvd
          exact ha1ne2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two ha1prime).mp hdvd).symm
        have step1 : step [q1, q2] 2 = some q1.num.natAbs := by
          rw [step_pair_of_dvd_left (by rw [hb1]), hb1]
          congr 1
          exact Nat.mul_div_cancel_left _ (by norm_num)
        by_cases hb2 : q2.den = q1.num.natAbs
        · have step2 : step [q1, q2] q1.num.natAbs = some 1 := by
            rw [step_pair_of_dvd_right hnot1 (by rw [hb2]), ha2eq, hb2]
            congr 1
            exact Nat.mul_div_cancel_left _ ha1pos
          have hnot2_1 : ¬q2.den ∣ 1 := by
            rw [hb2]
            exact fun h => ha1prime.ne_one (Nat.dvd_one.mp h)
          have stepnone : step [q1, q2] 1 = none :=
            step_pair_none (by rw [hb1]; norm_num) hnot2_1
          exact finish 2 (by norm_num) ⟨1, by rw [run_two, step1, Option.bind_some, step2], stepnone⟩
        · have hnot2 : ¬q2.den ∣ q1.num.natAbs := by
            intro hdvd
            exact hb2 ((Nat.prime_dvd_prime_iff_eq hb2prime ha1prime).mp hdvd)
          have stepnone : step [q1, q2] q1.num.natAbs = none := step_pair_none hnot1 hnot2
          exact finish 1 (by norm_num) ⟨q1.num.natAbs, by rw [run_one, step1], stepnone⟩
      · have hnot1 : ¬q1.den ∣ 2 := by
          intro hdvd
          exact hb1 ((Nat.prime_dvd_prime_iff_eq hb1prime Nat.prime_two).mp hdvd)
        by_cases hb2 : q2.den = 2
        · have step1 : step [q1, q2] 2 = some 1 := by
            rw [step_pair_of_dvd_right hnot1 (by rw [hb2]), ha2eq, hb2]
          have stepnone : step [q1, q2] 1 = none :=
            step_pair_none hnotdvd1_1 (by rw [hb2]; norm_num)
          exact finish 1 (by norm_num) ⟨1, by rw [run_one, step1], stepnone⟩
        · have hnot2 : ¬q2.den ∣ 2 := by
            intro hdvd
            exact hb2 ((Nat.prime_dvd_prime_iff_eq hb2prime Nat.prime_two).mp hdvd)
          have stepnone : step [q1, q2] 2 = none := step_pair_none hnot1 hnot2
          exact finish 0 (by norm_num) ⟨2, rfl, stepnone⟩
    · -- Case `q1 = 1 / b1`, `q2 = ℓ / b2` with `ℓ, b1, b2` prime.
      have hα1z : α1 = 0 := by omega
      have hα2eq : α2 = 1 := by omega
      have ha2prime : q2.num.natAbs.Prime :=
        prime_of_omega_eq_one (by rw [← hα2def]; exact hα2eq)
      have ha1eq : q1.num.natAbs = 1 :=
        (omega_eq_zero ha1pos.ne').mp (by rw [← hα1def]; exact hα1z)
      have ha2neb2 : q2.num.natAbs ≠ q2.den := by
        intro heq
        have hcop := q2.reduced
        rw [heq] at hcop
        have hgcd : Nat.gcd q2.den q2.den = 1 := hcop
        rw [Nat.gcd_self] at hgcd
        exact hb2prime.ne_one hgcd
      by_cases hb1 : q1.den = 2
      · have step1 : step [q1, q2] 2 = some 1 := by
          rw [step_pair_of_dvd_left (by rw [hb1]), ha1eq, hb1]
        have stepnone : step [q1, q2] 1 = none :=
          step_pair_none (by rw [hb1]; norm_num) hnotdvd2_1
        exact finish 1 (by norm_num) ⟨1, by rw [run_one, step1], stepnone⟩
      · have hnot1 : ¬q1.den ∣ 2 := by
          intro hdvd
          exact hb1 ((Nat.prime_dvd_prime_iff_eq hb1prime Nat.prime_two).mp hdvd)
        by_cases hb2 : q2.den = 2
        · have ha2ne2 : q2.num.natAbs ≠ 2 := fun h => ha2neb2 (by rw [h, hb2])
          have step1 : step [q1, q2] 2 = some q2.num.natAbs := by
            rw [step_pair_of_dvd_right hnot1 (by rw [hb2]), hb2]
            congr 1
            exact Nat.mul_div_cancel_left _ (by norm_num)
          by_cases hb1a : q1.den = q2.num.natAbs
          · have step2 : step [q1, q2] q2.num.natAbs = some 1 := by
              rw [step_pair_of_dvd_left (by rw [hb1a]), ha1eq, hb1a]
              congr 1
              exact Nat.mul_div_cancel_left _ ha2pos
            have stepnone : step [q1, q2] 1 = none :=
              step_pair_none hnotdvd1_1 (by rw [hb2]; norm_num)
            exact finish 2 (by norm_num) ⟨1, by rw [run_two, step1, Option.bind_some, step2], stepnone⟩
          · have hnot1' : ¬q1.den ∣ q2.num.natAbs := by
              intro hdvd
              exact hb1a ((Nat.prime_dvd_prime_iff_eq hb1prime ha2prime).mp hdvd)
            have hnot2' : ¬q2.den ∣ q2.num.natAbs := by
              rw [hb2]
              intro hdvd
              exact ha2ne2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two ha2prime).mp hdvd).symm
            have stepnone : step [q1, q2] q2.num.natAbs = none :=
              step_pair_none hnot1' hnot2'
            exact finish 1 (by norm_num) ⟨q2.num.natAbs, by rw [run_one, step1], stepnone⟩
        · have hnot2 : ¬q2.den ∣ 2 := by
            intro hdvd
            exact hb2 ((Nat.prime_dvd_prime_iff_eq hb2prime Nat.prime_two).mp hdvd)
          have stepnone : step [q1, q2] 2 = none := step_pair_none hnot1 hnot2
          exact finish 0 (by norm_num) ⟨2, rfl, stepnone⟩

/-- The table entry with 3 primes used and 2 fractions has maximum
runtime 2 (attained by `[3/2, 1/3]`). -/
theorem BBFractran_3_2 : BBFractran 3 2 = 2 := by
  apply le_antisymm
  · apply BBFractran_le
    intro n hn
    obtain ⟨prog, hlen, hp, hpos, hhalt⟩ := hn
    obtain ⟨q1, q2, rfl⟩ := List.length_eq_two.mp hlen
    have hp' : omega q1.num.natAbs + omega q1.den +
        (omega q2.num.natAbs + omega q2.den) = 3 := by
      simpa [primesUsed] using hp
    exact haltsIn_le_two (hpos q1 (by simp)) (hpos q2 (by simp)) hp' hhalt
  · exact le_BBFractran attains_3_2_two

end Fractran
