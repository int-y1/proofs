import AI.Fractran.Diagonal.F1
import AI.Fractran.Diagonal.Values

/-!
# Fractran busy beaver: slice `f = 2`

Values with two fractions.  Proved here:
- the lower-bound family `BBFractran p 2 ≥ p - 1` for all `p ≥ 2`,
  attained by `[3^(p-2)/2, 1/3]`;
- the matching upper bound for all `p ≥ 2`, hence
  `BBFractran p 2 = p - 1` for all `p` (both sides are `0` for
  `p ≤ 1`; in particular the values for `p ≤ 10`).  The upper
  bound for `p ≥ 2` is by
  strong induction on `p`: an incomplete program is reduced by prime
  deletion (`haltsIn_le_of_not_complete`) to a smaller entry, and for a
  complete length-`2` program the `2`-adic and deficient-prime accounts
  (by the position of the denominator-`2` row) bound the run directly.
-/

namespace Fractran

/-- Repeatedly applying a fraction with denominator `3` and numerator
`1` (when it is the first applicable fraction, the preceding fraction
having denominator `2`) divides powers of `3` down to `1`. -/
lemma run_one_third_pow : ∀ (k : ℕ) (q1 : ℚ), q1.den = 2 →
    run [q1, (1 : ℚ) / 3] k (3 ^ k) = some 1 := by
  intro k
  induction k with
  | zero =>
    intro q1 _
    rfl
  | succ k ih =>
    intro q1 hq1
    have hodd : ¬ (2 ∣ 3 ^ (k + 1)) := by
      intro hdvd
      have h23 : (2 : ℕ) ∣ 3 := Nat.Prime.dvd_of_dvd_pow Nat.prime_two hdvd
      norm_num at h23
    have hstep : step [q1, (1 : ℚ) / 3] (3 ^ (k + 1)) = some (3 ^ k) := by
      have h13den : ((1 : ℚ) / 3).den = 3 := by norm_num
      have h13num : ((1 : ℚ) / 3).num.natAbs = 1 := by norm_num
      have h1 : decide (q1.den ∣ 3 ^ (k + 1)) = false := by
        simp [hq1, hodd]
      have h2 : decide (((1 : ℚ) / 3).den ∣ 3 ^ (k + 1)) = true := by
        rw [h13den]
        exact decide_eq_true (dvd_pow_self 3 (Nat.succ_ne_zero k))
      have hfind : [q1, (1 : ℚ) / 3].find?
          (fun q => decide (q.den ∣ 3 ^ (k + 1))) = some ((1 : ℚ) / 3) := by
        simp [h1]
      simp only [step, hfind, h13den, h13num, Option.map_some]
      congr 1
      rw [pow_succ]
      omega
    simp only [run, hstep, Option.bind_some]
    exact ih q1 hq1

/-- The two-fraction champion `[3^k/2, 1/3]` attains `k+2` primes in
`k+1` steps. -/
lemma attains_two_champ (k : ℕ) : Attains (k + 2) 2 (k + 1) := by
  obtain ⟨hden, hnum⟩ := num_den_pow_three_half k
  have h13den : ((1 : ℚ) / 3).den = 3 := by norm_num
  have h13num : ((1 : ℚ) / 3).num.natAbs = 1 := by norm_num
  refine attains_explicit (prog := [(3 ^ k : ℚ) / 2, (1 : ℚ) / 3])
    (t := 1) rfl ?_ ?_ ?_ ?_
  · have hsign : (Int.sign (3 : ℤ)).natAbs = 1 := by decide
    simp [primesUsed, hden, hnum, hsign,
      omega_pow_prime Nat.prime_three, omega_prime Nat.prime_two,
      omega_prime Nat.prime_three, omega_one]
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> positivity
  · have hs1 : step [(3 ^ k : ℚ) / 2, (1 : ℚ) / 3] 2 = some (3 ^ k) := by
      simp [step, hden, hnum]
    calc run [(3 ^ k : ℚ) / 2, (1 : ℚ) / 3] (k + 1) 2
        = run [(3 ^ k : ℚ) / 2, (1 : ℚ) / 3] k (3 ^ k) := by
          simp only [run, hs1, Option.bind_some]
      _ = some 1 := run_one_third_pow k _ hden
  · simp [step, hden]

/-- Lower bound for the `f = 2` slice: `BBFractran p 2 ≥ p - 1` for
`p ≥ 2`. -/
theorem BBFractran_two_lower (p : ℕ) (hp : 2 ≤ p) :
    ((p - 1 : ℕ) : ℕ∞) ≤ BBFractran p 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 2 := ⟨p - 2, by omega⟩
  exact le_BBFractran (attains_two_champ k)

/-- Step arithmetic for the specific applied fraction. -/
lemma step_arith_applied {prog : List ℚ} {s s1 : ℕ} {q : ℚ} (happ : appliedFrac prog s = some q)
    (hstep : step prog s = some s1) (hs : s ≠ 0) (hpos : ∀ q ∈ prog, 0 < q) (ℓ : ℕ) :
    omega s1 + omega q.den = omega s + omega q.num.natAbs ∧
      s1.factorization ℓ + q.den.factorization ℓ =
        s.factorization ℓ + q.num.natAbs.factorization ℓ := by
  have hqmem : q ∈ prog := List.mem_of_find?_eq_some happ
  have hqpos : 0 < q := hpos q hqmem
  have hdvd : q.den ∣ s := by
    have h2 := List.find?_some (p := fun x : ℚ => decide (x.den ∣ s)) happ
    simpa using of_decide_eq_true h2
  have hs1eq : s1 = s * q.num.natAbs / q.den := by
    have := hstep
    rw [step_eq_appliedFrac, happ] at this
    exact (Option.some.inj this).symm
  have hnumpos : 0 < q.num.natAbs := Int.natAbs_pos.mpr (Rat.num_pos.mpr hqpos).ne'
  have hmul : s1 * q.den = s * q.num.natAbs := by
    rw [hs1eq]
    exact Nat.div_mul_cancel (dvd_mul_of_dvd_left hdvd _)
  have hs1ne : s1 ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hmul
    exact (Nat.mul_ne_zero hs hnumpos.ne') hmul.symm
  refine ⟨?_, ?_⟩
  · have h := congrArg omega hmul
    rwa [omega_mul hs1ne q.den_pos.ne', omega_mul hs hnumpos.ne'] at h
  · have h := congrArg Nat.factorization hmul
    rw [Nat.factorization_mul hs1ne q.den_pos.ne', Nat.factorization_mul hs hnumpos.ne'] at h
    have h2 := Finsupp.ext_iff.mp h ℓ
    simpa [Finsupp.add_apply] using h2

lemma run_appliedInRun_account {prog : List ℚ} (hpos : ∀ q ∈ prog, 0 < q) :
    ∀ {k s t : ℕ}, s ≠ 0 → run prog k s = some t →
      (appliedInRun prog k s).length = k ∧
      (omega t + ((appliedInRun prog k s).map fun q => omega q.den).sum =
        omega s + ((appliedInRun prog k s).map fun q => omega q.num.natAbs).sum) ∧
      ∀ ℓ : ℕ, t.factorization ℓ +
          ((appliedInRun prog k s).map fun q => q.den.factorization ℓ).sum =
        s.factorization ℓ +
          ((appliedInRun prog k s).map fun q => q.num.natAbs.factorization ℓ).sum := by
  intro k
  induction k with
  | zero =>
    intro s t hs hrun
    have hst : s = t := Option.some.inj hrun
    subst hst
    refine ⟨rfl, by simp [appliedInRun], fun ℓ => by simp [appliedInRun]⟩
  | succ k ih =>
    intro s t hs hrun
    have hstep : ∃ s1, step prog s = some s1 ∧ run prog k s1 = some t := by
      have h2 : run prog (k + 1) s = (step prog s).bind (run prog k) := rfl
      rw [h2] at hrun
      exact Option.bind_eq_some_iff.mp hrun
    obtain ⟨s1, hstep1, hrun1⟩ := hstep
    rw [step_eq_appliedFrac] at hstep1
    obtain ⟨q, hq, hs1eq⟩ := Option.map_eq_some_iff.mp hstep1
    have hs1eq' : s * q.num.natAbs / q.den = s1 := hs1eq
    have hstep_orig : step prog s = some s1 := by
      rw [step_eq_appliedFrac, hq]
      exact congrArg some hs1eq
    have hs1ne : s1 ≠ 0 :=
      state_ne_zero_of_run hpos hs (show run prog 1 s = some s1 from by
        rw [run_one]; exact hstep_orig)
    obtain ⟨hlen, homega, hfactall⟩ := ih hs1ne hrun1
    rw [appliedInRun_succ_some hq, hs1eq']
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.length_cons]
      rw [hlen]
    · simp only [List.map_cons, List.sum_cons]
      have hω := (step_arith_applied hq hstep_orig hs hpos 0).1
      omega
    · intro ℓ
      simp only [List.map_cons, List.sum_cons]
      have hfact := (step_arith_applied hq hstep_orig hs hpos ℓ).2
      have ihℓ := hfactall ℓ
      omega

lemma exists_lt_run_of_mem_appliedInRun {prog : List ℚ} {k s : ℕ} {q : ℚ}
    (h : q ∈ appliedInRun prog k s) :
    ∃ k' < k, ∃ s', run prog k' s = some s' ∧ appliedFrac prog s' = some q := by
  induction k generalizing s with
  | zero => simp [appliedInRun] at h
  | succ k ih =>
    cases h' : appliedFrac prog s with
    | none =>
      rw [appliedInRun_succ_none h'] at h
      simp at h
    | some q0 =>
      rw [appliedInRun_succ_some h'] at h
      rcases List.mem_cons.mp h with rfl | h''
      · exact ⟨0, by omega, s, rfl, h'⟩
      · obtain ⟨k', hk', s', hrun, happ⟩ := ih h''
        refine ⟨k' + 1, by omega, s', ?_, happ⟩
        have hstep : step prog s = some (s * q0.num.natAbs / q0.den) := by
          simp [step_eq_appliedFrac, h']
        have h2 : run prog (k' + 1) s = (step prog s).bind (run prog k') := rfl
        rw [h2, hstep, Option.bind_some]
        exact hrun

lemma sum_map_eq_length_mul_of_all_eq {l : List ℚ} {qstar : ℚ}
    (h : ∀ q ∈ l, q = qstar) (F : ℚ → ℕ) :
    (l.map F).sum = l.length * F qstar := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha : a = qstar := h a (by simp)
    have ih' := ih (fun q hq => h q (List.mem_cons_of_mem a hq))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [ha, ih']
    ring

lemma sum_map_pair_count {q1 q2 : ℚ} (hne : q1 ≠ q2) {l : List ℚ}
    (h : ∀ q ∈ l, q = q1 ∨ q = q2) (F : ℚ → ℕ) :
    (l.map F).sum = l.count q1 * F q1 + l.count q2 * F q2 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ih' := ih (fun q hq => h q (List.mem_cons_of_mem a hq))
    have ha := h a (by simp)
    simp only [List.map_cons, List.sum_cons]
    rw [ih', List.count_cons, List.count_cons]
    rcases ha with ha | ha
    · rw [ha]
      simp only [beq_iff_eq, hne, ↓reduceIte, add_mul, one_mul]
      omega
    · rw [ha]
      have h21 : q2 ≠ q1 := fun hh => hne hh.symm
      simp only [beq_iff_eq, h21, ↓reduceIte, add_mul, one_mul]
      omega

lemma exists_factorization_lt_of_not_dvd {d s : ℕ} (hd : d ≠ 0) (hs : s ≠ 0)
    (h : ¬d ∣ s) : ∃ ℓ, s.factorization ℓ < d.factorization ℓ := by
  by_contra hc
  push Not at hc
  exact h ((Nat.factorization_le_iff_dvd hd hs).mp (fun ℓ => hc ℓ))

lemma factorization_prime_eq_zero_of_not_dvd {p s : ℕ} (hp : p.Prime) (hs : s ≠ 0)
    (h : ¬p ∣ s) : s.factorization p = 0 := by
  by_contra hne
  exact h ((hp.dvd_iff_one_le_factorization hs).mpr (Nat.pos_of_ne_zero hne))

lemma prime_of_factorization_pos {ℓ n : ℕ} (h : 0 < n.factorization ℓ) : ℓ.Prime := by
  by_contra hp
  rw [Nat.factorization_eq_zero_of_not_prime n hp] at h
  exact lt_irrefl 0 h

lemma omega_eq_factorization_two_of_forall_ne_two {m : ℕ} (hm : m ≠ 0)
    (h : ∀ ℓ : ℕ, ℓ ≠ 2 → m.factorization ℓ = 0) : omega m = m.factorization 2 := by
  have hm_eq : m = 2 ^ m.factorization 2 := by
    apply Nat.eq_of_factorization_eq hm (pow_ne_zero _ (by norm_num))
    intro ℓ
    by_cases hℓ : ℓ = 2
    · subst hℓ
      rw [Nat.factorization_pow]
      simp [Nat.prime_two.factorization]
    · rw [h ℓ hℓ, Nat.factorization_pow]
      simp [factorization_two_of_ne hℓ]
  calc omega m = omega (2 ^ m.factorization 2) := congrArg omega hm_eq
    _ = m.factorization 2 := omega_pow_prime Nat.prime_two _

lemma num_factorization_eq_zero_of_den_two_left {q1 q2 : ℚ}
    (hcomp : CompleteOdd [q1, q2]) (hq2 : 0 < q2) (hden : q1.den = 2)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) : q2.num.natAbs.factorization ℓ = 0 := by
  by_contra hne
  have hposocc : posOccurs [q1, q2] ℓ := ⟨q2, by simp, hne⟩
  have hnegocc : negOccurs [q1, q2] ℓ := (hcomp ℓ hℓ hℓ2).mp hposocc
  obtain ⟨q, hqmem, hdenne⟩ := hnegocc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hqmem
  rcases hqmem with rfl | rfl
  · rw [hden] at hdenne
    exact hdenne (factorization_two_of_ne hℓ2)
  · rcases num_den_factorization_eq_zero_or hq2 ℓ with hnum | hdenf
    · exact hne hnum
    · exact hdenne hdenf

lemma num_factorization_eq_zero_of_den_two_right {q1 q2 : ℚ}
    (hcomp : CompleteOdd [q1, q2]) (hq1 : 0 < q1) (hden : q2.den = 2)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) : q1.num.natAbs.factorization ℓ = 0 := by
  by_contra hne
  have hposocc : posOccurs [q1, q2] ℓ := ⟨q1, by simp, hne⟩
  have hnegocc : negOccurs [q1, q2] ℓ := (hcomp ℓ hℓ hℓ2).mp hposocc
  obtain ⟨q, hqmem, hdenne⟩ := hnegocc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hqmem
  rcases hqmem with rfl | rfl
  · rcases num_den_factorization_eq_zero_or hq1 ℓ with hnum | hdenf
    · exact hne hnum
    · exact hdenne hdenf
  · rw [hden] at hdenne
    exact hdenne (factorization_two_of_ne hℓ2)

lemma exists_first_applied_of_mem {prog : List ℚ} {k s : ℕ} {qtarget qother : ℚ}
    (hmem : qtarget ∈ appliedInRun prog k s)
    (hpair : ∀ q ∈ prog, q = qtarget ∨ q = qother) :
    ∃ k0 s0, run prog k0 s = some s0 ∧ appliedFrac prog s0 = some qtarget ∧
      ∀ q ∈ appliedInRun prog k0 s, q = qother := by
  obtain ⟨k', -, s', hrun', happ'⟩ := exists_run_of_mem_appliedInRun hmem
  have hex : ∃ k0, ∃ s0, run prog k0 s = some s0 ∧ appliedFrac prog s0 = some qtarget :=
    ⟨k', s', hrun', happ'⟩
  obtain ⟨s0, hrun0, happ0⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, s0, hrun0, happ0, ?_⟩
  intro q hq
  have hqprog : q ∈ prog := mem_appliedInRun_mem hq
  rcases hpair q hqprog with rfl | hother
  · exfalso
    obtain ⟨k'', hklt, s'', hrun'', happ''⟩ := exists_lt_run_of_mem_appliedInRun hq
    exact Nat.find_min hex hklt ⟨s'', hrun'', happ''⟩
  · exact hother

lemma pair_applied_counts {q1 q2 : ℚ} {n t : ℕ} (hne : q1 ≠ q2)
    (hpos : ∀ q ∈ [q1, q2], 0 < q) (hrun : run [q1, q2] n 2 = some t)
    (hstepn : step [q1, q2] t = none) :
    ∃ x y : ℕ, x + y = n ∧
      (∀ ℓ : ℕ, t.factorization ℓ +
          (x * q1.den.factorization ℓ + y * q2.den.factorization ℓ) =
        (2 : ℕ).factorization ℓ +
          (x * q1.num.natAbs.factorization ℓ + y * q2.num.natAbs.factorization ℓ)) ∧
      (omega t + (x * omega q1.den + y * omega q2.den) =
        1 + (x * omega q1.num.natAbs + y * omega q2.num.natAbs)) ∧
      (0 < x ↔ q1 ∈ appliedInRun [q1, q2] n 2) ∧
        (0 < y ↔ q2 ∈ appliedInRun [q1, q2] n 2) := by
  set L := appliedInRun [q1, q2] n 2
  have hLlen : L.length = n := length_appliedInRun_of_run hrun hstepn
  have hLmem : ∀ q ∈ L, q = q1 ∨ q = q2 := by
    intro q hq
    have hprog : q ∈ [q1, q2] := mem_appliedInRun_mem hq
    simpa using hprog
  refine ⟨L.count q1, L.count q2, ?_, ?_, ?_, ?_, ?_⟩
  · have hsum := sum_map_pair_count hne hLmem (fun _ => 1)
    simp only [mul_one] at hsum
    rw [show (L.map fun _ => (1 : ℕ)).sum = L.length by simp, hLlen] at hsum
    exact hsum.symm
  · intro ℓ
    have h := (run_appliedInRun_account hpos (by norm_num) hrun).2.2 ℓ
    rw [sum_map_pair_count hne hLmem (fun q => q.den.factorization ℓ),
      sum_map_pair_count hne hLmem (fun q => q.num.natAbs.factorization ℓ)] at h
    exact h
  · have h := (run_appliedInRun_account hpos (by norm_num) hrun).2.1
    rw [sum_map_pair_count hne hLmem (fun q => omega q.den),
      sum_map_pair_count hne hLmem (fun q => omega q.num.natAbs),
      omega_prime Nat.prime_two] at h
    exact h
  · exact List.count_pos_iff
  · exact List.count_pos_iff

lemma haltsIn_pair_le_of_complete_left {q1 q2 : ℚ} {p n : ℕ} (hne : q1 ≠ q2)
    (hpos : ∀ q ∈ [q1, q2], 0 < q) (hp : primesUsed [q1, q2] = p)
    (hhalt : HaltsIn [q1, q2] n) (hcomp : CompleteOdd [q1, q2]) (hden1 : q1.den = 2) :
    n ≤ p - 1 := by
  obtain ⟨t, hrun, hstepn⟩ := hhalt
  have hhalt' : HaltsIn [q1, q2] n := ⟨t, hrun, hstepn⟩
  have hq1pos : 0 < q1 := hpos q1 (by simp)
  have hq2pos : 0 < q2 := hpos q2 (by simp)
  have htne : t ≠ 0 := state_ne_zero_of_run hpos (by norm_num) hrun
  have hnot1 : ¬q1.den ∣ t := (step_eq_none_iff.mp hstepn) q1 (by simp)
  have hnot2 : ¬q2.den ∣ t := (step_eq_none_iff.mp hstepn) q2 (by simp)
  have hβ1 : 1 ≤ omega q1.den := one_le_omega_den_of_haltsIn hhalt' (by simp)
  have hβ2 : 1 ≤ omega q2.den := one_le_omega_den_of_haltsIn hhalt' (by simp)
  have hp_eq : (omega q1.num.natAbs + omega q1.den) +
      (omega q2.num.natAbs + omega q2.den) = p := by
    simpa [primesUsed] using hp
  have hβ1eq : omega q1.den = 1 := by rw [hden1]; exact omega_prime Nat.prime_two
  obtain ⟨x, y, hxy, hfact, homega, _hxiff, hyiff⟩ :=
    pair_applied_counts hne hpos hrun hstepn
  have htf2 : t.factorization 2 = 0 := by
    apply factorization_prime_eq_zero_of_not_dvd Nat.prime_two htne
    rw [← hden1]
    exact hnot1
  have ha1f2 : q1.num.natAbs.factorization 2 = 0 := by
    rcases num_den_factorization_eq_zero_or hq1pos 2 with h | h
    · exact h
    · rw [hden1] at h
      simp [Nat.prime_two.factorization] at h
  have hb1f2 : q1.den.factorization 2 = 1 := by
    rw [hden1]
    simp [Nat.prime_two.factorization]
  have hb1f_odd : ∀ ℓ : ℕ, ℓ ≠ 2 → q1.den.factorization ℓ = 0 := by
    intro ℓ hℓ
    rw [hden1]
    exact factorization_two_of_ne hℓ
  have ha2_odd_prime : ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 →
      q2.num.natAbs.factorization ℓ = 0 :=
    fun ℓ hℓ hℓ2 => num_factorization_eq_zero_of_den_two_left hcomp hq2pos hden1 hℓ hℓ2
  have ha2_odd_all : ∀ ℓ : ℕ, ℓ ≠ 2 → q2.num.natAbs.factorization ℓ = 0 := by
    intro ℓ hℓ2
    by_cases hℓ : ℓ.Prime
    · exact ha2_odd_prime ℓ hℓ hℓ2
    · exact Nat.factorization_eq_zero_of_not_prime _ hℓ
  have ha2_omega_eq : omega q2.num.natAbs = q2.num.natAbs.factorization 2 :=
    omega_eq_factorization_two_of_forall_ne_two
      (Int.natAbs_pos.mpr (Rat.num_pos.mpr hq2pos).ne').ne' ha2_odd_all
  have h2init : (2 : ℕ).factorization 2 = 1 := by simp [Nat.prime_two.factorization]
  have hfact2 : x + y * q2.den.factorization 2 =
      1 + y * q2.num.natAbs.factorization 2 := by
    have h := hfact 2
    rw [htf2, hb1f2, ha1f2, h2init] at h
    omega
  by_cases hb2even : 2 ∣ q2.den
  · -- Denominator of the second row is even: the `2`-account alone bounds the run.
    have hb2f2pos : 0 < q2.den.factorization 2 :=
      (Nat.prime_two.dvd_iff_one_le_factorization q2.den_pos.ne').mp hb2even
    have ha2f2 : q2.num.natAbs.factorization 2 = 0 := by
      rcases num_den_factorization_eq_zero_or hq2pos 2 with h | h
      · exact h
      · omega
    rw [ha2f2] at hfact2
    have hyle : y ≤ y * q2.den.factorization 2 :=
      Nat.le_mul_of_pos_right y hb2f2pos
    have hn1 : n ≤ 1 := by omega
    omega
  · -- Second denominator is odd.
    have hb2f2 : q2.den.factorization 2 = 0 :=
      factorization_prime_eq_zero_of_not_dvd Nat.prime_two q2.den_pos.ne' hb2even
    rw [hb2f2, ← ha2_omega_eq] at hfact2
    have hx_eq : x = 1 + y * omega q2.num.natAbs := by omega
    by_cases hA2 : omega q2.num.natAbs = 0
    · -- Second numerator is `1`: the first row applies exactly once.
      rw [hA2] at hx_eq
      simp only [mul_zero, add_zero] at hx_eq
      have hyB : y * omega q2.den ≤ omega q1.num.natAbs := by
        rw [hx_eq, hA2, hβ1eq] at homega
        omega
      have hyle : y ≤ omega q1.num.natAbs :=
        le_trans (Nat.le_mul_of_pos_right y (by omega)) hyB
      omega
    · -- Second numerator is a nontrivial power of `2`: the second row never applies.
      have hA2pos : 0 < omega q2.num.natAbs := Nat.pos_of_ne_zero hA2
      have hy0 : y = 0 := by
        by_contra hyne
        have hypos : 0 < y := Nat.pos_of_ne_zero hyne
        obtain ⟨ℓ, hℓlt⟩ := exists_factorization_lt_of_not_dvd q2.den_pos.ne' htne hnot2
        have hbpos : 0 < q2.den.factorization ℓ := by omega
        have hℓprime : ℓ.Prime := prime_of_factorization_pos hbpos
        have hℓne2 : ℓ ≠ 2 := by
          intro hℓ2
          subst hℓ2
          rw [hb2f2] at hℓlt
          omega
        have ha2fℓ : q2.num.natAbs.factorization ℓ = 0 := ha2_odd_prime ℓ hℓprime hℓne2
        have hb1fℓ : q1.den.factorization ℓ = 0 := hb1f_odd ℓ hℓne2
        have hinitℓ : (2 : ℕ).factorization ℓ = 0 := factorization_two_of_ne hℓne2
        have hfactℓ : t.factorization ℓ + y * q2.den.factorization ℓ =
            x * q1.num.natAbs.factorization ℓ := by
          have h := hfact ℓ
          rw [hb1fℓ, ha2fℓ, hinitℓ] at h
          omega
        have hq2mem : q2 ∈ appliedInRun [q1, q2] n 2 := hyiff.mp hypos
        have hpair : ∀ q ∈ [q1, q2], q = q2 ∨ q = q1 := by
          intro q hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl
          · exact Or.inr rfl
          · exact Or.inl rfl
        obtain ⟨k0, s0, hrun0, happ0, hprefix⟩ :=
          exists_first_applied_of_mem (qother := q1) hq2mem hpair
        have hs0ne : s0 ≠ 0 := state_ne_zero_of_run hpos (by norm_num) hrun0
        have hs0f2 : s0.factorization 2 = 0 := by
          apply factorization_prime_eq_zero_of_not_dvd Nat.prime_two hs0ne
          have hnd : ¬q1.den ∣ s0 := by
            intro hdvd
            have happ1 : appliedFrac [q1, q2] s0 = some q1 := by
              simp [appliedFrac, hdvd]
            rw [happ1] at happ0
            exact hne (Option.some.inj happ0)
          rwa [hden1] at hnd
        have hs0ℓ : s0.factorization ℓ = k0 * q1.num.natAbs.factorization ℓ := by
          have h := (run_appliedInRun_account hpos (by norm_num) hrun0).2.2 ℓ
          rw [sum_map_eq_length_mul_of_all_eq hprefix (fun q => q.den.factorization ℓ),
            sum_map_eq_length_mul_of_all_eq hprefix
              (fun q => q.num.natAbs.factorization ℓ),
            (run_appliedInRun_account hpos (by norm_num) hrun0).1, hb1fℓ, hinitℓ] at h
          omega
        have hk0 : k0 = 1 := by
          have h := (run_appliedInRun_account hpos (by norm_num) hrun0).2.2 2
          rw [sum_map_eq_length_mul_of_all_eq hprefix (fun q => q.den.factorization 2),
            sum_map_eq_length_mul_of_all_eq hprefix
              (fun q => q.num.natAbs.factorization 2),
            (run_appliedInRun_account hpos (by norm_num) hrun0).1, hb1f2, ha1f2, h2init] at h
          omega
        have hageb : q2.den.factorization ℓ ≤ q1.num.natAbs.factorization ℓ := by
          have hdvd : q2.den ∣ s0 := by
            have h2 := List.find?_some (p := fun q : ℚ => decide (q.den ∣ s0)) happ0
            simpa using of_decide_eq_true h2
          have hle := (Nat.factorization_le_iff_dvd q2.den_pos.ne' hs0ne).mpr hdvd ℓ
          rw [hs0ℓ, hk0, one_mul] at hle
          exact hle
        have hmul1 : y * q2.den.factorization ℓ ≤
            y * (omega q2.num.natAbs * q1.num.natAbs.factorization ℓ) := by
          apply Nat.mul_le_mul_left
          exact le_trans hageb
            (Nat.le_mul_of_pos_left _ hA2pos)
        have hsumle : q2.den.factorization ℓ + y * q2.den.factorization ℓ ≤
            x * q1.num.natAbs.factorization ℓ := by
          rw [hx_eq]
          calc q2.den.factorization ℓ + y * q2.den.factorization ℓ
              ≤ q1.num.natAbs.factorization ℓ +
                  y * (omega q2.num.natAbs * q1.num.natAbs.factorization ℓ) :=
                Nat.add_le_add hageb hmul1
            _ = (1 + y * omega q2.num.natAbs) * q1.num.natAbs.factorization ℓ := by ring
        omega
      rw [hy0] at hx_eq
      simp only [zero_mul, add_zero] at hx_eq
      omega

lemma haltsIn_pair_le_of_complete_right {q1 q2 : ℚ} {p n : ℕ} (hne : q1 ≠ q2)
    (hpos : ∀ q ∈ [q1, q2], 0 < q) (hp : primesUsed [q1, q2] = p)
    (hhalt : HaltsIn [q1, q2] n) (hcomp : CompleteOdd [q1, q2]) (hden2 : q2.den = 2) :
    n ≤ p - 1 := by
  obtain ⟨t, hrun, hstepn⟩ := hhalt
  have hhalt' : HaltsIn [q1, q2] n := ⟨t, hrun, hstepn⟩
  have hq1pos : 0 < q1 := hpos q1 (by simp)
  have hq2pos : 0 < q2 := hpos q2 (by simp)
  have htne : t ≠ 0 := state_ne_zero_of_run hpos (by norm_num) hrun
  have hnot1 : ¬q1.den ∣ t := (step_eq_none_iff.mp hstepn) q1 (by simp)
  have hnot2 : ¬q2.den ∣ t := (step_eq_none_iff.mp hstepn) q2 (by simp)
  have hβ1 : 1 ≤ omega q1.den := one_le_omega_den_of_haltsIn hhalt' (by simp)
  have hβ2 : 1 ≤ omega q2.den := one_le_omega_den_of_haltsIn hhalt' (by simp)
  have hp_eq : (omega q1.num.natAbs + omega q1.den) +
      (omega q2.num.natAbs + omega q2.den) = p := by
    simpa [primesUsed] using hp
  have hβ2eq : omega q2.den = 1 := by rw [hden2]; exact omega_prime Nat.prime_two
  obtain ⟨x, y, hxy, hfact, homega, hxiff, _hyiff⟩ :=
    pair_applied_counts hne hpos hrun hstepn
  have htf2 : t.factorization 2 = 0 := by
    apply factorization_prime_eq_zero_of_not_dvd Nat.prime_two htne
    rw [← hden2]
    exact hnot2
  have ha2f2 : q2.num.natAbs.factorization 2 = 0 := by
    rcases num_den_factorization_eq_zero_or hq2pos 2 with h | h
    · exact h
    · rw [hden2] at h
      simp [Nat.prime_two.factorization] at h
  have hb2f2 : q2.den.factorization 2 = 1 := by
    rw [hden2]
    simp [Nat.prime_two.factorization]
  have hb2f_odd : ∀ ℓ : ℕ, ℓ ≠ 2 → q2.den.factorization ℓ = 0 := by
    intro ℓ hℓ
    rw [hden2]
    exact factorization_two_of_ne hℓ
  have ha1_odd_prime : ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 →
      q1.num.natAbs.factorization ℓ = 0 :=
    fun ℓ hℓ hℓ2 => num_factorization_eq_zero_of_den_two_right hcomp hq1pos hden2 hℓ hℓ2
  have ha1_odd_all : ∀ ℓ : ℕ, ℓ ≠ 2 → q1.num.natAbs.factorization ℓ = 0 := by
    intro ℓ hℓ2
    by_cases hℓ : ℓ.Prime
    · exact ha1_odd_prime ℓ hℓ hℓ2
    · exact Nat.factorization_eq_zero_of_not_prime _ hℓ
  have ha1_omega_eq : omega q1.num.natAbs = q1.num.natAbs.factorization 2 :=
    omega_eq_factorization_two_of_forall_ne_two
      (Int.natAbs_pos.mpr (Rat.num_pos.mpr hq1pos).ne').ne' ha1_odd_all
  have h2init : (2 : ℕ).factorization 2 = 1 := by simp [Nat.prime_two.factorization]
  have hfact2 : x * q1.den.factorization 2 + y =
      1 + x * q1.num.natAbs.factorization 2 := by
    have h := hfact 2
    rw [htf2, hb2f2, ha2f2, h2init] at h
    omega
  by_cases hb1even : 2 ∣ q1.den
  · -- Denominator of the first row is even: the `2`-account alone bounds the run.
    have hb1f2pos : 0 < q1.den.factorization 2 :=
      (Nat.prime_two.dvd_iff_one_le_factorization q1.den_pos.ne').mp hb1even
    have ha1f2 : q1.num.natAbs.factorization 2 = 0 := by
      rcases num_den_factorization_eq_zero_or hq1pos 2 with h | h
      · exact h
      · omega
    rw [ha1f2] at hfact2
    have hxle : x ≤ x * q1.den.factorization 2 :=
      Nat.le_mul_of_pos_right x hb1f2pos
    have hn1 : n ≤ 1 := by omega
    omega
  · -- First denominator is odd.
    have hb1f2 : q1.den.factorization 2 = 0 :=
      factorization_prime_eq_zero_of_not_dvd Nat.prime_two q1.den_pos.ne' hb1even
    rw [hb1f2, ← ha1_omega_eq] at hfact2
    have hy_eq : y = 1 + x * omega q1.num.natAbs := by omega
    by_cases hA1 : omega q1.num.natAbs = 0
    · -- First numerator is `1`: the second row applies exactly once.
      rw [hA1] at hy_eq
      simp only [mul_zero, add_zero] at hy_eq
      have hxB : x * omega q1.den ≤ omega q2.num.natAbs := by
        rw [hy_eq, hA1, hβ2eq] at homega
        omega
      have hxle : x ≤ omega q2.num.natAbs :=
        le_trans (Nat.le_mul_of_pos_right x (by omega)) hxB
      omega
    · -- First numerator is a nontrivial power of `2`: the first row never applies.
      have hA1pos : 0 < omega q1.num.natAbs := Nat.pos_of_ne_zero hA1
      have hx0 : x = 0 := by
        by_contra hxne
        have hxpos : 0 < x := Nat.pos_of_ne_zero hxne
        obtain ⟨ℓ, hℓlt⟩ := exists_factorization_lt_of_not_dvd q1.den_pos.ne' htne hnot1
        have hbpos : 0 < q1.den.factorization ℓ := by omega
        have hℓprime : ℓ.Prime := prime_of_factorization_pos hbpos
        have hℓne2 : ℓ ≠ 2 := by
          intro hℓ2
          subst hℓ2
          rw [hb1f2] at hℓlt
          omega
        have ha1fℓ : q1.num.natAbs.factorization ℓ = 0 := ha1_odd_prime ℓ hℓprime hℓne2
        have hb2fℓ : q2.den.factorization ℓ = 0 := hb2f_odd ℓ hℓne2
        have hinitℓ : (2 : ℕ).factorization ℓ = 0 := factorization_two_of_ne hℓne2
        have hfactℓ : t.factorization ℓ + x * q1.den.factorization ℓ =
            y * q2.num.natAbs.factorization ℓ := by
          have h := hfact ℓ
          rw [ha1fℓ, hb2fℓ, hinitℓ] at h
          omega
        have hq1mem : q1 ∈ appliedInRun [q1, q2] n 2 := hxiff.mp hxpos
        have hpair : ∀ q ∈ [q1, q2], q = q1 ∨ q = q2 := by
          intro q hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
        obtain ⟨k0, s0, hrun0, happ0, hprefix⟩ :=
          exists_first_applied_of_mem (qother := q2) hq1mem hpair
        have hs0ne : s0 ≠ 0 := state_ne_zero_of_run hpos (by norm_num) hrun0
        have hs0ℓ : s0.factorization ℓ = k0 * q2.num.natAbs.factorization ℓ := by
          have h := (run_appliedInRun_account hpos (by norm_num) hrun0).2.2 ℓ
          rw [sum_map_eq_length_mul_of_all_eq hprefix (fun q => q.den.factorization ℓ),
            sum_map_eq_length_mul_of_all_eq hprefix
              (fun q => q.num.natAbs.factorization ℓ),
            (run_appliedInRun_account hpos (by norm_num) hrun0).1, hb2fℓ, hinitℓ] at h
          omega
        have hk0le : k0 ≤ 1 := by
          have h := (run_appliedInRun_account hpos (by norm_num) hrun0).2.2 2
          rw [sum_map_eq_length_mul_of_all_eq hprefix (fun q => q.den.factorization 2),
            sum_map_eq_length_mul_of_all_eq hprefix
              (fun q => q.num.natAbs.factorization 2),
            (run_appliedInRun_account hpos (by norm_num) hrun0).1, hb2f2, ha2f2, h2init] at h
          omega
        have hble : q1.den.factorization ℓ ≤ k0 * q2.num.natAbs.factorization ℓ := by
          have hdvd : q1.den ∣ s0 := by
            have h2 := List.find?_some (p := fun q : ℚ => decide (q.den ∣ s0)) happ0
            simpa using of_decide_eq_true h2
          have hle := (Nat.factorization_le_iff_dvd q1.den_pos.ne' hs0ne).mpr hdvd ℓ
          rwa [hs0ℓ] at hle
        have hk0 : k0 = 1 := by
          by_cases hk00 : k0 = 0
          · rw [hk00] at hble
            simp only [zero_mul] at hble
            omega
          · omega
        have hageb : q1.den.factorization ℓ ≤ q2.num.natAbs.factorization ℓ := by
          rwa [hk0, one_mul] at hble
        have hmul1 : x * q1.den.factorization ℓ ≤
            x * (omega q1.num.natAbs * q2.num.natAbs.factorization ℓ) := by
          apply Nat.mul_le_mul_left
          exact le_trans hageb
            (Nat.le_mul_of_pos_left _ hA1pos)
        have hsumle : q1.den.factorization ℓ + x * q1.den.factorization ℓ ≤
            y * q2.num.natAbs.factorization ℓ := by
          rw [hy_eq]
          calc q1.den.factorization ℓ + x * q1.den.factorization ℓ
              ≤ q2.num.natAbs.factorization ℓ +
                  x * (omega q1.num.natAbs * q2.num.natAbs.factorization ℓ) :=
                Nat.add_le_add hageb hmul1
            _ = (1 + x * omega q1.num.natAbs) * q2.num.natAbs.factorization ℓ := by ring
        omega
      rw [hx0] at hy_eq
      simp only [zero_mul, add_zero] at hy_eq
      omega

lemma haltsIn_pair_self_le_one {q : ℚ} {n : ℕ} (hq : 0 < q)
    (h : HaltsIn [q, q] n) : n ≤ 1 := by
  obtain ⟨t, hrun, hstepn⟩ := h
  have hfo : firstOccurrences [q, q] = [q] := by simp [firstOccurrences]
  have hhalt1 : HaltsIn [q] n := by
    refine ⟨t, ?_, ?_⟩
    · have h1 := run_firstOccurrences (l := [q, q]) (k := n) (s := 2)
      rw [hfo] at h1
      rwa [h1]
    · have h1 := step_firstOccurrences [q, q] t
      rw [hfo] at h1
      rwa [h1]
  exact haltsIn_singleton_le_one hq hhalt1

lemma haltsIn_pair_le_of_complete {q1 q2 : ℚ} {p n : ℕ}
    (hpos : ∀ q ∈ [q1, q2], 0 < q) (hp : primesUsed [q1, q2] = p)
    (hhalt : HaltsIn [q1, q2] n) (hcomp : IsCompleteProg [q1, q2]) (hp2 : 2 ≤ p) :
    n ≤ p - 1 := by
  by_cases hdup : q1 = q2
  · have hhalt_self : HaltsIn [q2, q2] n := by
      rwa [hdup] at hhalt
    have hqpos : 0 < q2 := hpos q2 (by simp)
    have hn1 : n ≤ 1 := haltsIn_pair_self_le_one hqpos hhalt_self
    omega
  · obtain ⟨hcompodd, hhas⟩ := hcomp
    by_cases hden1 : q1.den = 2
    · exact haltsIn_pair_le_of_complete_left hdup hpos hp hhalt hcompodd hden1
    · obtain ⟨q, hqmem, hqden⟩ := hhas
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hqmem
      rcases hqmem with rfl | rfl
      · exfalso
        exact hden1 hqden
      · exact haltsIn_pair_le_of_complete_right hdup hpos hp hhalt hcompodd hqden

/-- Classification of the `f = 2` slice: `BBFractran p 2 = p - 1` for
all `p` (for `p ≤ 1` both sides are `0`: no halting length-`2` program
has `primesUsed < 2`, and `p - 1 = 0` by ℕ subtraction). -/
theorem BBFractran_two_eq (p : ℕ) :
    BBFractran p 2 = ((p - 1 : ℕ) : ℕ∞) := by
  have key : ∀ p : ℕ, 2 ≤ p → ∀ n : ℕ, Attains p 2 n → n ≤ p - 1 := by
    intro p
    induction p using Nat.strong_induction_on with
    | h p ih =>
      intro hp2 n hn
      obtain ⟨prog, hlen, hpp, hpos, hhalt⟩ := hn
      by_cases hcomp : IsCompleteProg prog
      · obtain ⟨q1, q2, hprog⟩ : ∃ q1 q2 : ℚ, prog = [q1, q2] := by
          cases prog with
          | nil => simp at hlen
          | cons a l =>
            cases l with
            | nil => simp at hlen
            | cons b l =>
              cases l with
              | nil => exact ⟨a, b, rfl⟩
              | cons c l => simp at hlen
        subst hprog
        exact haltsIn_pair_le_of_complete hpos hpp hhalt hcomp hp2
      · apply haltsIn_le_of_not_complete hpos hlen hpp hhalt _ _ hcomp
        · intro p' hp'lt
          by_cases hp'2 : 2 ≤ p'
          · have hBB : BBFractran p' 2 ≤ ((p' - 1 : ℕ) : ℕ∞) := by
              apply BBFractran_le
              intro m hm
              exact ih p' hp'lt hp'2 m hm
            refine le_trans hBB ?_
            exact_mod_cast (by omega : p' - 1 ≤ p - 1)
          · exact BBFractran_le_of_lt_length (by omega)
        · intro p' hp'lt f' hf'lt
          by_cases hf0 : f' = 0
          · subst hf0
            exact BBFractran_length_zero_le
          · have hf1 : f' = 1 := by omega
            subst hf1
            refine le_trans BBFractran_length_one_le ?_
            exact_mod_cast (by omega : 1 ≤ p - 1)
  apply le_antisymm
  · apply BBFractran_le
    intro n hn
    by_cases hp : 2 ≤ p
    · exact_mod_cast key p hp n hn
    · exfalso
      obtain ⟨prog, hlen, hpp, hpos, hhalt⟩ := hn
      have hge : prog.length ≤ primesUsed prog := by
        unfold primesUsed
        apply length_le_sum_map
        intro q hq
        have h1 := one_le_omega_den_of_haltsIn hhalt hq
        omega
      omega
  · by_cases hp : 2 ≤ p
    · exact BBFractran_two_lower p hp
    · have hp0 : p - 1 = 0 := by omega
      rw [hp0]
      simp
end Fractran
