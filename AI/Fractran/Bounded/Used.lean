import AI.Fractran.Lemmas
import Mathlib.Tactic

/-!
# Fractran busy beaver: the used subprogram

For a halting program with `length + c` primes used, the fractions that
are ever applied during its run are few: at most `c + (c+2)^(c+1)`
distinct values.  Deleting never-applied fractions and duplicate copies
preserves the halting run (`exists_used_subprogram`), and the remaining
program's primes lie in `numPrimeSupport prog`, a finset of card `≤ c+1`.
This is the first half of the proof of `Bounded c` for general `c`
(see `AI/tmp/bounded_proof_sketch.md`).
-/

namespace Fractran

lemma factorization_le_omega (n p : ℕ) : n.factorization p ≤ omega n := by
  have h1 := Finsupp.single_le_sum n.factorization (g := fun _ e => e)
    (fun i j => Nat.zero_le _) p
  simp only [Finsupp.sum_single_index] at h1
  exact h1

lemma card_primeFactors_le_omega (n : ℕ) : n.primeFactors.card ≤ omega n := by
  rw [← Nat.support_factorization, Finset.card_eq_sum_ones]
  unfold omega
  apply Finset.sum_le_sum
  intro p hp
  exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)

lemma prime_dvd_of_factorization_ne_zero {n p : ℕ} (hn : n ≠ 0)
    (hp : n.factorization p ≠ 0) : p ∣ n := by
  have hpprime : p.Prime := by
    by_contra hnp
    exact hp (Nat.factorization_eq_zero_of_not_prime _ hnp)
  have hle : p.factorization ≤ n.factorization := by
    intro p'
    by_cases hp' : p' = p
    · subst hp'
      rw [hpprime.factorization, Finsupp.single_eq_same]
      exact Nat.pos_of_ne_zero hp
    · rw [hpprime.factorization, Finsupp.single_eq_of_ne hp']
      exact Nat.zero_le _
  exact (Nat.factorization_le_iff_dvd hpprime.ne_zero hn).mp hle

/-- The primes that can ever appear in a state when running `prog`:
the start prime `2` together with all numerator primes of `prog`. -/
def numPrimeSupport (prog : List ℚ) : Finset ℕ :=
  insert 2 (prog.toFinset.biUnion fun q => q.num.natAbs.primeFactors)

lemma sum_toFinset_le_sum_list {l : List ℚ} {f : ℚ → ℕ} :
    (∑ q ∈ l.toFinset, f q) ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.toFinset_cons]
    by_cases ha : a ∈ l.toFinset
    · rw [Finset.insert_eq_of_mem ha]
      simp only [List.map_cons, List.sum_cons]
      omega
    · rw [Finset.sum_insert ha]
      simp only [List.map_cons, List.sum_cons]
      omega

lemma card_numPrimeSupport_le (prog : List ℚ) :
    (numPrimeSupport prog).card ≤ (prog.map fun q => omega q.num.natAbs).sum + 1 := by
  unfold numPrimeSupport
  calc (insert 2 (prog.toFinset.biUnion fun q => q.num.natAbs.primeFactors)).card
      ≤ (prog.toFinset.biUnion fun q => q.num.natAbs.primeFactors).card + 1 :=
        Finset.card_insert_le _ _
    _ ≤ (∑ q ∈ prog.toFinset, (q.num.natAbs.primeFactors).card) + 1 := by
        have h := Finset.card_biUnion_le (s := prog.toFinset)
          (t := fun q => q.num.natAbs.primeFactors)
        omega
    _ ≤ (∑ q ∈ prog.toFinset, omega q.num.natAbs) + 1 := by
        have h := Finset.sum_le_sum (s := prog.toFinset)
          (fun (q : ℚ) _ => card_primeFactors_le_omega q.num.natAbs)
        omega
    _ ≤ (prog.map fun q => omega q.num.natAbs).sum + 1 := by
        have h := sum_toFinset_le_sum_list (l := prog) (f := fun q => omega q.num.natAbs)
        omega

lemma sum_map_filter_le {l : List ℚ} {p : ℚ → Prop} [DecidablePred p] {f : ℚ → ℕ} :
    ((l.filter p).map f).sum ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases ha : p a
    · rw [List.filter_cons_of_pos (by simp [ha])]
      simp only [List.map_cons, List.sum_cons]
      omega
    · rw [List.filter_cons_of_neg (by simp [ha])]
      simp only [List.map_cons, List.sum_cons]
      omega

lemma factorization_ne_zero_mem_support {prog : List ℚ} (hpos : ∀ q ∈ prog, 0 < q) :
    ∀ {k s₀ s : ℕ}, s₀ ≠ 0 → run prog k s₀ = some s → ∀ {p : ℕ},
      s.factorization p ≠ 0 → s₀.factorization p ≠ 0 ∨ p ∈ numPrimeSupport prog := by
  intro k
  induction k with
  | zero =>
    intro s₀ s _ hrun p hp
    have hst : s₀ = s := Option.some.inj hrun
    subst hst
    exact Or.inl hp
  | succ k ih =>
    intro s₀ s hs₀ hrun p hp
    have hstep : ∃ s1, step prog s₀ = some s1 ∧ run prog k s1 = some s := by
      have h2 : run prog (k + 1) s₀ = (step prog s₀).bind (run prog k) := rfl
      rw [h2] at hrun
      exact Option.bind_eq_some_iff.mp hrun
    obtain ⟨s1, hstep1, hrun1⟩ := hstep
    have hs1ne : s1 ≠ 0 := state_ne_zero_of_run hpos hs₀
      (show run prog 1 s₀ = some s1 from by rw [run_one]; exact hstep1)
    rcases ih hs1ne hrun1 hp with h1 | h1
    · obtain ⟨q, hqmem, -, -, -, hfact⟩ := step_arith hstep1 hs₀ hpos (p := p)
      by_cases hnum : q.num.natAbs.factorization p = 0
      · exact Or.inl (by omega)
      · right
        have hpdvd : p ∣ q.num.natAbs :=
          prime_dvd_of_factorization_ne_zero
            (Int.natAbs_pos.mpr (Rat.num_pos.mpr (hpos q hqmem)).ne').ne' hnum
        have hpprime : p.Prime := by
          by_contra hnp
          exact hnum (Nat.factorization_eq_zero_of_not_prime _ hnp)
        apply Finset.mem_insert_of_mem
        apply Finset.mem_biUnion.mpr
        exact ⟨q, List.mem_toFinset.mpr hqmem,
          Nat.mem_primeFactors.mpr ⟨hpprime, hpdvd,
            (Int.natAbs_pos.mpr (Rat.num_pos.mpr (hpos q hqmem)).ne').ne'⟩⟩
    · exact Or.inr h1

lemma factorization_ne_zero_mem_support_of_two {prog : List ℚ} (hpos : ∀ q ∈ prog, 0 < q)
    {k s p : ℕ} (hrun : run prog k 2 = some s) (hp : s.factorization p ≠ 0) :
    p ∈ numPrimeSupport prog := by
  rcases factorization_ne_zero_mem_support hpos (by norm_num) hrun hp with h | h
  · have hp2 : p = 2 := by
      by_contra hne
      rw [Nat.prime_two.factorization] at h
      simp [show ¬(2 : ℕ) = p from fun hh => hne hh.symm] at h
    rw [hp2]
    exact Finset.mem_insert_self _ _
  · exact h

lemma sum_map_erase_add {l : List ℚ} {f : ℚ → ℕ} {q : ℚ} (hq : q ∈ l) :
    ((l.erase q).map f).sum + f q = (l.map f).sum := by
  induction l with
  | nil => simp at hq
  | cons a l ih =>
    by_cases haq : a = q
    · subst haq
      have herase : (a :: l).erase a = l := by simp
      rw [herase]
      simp only [List.map_cons, List.sum_cons]
      omega
    · have hq' : q ∈ l := (List.mem_cons.mp hq).resolve_left (fun h => haq h.symm)
      have herase : (a :: l).erase q = a :: (l.erase q) := by
        simp [haq]
      rw [herase]
      simp only [List.map_cons, List.sum_cons]
      have h2 := ih hq'
      omega

lemma omega_le_of_mem_c {prog : List ℚ} (hpos : ∀ q ∈ prog, 0 < q)
    (hp : primesUsed prog = prog.length + c) {k : ℕ} (hhalt : HaltsIn prog k)
    {q : ℚ} (hq : q ∈ prog) :
    omega q.num.natAbs + omega q.den ≤ c + 1 := by
  have hβge : ∀ x ∈ prog, 1 ≤ omega x.den :=
    fun x hx => one_le_omega_den_of_haltsIn hhalt hx
  have hsum := sum_map_erase_add (f := fun q => omega q.num.natAbs + omega q.den) hq
  have hp' : (prog.map fun q => omega q.num.natAbs + omega q.den).sum =
      prog.length + c := hp
  have herase_ge : prog.length - 1 ≤
      ((prog.erase q).map fun q => omega q.num.natAbs + omega q.den).sum := by
    have h := length_le_sum_map (l := prog.erase q)
      (f := fun q => omega q.num.natAbs + omega q.den) (fun x hx => by
        have hxprog : x ∈ prog := List.mem_of_mem_erase hx
        have hb := hβge x hxprog
        omega)
    rwa [List.length_erase_of_mem hq] at h
  have hlenpos : 0 < prog.length := by
    cases prog with
    | nil => simp at hq
    | cons a l => simp
  omega

lemma den_factorization_ne_zero_mem_support {prog : List ℚ} (hpos : ∀ q ∈ prog, 0 < q)
    {k : ℕ} {q : ℚ} (hq : q ∈ appliedInRun prog k 2) {p : ℕ}
    (hp : q.den.factorization p ≠ 0) : p ∈ numPrimeSupport prog := by
  obtain ⟨k', -, s', hrun', happ'⟩ := exists_run_of_mem_appliedInRun hq
  have hdvd : q.den ∣ s' :=
    of_decide_eq_true (List.find?_some (p := fun (q : ℚ) => decide (q.den ∣ s')) happ')
  have hs'ne : s' ≠ 0 := state_ne_zero_of_run hpos (by norm_num) hrun'
  have hle : q.den.factorization ≤ s'.factorization :=
    (Nat.factorization_le_iff_dvd q.den_pos.ne' hs'ne).mpr hdvd
  exact factorization_ne_zero_mem_support_of_two hpos hrun' (by
    have hlep := hle p
    omega)

/-- Bound on the number of distinct fractions that can be applied in a
halting run with offset `c`: at most `c` with prime numerator, at most
`c+1` reciprocals `1/p` with prime denominator (these inject into the
prime support), and at most `c` reciprocals with denominator `Ω ≥ 2`
(each contributes `Ω(den) - 1 ≥ 1` to `Σ (Ω(den) - 1) ≤ c`). -/
def usedBound (c : ℕ) : ℕ :=
  3 * c + 1

lemma card_beta_one_used_le {prog : List ℚ} (hpos : ∀ q ∈ prog, 0 < q)
    (hp : primesUsed prog = prog.length + c) {k : ℕ} (hhalt : HaltsIn prog k) :
    ((appliedInRun prog k 2).toFinset.filter
      (fun q => omega q.num.natAbs = 0 ∧ omega q.den = 1)).card ≤ c + 1 := by
  have hβge : ∀ q ∈ prog, 1 ≤ omega q.den :=
    fun q hq => one_le_omega_den_of_haltsIn hhalt hq
  have hsum : (prog.map fun q => omega q.num.natAbs).sum +
      (prog.map fun q => omega q.den).sum = prog.length + c := by
    rw [← primesUsed_eq_sum_add]; exact hp
  have hβsum_ge : prog.length ≤ (prog.map fun q => omega q.den).sum :=
    length_le_sum_map hβge
  have hαsum_le : (prog.map fun q => omega q.num.natAbs).sum ≤ c := by omega
  have hcardS : (numPrimeSupport prog).card ≤ c + 1 := by
    have h := card_numPrimeSupport_le prog
    omega
  have hmemprog : ∀ q ∈ (appliedInRun prog k 2).toFinset.filter
        (fun q => omega q.num.natAbs = 0 ∧ omega q.den = 1), q ∈ prog := by
    intro q hq
    exact mem_appliedInRun_mem (List.mem_toFinset.mp (Finset.mem_filter.mp hq).1)
  have hcardle := Finset.card_le_card_of_injOn
    (f := fun q : ↥((appliedInRun prog k 2).toFinset.filter
      (fun q => omega q.num.natAbs = 0 ∧ omega q.den = 1)) => q.1.den)
    (s := Finset.univ) (t := numPrimeSupport prog)
    (by
      intro q _
      have hβ1 : omega q.1.den = 1 := (Finset.mem_filter.mp q.2).2.2
      have hprime : q.1.den.Prime := prime_of_omega_eq_one hβ1
      have hfact : q.1.den.factorization q.1.den ≠ 0 := by
        rw [hprime.factorization, Finsupp.single_eq_same]
        norm_num
      exact den_factorization_ne_zero_mem_support hpos
        (List.mem_toFinset.mp (Finset.mem_filter.mp q.2).1) hfact)
    (by
      intro q1 _ q2 _ heq
      apply Subtype.ext
      have hdeneq : q1.1.den = q2.1.den := heq
      have hα01 : omega q1.1.num.natAbs = 0 := (Finset.mem_filter.mp q1.2).2.1
      have hα02 : omega q2.1.num.natAbs = 0 := (Finset.mem_filter.mp q2.2).2.1
      have hpg1 : q1.1 ∈ prog := hmemprog q1.1 q1.2
      have hpg2 : q2.1 ∈ prog := hmemprog q2.1 q2.2
      have hna1 : q1.1.num.natAbs = 1 :=
        (omega_eq_zero (Int.natAbs_pos.mpr (Rat.num_pos.mpr (hpos _ hpg1)).ne').ne').mp hα01
      have hna2 : q2.1.num.natAbs = 1 :=
        (omega_eq_zero (Int.natAbs_pos.mpr (Rat.num_pos.mpr (hpos _ hpg2)).ne').ne').mp hα02
      have hpos1 : 0 < q1.1.num := Rat.num_pos.mpr (hpos _ hpg1)
      have hpos2 : 0 < q2.1.num := Rat.num_pos.mpr (hpos _ hpg2)
      have hq1num : q1.1.num = 1 := by omega
      have hq2num : q2.1.num = 1 := by omega
      rw [← Rat.num_div_den q1.1, ← Rat.num_div_den q2.1, hq1num, hq2num, hdeneq])
  simp only [Finset.card_univ, Fintype.card_coe] at hcardle
  exact le_trans hcardle hcardS

lemma card_appliedInRun_toFinset_le {prog : List ℚ} (hpos : ∀ q ∈ prog, 0 < q)
    (hp : primesUsed prog = prog.length + c) {k : ℕ} (hhalt : HaltsIn prog k) :
    (appliedInRun prog k 2).toFinset.card ≤ usedBound c := by
  have hβge : ∀ q ∈ prog, 1 ≤ omega q.den :=
    fun q hq => one_le_omega_den_of_haltsIn hhalt hq
  have hsum : (prog.map fun q => omega q.num.natAbs).sum +
      (prog.map fun q => omega q.den).sum = prog.length + c := by
    rw [← primesUsed_eq_sum_add]; exact hp
  have hβsum_ge : prog.length ≤ (prog.map fun q => omega q.den).sum :=
    length_le_sum_map hβge
  have hαsum_le : (prog.map fun q => omega q.num.natAbs).sum ≤ c := by omega
  have hΩle : ∀ q ∈ prog, omega q.num.natAbs + omega q.den ≤ c + 1 :=
    fun q hq => omega_le_of_mem_c hpos hp hhalt hq
  have hcardS : (numPrimeSupport prog).card ≤ c + 1 := by
    have h := card_numPrimeSupport_le prog
    omega
  set U := (appliedInRun prog k 2).toFinset with hUdef
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := U) (p := fun q => 0 < omega q.num.natAbs)
  have hbound1 : (U.filter fun q => 0 < omega q.num.natAbs).card ≤ c := by
    calc (U.filter fun q => 0 < omega q.num.natAbs).card
        ≤ (prog.filter fun q => 0 < omega q.num.natAbs).toFinset.card := by
          apply Finset.card_le_card
          intro q hq
          rw [List.mem_toFinset]
          apply List.mem_filter.mpr
          exact ⟨mem_appliedInRun_mem (List.mem_toFinset.mp (Finset.mem_filter.mp hq).1),
            by simp [(Finset.mem_filter.mp hq).2]⟩
      _ ≤ (prog.filter fun q => 0 < omega q.num.natAbs).length :=
          List.toFinset_card_le _
      _ ≤ ((prog.filter fun q => 0 < omega q.num.natAbs).map
            fun q => omega q.num.natAbs).sum :=
          length_le_sum_map (fun q hq => of_decide_eq_true (List.mem_filter.mp hq).2)
      _ ≤ (prog.map fun q => omega q.num.natAbs).sum := sum_map_filter_le
      _ ≤ c := hαsum_le
  have hbound2 : (U.filter fun q => ¬0 < omega q.num.natAbs).card ≤ (c + 1) + c := by
    have hmemprog : ∀ q ∈ U.filter (fun q => ¬0 < omega q.num.natAbs), q ∈ prog := by
      intro q hq
      exact mem_appliedInRun_mem (List.mem_toFinset.mp (Finset.mem_filter.mp hq).1)
    have hα0 : ∀ q ∈ U.filter (fun q => ¬0 < omega q.num.natAbs),
        omega q.num.natAbs = 0 := by
      intro q hq
      have h2 := (Finset.mem_filter.mp hq).2
      omega
    have hsplit2 := Finset.card_filter_add_card_filter_not
      (s := U.filter fun q => ¬0 < omega q.num.natAbs) (p := fun q => omega q.den = 1)
    have hP2 : ((U.filter fun q => ¬0 < omega q.num.natAbs).filter
        fun q => omega q.den = 1).card ≤ c + 1 := by
      have hcardle := Finset.card_le_card_of_injOn
        (f := fun q : ↥((U.filter fun q => ¬0 < omega q.num.natAbs).filter
          fun q => omega q.den = 1) => q.1.den)
        (s := Finset.univ) (t := numPrimeSupport prog)
        (by
          intro q _
          have hqV0 : q.1 ∈ U.filter (fun q => ¬0 < omega q.num.natAbs) :=
            (Finset.mem_filter.mp q.2).1
          have hβ1 : omega q.1.den = 1 := (Finset.mem_filter.mp q.2).2
          have hprime : q.1.den.Prime := prime_of_omega_eq_one hβ1
          have hfact : q.1.den.factorization q.1.den ≠ 0 := by
            rw [hprime.factorization, Finsupp.single_eq_same]
            norm_num
          exact den_factorization_ne_zero_mem_support hpos
            (List.mem_toFinset.mp (Finset.mem_filter.mp hqV0).1) hfact)
        (by
          intro q1 _ q2 _ heq
          apply Subtype.ext
          have hq1V0 : q1.1 ∈ U.filter (fun q => ¬0 < omega q.num.natAbs) :=
            (Finset.mem_filter.mp q1.2).1
          have hq2V0 : q2.1 ∈ U.filter (fun q => ¬0 < omega q.num.natAbs) :=
            (Finset.mem_filter.mp q2.2).1
          have hpg1 : q1.1 ∈ prog := hmemprog q1.1 hq1V0
          have hpg2 : q2.1 ∈ prog := hmemprog q2.1 hq2V0
          have hna1 : q1.1.num.natAbs = 1 :=
            (omega_eq_zero (Int.natAbs_pos.mpr (Rat.num_pos.mpr (hpos _ hpg1)).ne').ne').mp
              (hα0 q1.1 hq1V0)
          have hna2 : q2.1.num.natAbs = 1 :=
            (omega_eq_zero (Int.natAbs_pos.mpr (Rat.num_pos.mpr (hpos _ hpg2)).ne').ne').mp
              (hα0 q2.1 hq2V0)
          have hpos1 : 0 < q1.1.num := Rat.num_pos.mpr (hpos _ hpg1)
          have hpos2 : 0 < q2.1.num := Rat.num_pos.mpr (hpos _ hpg2)
          have hq1num : q1.1.num = 1 := by omega
          have hq2num : q2.1.num = 1 := by omega
          have hdeneq : q1.1.den = q2.1.den := heq
          rw [← Rat.num_div_den q1.1, ← Rat.num_div_den q2.1, hq1num, hq2num, hdeneq])
      simp only [Finset.card_univ, Fintype.card_coe] at hcardle
      exact le_trans hcardle hcardS
    have hP3 : ((U.filter fun q => ¬0 < omega q.num.natAbs).filter
        fun q => ¬omega q.den = 1).card ≤ c := by
      have hsub : (U.filter fun q => ¬0 < omega q.num.natAbs).filter
            (fun q => ¬omega q.den = 1) ⊆
          (prog.filter fun q => omega q.num.natAbs = 0 ∧ 2 ≤ omega q.den).toFinset := by
        intro q hq
        rw [Finset.mem_filter] at hq
        have hqV0 : q ∈ U.filter (fun q => ¬0 < omega q.num.natAbs) := hq.1
        have hβne : ¬omega q.den = 1 := hq.2
        have hqprog : q ∈ prog := hmemprog q hqV0
        have hβge1 : 1 ≤ omega q.den := hβge q hqprog
        have hβ2 : 2 ≤ omega q.den := by omega
        rw [List.mem_toFinset]
        exact List.mem_filter.mpr ⟨hqprog, by simp [hα0 q hqV0, hβ2]⟩
      calc ((U.filter fun q => ¬0 < omega q.num.natAbs).filter
              fun q => ¬omega q.den = 1).card
          ≤ (prog.filter fun q => omega q.num.natAbs = 0 ∧ 2 ≤ omega q.den).length :=
            le_trans (Finset.card_le_card hsub) (List.toFinset_card_le _)
        _ ≤ ((prog.filter fun q => omega q.num.natAbs = 0 ∧ 2 ≤ omega q.den).map
              fun q => omega q.den - 1).sum := by
            apply length_le_sum_map
            intro q hq
            have h2 : 2 ≤ omega q.den := (of_decide_eq_true (List.mem_filter.mp hq).2).2
            omega
        _ ≤ ((prog.filter fun q => omega q.num.natAbs = 0).map
              fun q => omega q.den - 1).sum := by
            have hfilter_eq : prog.filter (fun q => omega q.num.natAbs = 0 ∧ 2 ≤ omega q.den) =
                (prog.filter fun q => omega q.num.natAbs = 0).filter
                  (fun q => 2 ≤ omega q.den) := by
              rw [List.filter_filter]
              apply List.filter_congr
              intro q _
              simp only [Bool.decide_and]
              exact Bool.and_comm _ _
            rw [hfilter_eq]
            exact sum_map_filter_le
        _ ≤ ((prog.map fun q => omega q.den - 1).sum) := sum_map_filter_le
        _ = c - (prog.map fun q => omega q.num.natAbs).sum := by
            rw [sum_map_sub_one (fun q hq => hβge q hq)]
            omega
        _ ≤ c := Nat.sub_le _ _
    omega

  unfold usedBound
  omega

/-- Extraction package: from a halting program with `length + c` primes
used, produce a nodup subprogram-program with the same halting time,
length `≤ usedBound c`, each fraction `Ω ≤ c+1`, and all prime
factors (numerator or denominator) inside `numPrimeSupport prog`. -/
lemma exists_used_subprogram {prog : List ℚ} (hpos : ∀ q ∈ prog, 0 < q)
    (hp : primesUsed prog = prog.length + c) {k : ℕ} (hhalt : HaltsIn prog k) :
    ∃ prog₂ : List ℚ, HaltsIn prog₂ k ∧ prog₂.Nodup ∧
      prog₂.length ≤ usedBound c ∧
      (∀ q ∈ prog₂, q ∈ prog) ∧
      (∀ q ∈ prog₂, omega q.num.natAbs + omega q.den ≤ c + 1) ∧
      (∀ q ∈ prog₂, ∀ p, q.num.natAbs.factorization p ≠ 0 →
        p ∈ numPrimeSupport prog) ∧
      (∀ q ∈ prog₂, ∀ p, q.den.factorization p ≠ 0 →
        p ∈ numPrimeSupport prog) ∧ (List.Sublist prog₂ prog) ∧
      (∀ q ∈ prog₂, q ∈ appliedInRun prog k 2) ∧
      (∀ q ∈ appliedInRun prog k 2, q ∈ prog₂) ∧
      (appliedInRun prog₂ k 2 = appliedInRun prog k 2) := by
  obtain ⟨t, hrun, hstepn⟩ := hhalt
  have hhalt2 : HaltsIn prog k := ⟨t, hrun, hstepn⟩
  set U := appliedInRun prog k 2 with hUdef
  have hkeep : ∀ q ∈ U, q ∈ U := fun q hq => hq
  obtain ⟨hrun1, hstep1⟩ := run_filter_sup (p := fun q => q ∈ U) hrun hstepn hkeep
  have hmem2 : ∀ {q : ℚ}, q ∈ firstOccurrences (prog.filter (· ∈ U)) →
      q ∈ prog ∧ q ∈ U := by
    intro q hq
    have h1 : q ∈ prog.filter (· ∈ U) := mem_firstOccurrences.mp hq
    exact ⟨(List.mem_filter.mp h1).1, of_decide_eq_true (List.mem_filter.mp h1).2⟩
  refine ⟨firstOccurrences (prog.filter (· ∈ U)), ?_, nodup_firstOccurrences _, ?_,
    fun q hq => (hmem2 hq).1,
    fun q hq => omega_le_of_mem_c hpos hp hhalt2 (hmem2 hq).1, ?_, ?_,
    (sublist_firstOccurrences _).trans List.filter_sublist,
    fun q hq => of_decide_eq_true (List.mem_filter.mp (mem_firstOccurrences.mp hq)).2,
    fun q hq => mem_firstOccurrences.mpr (List.mem_filter.mpr
      ⟨mem_appliedInRun_mem hq, decide_eq_true hq⟩),
    appliedInRun_firstOccurrences.trans (appliedInRun_filter_eq hrun hstepn hkeep)⟩
  · exact ⟨t, by rw [run_firstOccurrences]; exact hrun1,
      by rw [step_firstOccurrences]; exact hstep1⟩
  · rw [length_firstOccurrences]
    have hset : (prog.filter (· ∈ U)).toFinset = U.toFinset := by
      ext x
      simp only [List.mem_toFinset, List.mem_filter]
      constructor
      · intro h; exact of_decide_eq_true h.2
      · intro h
        exact ⟨mem_appliedInRun_mem h, by simp [h]⟩
    rw [hset]
    exact card_appliedInRun_toFinset_le hpos hp hhalt2
  · intro q hq p hpne
    have hqprog : q ∈ prog := (hmem2 hq).1
    apply Finset.mem_insert_of_mem
    apply Finset.mem_biUnion.mpr
    exact ⟨q, List.mem_toFinset.mpr hqprog,
      Nat.mem_primeFactors.mpr ⟨by
        by_contra hnp
        exact hpne (Nat.factorization_eq_zero_of_not_prime _ hnp),
        prime_dvd_of_factorization_ne_zero
          (Int.natAbs_pos.mpr (Rat.num_pos.mpr (hpos q hqprog)).ne').ne' hpne,
        (Int.natAbs_pos.mpr (Rat.num_pos.mpr (hpos q hqprog)).ne').ne'⟩⟩
  · intro q hq p hpne
    exact den_factorization_ne_zero_mem_support hpos (hmem2 hq).2 hpne

end Fractran
