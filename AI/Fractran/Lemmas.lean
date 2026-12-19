import AI.Fractran.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Fractran busy beaver: basic lemmas about the definitions in `Basic.lean`
-/

namespace Fractran

lemma omega_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) : omega (a * b) = omega a + omega b := by
  unfold omega
  rw [Nat.factorization_mul ha hb]
  exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

lemma omega_eq_zero {n : ℕ} (hn : n ≠ 0) : omega n = 0 ↔ n = 1 := by
  constructor
  · intro h
    have h0 : n.factorization = 0 := by
      by_contra hne
      obtain ⟨p, hp⟩ := Finsupp.ne_iff.mp hne
      simp only [Finsupp.zero_apply] at hp
      have hle : n.factorization p ≤ omega n := by
        have h1 := Finsupp.single_le_sum n.factorization (g := fun _ e => e)
          (fun i j => Nat.zero_le _) p
        simp only [Finsupp.sum_single_index] at h1
        exact h1
      omega
    rcases (Nat.factorization_eq_zero_iff' n).mp h0 with h1 | h1
    · exact absurd h1 hn
    · exact h1
  · intro h; subst h; simp [omega]

lemma omega_one : omega 1 = 0 := by simp [omega]

lemma omega_prime {p : ℕ} (hp : p.Prime) : omega p = 1 := by
  unfold omega
  rw [hp.factorization]
  simp

lemma prime_of_omega_eq_one {n : ℕ} (h : omega n = 1) : n.Prime := by
  have hn0 : n ≠ 0 := by rintro rfl; simp [omega] at h
  have hn1 : n ≠ 1 := by rintro rfl; simp [omega] at h
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hn1
  obtain ⟨m, hm⟩ := hpdvd
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at hm
    exact hn0 hm
  have hmul : omega n = omega p + omega m := by rw [hm]; exact omega_mul hp.ne_zero hm0
  rw [h, omega_prime hp] at hmul
  have hm1 : omega m = 0 := by omega
  have hm1' : m = 1 := (omega_eq_zero hm0).mp hm1
  rw [hm, hm1', mul_one]; exact hp

lemma omega_le_of_dvd {a b : ℕ} (hb : b ≠ 0) (h : a ∣ b) : omega a ≤ omega b := by
  have ha : a ≠ 0 := by
    rintro rfl
    simp at h
    exact hb h
  obtain ⟨c, rfl⟩ := h
  have hc : c ≠ 0 := by
    rintro rfl
    simp at hb
  rw [omega_mul ha hc]
  omega

lemma step_eq_none_iff {prog : List ℚ} {s : ℕ} :
    step prog s = none ↔ ∀ q ∈ prog, ¬q.den ∣ s := by
  unfold step
  rw [Option.map_eq_none_iff, List.find?_eq_none]
  simp

lemma step_cons_of_dvd_left {q : ℚ} {rest : List ℚ} {s : ℕ} (h : q.den ∣ s) :
    step (q :: rest) s = some (s * q.num.natAbs / q.den) := by
  unfold step
  simp [h]

lemma step_cons_of_dvd_right {q1 q2 : ℚ} {rest : List ℚ} {s : ℕ}
    (h1 : ¬q1.den ∣ s) (h2 : q2.den ∣ s) :
    step (q1 :: q2 :: rest) s = some (s * q2.num.natAbs / q2.den) := by
  unfold step
  simp [h1, h2]

lemma step_pair_of_dvd_left {q1 q2 : ℚ} {s : ℕ} (h : q1.den ∣ s) :
    step [q1, q2] s = some (s * q1.num.natAbs / q1.den) :=
  step_cons_of_dvd_left h

lemma step_pair_of_dvd_right {q1 q2 : ℚ} {s : ℕ} (h1 : ¬q1.den ∣ s) (h2 : q2.den ∣ s) :
    step [q1, q2] s = some (s * q2.num.natAbs / q2.den) :=
  step_cons_of_dvd_right h1 h2

lemma step_pair_none {q1 q2 : ℚ} {s : ℕ} (h1 : ¬q1.den ∣ s) (h2 : ¬q2.den ∣ s) :
    step [q1, q2] s = none := by
  unfold step
  simp [h1, h2]

/-- If `step prog s = some t`, some fraction in the program was applied. -/
lemma exists_mem_of_step_eq_some {prog : List ℚ} {s t : ℕ} (h : step prog s = some t) :
    ∃ q ∈ prog, q.den ∣ s ∧ t = s * q.num.natAbs / q.den := by
  unfold step at h
  obtain ⟨q, hfind, hmap⟩ := Option.map_eq_some_iff.mp h
  refine ⟨q, List.mem_of_find?_eq_some hfind, ?_, hmap.symm⟩
  have := List.find?_some hfind
  simpa using this

/-- Arithmetic of one step: the applied fraction `q` satisfies
`t * den = s * num`, and hence the `omega` and factorization equations. -/
lemma step_arith {prog : List ℚ} {s s1 p : ℕ} (hstep : step prog s = some s1) (hs : s ≠ 0)
    (hpos : ∀ q ∈ prog, 0 < q) :
    ∃ q ∈ prog, q.den ∣ s ∧ s1 * q.den = s * q.num.natAbs ∧
      omega s1 + omega q.den = omega s + omega q.num.natAbs ∧
      s1.factorization p + q.den.factorization p =
        s.factorization p + q.num.natAbs.factorization p := by
  obtain ⟨q, hqmem, hqdvd, rfl⟩ := exists_mem_of_step_eq_some hstep
  have hqpos : 0 < q := hpos q hqmem
  have hnumpos : 0 < q.num.natAbs := Int.natAbs_pos.mpr (Rat.num_pos.mpr hqpos).ne'
  have hmul : s * q.num.natAbs / q.den * q.den = s * q.num.natAbs :=
    Nat.div_mul_cancel (dvd_mul_of_dvd_left hqdvd _)
  have hs1ne : s * q.num.natAbs / q.den ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hmul
    exact (Nat.mul_ne_zero hs hnumpos.ne') hmul.symm
  refine ⟨q, hqmem, hqdvd, hmul, ?_, ?_⟩
  · have h := congrArg omega hmul
    rwa [omega_mul hs1ne q.den_pos.ne', omega_mul hs hnumpos.ne'] at h
  · have h := congrArg Nat.factorization hmul
    rw [Nat.factorization_mul hs1ne q.den_pos.ne', Nat.factorization_mul hs hnumpos.ne'] at h
    have h2 := Finsupp.ext_iff.mp h p
    simpa [Finsupp.add_apply] using h2

lemma run_add (prog : List ℚ) (m n s : ℕ) :
    run prog (m + n) s = (run prog m s).bind (run prog n) := by
  induction m generalizing s with
  | zero => simp [run]
  | succ m ih =>
    show run prog (m + 1 + n) s = _
    rw [show m + 1 + n = (m + n) + 1 by omega]
    simp only [run, ih]
    rw [Option.bind_assoc]

lemma haltsIn_unique {prog : List ℚ} {a b : ℕ} (ha : HaltsIn prog a) (hb : HaltsIn prog b) :
    a = b := by
  obtain ⟨x, hxa, hx⟩ := ha
  obtain ⟨y, hyb, hy⟩ := hb
  rcases lt_trichotomy a b with h | h | h
  · exfalso
    have h1 : run prog b 2 = none := by
      conv_lhs => rw [show b = a + (b - a) by omega]
      rw [run_add, hxa]
      obtain ⟨k, hk⟩ : ∃ k, b - a = k + 1 := ⟨b - a - 1, by omega⟩
      rw [hk]
      simp [run, hx]
    rw [h1] at hyb
    simp at hyb
  · exact h
  · exfalso
    have h1 : run prog a 2 = none := by
      conv_lhs => rw [show a = b + (a - b) by omega]
      rw [run_add, hyb]
      obtain ⟨k, hk⟩ : ∃ k, a - b = k + 1 := ⟨a - b - 1, by omega⟩
      rw [hk]
      simp [run, hy]
    rw [h1] at hxa
    simp at hxa

/-- If some fraction in the program is an integer (denominator `1`), it
applies to every state, so the program can never halt. -/
lemma not_haltsIn_of_den_eq_one {prog : List ℚ} {q : ℚ} (hq : q ∈ prog) (hden : q.den = 1)
    (n : ℕ) : ¬HaltsIn prog n := by
  rintro ⟨t, _, ht⟩
  rw [step_eq_none_iff] at ht
  exact ht q hq (by rw [hden]; exact one_dvd t)

/-- For a positive fraction `q`, its denominator divides the state `s`
iff multiplying `s` by `q` (in `ℚ`) gives a natural number. This is the
usual Fractran applicability condition. -/
lemma den_dvd_iff_exists {q : ℚ} (hq : 0 < q) {s : ℕ} :
    q.den ∣ s ↔ ∃ n : ℕ, (s : ℚ) * q = (n : ℚ) := by
  have hnum : 0 < q.num := Rat.num_pos.mpr hq
  have hnumAbs : (q.num.natAbs : ℚ) = (q.num : ℚ) := by
    rw [Nat.cast_natAbs, abs_of_nonneg]
    exact_mod_cast hnum.le
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨t * q.num.natAbs, ?_⟩
    have h1 : ((q.den * t : ℕ) : ℚ) * q = (t : ℚ) * ((q.den : ℚ) * q) := by push_cast; ring
    rw [h1, Rat.den_mul_eq_num, ← hnumAbs]
    push_cast
    ring
  · rintro ⟨n, hn⟩
    have key : s * q.num.natAbs = n * q.den := by
      have h2 : (s : ℚ) * (q.num : ℚ) = (n : ℚ) * (q.den : ℚ) := by
        have h3 := congrArg (fun x : ℚ => x * (q.den : ℚ)) hn
        rw [mul_assoc, Rat.mul_den_eq_num] at h3
        exact h3
      have h4 : ((s * q.num.natAbs : ℕ) : ℚ) = ((n * q.den : ℕ) : ℚ) := by
        push_cast
        rw [hnumAbs]
        exact h2
      exact_mod_cast h4
    have hdvd : q.den ∣ s * q.num.natAbs := ⟨n, by rw [key]; ring⟩
    exact q.reduced.symm.dvd_of_dvd_mul_right hdvd

lemma le_BBFractran {p f n : ℕ} (h : Attains p f n) : (n : ℕ∞) ≤ BBFractran p f :=
  le_iSup_of_le n (le_iSup_of_le h le_rfl)

lemma BBFractran_le {p f m : ℕ} (h : ∀ n, Attains p f n → n ≤ m) :
    BBFractran p f ≤ (m : ℕ∞) := by
  apply iSup_le
  intro n
  apply iSup_le
  intro hn
  exact_mod_cast h n hn

lemma step_cons_of_not_dvd {a : ℚ} {rest : List ℚ} {s : ℕ} (h : ¬a.den ∣ s) :
    step (a :: rest) s = step rest s := by
  simp [step, h]

/-- The fraction applied first at a state, if any. -/
def appliedFrac (prog : List ℚ) (s : ℕ) : Option ℚ :=
  prog.find? fun q => decide (q.den ∣ s)

lemma step_eq_appliedFrac (prog : List ℚ) (s : ℕ) :
    step prog s = (appliedFrac prog s).map (fun q => s * q.num.natAbs / q.den) :=
  rfl

lemma appliedFrac_append (l1 l2 : List ℚ) (s : ℕ) :
    appliedFrac (l1 ++ l2) s = (appliedFrac l1 s).or (appliedFrac l2 s) := by
  induction l1 with
  | nil => simp [appliedFrac]
  | cons a l1 ih =>
    by_cases h : a.den ∣ s <;> simp [appliedFrac, h]

lemma appliedFrac_filter {l : List ℚ} {p : ℚ → Prop} [DecidablePred p] {s : ℕ} {qstar : ℚ}
    (h : appliedFrac l s = some qstar) (hp : p qstar) :
    appliedFrac (l.filter p) s = some qstar := by
  induction l with
  | nil => simp [appliedFrac] at h
  | cons a l ih =>
    by_cases ha : a.den ∣ s
    · have h1 : appliedFrac (a :: l) s = some a := by simp [appliedFrac, ha]
      rw [h1] at h
      injection h with hqq
      subst hqq
      simp [appliedFrac, ha, hp]
    · have h2 : appliedFrac l s = some qstar := by simpa [appliedFrac, ha] using h
      have ih' := ih h2
      by_cases hpa : p a
      · rw [List.filter_cons_of_pos (by simp [hpa])]
        simpa [appliedFrac, ha] using ih'
      · rw [List.filter_cons_of_neg (by simp [hpa])]
        exact ih'

/-- The list of fractions applied during a run of length `k` from state `s`
(with repetitions, in application order). -/
def appliedInRun (prog : List ℚ) : ℕ → ℕ → List ℚ
  | 0, _ => []
  | k + 1, s => match appliedFrac prog s with
    | none => []
    | some q => q :: appliedInRun prog k (s * q.num.natAbs / q.den)

lemma appliedInRun_succ_some {prog : List ℚ} {k s : ℕ} {q : ℚ}
    (h : appliedFrac prog s = some q) :
    appliedInRun prog (k + 1) s = q :: appliedInRun prog k (s * q.num.natAbs / q.den) := by
  simp [appliedInRun, h]

lemma appliedInRun_succ_none {prog : List ℚ} {k s : ℕ}
    (h : appliedFrac prog s = none) :
    appliedInRun prog (k + 1) s = [] := by
  simp [appliedInRun, h]

lemma mem_appliedInRun_mem {prog : List ℚ} {k s : ℕ} {q : ℚ}
    (h : q ∈ appliedInRun prog k s) : q ∈ prog := by
  induction k generalizing s with
  | zero => simp [appliedInRun] at h
  | succ k ih =>
    cases h' : appliedFrac prog s with
    | none =>
      rw [appliedInRun_succ_none h'] at h
      simp at h
    | some q0 =>
      rw [appliedInRun_succ_some h'] at h
      rcases List.mem_cons.mp h with rfl | h'
      · exact List.mem_of_find?_eq_some h'
      · exact ih h'

lemma exists_run_of_mem_appliedInRun {prog : List ℚ} {k s : ℕ} {q : ℚ}
    (h : q ∈ appliedInRun prog k s) :
    ∃ k' ≤ k, ∃ s', run prog k' s = some s' ∧ appliedFrac prog s' = some q := by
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
      · exact ⟨0, Nat.zero_le _, s, rfl, h'⟩
      · obtain ⟨k', hk', s', hrun, happ⟩ := ih h''
        refine ⟨k' + 1, by omega, s', ?_, happ⟩
        have hstep : step prog s = some (s * q0.num.natAbs / q0.den) := by
          simp [step_eq_appliedFrac, h']
        have h2 : run prog (k' + 1) s = (step prog s).bind (run prog k') := rfl
        rw [h2, hstep, Option.bind_some]
        exact hrun

/-- Filtering a program by any predicate that keeps all fractions applied
during a halting run does not change that run. -/
lemma run_filter_sup {prog : List ℚ} {p : ℚ → Prop} [DecidablePred p] :
    ∀ {k s t : ℕ}, run prog k s = some t → step prog t = none →
      (∀ q ∈ appliedInRun prog k s, p q) →
      run (prog.filter p) k s = some t ∧ step (prog.filter p) t = none := by
  intro k
  induction k with
  | zero =>
    intro s t hrun hstepn _
    have hst : s = t := Option.some.inj hrun
    rw [← hst] at hstepn ⊢
    refine ⟨rfl, ?_⟩
    rw [step_eq_none_iff] at hstepn ⊢
    intro q hq
    exact hstepn q (List.mem_filter.mp hq).1
  | succ k ih =>
    intro s t hrun hstepn hkeep
    have hstep : ∃ s1, step prog s = some s1 ∧ run prog k s1 = some t := by
      have h2 : run prog (k + 1) s = (step prog s).bind (run prog k) := rfl
      rw [h2] at hrun
      exact Option.bind_eq_some_iff.mp hrun
    obtain ⟨s1, hstep1, hrun1⟩ := hstep
    rw [step_eq_appliedFrac] at hstep1
    obtain ⟨qstar, hqstar, hs1eq⟩ := Option.map_eq_some_iff.mp hstep1
    have hqmem : qstar ∈ appliedInRun prog (k + 1) s := by
      rw [appliedInRun_succ_some hqstar]
      exact List.mem_cons_self
    have hpstar : p qstar := hkeep qstar hqmem
    have happf : appliedFrac (prog.filter p) s = some qstar :=
      appliedFrac_filter hqstar hpstar
    have hstepf : step (prog.filter p) s = some s1 := by
      rw [step_eq_appliedFrac, happf]
      exact congrArg some hs1eq
    have hkeep' : ∀ q ∈ appliedInRun prog k s1, p q := by
      intro q hq
      apply hkeep
      rw [← hs1eq] at hq
      rw [appliedInRun_succ_some hqstar]
      exact List.mem_cons_of_mem _ hq
    obtain ⟨hrun2, hstep2⟩ := ih hrun1 hstepn hkeep'
    refine ⟨?_, hstep2⟩
    have h2 : run (prog.filter p) (k + 1) s =
        (step (prog.filter p) s).bind (run (prog.filter p) k) := rfl
    rw [h2, hstepf, Option.bind_some]
    exact hrun2

lemma step_filter_of_removed_inapplicable {l : List ℚ} {p : ℚ → Prop} [DecidablePred p]
    {s : ℕ} (h : ∀ q ∈ l, ¬p q → ¬q.den ∣ s) :
    step (l.filter p) s = step l s := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases hpa : p a
    · by_cases ha : a.den ∣ s
      · rw [List.filter_cons_of_pos (by simp [hpa]), step_cons_of_dvd_left ha,
          step_cons_of_dvd_left ha]
      · have ih' := ih (fun q hq hpq => h q (List.mem_cons_of_mem a hq) hpq)
        rw [List.filter_cons_of_pos (p := fun b => decide (p b)) (by simp [hpa]),
          step_cons_of_not_dvd ha, step_cons_of_not_dvd ha]
        exact ih'
    · have ha : ¬a.den ∣ s := h a (by simp) hpa
      rw [List.filter_cons_of_neg (by simp [hpa]), step_cons_of_not_dvd ha]
      exact ih (fun q hq hpq => h q (List.mem_cons_of_mem a hq) hpq)

/-- First occurrences, in order of first appearance. (Mathlib's
`List.dedup` keeps last occurrences, which does not preserve `step`.) -/
def firstOccurrences : List ℚ → List ℚ
  | [] => []
  | q :: l => q :: (firstOccurrences l).filter (· ≠ q)

lemma mem_firstOccurrences {l : List ℚ} {q : ℚ} :
    q ∈ firstOccurrences l ↔ q ∈ l := by
  induction l with
  | nil => simp [firstOccurrences]
  | cons a l ih =>
    have heq : firstOccurrences (a :: l) = a :: (firstOccurrences l).filter (· ≠ a) := rfl
    rw [heq]
    constructor
    · intro h
      rcases List.mem_cons.mp h with rfl | h'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih.mp (List.mem_filter.mp h').1)
    · intro h
      rcases List.mem_cons.mp h with rfl | h'
      · exact List.mem_cons_self
      · by_cases hqa : q = a
        · subst hqa; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨ih.mpr h', by simp [hqa]⟩)

lemma nodup_firstOccurrences (l : List ℚ) : (firstOccurrences l).Nodup := by
  induction l with
  | nil => simp [firstOccurrences]
  | cons a l ih =>
    have heq : firstOccurrences (a :: l) = a :: (firstOccurrences l).filter (· ≠ a) := rfl
    rw [heq, List.nodup_cons]
    constructor
    · intro hmem
      have h2 := (List.mem_filter.mp hmem).2
      simp at h2
    · exact ih.filter _

lemma length_firstOccurrences (l : List ℚ) :
    (firstOccurrences l).length = l.toFinset.card := by
  have h1 : (firstOccurrences l).toFinset = l.toFinset := by
    ext x
    simp [mem_firstOccurrences]
  rw [← h1]
  exact (List.toFinset_card_of_nodup (nodup_firstOccurrences l)).symm

lemma step_firstOccurrences (l : List ℚ) (s : ℕ) :
    step (firstOccurrences l) s = step l s := by
  induction l generalizing s with
  | nil => simp [firstOccurrences, step]
  | cons a l ih =>
    have heq : firstOccurrences (a :: l) = a :: (firstOccurrences l).filter (· ≠ a) := rfl
    rw [heq]
    by_cases ha : a.den ∣ s
    · rw [step_cons_of_dvd_left ha, step_cons_of_dvd_left ha]
    · simp only [step_cons_of_not_dvd ha]
      rw [step_filter_of_removed_inapplicable (l := firstOccurrences l) (p := (· ≠ a))
        (fun q _ hnotp => by
          by_cases hqa : q = a
          · subst hqa; exact ha
          · exact absurd hqa hnotp), ih]

lemma run_firstOccurrences {l : List ℚ} {k s : ℕ} :
    run (firstOccurrences l) k s = run l k s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => simp only [run, step_firstOccurrences, ih]

lemma run_one (prog : List ℚ) (s : ℕ) : run prog 1 s = step prog s := by
  cases h : step prog s <;> simp [run, h]

lemma run_two (prog : List ℚ) (s : ℕ) :
    run prog 2 s = (step prog s).bind (fun t => step prog t) := by
  cases h : step prog s <;> simp [run, h]

lemma state_ne_zero_of_run {prog : List ℚ} (hpos : ∀ q ∈ prog, 0 < q) :
    ∀ {k s t : ℕ}, s ≠ 0 → run prog k s = some t → t ≠ 0 := by
  intro k
  induction k with
  | zero =>
    intro s t hs hrun
    have hst : s = t := Option.some.inj hrun
    rw [← hst]; exact hs
  | succ k ih =>
    intro s t hs hrun
    have hstep : ∃ s1, step prog s = some s1 ∧ run prog k s1 = some t := by
      have h2 : run prog (k + 1) s = (step prog s).bind (run prog k) := rfl
      rw [h2] at hrun
      exact Option.bind_eq_some_iff.mp hrun
    obtain ⟨s1, hstep1, hrun1⟩ := hstep
    obtain ⟨q, hqmem, hqdvd, hs1eq⟩ := exists_mem_of_step_eq_some hstep1
    have hs1ne : s1 ≠ 0 := by
      have hmul : s1 * q.den = s * q.num.natAbs := by
        rw [hs1eq]
        exact Nat.div_mul_cancel (dvd_mul_of_dvd_left hqdvd _)
      intro h0
      rw [h0, zero_mul] at hmul
      exact (Nat.mul_ne_zero hs
        (Int.natAbs_pos.mpr (Rat.num_pos.mpr (hpos q hqmem)).ne').ne') hmul.symm
    exact ih hs1ne hrun1

lemma length_le_sum_map {l : List ℚ} {f : ℚ → ℕ} (h : ∀ q ∈ l, 1 ≤ f q) :
    l.length ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha : 1 ≤ f a := h a (by simp)
    have ih' := ih (fun q hq => h q (List.mem_cons_of_mem a hq))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

lemma eq_one_of_sum_eq_length {l : List ℚ} {f : ℚ → ℕ} (h : ∀ q ∈ l, 1 ≤ f q)
    (hsum : (l.map f).sum = l.length) {q : ℚ} (hq : q ∈ l) : f q = 1 := by
  induction l with
  | nil => simp at hq
  | cons a l ih =>
    have ha : 1 ≤ f a := h a (by simp)
    have htail_ge : l.length ≤ (l.map f).sum :=
      length_le_sum_map (fun q hq => h q (List.mem_cons_of_mem a hq))
    simp only [List.map_cons, List.sum_cons, List.length_cons] at hsum
    rcases List.mem_cons.mp hq with rfl | hq'
    · omega
    · have htail : (l.map f).sum = l.length := by omega
      exact ih (fun q hq => h q (List.mem_cons_of_mem a hq)) htail hq'

lemma exists_eq_one_of_sum_eq_one {l : List ℚ} {f : ℚ → ℕ}
    (hsum : (l.map f).sum = 1) : ∃ q ∈ l, f q = 1 := by
  induction l with
  | nil => simp at hsum
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons] at hsum ⊢
    by_cases ha : f a = 1
    · exact ⟨a, by simp, ha⟩
    · have htail : (l.map f).sum = 1 := by omega
      obtain ⟨q, hq, hq1⟩ := ih htail
      exact ⟨q, List.mem_cons_of_mem a hq, hq1⟩

lemma le_sum_map_of_mem {l : List ℚ} {f : ℚ → ℕ} {q : ℚ} (hq : q ∈ l) :
    f q ≤ (l.map f).sum :=
  List.single_le_sum (fun x _ => Nat.zero_le x) (f q) (List.mem_map_of_mem hq)

lemma two_le_sum_map_of_ne {l : List ℚ} {f : ℚ → ℕ} {a b : ℚ}
    (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) (ha1 : f a = 1) (hb1 : f b = 1) :
    2 ≤ (l.map f).sum := by
  induction l with
  | nil => simp at ha
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact absurd rfl hne
      · have hle : f b ≤ (l.map f).sum := le_sum_map_of_mem hb'
        omega
    · rcases List.mem_cons.mp hb with rfl | hb'
      · have hle : f a ≤ (l.map f).sum := le_sum_map_of_mem ha'
        omega
      · have h2 := ih ha' hb'
        omega

lemma eq_of_sum_eq_one {l : List ℚ} {f : ℚ → ℕ} (hsum : (l.map f).sum = 1)
    {a b : ℚ} (ha : a ∈ l) (hb : b ∈ l) (ha1 : f a = 1) (hb1 : f b = 1) : a = b := by
  by_contra hne
  have h2 := two_le_sum_map_of_ne ha hb hne ha1 hb1
  omega

lemma primesUsed_eq_sum_add (prog : List ℚ) :
    primesUsed prog = (prog.map fun q => omega q.num.natAbs).sum +
      (prog.map fun q => omega q.den).sum := by
  unfold primesUsed
  exact List.sum_map_add

lemma one_le_omega_den_of_haltsIn {prog : List ℚ} {n : ℕ} (hhalt : HaltsIn prog n)
    {q : ℚ} (hq : q ∈ prog) : 1 ≤ omega q.den := by
  by_contra hlt
  have h0 : omega q.den = 0 := by omega
  have hden : q.den = 1 := (omega_eq_zero q.den_pos.ne').mp h0
  exact not_haltsIn_of_den_eq_one hq hden n hhalt

/-- Choose `c+1` distinct prime slots, slot `0` being `2`, covering `S`. -/
lemma exists_slots {c : ℕ} {S : Finset ℕ} (hS2 : 2 ∈ S)
    (hSprime : ∀ p ∈ S, p.Prime) (hcard : S.card ≤ c + 1) :
    ∃ slot : Fin (c + 1) → ℕ, Function.Injective slot ∧ slot 0 = 2 ∧
      (∀ p ∈ S, ∃ j, slot j = p) ∧ ∀ j, (slot j).Prime := by
  have key : ∀ m : ℕ, ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → S.card + m = c + 1 →
      ∃ S' : Finset ℕ, S ⊆ S' ∧ S'.card = c + 1 ∧ ∀ p ∈ S', p.Prime := by
    intro m
    induction m with
    | zero =>
      intro S hSprime hcardS
      exact ⟨S, Finset.Subset.refl S, by omega, hSprime⟩
    | succ m ih =>
      intro S hSprime hcardS
      obtain ⟨ℓ, hℓge, hℓprime⟩ := Nat.exists_infinite_primes (∑ p ∈ S, p + 1)
      have hℓnotmem : ℓ ∉ S := by
        intro hmem
        have hle : ℓ ≤ ∑ p ∈ S, p :=
          Finset.single_le_sum (fun x _ => Nat.zero_le x) hmem
        omega
      have hcard' : (insert ℓ S).card = S.card + 1 := Finset.card_insert_of_notMem hℓnotmem
      obtain ⟨S'', hsub, hcard'', hprime''⟩ := ih (insert ℓ S) (by
        intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hp
        · exact hℓprime
        · exact hSprime p hp) (by omega)
      exact ⟨S'', Finset.Subset.trans (Finset.subset_insert ℓ S) hsub, hcard'', hprime''⟩
  obtain ⟨S', hSS', hcard', hS'prime⟩ := key (c + 1 - S.card) S hSprime (by omega)
  have hS'2 : 2 ∈ S' := hSS' hS2
  have hslotinj : Function.Injective (S'.orderEmbOfFin hcard') :=
    (S'.orderEmbOfFin hcard').strictMono.injective
  have hsurj : ∀ p ∈ S', ∃ j, (S'.orderEmbOfFin hcard') j = p := by
    have himage : Finset.univ.image (S'.orderEmbOfFin hcard') = S' := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.orderEmbOfFin_mem _ _ _
      · rw [Finset.card_image_of_injective _ hslotinj, Finset.card_univ, Fintype.card_fin,
          hcard']
    intro p hp
    have hp' : p ∈ Finset.univ.image (S'.orderEmbOfFin hcard') := by
      rw [himage]; exact hp
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hp'
    exact ⟨j, hj⟩
  refine ⟨⇑(S'.orderEmbOfFin hcard'), hslotinj, ?_, ?_, ?_⟩
  · have h0mem : (S'.orderEmbOfFin hcard') 0 ∈ S' := Finset.orderEmbOfFin_mem _ _ _
    have h0prime : ((S'.orderEmbOfFin hcard') 0).Prime := hS'prime _ h0mem
    obtain ⟨j, hj⟩ := hsurj 2 hS'2
    have hmono : (S'.orderEmbOfFin hcard') 0 ≤ (S'.orderEmbOfFin hcard') j :=
      (S'.orderEmbOfFin hcard').strictMono.monotone (Fin.zero_le j)
    have hle2 : 2 ≤ (S'.orderEmbOfFin hcard') 0 := h0prime.two_le
    omega
  · intro p hp
    exact hsurj p (hSS' hp)
  · intro j
    exact hS'prime _ (Finset.orderEmbOfFin_mem _ _ _)



lemma sublist_firstOccurrences (l : List ℚ) : List.Sublist (firstOccurrences l) l := by
  induction l with
  | nil => exact List.Sublist.slnil
  | cons a l ih =>
    have heq : firstOccurrences (a :: l) = a :: (firstOccurrences l).filter (· ≠ a) := rfl
    rw [heq]
    apply List.Sublist.cons_cons
    exact List.filter_sublist.trans ih

lemma sublist_sum_map_le {l₁ l₂ : List ℚ} (h : List.Sublist l₁ l₂) (f : ℚ → ℕ) :
    (l₁.map f).sum ≤ (l₂.map f).sum := by
  induction h with
  | slnil => simp
  | cons a _ ih =>
    simp only [List.map_cons, List.sum_cons]
    omega
  | cons_cons a _ ih =>
    simp only [List.map_cons, List.sum_cons]
    omega

lemma sum_map_sub_one {l : List ℚ} {f : ℚ → ℕ} (h : ∀ q ∈ l, 1 ≤ f q) :
    ((l.map fun q => f q - 1).sum) = (l.map f).sum - l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha : 1 ≤ f a := h a (by simp)
    have ih' := ih (fun q hq => h q (List.mem_cons_of_mem a hq))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have hlen : l.length ≤ (l.map f).sum :=
      length_le_sum_map (fun q hq => h q (List.mem_cons_of_mem a hq))
    omega



lemma sum_map_two_sub_int {l : List ℚ} (f : ℚ → ℕ) :
    ((l.map fun q => 2 - ((f q : ℕ) : ℤ)).sum) =
      2 * (l.length : ℤ) - (((l.map f).sum : ℕ) : ℤ) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    push_cast at ih ⊢
    omega

lemma sum_ite_eq_filter_length_int {l : List ℚ} {p : ℚ → Prop} [DecidablePred p] :
    ((l.map fun q => if p q then (1 : ℤ) else 0).sum) = ((l.filter p).length : ℤ) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases ha : p a
    · simp only [List.map_cons, List.sum_cons,
        List.filter_cons_of_pos (p := fun b => decide (p b)) (decide_eq_true ha),
        List.length_cons, ha, ite_true, Nat.cast_add, Nat.cast_one]
      omega
    · simp only [List.map_cons, List.sum_cons,
        List.filter_cons_of_neg (p := fun b => decide (p b)) (a := a) (by simp [ha]), ha,
        ite_false, zero_add]
      exact ih


lemma appliedFrac_eq_none_iff {l : List ℚ} {s : ℕ} :
    appliedFrac l s = none ↔ ∀ q ∈ l, ¬q.den ∣ s := by
  rw [← Option.map_eq_none_iff, ← step_eq_appliedFrac]
  exact step_eq_none_iff

lemma appliedFrac_firstOccurrences (l : List ℚ) (s : ℕ) :
    appliedFrac (firstOccurrences l) s = appliedFrac l s := by
  induction l with
  | nil => simp [firstOccurrences, appliedFrac]
  | cons a l ih =>
    have heq : firstOccurrences (a :: l) = a :: (firstOccurrences l).filter (· ≠ a) := rfl
    rw [heq]
    by_cases ha : a.den ∣ s
    · simp [appliedFrac, ha]
    · have h1 : appliedFrac (a :: (firstOccurrences l).filter (· ≠ a)) s =
          appliedFrac ((firstOccurrences l).filter (· ≠ a)) s := by simp [appliedFrac, ha]
      have h2 : appliedFrac (a :: l) s = appliedFrac l s := by simp [appliedFrac, ha]
      rw [h1, h2, ← ih]
      cases happ : appliedFrac (firstOccurrences l) s with
      | none =>
        rw [appliedFrac_eq_none_iff] at happ ⊢
        intro q hq
        exact happ q (List.mem_filter.mp hq).1
      | some qstar =>
        have hqne : qstar ≠ a := by
          intro heq2
          apply ha
          rw [← heq2]
          exact of_decide_eq_true (List.find?_some (p := fun (q : ℚ) => decide (q.den ∣ s)) happ)
        exact appliedFrac_filter happ hqne

lemma appliedInRun_firstOccurrences {l : List ℚ} {k s : ℕ} :
    appliedInRun (firstOccurrences l) k s = appliedInRun l k s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    cases happ : appliedFrac l s with
    | none =>
      rw [appliedInRun_succ_none (by rw [appliedFrac_firstOccurrences]; exact happ),
        appliedInRun_succ_none happ]
    | some q =>
      rw [appliedInRun_succ_some (by rw [appliedFrac_firstOccurrences]; exact happ),
        appliedInRun_succ_some happ]
      congr 1
      exact ih

lemma appliedInRun_filter_eq {prog : List ℚ} {p : ℚ → Prop} [DecidablePred p] :
    ∀ {k s t : ℕ}, run prog k s = some t → step prog t = none →
      (∀ q ∈ appliedInRun prog k s, p q) →
      appliedInRun (prog.filter p) k s = appliedInRun prog k s := by
  intro k
  induction k with
  | zero => intro s t _ _ _; rfl
  | succ k ih =>
    intro s t hrun hstepn hkeep
    have hstep : ∃ s1, step prog s = some s1 ∧ run prog k s1 = some t := by
      have h2 : run prog (k + 1) s = (step prog s).bind (run prog k) := rfl
      rw [h2] at hrun
      exact Option.bind_eq_some_iff.mp hrun
    obtain ⟨s1, hstep1, hrun1⟩ := hstep
    rw [step_eq_appliedFrac] at hstep1
    obtain ⟨qstar, hqstar, hs1eq⟩ := Option.map_eq_some_iff.mp hstep1
    have hs1eq' : s * qstar.num.natAbs / qstar.den = s1 := hs1eq
    have hqmem : qstar ∈ appliedInRun prog (k + 1) s := by
      rw [appliedInRun_succ_some hqstar]
      exact List.mem_cons_self
    have happf : appliedFrac (prog.filter p) s = some qstar :=
      appliedFrac_filter hqstar (hkeep qstar hqmem)
    rw [appliedInRun_succ_some happf, appliedInRun_succ_some hqstar]
    congr 1
    apply ih
    · rwa [hs1eq']
    · exact hstepn
    · intro q hq
      apply hkeep
      rw [appliedInRun_succ_some hqstar]
      exact List.mem_cons_of_mem _ hq

lemma length_appliedInRun_of_run {prog : List ℚ} :
    ∀ {k s t : ℕ}, run prog k s = some t → step prog t = none →
      (appliedInRun prog k s).length = k := by
  intro k
  induction k with
  | zero => intro s t _ _; rfl
  | succ k ih =>
    intro s t hrun hstepn
    have hstep : ∃ s1, step prog s = some s1 ∧ run prog k s1 = some t := by
      have h2 : run prog (k + 1) s = (step prog s).bind (run prog k) := rfl
      rw [h2] at hrun
      exact Option.bind_eq_some_iff.mp hrun
    obtain ⟨s1, hstep1, hrun1⟩ := hstep
    rw [step_eq_appliedFrac] at hstep1
    obtain ⟨q, hq, hs1eq⟩ := Option.map_eq_some_iff.mp hstep1
    have hs1eq' : s * q.num.natAbs / q.den = s1 := hs1eq
    rw [appliedInRun_succ_some hq, hs1eq']
    simp only [List.length_cons]
    rw [ih hrun1 hstepn]

lemma eq_of_sum_eq_of_le {l : List ℚ} {f g : ℚ → ℤ}
    (hle : ∀ q ∈ l, f q ≤ g q) (heq : (l.map f).sum = (l.map g).sum) :
    ∀ q ∈ l, f q = g q := by
  induction l with
  | nil => intro q hq; simp at hq
  | cons a l ih =>
    have hle_tail : ∀ q ∈ l, f q ≤ g q :=
      fun q hq => hle q (List.mem_cons_of_mem a hq)
    have hsum_tail : ((l.map f).sum) ≤ ((l.map g).sum) := List.sum_le_sum hle_tail
    simp only [List.map_cons, List.sum_cons] at heq
    have ha_le : f a ≤ g a := hle a (by simp)
    have ha_eq : f a = g a := by omega
    have htail_eq : (l.map f).sum = (l.map g).sum := by omega
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ha_eq
    · exact ih hle_tail htail_eq q hq

lemma sum_map_eq_length_filter {l : List ℚ} {f : ℚ → ℕ} (h : ∀ q ∈ l, f q ≤ 1) :
    ((l.map f).sum) = (l.filter fun q => f q = 1).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ih' := ih (fun q hq => h q (List.mem_cons_of_mem a hq))
    have ha : f a ≤ 1 := h a (by simp)
    by_cases ha1 : f a = 1
    · simp only [List.map_cons, List.sum_cons,
        List.filter_cons_of_pos (p := fun q => decide (f q = 1)) (decide_eq_true ha1),
        List.length_cons, ha1]
      omega
    · have ha0 : f a = 0 := by omega
      simp only [List.map_cons, List.sum_cons,
        List.filter_cons_of_neg (p := fun q => decide (f q = 1)) (a := a) (by simp [ha1]),
        ha0]
      omega


end Fractran
