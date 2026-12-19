import AI.Fractran.Lemmas
import AI.Fractran.Bounded.Used
import AI.Fractran.Bounded.Matrix
import Mathlib.Tactic

/-!
# Fractran busy beaver: boundedness in the number of fractions

Fix the offset `c` and let the number of fractions `n` grow, considering
programs with `n + c` primes used and `n` fractions.  The champions table
suggests that the maximum runtime then stops growing: it "reaches a
maximum runtime" (the table conjectures eventual constancy for
`c ≤ 7`, with values `1, 2, 3, 5, 7, 11, 16, 28`).

We formalize that observation here as the predicates `Bounded` and
`EventuallyConstant`.  For general `c` we prove the reduction
`eventuallyConstant_of_bounded`: the values are monotone in `n`
(by padding a program with an unused fraction `1/ℓ`), so boundedness
implies eventual constancy.  We then prove `EventuallyConstant` for
`c = 0` (value `1`) and `c = 1` (value `2`), hence also `Bounded` for
those offsets.  The key counting idea for the upper bounds: in a halting
program every denominator is nontrivial, so if `α q = Ω(num q)` and
`β q = Ω(den q)` then `Σ α q ≤ c`; each step either decreases `Ω(state)`
or applies a numerator-prime fraction, and there are only boundedly
many of the latter available.  For general `c`, `bounded_all` below
proves `Bounded c` by extracting the used subprogram (`Used.lean`:
only boundedly many distinct fractions are ever applied) and bounding
its runtime over finitely many slot matrices (`Matrix.lean`).
-/

namespace Fractran

/-- For fixed offset `c`, the values `BBFractran (n + c) n` are bounded
as `n` varies. -/
def Bounded (c : ℕ) : Prop :=
  ∃ B : ℕ, ∀ n, BBFractran (n + c) n ≤ (B : ℕ∞)

/-- For fixed offset `c`, the values `BBFractran (n + c) n` are
eventually constant as `n` varies. -/
def EventuallyConstant (c : ℕ) : Prop :=
  ∃ B N : ℕ, ∀ n ≥ N, BBFractran (n + c) n = (B : ℕ∞)

/-- If every fraction has numerator `1` (i.e. `Ω(num) = 0`) and every
denominator is nontrivial, every step strictly decreases `Ω(state)`, so
a run of length `k` from state `s` gives `k ≤ Ω s`. -/
lemma runtime_le_omega {prog : List ℚ} (hpos : ∀ q ∈ prog, 0 < q)
    (hα0 : ∀ q ∈ prog, omega q.num.natAbs = 0)
    (hβ : ∀ q ∈ prog, 1 ≤ omega q.den) :
    ∀ {k s t : ℕ}, s ≠ 0 → run prog k s = some t → k ≤ omega s := by
  intro k
  induction k with
  | zero => intro s t _ _; exact Nat.zero_le _
  | succ k ih =>
    intro s t hs hrun
    have hstep : ∃ s1, step prog s = some s1 ∧ run prog k s1 = some t := by
      have h2 : run prog (k + 1) s = (step prog s).bind (run prog k) := rfl
      rw [h2] at hrun
      exact Option.bind_eq_some_iff.mp hrun
    obtain ⟨s1, hstep1, hrun1⟩ := hstep
    obtain ⟨q, hqmem, -, hmul, hω, -⟩ := step_arith hstep1 hs hpos (p := 0)
    have hqpos : 0 < q := hpos q hqmem
    have hnumne : q.num.natAbs ≠ 0 :=
      (Int.natAbs_pos.mpr (Rat.num_pos.mpr hqpos).ne').ne'
    have hs1ne : s1 ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hmul
      exact (Nat.mul_ne_zero hs hnumne) hmul.symm
    have hβq : 1 ≤ omega q.den := hβ q hqmem
    have hαq : omega q.num.natAbs = 0 := hα0 q hqmem
    have hik := ih hs1ne hrun1
    omega

/-- The `c = 1` counting bound: if every denominator is prime
(`Ω(den) = 1`), at most one fraction (up to equality) has a prime
numerator, and all others have numerator `1`, then a run of length `k`
from state `s` satisfies `k ≤ Ω s + (exponent of qstar.den in s)`.
The distinguished fraction can apply only while that exponent is
positive, and it never increases. -/
lemma runtime_le_omega_add_fact {prog : List ℚ} {qstar : ℚ}
    (hpos : ∀ q ∈ prog, 0 < q)
    (hβ : ∀ q ∈ prog, omega q.den = 1)
    (hαle : ∀ q ∈ prog, omega q.num.natAbs ≤ 1)
    (huniq : ∀ q ∈ prog, omega q.num.natAbs = 1 → q = qstar)
    (hqstar : qstar ∈ prog) (hαstar : omega qstar.num.natAbs = 1) :
    ∀ {k s t : ℕ}, s ≠ 0 → run prog k s = some t →
      k ≤ omega s + s.factorization qstar.den := by
  have hbprime : qstar.den.Prime := prime_of_omega_eq_one (hβ qstar hqstar)
  intro k
  induction k with
  | zero => intro s t _ _; exact Nat.zero_le _
  | succ k ih =>
    intro s t hs hrun
    have hstep : ∃ s1, step prog s = some s1 ∧ run prog k s1 = some t := by
      have h2 : run prog (k + 1) s = (step prog s).bind (run prog k) := rfl
      rw [h2] at hrun
      exact Option.bind_eq_some_iff.mp hrun
    obtain ⟨s1, hstep1, hrun1⟩ := hstep
    obtain ⟨q, hqmem, -, hmul, hω, hfact⟩ :=
      step_arith hstep1 hs hpos (p := qstar.den)
    have hqpos : 0 < q := hpos q hqmem
    have hnumne : q.num.natAbs ≠ 0 :=
      (Int.natAbs_pos.mpr (Rat.num_pos.mpr hqpos).ne').ne'
    have hs1ne : s1 ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hmul
      exact (Nat.mul_ne_zero hs hnumne) hmul.symm
    have hβq : omega q.den = 1 := hβ q hqmem
    by_cases hαq1 : omega q.num.natAbs = 1
    · -- The distinguished fraction `qstar` applies: `Ω` is unchanged and
      -- the exponent of `qstar.den` drops by one.
      have hqq : q = qstar := huniq q hqmem hαq1
      rw [hqq] at hfact
      have hωs1 : omega s1 = omega s := by omega
      have hfactden : qstar.den.factorization qstar.den = 1 := by
        rw [hbprime.factorization]
        exact Finsupp.single_eq_same
      have hℓprime : qstar.num.natAbs.Prime := prime_of_omega_eq_one hαstar
      have hℓne : qstar.num.natAbs ≠ qstar.den := by
        intro heq
        have hcop := qstar.reduced
        rw [heq] at hcop
        have hgcd : Nat.gcd qstar.den qstar.den = 1 := hcop
        rw [Nat.gcd_self] at hgcd
        exact hbprime.ne_one hgcd
      have hfactnum : qstar.num.natAbs.factorization qstar.den = 0 := by
        rw [hℓprime.factorization]
        exact Finsupp.single_eq_of_ne (fun h => hℓne h.symm)
      rw [hfactden, hfactnum] at hfact
      have hik := ih hs1ne hrun1
      omega
    · -- Any other fraction has numerator `1`: `Ω` drops by one and the
      -- exponent of `qstar.den` does not increase.
      have hαq0 : omega q.num.natAbs = 0 := by
        have hle := hαle q hqmem
        omega
      have hnum1 : q.num.natAbs = 1 := (omega_eq_zero hnumne).mp hαq0
      rw [hnum1, Nat.factorization_one] at hfact
      simp only [Finsupp.zero_apply] at hfact
      have hfactle : s1.factorization qstar.den ≤ s.factorization qstar.den := by omega
      have hik := ih hs1ne hrun1
      omega

/-- Upper bound for offset `0`: halting programs with
`primesUsed = length` halt in at most 1 step. -/
lemma haltsIn_le_one_c0 {prog : List ℚ} (hpos : ∀ q ∈ prog, 0 < q)
    (hp : primesUsed prog = prog.length) {k : ℕ} (hhalt : HaltsIn prog k) : k ≤ 1 := by
  have hβge : ∀ q ∈ prog, 1 ≤ omega q.den :=
    fun q hq => one_le_omega_den_of_haltsIn hhalt hq
  have hsum : (prog.map fun q => omega q.num.natAbs).sum +
      (prog.map fun q => omega q.den).sum = prog.length := by
    rw [← primesUsed_eq_sum_add]; exact hp
  have hβsum_ge : prog.length ≤ (prog.map fun q => omega q.den).sum :=
    length_le_sum_map hβge
  have hαsum : (prog.map fun q => omega q.num.natAbs).sum = 0 := by omega
  have hα0 : ∀ q ∈ prog, omega q.num.natAbs = 0 := by
    intro q hq
    have hle := le_sum_map_of_mem (f := fun q => omega q.num.natAbs) hq
    omega
  obtain ⟨t, hrun, -⟩ := hhalt
  have hk := runtime_le_omega hpos hα0 hβge (by norm_num) hrun
  rwa [omega_prime Nat.prime_two] at hk

/-- Upper bound for offset `1`: halting programs with
`primesUsed = length + 1` halt in at most 2 steps. -/
lemma haltsIn_le_two_c1 {prog : List ℚ} (hpos : ∀ q ∈ prog, 0 < q)
    (hp : primesUsed prog = prog.length + 1) {k : ℕ} (hhalt : HaltsIn prog k) : k ≤ 2 := by
  have hβge : ∀ q ∈ prog, 1 ≤ omega q.den :=
    fun q hq => one_le_omega_den_of_haltsIn hhalt hq
  have hsum : (prog.map fun q => omega q.num.natAbs).sum +
      (prog.map fun q => omega q.den).sum = prog.length + 1 := by
    rw [← primesUsed_eq_sum_add]; exact hp
  have hβsum_ge : prog.length ≤ (prog.map fun q => omega q.den).sum :=
    length_le_sum_map hβge
  obtain ⟨t, hrun, -⟩ := hhalt
  by_cases hαsum0 : (prog.map fun q => omega q.num.natAbs).sum = 0
  · have hα0 : ∀ q ∈ prog, omega q.num.natAbs = 0 := by
      intro q hq
      have hle := le_sum_map_of_mem (f := fun q => omega q.num.natAbs) hq
      omega
    have hk := runtime_le_omega hpos hα0 hβge (by norm_num) hrun
    rw [omega_prime Nat.prime_two] at hk
    omega
  · have hαsum1 : (prog.map fun q => omega q.num.natAbs).sum = 1 := by omega
    have hβsum : (prog.map fun q => omega q.den).sum = prog.length := by omega
    have hβall : ∀ q ∈ prog, omega q.den = 1 :=
      fun q hq => eq_one_of_sum_eq_length hβge hβsum hq
    have hαle : ∀ q ∈ prog, omega q.num.natAbs ≤ 1 := by
      intro q hq
      have hle := le_sum_map_of_mem (f := fun q => omega q.num.natAbs) hq
      omega
    obtain ⟨qstar, hqstarmem, hαstar⟩ := exists_eq_one_of_sum_eq_one hαsum1
    have huniq : ∀ q ∈ prog, omega q.num.natAbs = 1 → q = qstar :=
      fun q hq hαq => eq_of_sum_eq_one hαsum1 hq hqstarmem hαq hαstar
    have hbprime : qstar.den.Prime := prime_of_omega_eq_one (hβall qstar hqstarmem)
    have hfact2 : (2 : ℕ).factorization qstar.den ≤ 1 := by
      rw [Nat.prime_two.factorization]
      by_cases hb : qstar.den = 2
      · simp [hb]
      · simp [show ¬(2 : ℕ) = qstar.den by omega]
    have hk := runtime_le_omega_add_fact hpos hβall hαle huniq hqstarmem hαstar
      (by norm_num) hrun
    rw [omega_prime Nat.prime_two] at hk
    omega

/-- Attainment for offset `0`: `n` copies of `1/2` halt in 1 step. -/
lemma attains_c0 {n : ℕ} (hn : 1 ≤ n) : Attains n n 1 := by
  refine ⟨List.replicate n (1 / 2 : ℚ), List.length_replicate, ?_, ?_, ?_⟩
  · have h2 : omega 2 = 1 := omega_prime (by norm_num)
    norm_num [primesUsed, List.map_replicate, List.sum_replicate, h2, omega_one]
  · intro q hq
    rw [List.mem_replicate] at hq
    rw [hq.2]
    norm_num
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have hprog : List.replicate (m + 1) (1 / 2 : ℚ) =
        (1 / 2 : ℚ) :: List.replicate m (1 / 2 : ℚ) := rfl
    refine ⟨1, ?_, ?_⟩
    · rw [run_one, hprog, step_cons_of_dvd_left (by norm_num)]
      norm_num
    · rw [step_eq_none_iff, hprog]
      intro q hq
      rw [List.mem_cons] at hq
      rcases hq with rfl | hq
      · norm_num
      · rw [List.mem_replicate] at hq
        rw [hq.2]
        norm_num

/-- Attainment for offset `1` (`n ≥ 2`): `[3/2, 1/3]` followed by
`n - 2` copies of `1/2` halts in 2 steps. -/
lemma attains_c1 {n : ℕ} (hn : 2 ≤ n) : Attains (n + 1) n 2 := by
  refine ⟨(3 / 2 : ℚ) :: (1 / 3 : ℚ) :: List.replicate (n - 2) (1 / 2 : ℚ), ?_, ?_, ?_, ?_⟩
  · simp only [List.length_cons, List.length_replicate]
    omega
  · have h2 : omega 2 = 1 := omega_prime (by norm_num)
    have h3 : omega 3 = 1 := omega_prime (by norm_num)
    unfold primesUsed
    simp only [List.map_cons, List.sum_cons, List.map_replicate, List.sum_replicate]
    norm_num [h2, h3, omega_one]
    omega
  · intro q hq
    simp only [List.mem_cons, List.mem_replicate] at hq
    rcases hq with rfl | rfl | ⟨-, rfl⟩ <;> norm_num
  · refine ⟨1, ?_, ?_⟩
    · rw [run_two,
        step_cons_of_dvd_left (by norm_num : (3 / 2 : ℚ).den ∣ 2), Option.bind_some]
      norm_num [step_cons_of_dvd_right (by norm_num : ¬(3 / 2 : ℚ).den ∣ 3)
        (by norm_num : (1 / 3 : ℚ).den ∣ 3)]
    · rw [step_eq_none_iff]
      intro q hq
      simp only [List.mem_cons, List.mem_replicate] at hq
      rcases hq with rfl | rfl | ⟨-, rfl⟩ <;> norm_num

/-- Offset `0` is eventually constant, with value `1`. -/
theorem eventuallyConstant_zero : EventuallyConstant 0 := by
  refine ⟨1, 1, ?_⟩
  intro n hn
  show BBFractran n n = _
  apply le_antisymm
  · apply BBFractran_le
    intro k hk
    obtain ⟨prog, hlen, hp, hpos, hhalt⟩ := hk
    have hp' : primesUsed prog = prog.length := by rw [hp, hlen]
    exact haltsIn_le_one_c0 hpos hp' hhalt
  · exact le_BBFractran (attains_c0 hn)

/-- Offset `1` is eventually constant, with value `2`. -/
theorem eventuallyConstant_one : EventuallyConstant 1 := by
  refine ⟨2, 2, ?_⟩
  intro n hn
  apply le_antisymm
  · apply BBFractran_le
    intro k hk
    obtain ⟨prog, hlen, hp, hpos, hhalt⟩ := hk
    have hp' : primesUsed prog = prog.length + 1 := by rw [hp, hlen]
    exact haltsIn_le_two_c1 hpos hp' hhalt
  · exact le_BBFractran (attains_c1 hn)

/-- Appending a fraction that does not apply at the halting state does
not change a halting run. -/
lemma run_append {prog : List ℚ} {x : ℚ} :
    ∀ {k s t : ℕ}, run prog k s = some t → step prog t = none → ¬x.den ∣ t →
      run (prog ++ [x]) k s = some t ∧ step (prog ++ [x]) t = none := by
  intro k
  induction k with
  | zero =>
    intro s t hrun hstepn hx
    have hst : s = t := Option.some.inj hrun
    rw [← hst] at hstepn hx ⊢
    refine ⟨rfl, ?_⟩
    have h1 : appliedFrac prog s = none := by
      have h2 := hstepn
      rw [step_eq_appliedFrac] at h2
      exact Option.map_eq_none_iff.mp h2
    have h2 : appliedFrac [x] s = none := by simp [appliedFrac, hx]
    rw [step_eq_appliedFrac, appliedFrac_append, h1, h2]
    simp
  | succ k ih =>
    intro s t hrun hstepn hx
    have hstep : ∃ s1, step prog s = some s1 ∧ run prog k s1 = some t := by
      have h2 : run prog (k + 1) s = (step prog s).bind (run prog k) := rfl
      rw [h2] at hrun
      exact Option.bind_eq_some_iff.mp hrun
    obtain ⟨s1, hstep1, hrun1⟩ := hstep
    have hstepapp : step (prog ++ [x]) s = some s1 := by
      rw [step_eq_appliedFrac] at hstep1 ⊢
      obtain ⟨q, hq, hqeq⟩ := Option.map_eq_some_iff.mp hstep1
      rw [appliedFrac_append, hq]
      exact congrArg some hqeq
    obtain ⟨hrun2, hstep2⟩ := ih hrun1 hstepn hx
    refine ⟨?_, hstep2⟩
    have h2 : run (prog ++ [x]) (k + 1) s =
        (step (prog ++ [x]) s).bind (run (prog ++ [x]) k) := rfl
    rw [h2, hstepapp, Option.bind_some]
    exact hrun2

/-- Padding: append `1/ℓ` for a prime `ℓ` not dividing the halting
state; the runtime is unchanged, while primes used and fractions
both increase by one. -/
lemma attains_pad {p f k : ℕ} (h : Attains p f k) : Attains (p + 1) (f + 1) k := by
  obtain ⟨prog, hlen, hp, hpos, t, hrun, hstepn⟩ := h
  have htne : t ≠ 0 := state_ne_zero_of_run hpos (by norm_num) hrun
  obtain ⟨ℓ, hℓge, hℓprime⟩ := Nat.exists_infinite_primes (t + 1)
  have hℓpos : 0 < ℓ := hℓprime.pos
  have hxden : ((1 : ℚ) / (ℓ : ℚ)).den = ℓ := by norm_num [hℓpos.ne']
  have hxnum : ((1 : ℚ) / (ℓ : ℚ)).num.natAbs = 1 := by
    norm_num [hℓpos.ne']
    rw [Int.sign_eq_one_of_pos]
    · rfl
    · exact_mod_cast hℓpos
  have hxdvd : ¬((1 : ℚ) / (ℓ : ℚ)).den ∣ t := by
    rw [hxden]
    intro hdvd
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero htne) hdvd
    omega
  obtain ⟨hrun2, hstep2⟩ := run_append hrun hstepn hxdvd
  refine ⟨prog ++ [(1 : ℚ) / (ℓ : ℚ)], ?_, ?_, ?_, t, hrun2, hstep2⟩
  · simp [List.length_append, hlen]
  · have hx : omega ((1 : ℚ) / (ℓ : ℚ)).num.natAbs + omega ((1 : ℚ) / (ℓ : ℚ)).den = 1 := by
      rw [hxnum, hxden, omega_one, omega_prime hℓprime]
    simp only [primesUsed, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero] at hp ⊢
    omega
  · intro q hq
    rw [List.mem_append] at hq
    rcases hq with hq | hq
    · exact hpos q hq
    · simp at hq
      rw [hq]
      exact inv_pos.mpr (show (0 : ℚ) < (ℓ : ℚ) by exact_mod_cast hℓpos)

/-- Monotonicity in `n` for fixed offset `c`, by padding. -/
lemma BBFractran_mono (c n : ℕ) :
    BBFractran (n + c) n ≤ BBFractran (n + c + 1) (n + 1) := by
  unfold BBFractran
  apply iSup_le
  intro k
  apply iSup_le
  intro hk
  exact le_BBFractran (attains_pad hk)

lemma exists_natCast_le_of_le_coe {x : ℕ∞} {B : ℕ} (h : x ≤ (B : ℕ∞)) :
    ∃ b ≤ B, x = (b : ℕ∞) := by
  have hne : x ≠ ⊤ := ne_top_of_le_ne_top (by simp) h
  obtain ⟨b, hb⟩ := ENat.ne_top_iff_exists.mp hne
  refine ⟨b, ?_, hb.symm⟩
  rw [← hb] at h
  exact_mod_cast h

/-- Boundedness for a fixed offset implies eventual constancy:
the values are monotone (by padding) and bounded. -/
lemma eventuallyConstant_of_bounded {c : ℕ} (hB : Bounded c) :
    EventuallyConstant c := by
  obtain ⟨B, hB⟩ := hB
  have hmono : ∀ n, BBFractran (n + c) n ≤ BBFractran ((n + 1) + c) (n + 1) := by
    intro n
    have h := BBFractran_mono c n
    rwa [show n + 1 + c = n + c + 1 by ring]
  have hmono_le : ∀ {m n : ℕ}, m ≤ n →
      BBFractran (m + c) m ≤ BBFractran (n + c) n := by
    intro m n hmn
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
    clear hmn
    induction d with
    | zero => exact le_rfl
    | succ d ih => exact le_trans ih (hmono _)
  have hSle : (⨆ n, BBFractran (n + c) n) ≤ (B : ℕ∞) := iSup_le hB
  obtain ⟨B', -, hB'eq⟩ := exists_natCast_le_of_le_coe hSle
  have hex : ∃ N, BBFractran (N + c) N = (B' : ℕ∞) := by
    by_contra hcon
    push Not at hcon
    by_cases hB'0 : B' = 0
    · subst hB'0
      apply hcon 0
      apply le_antisymm
      · rw [← hB'eq]
        exact le_iSup (fun n => BBFractran (n + c) n) 0
      · simp
    · have hle : ∀ n, BBFractran (n + c) n ≤ ((B' - 1 : ℕ) : ℕ∞) := by
        intro n
        have hleB : BBFractran (n + c) n ≤ (B' : ℕ∞) :=
          (le_iSup (fun n => BBFractran (n + c) n) n).trans_eq hB'eq
        obtain ⟨b, hble, hbeq⟩ := exists_natCast_le_of_le_coe hleB
        have hbne : b ≠ B' := by
          intro hb
          apply hcon n
          rw [hbeq, hb]
        have hb1 : b ≤ B' - 1 := by omega
        rw [hbeq]
        exact_mod_cast hb1
      have hSle2 : (⨆ n, BBFractran (n + c) n) ≤ ((B' - 1 : ℕ) : ℕ∞) := iSup_le hle
      rw [hB'eq] at hSle2
      have hle3 : B' ≤ B' - 1 := by exact_mod_cast hSle2
      omega
  obtain ⟨N, hN⟩ := hex
  refine ⟨B', N, ?_⟩
  intro n hn
  apply le_antisymm
  · rw [← hB'eq]
    exact le_iSup (fun n => BBFractran (n + c) n) n
  · exact hN.ge.trans (hmono_le hn)

/-- Boundedness for offset `0`. -/
lemma bounded_zero : Bounded 0 := by
  refine ⟨1, fun n => ?_⟩
  apply BBFractran_le
  intro k hk
  obtain ⟨prog, hlen, hp, hpos, hhalt⟩ := hk
  have hp' : primesUsed prog = prog.length := by simp [hp, hlen]
  exact haltsIn_le_one_c0 hpos hp' hhalt

/-- Boundedness for offset `1`. -/
lemma bounded_one : Bounded 1 := by
  refine ⟨2, fun n => ?_⟩
  apply BBFractran_le
  intro k hk
  obtain ⟨prog, hlen, hp, hpos, hhalt⟩ := hk
  have hp' : primesUsed prog = prog.length + 1 := by rw [hp, hlen]
  exact haltsIn_le_two_c1 hpos hp' hhalt


/-- Boundedness for every offset `c`: extract the used subprogram
(at most `c + (c+2)^(c+1)` distinct fractions, all prime factors in
`numPrimeSupport prog`, which has at most `c+1` elements), transfer its
run to a slot matrix, and bound the runtime over all such matrices. -/
theorem bounded_all (c : ℕ) : Bounded c := by
  refine ⟨boundOf c, fun n => ?_⟩
  apply BBFractran_le
  intro k hk
  obtain ⟨prog, hlen, hp, hpos, hhalt⟩ := hk
  have hp' : primesUsed prog = prog.length + c := by rw [hp, hlen]
  have hβge : ∀ q ∈ prog, 1 ≤ omega q.den :=
    fun q hq => one_le_omega_den_of_haltsIn hhalt hq
  have hsum : (prog.map fun q => omega q.num.natAbs).sum +
      (prog.map fun q => omega q.den).sum = prog.length + c := by
    rw [← primesUsed_eq_sum_add]; exact hp'
  have hβsum_ge : prog.length ≤ (prog.map fun q => omega q.den).sum :=
    length_le_sum_map hβge
  have hαsum_le : (prog.map fun q => omega q.num.natAbs).sum ≤ c := by omega
  have hcardS : (numPrimeSupport prog).card ≤ c + 1 := by
    have h := card_numPrimeSupport_le prog
    omega
  obtain ⟨prog₂, hhalt2, -, hlen2, hmem2, hΩ2, hnumsupp, hdensupp, -, -, -⟩ :=
    exists_used_subprogram hpos hp' hhalt
  have hpos2 : ∀ q ∈ prog₂, 0 < q := fun q hq => hpos q (hmem2 q hq)
  obtain ⟨slot, hslotinj, hslot0, hslotS, -⟩ := exists_slots
    (S := numPrimeSupport prog) (Finset.mem_insert_self 2 _) (by
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact Nat.prime_two
      · obtain ⟨q, -, hq⟩ := Finset.mem_biUnion.mp hp
        exact (Nat.mem_primeFactors.mp hq).1) hcardS
  have hsupp : ∀ q ∈ prog₂, ∀ p, q.num.natAbs.factorization p ≠ 0 ∨
      q.den.factorization p ≠ 0 → ∃ j, slot j = p := by
    intro q hq p hp
    rcases hp with h | h
    · exact hslotS p (hnumsupp q hq p h)
    · exact hslotS p (hdensupp q hq p h)
  have hmat : HaltsInMat (prog₂.map (rowOf slot)) k :=
    (haltsIn_iff_haltsInMat hslotinj hslot0 hpos2 hsupp).mp hhalt2
  have hmemmat : (prog₂.map (rowOf slot)) ∈ allMatsUpTo c (usedBound c) := by
    rw [mem_allMatsUpTo]
    refine ⟨by simpa using hlen2, ?_⟩
    intro row hrow j
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hrow
    have hΩ := hΩ2 q hq
    have h1 : q.num.natAbs.factorization (slot j) ≤ c + 1 :=
      le_trans (factorization_le_omega _ _) (by omega)
    have h2 : q.den.factorization (slot j) ≤ c + 1 :=
      le_trans (factorization_le_omega _ _) (by omega)
    unfold rowOf
    constructor <;> omega
  exact le_boundOf hmemmat hmat

/-- Eventual constancy for every offset `c`. -/
theorem eventuallyConstant_all (c : ℕ) : EventuallyConstant c :=
  eventuallyConstant_of_bounded (bounded_all c)


lemma BBFractran_mono_le {c m n : ℕ} (h : m ≤ n) :
    BBFractran (m + c) m ≤ BBFractran (n + c) n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    have hmono := BBFractran_mono c (m + d)
    have e1 : m + (d + 1) + c = (m + d) + c + 1 := by ring
    rw [e1]
    exact le_trans ih hmono

/-- If the supremum value is a natural number `B` and some program
attains a runtime, then `B` itself is attained. -/
lemma attains_of_BBFractran_eq_cast {p f B : ℕ} (hBB : BBFractran p f = (B : ℕ∞))
    (hne : ∃ k, Attains p f k) : Attains p f B := by
  by_cases hB : B = 0
  · subst hB
    obtain ⟨k, hk⟩ := hne
    have hle := le_BBFractran hk
    rw [hBB] at hle
    have hk0 : k = 0 := by
      have h1 : k ≤ 0 := by exact_mod_cast hle
      omega
    subst hk0
    exact hk
  · by_contra hnot
    have hle : ∀ k, Attains p f k → k ≤ B - 1 := by
      intro k hk
      have hkB : k ≤ B := by
        have h1 := le_BBFractran hk
        rw [hBB] at h1
        exact_mod_cast h1
      have hkne : k ≠ B := fun heq => hnot (heq ▸ hk)
      omega
    have hle2 := BBFractran_le hle
    rw [hBB] at hle2
    have h3 : B ≤ B - 1 := by exact_mod_cast hle2
    omega

/-- Padding with an excess-increasing unused fraction `ℓ/ℓ'`
(fresh primes larger than the halting state): primes used increase
by 2, fractions by 1, runtime unchanged. -/
lemma attains_pad_excess {p f k : ℕ} (h : Attains p f k) : Attains (p + 2) (f + 1) k := by
  obtain ⟨prog, hlen, hp, hpos, t, hrun, hstepn⟩ := h
  have htne : t ≠ 0 := state_ne_zero_of_run hpos (by norm_num) hrun
  obtain ⟨ℓ, hℓge, hℓprime⟩ := Nat.exists_infinite_primes (t + 1)
  obtain ⟨ℓ', hℓ'ge, hℓ'prime⟩ := Nat.exists_infinite_primes (ℓ + 1)
  have hℓpos : 0 < ℓ := hℓprime.pos
  have hℓ'pos : 0 < ℓ' := hℓ'prime.pos
  have hcop : Nat.Coprime ℓ ℓ' := by
    rw [Nat.coprime_primes hℓprime hℓ'prime]
    omega
  have hcop' : Nat.Coprime (ℓ : ℤ).natAbs (ℓ' : ℤ).natAbs := by simpa using hcop
  have hxden : ((ℓ : ℚ) / (ℓ' : ℚ)).den = ℓ' := by
    have h1 := Rat.den_div_eq_of_coprime (a := (ℓ : ℤ)) (b := (ℓ' : ℤ))
      (by exact_mod_cast hℓ'pos) hcop'
    simpa using h1
  have hxnum : ((ℓ : ℚ) / (ℓ' : ℚ)).num.natAbs = ℓ := by
    have h1 := Rat.num_div_eq_of_coprime (a := (ℓ : ℤ)) (b := (ℓ' : ℤ))
      (by exact_mod_cast hℓ'pos) hcop'
    simpa using congrArg Int.natAbs h1
  have hxdvd : ¬((ℓ : ℚ) / (ℓ' : ℚ)).den ∣ t := by
    rw [hxden]
    intro hdvd
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero htne) hdvd
    omega
  obtain ⟨hrun2, hstep2⟩ := run_append hrun hstepn hxdvd
  refine ⟨prog ++ [(ℓ : ℚ) / (ℓ' : ℚ)], ?_, ?_, ?_, t, hrun2, hstep2⟩
  · simp [List.length_append, hlen]
  · have hx : omega ((ℓ : ℚ) / (ℓ' : ℚ)).num.natAbs +
        omega ((ℓ : ℚ) / (ℓ' : ℚ)).den = 2 := by
      rw [hxnum, hxden, omega_prime hℓprime, omega_prime hℓ'prime]
    simp only [primesUsed, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero] at hp ⊢
    omega
  · intro q hq
    rw [List.mem_append] at hq
    rcases hq with hq | hq
    · exact hpos q hq
    · simp at hq
      rw [hq]
      exact div_pos (by exact_mod_cast hℓpos) (by exact_mod_cast hℓ'pos)

lemma attains_pad_excess_iter {p f k : ℕ} (h : Attains p f k) (m : ℕ) :
    Attains (p + 2 * m) (f + m) k := by
  induction m generalizing p f with
  | zero => exact h
  | succ m ih =>
    have h2 := attains_pad_excess (ih h)
    have e1 : p + 2 * (m + 1) = (p + 2 * m) + 2 := by ring
    rw [e1]
    exact h2

lemma attains_pad_recip_iter {p f k : ℕ} (h : Attains p f k) (m : ℕ) :
    Attains (p + m) (f + m) k := by
  induction m generalizing p f with
  | zero => exact h
  | succ m ih => exact attains_pad (ih h)

/-- Explicit stabilization index: for `n ≥ usedBound c + c`, the value
`BBFractran (n+c) n` is already the eventual one.  Proof: take an
optimal program, extract its used subprogram (length `≤ usedBound c`,
excess `c₂ ≤ c`), then pad excess and reciprocal fractions to reach
every larger `n` with the same runtime. -/
theorem eventuallyConstant_explicit (c : ℕ) :
    ∃ B : ℕ, ∀ n ≥ 2 * c + 1, BBFractran (n + c) n = (B : ℕ∞) := by
  obtain ⟨B0, N0, hB0⟩ := eventuallyConstant_all c
  refine ⟨B0, ?_⟩
  -- An attaining program at some large index, with value `B0`.
  have hn1N0 : N0 ≤ max N0 1 + c := by omega
  have hNval : BBFractran ((max N0 1 + c) + c) (max N0 1 + c) = (B0 : ℕ∞) :=
    hB0 _ (by omega)
  have hne : ∃ k, Attains ((max N0 1 + c) + c) (max N0 1 + c) k := by
    refine ⟨1, ?_⟩
    have h1 : Attains (max N0 1) (max N0 1) 1 :=
      attains_c0 (Nat.le_max_right N0 1)
    have h2 := attains_pad_excess_iter h1 c
    have e1 : max N0 1 + 2 * c = (max N0 1 + c) + c := by ring
    rwa [e1] at h2
  obtain ⟨prog, hlen, hp, hpos, hhaltB⟩ :=
    attains_of_BBFractran_eq_cast hNval hne
  have hp' : primesUsed prog = prog.length + c := by rw [hp, hlen]
  have hβge : ∀ q ∈ prog, 1 ≤ omega q.den :=
    fun q hq => one_le_omega_den_of_haltsIn hhaltB hq
  obtain ⟨prog₂, hhalt2, hnodup2, hlen2, hmem2, -, -, -, hsub2, hU2, hmemU2, hAiEq⟩ :=
    exists_used_subprogram hpos hp' hhaltB
  -- The excess of the used subprogram is at most `c`.
  have hΩge : ∀ q ∈ prog₂, 1 ≤ omega q.num.natAbs + omega q.den := by
    intro q hq
    have hb := hβge q (hmem2 q hq)
    omega
  have hsum_g_prog : ((prog.map fun q => (omega q.num.natAbs + omega q.den) - 1).sum) = c := by
    rw [sum_map_sub_one (fun q hq => by
      have hb := hβge q hq
      omega)]
    have hp'' : (prog.map fun q => omega q.num.natAbs + omega q.den).sum =
        prog.length + c := hp'
    omega
  have hsum_g_prog2 : ((prog₂.map fun q => (omega q.num.natAbs + omega q.den) - 1).sum) =
      primesUsed prog₂ - prog₂.length := by
    rw [sum_map_sub_one hΩge]
    rfl
  have hsub_g : ((prog₂.map fun q => (omega q.num.natAbs + omega q.den) - 1).sum) ≤
      ((prog.map fun q => (omega q.num.natAbs + omega q.den) - 1).sum) :=
    sublist_sum_map_le hsub2 _
  have hc2le : primesUsed prog₂ - prog₂.length ≤ c := by omega
  have hlen2le : prog₂.length ≤ primesUsed prog₂ := by
    have h := length_le_sum_map (l := prog₂)
      (f := fun q => omega q.num.natAbs + omega q.den) (fun q hq => hΩge q hq)
    exact h
  set c₂ := primesUsed prog₂ - prog₂.length with hc₂def
  have hc2primes : primesUsed prog₂ = prog₂.length + c₂ := by omega
  have hatt2 : Attains (prog₂.length + c₂) prog₂.length B0 :=
    ⟨prog₂, rfl, hc2primes, fun q hq => hpos q (hmem2 q hq), hhalt2⟩
  have hB1le : (prog₂.filter fun q => omega q.num.natAbs = 0 ∧ omega q.den = 1).length ≤ c + 1 := by
    have h1 : (prog₂.filter fun q => omega q.num.natAbs = 0 ∧ omega q.den = 1).length =
        ((appliedInRun prog B0 2).toFinset.filter
          fun q => omega q.num.natAbs = 0 ∧ omega q.den = 1).card := by
      rw [← List.toFinset_card_of_nodup (hnodup2.filter _)]
      congr 1
      ext q
      simp only [List.mem_toFinset, List.mem_filter, Finset.mem_filter]
      constructor
      · intro h
        exact ⟨hU2 q h.1, of_decide_eq_true h.2⟩
      · intro h
        exact ⟨hmemU2 q h.1, by simp [h.2]⟩
    rw [h1]
    exact card_beta_one_used_le hpos hp' hhaltB
  have hsumZ_le : ((prog₂.map fun q => 2 - ((omega q.num.natAbs + omega q.den : ℕ) : ℤ)).sum) ≤
      ((prog₂.filter fun q => omega q.num.natAbs = 0 ∧ omega q.den = 1).length : ℤ) := by
    calc ((prog₂.map fun q => 2 - ((omega q.num.natAbs + omega q.den : ℕ) : ℤ)).sum)
        ≤ ((prog₂.map fun q => if omega q.num.natAbs = 0 ∧ omega q.den = 1 then (1 : ℤ) else 0).sum) := by
          apply List.sum_le_sum
          intro q hq
          have hb : 1 ≤ omega q.den := hβge q (hmem2 q hq)
          by_cases hP : omega q.num.natAbs = 0 ∧ omega q.den = 1
          · obtain ⟨h1, h2⟩ := hP
            simp only [h1, h2]
            norm_num
          · simp only [hP, ite_false]
            have hΩ2 : 2 ≤ omega q.num.natAbs + omega q.den := by omega
            omega
      _ = ((prog₂.filter fun q => omega q.num.natAbs = 0 ∧ omega q.den = 1).length : ℤ) :=
          sum_ite_eq_filter_length_int
  have hNbound : prog₂.length + (c - c₂) ≤ 2 * c + 1 := by
    have hsumZeq : ((prog₂.map fun q => 2 - ((omega q.num.natAbs + omega q.den : ℕ) : ℤ)).sum) =
        2 * (prog₂.length : ℤ) - (primesUsed prog₂ : ℤ) :=
      sum_map_two_sub_int _
    omega
  intro n hn
  have hle_n : prog₂.length + (c - c₂) ≤ n := by omega
  have h1 := attains_pad_excess_iter hatt2 (c - c₂)
  have h2 := attains_pad_recip_iter h1 (n - (prog₂.length + (c - c₂)))
  have e2 : prog₂.length + (c - c₂) + (n - (prog₂.length + (c - c₂))) = n := by omega
  have e1 : (prog₂.length + c₂) + 2 * (c - c₂) +
      (n - (prog₂.length + (c - c₂))) = n + c := by omega
  rw [e1, e2] at h2
  have hatt : Attains (n + c) n B0 := h2
  apply le_antisymm
  · have hle := BBFractran_mono_le (c := c) (Nat.le_max_left n N0)
    have hval := hB0 (max n N0) (Nat.le_max_right n N0)
    rwa [hval] at hle
  · exact le_BBFractran hatt

theorem eventuallyConstant_explicit_two {c : ℕ} (hc : 1 ≤ c) :
    ∃ B : ℕ, ∀ n ≥ 2 * c, BBFractran (n + c) n = (B : ℕ∞) := by
  obtain ⟨B0, N0, hB0⟩ := eventuallyConstant_all c
  refine ⟨B0, ?_⟩
  -- An attaining program at some large index, with value `B0`.
  have hn1N0 : N0 ≤ max N0 1 + c := by omega
  have hNval : BBFractran ((max N0 1 + c) + c) (max N0 1 + c) = (B0 : ℕ∞) :=
    hB0 _ (by omega)
  have hne : ∃ k, Attains ((max N0 1 + c) + c) (max N0 1 + c) k := by
    refine ⟨1, ?_⟩
    have h1 : Attains (max N0 1) (max N0 1) 1 :=
      attains_c0 (Nat.le_max_right N0 1)
    have h2 := attains_pad_excess_iter h1 c
    have e1 : max N0 1 + 2 * c = (max N0 1 + c) + c := by ring
    rwa [e1] at h2
  obtain ⟨prog, hlen, hp, hpos, hhaltB⟩ :=
    attains_of_BBFractran_eq_cast hNval hne
  have hp' : primesUsed prog = prog.length + c := by rw [hp, hlen]
  have hβge : ∀ q ∈ prog, 1 ≤ omega q.den :=
    fun q hq => one_le_omega_den_of_haltsIn hhaltB hq
  obtain ⟨prog₂, hhalt2, hnodup2, hlen2, hmem2, -, -, -, hsub2, hU2, hmemU2, hAiEq⟩ :=
    exists_used_subprogram hpos hp' hhaltB
  -- The excess of the used subprogram is at most `c`.
  have hΩge : ∀ q ∈ prog₂, 1 ≤ omega q.num.natAbs + omega q.den := by
    intro q hq
    have hb := hβge q (hmem2 q hq)
    omega
  have hsum_g_prog : ((prog.map fun q => (omega q.num.natAbs + omega q.den) - 1).sum) = c := by
    rw [sum_map_sub_one (fun q hq => by
      have hb := hβge q hq
      omega)]
    have hp'' : (prog.map fun q => omega q.num.natAbs + omega q.den).sum =
        prog.length + c := hp'
    omega
  have hsum_g_prog2 : ((prog₂.map fun q => (omega q.num.natAbs + omega q.den) - 1).sum) =
      primesUsed prog₂ - prog₂.length := by
    rw [sum_map_sub_one hΩge]
    rfl
  have hsub_g : ((prog₂.map fun q => (omega q.num.natAbs + omega q.den) - 1).sum) ≤
      ((prog.map fun q => (omega q.num.natAbs + omega q.den) - 1).sum) :=
    sublist_sum_map_le hsub2 _
  have hc2le : primesUsed prog₂ - prog₂.length ≤ c := by omega
  have hlen2le : prog₂.length ≤ primesUsed prog₂ := by
    have h := length_le_sum_map (l := prog₂)
      (f := fun q => omega q.num.natAbs + omega q.den) (fun q hq => hΩge q hq)
    exact h
  set c₂ := primesUsed prog₂ - prog₂.length with hc₂def
  have hc2primes : primesUsed prog₂ = prog₂.length + c₂ := by omega
  have hatt2 : Attains (prog₂.length + c₂) prog₂.length B0 :=
    ⟨prog₂, rfl, hc2primes, fun q hq => hpos q (hmem2 q hq), hhalt2⟩
  have hB1le : (prog₂.filter fun q => omega q.num.natAbs = 0 ∧ omega q.den = 1).length ≤ c + 1 := by
    have h1 : (prog₂.filter fun q => omega q.num.natAbs = 0 ∧ omega q.den = 1).length =
        ((appliedInRun prog B0 2).toFinset.filter
          fun q => omega q.num.natAbs = 0 ∧ omega q.den = 1).card := by
      rw [← List.toFinset_card_of_nodup (hnodup2.filter _)]
      congr 1
      ext q
      simp only [List.mem_toFinset, List.mem_filter, Finset.mem_filter]
      constructor
      · intro h
        exact ⟨hU2 q h.1, of_decide_eq_true h.2⟩
      · intro h
        exact ⟨hmemU2 q h.1, by simp [h.2]⟩
    rw [h1]
    exact card_beta_one_used_le hpos hp' hhaltB
  have hsumZ_le : ((prog₂.map fun q => 2 - ((omega q.num.natAbs + omega q.den : ℕ) : ℤ)).sum) ≤
      ((prog₂.filter fun q => omega q.num.natAbs = 0 ∧ omega q.den = 1).length : ℤ) := by
    calc ((prog₂.map fun q => 2 - ((omega q.num.natAbs + omega q.den : ℕ) : ℤ)).sum)
        ≤ ((prog₂.map fun q => if omega q.num.natAbs = 0 ∧ omega q.den = 1 then (1 : ℤ) else 0).sum) := by
          apply List.sum_le_sum
          intro q hq
          have hb : 1 ≤ omega q.den := hβge q (hmem2 q hq)
          by_cases hP : omega q.num.natAbs = 0 ∧ omega q.den = 1
          · obtain ⟨h1, h2⟩ := hP
            simp only [h1, h2]
            norm_num
          · simp only [hP, ite_false]
            have hΩ2 : 2 ≤ omega q.num.natAbs + omega q.den := by omega
            omega
      _ = ((prog₂.filter fun q => omega q.num.natAbs = 0 ∧ omega q.den = 1).length : ℤ) :=
          sum_ite_eq_filter_length_int
  have hNbound : prog₂.length + (c - c₂) ≤ 2 * c + 1 := by
    have hsumZeq : ((prog₂.map fun q => 2 - ((omega q.num.natAbs + omega q.den : ℕ) : ℤ)).sum) =
        2 * (prog₂.length : ℤ) - (primesUsed prog₂ : ℤ) :=
      sum_map_two_sub_int _
    omega
  have hNbound2 : prog₂.length + (c - c₂) ≤ 2 * c := by
    by_cases hEq : prog₂.length + (c - c₂) = 2 * c + 1
    · exfalso
      have hsumZeq : ((prog₂.map fun q => 2 - ((omega q.num.natAbs + omega q.den : ℕ) : ℤ)).sum) =
          2 * (prog₂.length : ℤ) - (primesUsed prog₂ : ℤ) := sum_map_two_sub_int _
      have hSeq : ((prog₂.map fun q => 2 - ((omega q.num.natAbs + omega q.den : ℕ) : ℤ)).sum) =
          (c + 1 : ℤ) := by omega
      have hterm : ∀ q ∈ prog₂, (2 - ((omega q.num.natAbs + omega q.den : ℕ) : ℤ)) ≤
          (if omega q.num.natAbs = 0 ∧ omega q.den = 1 then (1 : ℤ) else 0) := by
        intro q hq
        have hb : 1 ≤ omega q.den := hβge q (hmem2 q hq)
        by_cases hP : omega q.num.natAbs = 0 ∧ omega q.den = 1
        · simp only [hP]
          norm_num
        · simp only [hP, ite_false]
          have hΩ2 : 2 ≤ omega q.num.natAbs + omega q.den := by omega
          omega
      have hB1len : (prog₂.filter fun q => omega q.num.natAbs = 0 ∧ omega q.den = 1).length = c + 1 := by
        omega
      have htermEq : ∀ q ∈ prog₂, (2 - ((omega q.num.natAbs + omega q.den : ℕ) : ℤ)) =
          (if omega q.num.natAbs = 0 ∧ omega q.den = 1 then (1 : ℤ) else 0) := by
        apply eq_of_sum_eq_of_le hterm
        rw [sum_ite_eq_filter_length_int]
        omega
      have hcases : ∀ q ∈ prog₂, (omega q.num.natAbs = 0 ∧ omega q.den = 1) ∨
          (omega q.num.natAbs = 1 ∧ omega q.den = 1) ∨
          (omega q.num.natAbs = 0 ∧ omega q.den = 2) := by
        intro q hq
        have hb : 1 ≤ omega q.den := hβge q (hmem2 q hq)
        have heq := htermEq q hq
        by_cases hP : omega q.num.natAbs = 0 ∧ omega q.den = 1
        · exact Or.inl hP
        · simp only [hP, ite_false] at heq
          have hΩ2 : omega q.num.natAbs + omega q.den = 2 := by omega
          by_cases hα : omega q.num.natAbs = 0
          · exact Or.inr (Or.inr ⟨hα, by omega⟩)
          · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
      have hαsum_le_prog : (prog.map fun q => omega q.num.natAbs).sum ≤ c := by
        have hsumα : (prog.map fun q => omega q.num.natAbs).sum +
            (prog.map fun q => omega q.den).sum = prog.length + c := by
          rw [← primesUsed_eq_sum_add]; exact hp'
        have hβsum_ge : prog.length ≤ (prog.map fun q => omega q.den).sum :=
          length_le_sum_map hβge
        omega
      have hαsum_prog2_le : (prog₂.map fun q => omega q.num.natAbs).sum ≤ c :=
        le_trans (sublist_sum_map_le hsub2 _) hαsum_le_prog
      have hdenset_sub : (prog₂.filter fun q => omega q.num.natAbs = 0 ∧ omega q.den = 1).toFinset.image
          (fun q => q.den) ⊆ numPrimeSupport prog₂ := by
        intro p hp
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
        have hqmem : q ∈ prog₂.filter (fun q => omega q.num.natAbs = 0 ∧ omega q.den = 1) :=
          List.mem_toFinset.mp hq
        have hβ1 : omega q.den = 1 :=
          (of_decide_eq_true (List.mem_filter.mp hqmem).2).2
        have hprime : q.den.Prime := prime_of_omega_eq_one hβ1
        have hfact : q.den.factorization q.den ≠ 0 := by
          rw [hprime.factorization, Finsupp.single_eq_same]
          norm_num
        have hqmem2 : q ∈ appliedInRun prog₂ B0 2 := by
          rw [hAiEq]
          exact hU2 q (List.mem_filter.mp hqmem).1
        exact den_factorization_ne_zero_mem_support (fun x hx => hpos x (hmem2 x hx)) hqmem2 hfact
      have hdenset_card : ((prog₂.filter fun q => omega q.num.natAbs = 0 ∧ omega q.den = 1).toFinset.image
          fun q => q.den).card = c + 1 := by
        rw [Finset.card_image_of_injOn, List.toFinset_card_of_nodup (hnodup2.filter _), hB1len]
        intro q1 hq1 q2 hq2 heq
        have hdeneq : q1.den = q2.den := heq
        have hq1P : omega q1.num.natAbs = 0 ∧ omega q1.den = 1 :=
          of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hq1)).2
        have hq2P : omega q2.num.natAbs = 0 ∧ omega q2.den = 1 :=
          of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hq2)).2
        have hq1prog2 : q1 ∈ prog₂ := (List.mem_filter.mp (List.mem_toFinset.mp hq1)).1
        have hq2prog2 : q2 ∈ prog₂ := (List.mem_filter.mp (List.mem_toFinset.mp hq2)).1
        have hna1 : q1.num.natAbs = 1 :=
          (omega_eq_zero (Int.natAbs_pos.mpr (Rat.num_pos.mpr (hpos _ (hmem2 _ hq1prog2))).ne').ne').mp hq1P.1
        have hna2 : q2.num.natAbs = 1 :=
          (omega_eq_zero (Int.natAbs_pos.mpr (Rat.num_pos.mpr (hpos _ (hmem2 _ hq2prog2))).ne').ne').mp hq2P.1
        have hpos1 : 0 < q1.num := Rat.num_pos.mpr (hpos _ (hmem2 _ hq1prog2))
        have hpos2 : 0 < q2.num := Rat.num_pos.mpr (hpos _ (hmem2 _ hq2prog2))
        have hq1num : q1.num = 1 := by omega
        have hq2num : q2.num = 1 := by omega
        rw [← Rat.num_div_den q1, ← Rat.num_div_den q2, hq1num, hq2num, hdeneq]
      have hS2card : (numPrimeSupport prog₂).card = c + 1 := by
        have hle1 := card_numPrimeSupport_le prog₂
        have hle2 := Finset.card_le_card hdenset_sub
        omega
      have hαsum_eq : (prog₂.map fun q => omega q.num.natAbs).sum = c := by
        have hle1 := card_numPrimeSupport_le prog₂
        omega
      have h2notX : ∀ q ∈ prog₂, q.num.natAbs.factorization 2 = 0 := by
        intro q hq
        by_contra hc
        have h2X : 2 ∈ prog₂.toFinset.biUnion (fun q => q.num.natAbs.primeFactors) := by
          apply Finset.mem_biUnion.mpr
          exact ⟨q, List.mem_toFinset.mpr hq, Nat.mem_primeFactors.mpr
            ⟨Nat.prime_two,
             prime_dvd_of_factorization_ne_zero
               (Int.natAbs_pos.mpr (Rat.num_pos.mpr (hpos _ (hmem2 _ hq))).ne').ne' hc,
             (Int.natAbs_pos.mpr (Rat.num_pos.mpr (hpos _ (hmem2 _ hq))).ne').ne'⟩⟩
        have hXle : (prog₂.toFinset.biUnion fun q => q.num.natAbs.primeFactors).card ≤ c := by
          calc (prog₂.toFinset.biUnion fun q => q.num.natAbs.primeFactors).card
              ≤ ∑ t ∈ prog₂.toFinset, (t.num.natAbs.primeFactors).card :=
                Finset.card_biUnion_le
            _ ≤ ∑ t ∈ prog₂.toFinset, omega t.num.natAbs :=
                Finset.sum_le_sum fun t _ => card_primeFactors_le_omega _
            _ ≤ (prog₂.map fun q => omega q.num.natAbs).sum := sum_toFinset_le_sum_list
            _ = c := hαsum_eq
        have hS2eq : numPrimeSupport prog₂ =
            prog₂.toFinset.biUnion (fun q => q.num.natAbs.primeFactors) := by
          unfold numPrimeSupport
          rw [Finset.insert_eq_of_mem h2X]
        rw [hS2eq] at hS2card
        omega
      have hdenset_eq : (prog₂.filter fun q => omega q.num.natAbs = 0 ∧ omega q.den = 1).toFinset.image
          (fun q => q.den) = numPrimeSupport prog₂ :=
        Finset.eq_of_subset_of_card_le hdenset_sub (by omega)
      have h2mem : 2 ∈ (prog₂.filter fun q => omega q.num.natAbs = 0 ∧ omega q.den = 1).toFinset.image
          (fun q => q.den) := by
        rw [hdenset_eq]
        exact Finset.mem_insert_self 2 _
      obtain ⟨q12, hq12filt, hq12den⟩ := Finset.mem_image.mp h2mem
      have hq12mem : q12 ∈ prog₂.filter (fun q => omega q.num.natAbs = 0 ∧ omega q.den = 1) :=
        List.mem_toFinset.mp hq12filt
      have hq12prog2 : q12 ∈ prog₂ := (List.mem_filter.mp hq12mem).1
      have hq12P : omega q12.num.natAbs = 0 ∧ omega q12.den = 1 :=
        of_decide_eq_true (List.mem_filter.mp hq12mem).2
      have hq12den' : q12.den = 2 := hq12den
      have hq12eq : q12 = (1 : ℚ) / 2 := by
        have hna : q12.num.natAbs = 1 :=
          (omega_eq_zero (Int.natAbs_pos.mpr (Rat.num_pos.mpr (hpos _ (hmem2 _ hq12prog2))).ne').ne').mp hq12P.1
        have hposnum : 0 < q12.num := Rat.num_pos.mpr (hpos _ (hmem2 _ hq12prog2))
        have hnum : q12.num = 1 := by omega
        rw [← Rat.num_div_den q12, hnum, hq12den']
        norm_num
      have hq12mem2 : q12 ∈ appliedInRun prog₂ B0 2 := by
        rw [hAiEq]
        exact hU2 q12 hq12prog2
      have hhalt2' : HaltsIn prog₂ B0 := hhalt2
      obtain ⟨t2, hrun2, hstepn2⟩ := hhalt2
      have hB0pos : 0 < B0 := by
        by_contra h0
        push Not at h0
        have hB00 : B0 = 0 := by omega
        subst hB00
        simp [appliedInRun] at hq12mem2
      obtain ⟨k'', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : B0 ≠ 0)
      obtain ⟨s1, hstep1, hrun1⟩ : ∃ s1, step prog₂ 2 = some s1 ∧ run prog₂ k'' s1 = some t2 := by
        have h2 : run prog₂ (k'' + 1) 2 = (step prog₂ 2).bind (run prog₂ k'') := rfl
        rw [h2] at hrun2
        exact Option.bind_eq_some_iff.mp hrun2
      rw [step_eq_appliedFrac] at hstep1
      obtain ⟨qstar, hqstar, hs1eq⟩ := Option.map_eq_some_iff.mp hstep1
      have hs1eq' : 2 * qstar.num.natAbs / qstar.den = s1 := hs1eq
      have hqstarmem : qstar ∈ prog₂ := List.mem_of_find?_eq_some hqstar
      have hden_dvd : qstar.den ∣ 2 :=
        of_decide_eq_true (List.find?_some (p := fun (q : ℚ) => decide (q.den ∣ 2)) hqstar)
      have hβ1star : omega qstar.den = 1 := by
        rcases hcases qstar hqstarmem with h | h | h
        · exact h.2
        · exact h.2
        · exfalso
          rcases (Nat.dvd_prime Nat.prime_two).mp hden_dvd with hd | hd <;> rw [hd] at h
          · simp [omega_one] at h
          · simp [omega_prime Nat.prime_two] at h
      have hden2 : qstar.den = 2 :=
        (Nat.prime_dvd_prime_iff_eq (prime_of_omega_eq_one hβ1star) Nat.prime_two).mp hden_dvd
      rcases hcases qstar hqstarmem with hP | hA | hB2
      · have hqstarEq : qstar = (1 : ℚ) / 2 := by
          have hna : qstar.num.natAbs = 1 :=
            (omega_eq_zero (Int.natAbs_pos.mpr (Rat.num_pos.mpr (hpos _ (hmem2 _ hqstarmem))).ne').ne').mp hP.1
          have hposnum : 0 < qstar.num := Rat.num_pos.mpr (hpos _ (hmem2 _ hqstarmem))
          have hnum : qstar.num = 1 := by omega
          rw [← Rat.num_div_den qstar, hnum, hden2]
          norm_num
        have hs1eq1 : s1 = 1 := by
          rw [← hs1eq', hqstarEq]
          norm_num
        have hh1 : HaltsIn prog₂ 1 := by
          refine ⟨1, by rw [run_one, step_eq_appliedFrac, hqstar]; exact congrArg some (hs1eq'.trans hs1eq1), ?_⟩
          rw [step_eq_none_iff]
          intro q hq hdvd1
          have hβ : 1 ≤ omega q.den := hβge q (hmem2 q hq)
          have hd1 : q.den = 1 := Nat.dvd_one.mp hdvd1
          rw [hd1, omega_one] at hβ
          norm_num at hβ
        have hB01 : k'' + 1 = 1 := haltsIn_unique hhalt2' hh1
        have hlenle : prog₂.length ≤ (appliedInRun prog₂ (k'' + 1) 2).length := by
          rw [← List.toFinset_card_of_nodup hnodup2]
          exact le_trans (Finset.card_le_card (by
            intro q hq
            rw [List.mem_toFinset] at hq ⊢
            rw [hAiEq]
            exact hU2 q hq)) (List.toFinset_card_le _)
        rw [length_appliedInRun_of_run hrun2 hstepn2] at hlenle
        have hfilterle : (prog₂.filter fun q => omega q.num.natAbs = 0 ∧ omega q.den = 1).length ≤
            prog₂.length := List.length_filter_le _ _
        omega
      · obtain ⟨hα1, -⟩ := hA
        have hℓprime : qstar.num.natAbs.Prime := prime_of_omega_eq_one hα1
        have hs1eqℓ : s1 = qstar.num.natAbs := by
          rw [← hs1eq', hden2]
          exact Nat.mul_div_cancel_left _ (by norm_num)
        have hfact_s1 : s1.factorization 2 = 0 := by
          rw [hs1eqℓ, hℓprime.factorization]
          exact Finsupp.single_eq_of_ne (fun h => by
            have h0 := h2notX qstar hqstarmem
            rw [← h, Nat.prime_two.factorization, Finsupp.single_eq_same] at h0
            norm_num at h0)
        have hinv : ∀ {k s t : ℕ}, s ≠ 0 → run prog₂ k s = some t →
            s.factorization 2 = 0 → t.factorization 2 = 0 := by
          intro k
          induction k with
          | zero =>
            intro s t _ hrun hs0
            have hst : s = t := Option.some.inj hrun
            subst hst
            exact hs0
          | succ k ih =>
            intro s t hs hrun hs0
            have hstep2 : ∃ s2, step prog₂ s = some s2 ∧ run prog₂ k s2 = some t := by
              have h2 : run prog₂ (k + 1) s = (step prog₂ s).bind (run prog₂ k) := rfl
              rw [h2] at hrun
              exact Option.bind_eq_some_iff.mp hrun
            obtain ⟨s2, hstep2, hrun2⟩ := hstep2
            have hs2ne : s2 ≠ 0 := state_ne_zero_of_run (fun x hx => hpos x (hmem2 x hx)) hs
              (show run prog₂ 1 s = some s2 from by rw [run_one]; exact hstep2)
            have hs20 : s2.factorization 2 = 0 := by
              obtain ⟨q, hqmem, -, -, -, hfact⟩ :=
                step_arith hstep2 hs (fun x hx => hpos x (hmem2 x hx)) (p := 2)
              have hnum0 : q.num.natAbs.factorization 2 = 0 := h2notX q hqmem
              omega
            exact ih hs2ne hrun2 hs20
        obtain ⟨k', -, s', hrun', happ'⟩ := exists_run_of_mem_appliedInRun hq12mem2
        cases k' with
        | zero =>
          have hs' : s' = 2 := (Option.some.inj hrun').symm
          subst hs'
          have hqq : q12 = qstar := Option.some.inj (happ'.symm.trans hqstar)
          have hαeq := congrArg (fun q => omega q.num.natAbs) hqq
          rw [hq12P.1, hα1] at hαeq
          norm_num at hαeq
        | succ k'' =>
          obtain ⟨s1', hstep1', hrun1'⟩ : ∃ s1', step prog₂ 2 = some s1' ∧
              run prog₂ k'' s1' = some s' := by
            have h2 : run prog₂ (k'' + 1) 2 = (step prog₂ 2).bind (run prog₂ k'') := rfl
            rw [h2] at hrun'
            exact Option.bind_eq_some_iff.mp hrun'
          have hs1'eq : s1' = s1 := Option.some.inj (hstep1'.symm.trans hstep1)
          subst hs1'eq
          have hfact_s' : s'.factorization 2 = 0 :=
            hinv (by
              have hℓpos : 0 < qstar.num.natAbs := hℓprime.pos
              omega) hrun1' hfact_s1
          have hdvd2 : (2 : ℕ) ∣ s' := by
            have h1 : decide (q12.den ∣ s') = true :=
              List.find?_some (p := fun (q : ℚ) => decide (q.den ∣ s')) happ'
            rw [hq12den'] at h1
            exact of_decide_eq_true h1
          have hs'ne : s' ≠ 0 := state_ne_zero_of_run
            (fun x hx => hpos x (hmem2 x hx)) (by norm_num) hrun'
          have hle : (2 : ℕ).factorization ≤ s'.factorization :=
            (Nat.factorization_le_iff_dvd (by norm_num) hs'ne).mpr hdvd2
          have hle2 := hle 2
          rw [Nat.prime_two.factorization, Finsupp.single_eq_same, hfact_s'] at hle2
          norm_num at hle2
      · obtain ⟨-, hβ2⟩ := hB2
        rcases (Nat.dvd_prime Nat.prime_two).mp hden_dvd with hd | hd <;> rw [hd] at hβ2
        · simp [omega_one] at hβ2
        · simp [omega_prime Nat.prime_two] at hβ2
    · omega
  intro n hn
  have hle_n : prog₂.length + (c - c₂) ≤ n := by omega
  have h1 := attains_pad_excess_iter hatt2 (c - c₂)
  have h2 := attains_pad_recip_iter h1 (n - (prog₂.length + (c - c₂)))
  have e2 : prog₂.length + (c - c₂) + (n - (prog₂.length + (c - c₂))) = n := by omega
  have e1 : (prog₂.length + c₂) + 2 * (c - c₂) +
      (n - (prog₂.length + (c - c₂))) = n + c := by omega
  rw [e1, e2] at h2
  have hatt : Attains (n + c) n B0 := h2
  apply le_antisymm
  · have hle := BBFractran_mono_le (c := c) (Nat.le_max_left n N0)
    have hval := hB0 (max n N0) (Nat.le_max_right n N0)
    rwa [hval] at hle
  · exact le_BBFractran hatt



/-- The eventual value for offset `c ≥ 1` is already attained at the
threshold index `2 * c`: for every `n ≥ 2 * c`,
`BBFractran (n + c) n = BBFractran (3 * c) (2 * c)`. -/
theorem BBFractran_eq_at_threshold {c : ℕ} (hc : 1 ≤ c) {n : ℕ} (hn : 2 * c ≤ n) :
    BBFractran (n + c) n = BBFractran (3 * c) (2 * c) := by
  obtain ⟨B, hB⟩ := eventuallyConstant_explicit_two hc
  have h1 := hB n hn
  have h2 := hB (2 * c) le_rfl
  have e : 2 * c + c = 3 * c := by ring
  rw [e] at h2
  rw [h1, h2]

end Fractran
