import AI.Fractran.Bounded.Used
import Mathlib.Tactic

/-!
# Fractran busy beaver: slot matrices

A program whose prime factors all lie in a finite set `S` of primes
(with `2 ∈ S`, `|S| ≤ c+1`) can be simulated on exponent vectors over
`S`: a *slot matrix* whose rows are the fractions' exponent vectors.
Slot `0` is reserved for the prime `2` (the start prime).  This file
defines matrix runs, proves they agree with `ℚ`-fraction runs
(`haltsIn_iff_haltsInMat`), and defines the finite bound `boundOf c`
over all matrices with bounded length and entries.
-/

namespace Fractran

/-- Exponent-vector states over `c+1` prime slots. -/
abbrev MatState (c : ℕ) := Fin (c + 1) → ℕ

/-- The start state: exponent `1` at slot `0` (the prime `2`). -/
def matInit (c : ℕ) : MatState c :=
  fun j => if j = 0 then 1 else 0

/-- One matrix step: apply the first row keeping all exponents nonnegative. -/
def matStep {c : ℕ} (mat : List (Fin (c + 1) → ℤ)) (s : MatState c) : Option (MatState c) :=
  (mat.find? fun r => decide (∀ j, 0 ≤ (s j : ℤ) + r j)).map
    fun r j => ((s j : ℤ) + r j).toNat

/-- Run a matrix program for `k` steps. -/
def matRun {c : ℕ} (mat : List (Fin (c + 1) → ℤ)) : ℕ → MatState c → Option (MatState c)
  | 0, s => some s
  | k + 1, s => (matStep mat s).bind (matRun mat k)

/-- Halting in exactly `k` steps from `matInit`. -/
def HaltsInMat {c : ℕ} (mat : List (Fin (c + 1) → ℤ)) (k : ℕ) : Prop :=
  ∃ t, matRun mat k (matInit c) = some t ∧ matStep mat t = none

lemma matRun_add {c : ℕ} (mat : List (Fin (c + 1) → ℤ)) (m n : ℕ) (s : MatState c) :
    matRun mat (m + n) s = (matRun mat m s).bind (matRun mat n) := by
  induction m generalizing s with
  | zero => simp [matRun]
  | succ m ih =>
    show matRun mat (m + 1 + n) s = _
    rw [show m + 1 + n = (m + n) + 1 by omega]
    simp only [matRun, ih]
    rw [Option.bind_assoc]

lemma matHaltsIn_unique {c : ℕ} {mat : List (Fin (c + 1) → ℤ)} {a b : ℕ}
    (ha : HaltsInMat mat a) (hb : HaltsInMat mat b) : a = b := by
  obtain ⟨x, hxa, hx⟩ := ha
  obtain ⟨y, hyb, hy⟩ := hb
  rcases lt_trichotomy a b with h | h | h
  · exfalso
    have h1 : matRun mat b (matInit c) = none := by
      conv_lhs => rw [show b = a + (b - a) by omega]
      rw [matRun_add, hxa]
      obtain ⟨k, hk⟩ : ∃ k, b - a = k + 1 := ⟨b - a - 1, by omega⟩
      rw [hk]
      simp [matRun, hx]
    rw [h1] at hyb
    simp at hyb
  · exact h
  · exfalso
    have h1 : matRun mat a (matInit c) = none := by
      conv_lhs => rw [show a = b + (a - b) by omega]
      rw [matRun_add, hyb]
      obtain ⟨k, hk⟩ : ∃ k, a - b = k + 1 := ⟨a - b - 1, by omega⟩
      rw [hk]
      simp [matRun, hy]
    rw [h1] at hxa
    simp at hxa

/-- The exponent-vector row of a fraction `q` over prime slots `slot`. -/
def rowOf {c : ℕ} (slot : Fin (c + 1) → ℕ) (q : ℚ) (j : Fin (c + 1)) : ℤ :=
  (q.num.natAbs.factorization (slot j) : ℤ) - (q.den.factorization (slot j) : ℤ)

lemma applicable_iff {c : ℕ} {slot : Fin (c + 1) → ℕ}
    {q : ℚ} (hqpos : 0 < q)
    (hqsupp : ∀ p, q.num.natAbs.factorization p ≠ 0 ∨ q.den.factorization p ≠ 0 →
      ∃ j, slot j = p)
    {s : ℕ} (hs : s ≠ 0) :
    q.den ∣ s ↔ ∀ j, 0 ≤ (s.factorization (slot j) : ℤ) + rowOf slot q j := by
  constructor
  · intro hdvd j
    have hle : q.den.factorization (slot j) ≤ s.factorization (slot j) :=
      (Nat.factorization_le_iff_dvd q.den_pos.ne' hs).mpr hdvd (slot j)
    unfold rowOf
    omega
  · intro h
    apply (Nat.factorization_le_iff_dvd q.den_pos.ne' hs).mp
    intro p
    by_cases hex : ∃ j, slot j = p
    · obtain ⟨j, rfl⟩ := hex
      have hcop : q.den.factorization (slot j) = 0 ∨
          q.num.natAbs.factorization (slot j) = 0 := by
        by_contra hcon
        push Not at hcon
        obtain ⟨hd, hn⟩ := hcon
        have hprime : (slot j).Prime := by
          by_contra hnp
          exact hd (Nat.factorization_eq_zero_of_not_prime _ hnp)
        have hdvd1 : slot j ∣ q.den :=
          prime_dvd_of_factorization_ne_zero q.den_pos.ne' hd
        have hdvd2 : slot j ∣ q.num.natAbs :=
          prime_dvd_of_factorization_ne_zero
            (Int.natAbs_pos.mpr (Rat.num_pos.mpr hqpos).ne').ne' hn
        have hgcd : Nat.gcd q.num.natAbs q.den = 1 := q.reduced
        have h1dvd : slot j ∣ 1 := by
          rw [← hgcd]
          exact Nat.dvd_gcd hdvd2 hdvd1
        exact hprime.ne_one (Nat.dvd_one.mp h1dvd)
      rcases hcop with h0 | h0
      · rw [h0]; exact Nat.zero_le _
      · have hj := h j
        unfold rowOf at hj
        omega
    · have h0 : q.den.factorization p = 0 := by
        by_contra hc
        exact hex (hqsupp p (Or.inr hc))
      rw [h0]
      exact Nat.zero_le _

lemma support_of_step {c : ℕ} {slot : Fin (c + 1) → ℕ} {l : List ℚ}
    (hpos : ∀ q ∈ l, 0 < q)
    (hqsupp : ∀ q ∈ l, ∀ p, q.num.natAbs.factorization p ≠ 0 ∨
      q.den.factorization p ≠ 0 → ∃ j, slot j = p)
    {s t : ℕ} (hs : s ≠ 0) (hstep : step l s = some t)
    (hsupp : ∀ p, s.factorization p ≠ 0 → ∃ j, slot j = p) :
    ∀ p, t.factorization p ≠ 0 → ∃ j, slot j = p := by
  intro p hp
  obtain ⟨q, hqmem, -, -, -, hfact⟩ := step_arith hstep hs hpos (p := p)
  by_cases hnum : q.num.natAbs.factorization p = 0
  · exact hsupp p (by omega)
  · exact hqsupp q hqmem p (Or.inl hnum)

lemma matStep_none_iff {c : ℕ} {slot : Fin (c + 1) → ℕ}
    {l : List ℚ} (hpos : ∀ q ∈ l, 0 < q)
    (hqsupp : ∀ q ∈ l, ∀ p, q.num.natAbs.factorization p ≠ 0 ∨
      q.den.factorization p ≠ 0 → ∃ j, slot j = p)
    {s : ℕ} (hs : s ≠ 0) (_hsupp : ∀ p, s.factorization p ≠ 0 → ∃ j, slot j = p) :
    matStep (l.map (rowOf slot)) (fun j => s.factorization (slot j)) = none ↔
      ∀ q ∈ l, ¬q.den ∣ s := by
  have h1 : matStep (l.map (rowOf slot)) (fun j => s.factorization (slot j)) = none ↔
      ∀ r ∈ l.map (rowOf slot), ¬(∀ j, 0 ≤ (s.factorization (slot j) : ℤ) + r j) := by
    simp only [matStep, Option.map_eq_none_iff, List.find?_eq_none, decide_eq_true_eq]
  rw [h1]
  constructor
  · intro h q hq hdvd
    exact h (rowOf slot q) (List.mem_map_of_mem hq)
      ((applicable_iff (hpos q hq) (hqsupp q hq) hs).mp hdvd)
  · intro h r hr hall
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
    exact h q hq ((applicable_iff (hpos q hq) (hqsupp q hq) hs).mpr hall)

lemma matStep_some_iff {c : ℕ} {slot : Fin (c + 1) → ℕ} :
    ∀ {l : List ℚ} (_hpos : ∀ q ∈ l, 0 < q)
      (_hqsupp : ∀ q ∈ l, ∀ p, q.num.natAbs.factorization p ≠ 0 ∨
        q.den.factorization p ≠ 0 → ∃ j, slot j = p)
      {s : ℕ} (_hs : s ≠ 0) (_hsupp : ∀ p, s.factorization p ≠ 0 → ∃ j, slot j = p)
      {u : MatState c},
      matStep (l.map (rowOf slot)) (fun j => s.factorization (slot j)) = some u ↔
        ∃ t, step l s = some t ∧ u = (fun j => t.factorization (slot j)) ∧
          ∀ p, t.factorization p ≠ 0 → ∃ j, slot j = p := by
  intro l
  induction l with
  | nil =>
    intro _ _ _ _ u
    simp [matStep, step]
  | cons q l ih =>
    intro hpos hqsupp s hs hsupp u
    have hposq : 0 < q := hpos q (by simp)
    have hsuppq : ∀ p, q.num.natAbs.factorization p ≠ 0 ∨
        q.den.factorization p ≠ 0 → ∃ j, slot j = p := hqsupp q (by simp)
    have hposl : ∀ q' ∈ l, 0 < q' := fun q' hq' => hpos q' (List.mem_cons_of_mem _ hq')
    have hsuppl : ∀ q' ∈ l, ∀ p, q'.num.natAbs.factorization p ≠ 0 ∨
        q'.den.factorization p ≠ 0 → ∃ j, slot j = p :=
      fun q' hq' => hqsupp q' (List.mem_cons_of_mem _ hq')
    by_cases hq : q.den ∣ s
    · have happ : ∀ j, 0 ≤ (s.factorization (slot j) : ℤ) + rowOf slot q j :=
        (applicable_iff hposq hsuppq hs).mp hq
      have hstep : step (q :: l) s = some (s * q.num.natAbs / q.den) :=
        step_cons_of_dvd_left hq
      have hnumne : q.num.natAbs ≠ 0 :=
        (Int.natAbs_pos.mpr (Rat.num_pos.mpr hposq).ne').ne'
      have hmul : (s * q.num.natAbs / q.den) * q.den = s * q.num.natAbs :=
        Nat.div_mul_cancel (dvd_mul_of_dvd_left hq _)
      have htne : s * q.num.natAbs / q.den ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hmul
        exact (Nat.mul_ne_zero hs hnumne) hmul.symm
      have hvec : ∀ j, (((s.factorization (slot j) : ℕ) : ℤ) + rowOf slot q j).toNat =
          (s * q.num.natAbs / q.den).factorization (slot j) := by
        intro j
        have hfact := congrArg Nat.factorization hmul
        rw [Nat.factorization_mul htne q.den_pos.ne',
          Nat.factorization_mul hs hnumne] at hfact
        have h2 := Finsupp.ext_iff.mp hfact (slot j)
        simp only [Finsupp.add_apply] at h2
        have heq : ((s.factorization (slot j) : ℕ) : ℤ) + rowOf slot q j =
            (((s * q.num.natAbs / q.den).factorization (slot j) : ℕ) : ℤ) := by
          unfold rowOf
          omega
        rw [heq]
        exact Int.toNat_natCast _
      have htsupp : ∀ p, (s * q.num.natAbs / q.den).factorization p ≠ 0 →
          ∃ j, slot j = p :=
        support_of_step (l := q :: l) hpos hqsupp hs hstep hsupp
      have hdec : decide (∀ j, 0 ≤ ((s.factorization (slot j) : ℕ) : ℤ) +
          (rowOf slot q) j) = true := decide_eq_true happ
      constructor
      · intro hu
        have hu2 : u = fun j => (((s.factorization (slot j) : ℕ) : ℤ) + rowOf slot q j).toNat := by
          simp only [List.map_cons, matStep, List.find?_cons, hdec, Option.map_some] at hu
          exact Option.some.inj hu |>.symm
        refine ⟨s * q.num.natAbs / q.den, hstep, ?_, htsupp⟩
        rw [hu2]
        funext j
        exact hvec j
      · intro h
        obtain ⟨t, htstep, htu, -⟩ := h
        rw [hstep] at htstep
        injection htstep with ht_eq
        subst ht_eq
        have hm : matStep ((q :: l).map (rowOf slot)) (fun j => s.factorization (slot j)) =
            some (fun j => (((s.factorization (slot j) : ℕ) : ℤ) + rowOf slot q j).toNat) := by
          simp [matStep, hdec]
        rw [hm, htu]
        congr 1
        funext j
        exact hvec j
    · have hnotapp : ¬∀ j, 0 ≤ ((s.factorization (slot j) : ℕ) : ℤ) + rowOf slot q j :=
        fun hall => hq ((applicable_iff hposq hsuppq hs).mpr hall)
      have hdecfalse : decide (∀ j, 0 ≤ ((s.factorization (slot j) : ℕ) : ℤ) +
          rowOf slot q j) = false := decide_eq_false hnotapp
      have hmat_tail : matStep ((q :: l).map (rowOf slot))
            (fun j => s.factorization (slot j)) =
          matStep (l.map (rowOf slot)) (fun j => s.factorization (slot j)) := by
        simp only [List.map_cons, matStep, List.find?_cons, hdecfalse]
      rw [hmat_tail, step_cons_of_not_dvd hq]
      exact ih hposl hsuppl hs hsupp

lemma vecOf_two {c : ℕ} {slot : Fin (c + 1) → ℕ} (hslot0 : slot 0 = 2)
    (hslotinj : Function.Injective slot) :
    (fun j => (2 : ℕ).factorization (slot j)) = matInit c := by
  funext j
  by_cases hj : j = 0
  · subst hj
    simp [matInit, hslot0, Nat.prime_two.factorization]
  · have hne : slot j ≠ 2 := by
      intro h
      apply hj
      apply hslotinj
      rw [h, hslot0]
    simp [matInit, hj, Nat.prime_two.factorization, Finsupp.single_eq_of_ne hne]

lemma haltsIn_iff_haltsInMat {c : ℕ} {slot : Fin (c + 1) → ℕ}
    (hslotinj : Function.Injective slot) (hslot0 : slot 0 = 2)
    {prog₂ : List ℚ} (hpos : ∀ q ∈ prog₂, 0 < q)
    (hsupp : ∀ q ∈ prog₂, ∀ p, q.num.natAbs.factorization p ≠ 0 ∨
      q.den.factorization p ≠ 0 → ∃ j, slot j = p) :
    ∀ {k : ℕ}, HaltsIn prog₂ k ↔ HaltsInMat (prog₂.map (rowOf slot)) k := by
  have supp_two : ∀ p, (2 : ℕ).factorization p ≠ 0 → ∃ j, slot j = p := by
    intro p hp
    have hp2 : p = 2 := by
      by_contra hne
      rw [Nat.prime_two.factorization] at hp
      simp [show ¬(2 : ℕ) = p from fun h => hne h.symm] at hp
    exact ⟨0, by rw [hp2, hslot0]⟩
  have key : ∀ {k s : ℕ}, s ≠ 0 → (∀ p, s.factorization p ≠ 0 → ∃ j, slot j = p) →
      ((∀ {t : ℕ}, run prog₂ k s = some t →
        matRun (prog₂.map (rowOf slot)) k (fun j => s.factorization (slot j)) =
            some (fun j => t.factorization (slot j)) ∧
          ∀ p, t.factorization p ≠ 0 → ∃ j, slot j = p) ∧
       (∀ {u : MatState c},
        matRun (prog₂.map (rowOf slot)) k (fun j => s.factorization (slot j)) = some u →
        ∃ t, run prog₂ k s = some t ∧ u = (fun j => t.factorization (slot j)) ∧
          ∀ p, t.factorization p ≠ 0 → ∃ j, slot j = p)) := by
    intro k
    induction k with
    | zero =>
      intro s hs hsupps
      constructor
      · intro t hrun
        have hst : s = t := Option.some.inj hrun
        subst hst
        exact ⟨rfl, hsupps⟩
      · intro u hu
        exact ⟨s, rfl, (Option.some.inj hu).symm, hsupps⟩
    | succ k ih =>
      intro s hs hsupps
      constructor
      · intro t hrun
        have hstep : ∃ s1, step prog₂ s = some s1 ∧ run prog₂ k s1 = some t := by
          have h2 : run prog₂ (k + 1) s = (step prog₂ s).bind (run prog₂ k) := rfl
          rw [h2] at hrun
          exact Option.bind_eq_some_iff.mp hrun
        obtain ⟨s1, hstep1, hrun1⟩ := hstep
        have hs1ne : s1 ≠ 0 := state_ne_zero_of_run hpos hs
          (show run prog₂ 1 s = some s1 from by rw [run_one]; exact hstep1)
        have hsupps1 : ∀ p, s1.factorization p ≠ 0 → ∃ j, slot j = p :=
          support_of_step hpos hsupp hs hstep1 hsupps
        have hmatstep : matStep (prog₂.map (rowOf slot)) (fun j => s.factorization (slot j)) =
            some (fun j => s1.factorization (slot j)) :=
          (matStep_some_iff hpos hsupp hs hsupps).mpr ⟨s1, hstep1, rfl, hsupps1⟩
        obtain ⟨hrunmat2, hsuppt⟩ := (ih hs1ne hsupps1).1 hrun1
        refine ⟨?_, hsuppt⟩
        have h2 : matRun (prog₂.map (rowOf slot)) (k + 1) (fun j => s.factorization (slot j)) =
            (matStep (prog₂.map (rowOf slot)) (fun j => s.factorization (slot j))).bind
              (matRun (prog₂.map (rowOf slot)) k) := rfl
        rw [h2, hmatstep, Option.bind_some]
        exact hrunmat2
      · intro u hu
        have h2 : matRun (prog₂.map (rowOf slot)) (k + 1) (fun j => s.factorization (slot j)) =
            (matStep (prog₂.map (rowOf slot)) (fun j => s.factorization (slot j))).bind
              (matRun (prog₂.map (rowOf slot)) k) := rfl
        rw [h2] at hu
        obtain ⟨u1, hmu1, hmu2⟩ := Option.bind_eq_some_iff.mp hu
        obtain ⟨s1', hstep1', rfl, hsupps1'⟩ :=
          (matStep_some_iff hpos hsupp hs hsupps).mp hmu1
        have hs1'ne : s1' ≠ 0 := state_ne_zero_of_run hpos hs
          (show run prog₂ 1 s = some s1' from by rw [run_one]; exact hstep1')
        obtain ⟨t', hrun', rfl, hsuppt'⟩ := (ih hs1'ne hsupps1').2 hmu2
        refine ⟨t', ?_, rfl, hsuppt'⟩
        have h3 : run prog₂ (k + 1) s = (step prog₂ s).bind (run prog₂ k) := rfl
        rw [h3, hstep1', Option.bind_some]
        exact hrun'
  intro k
  constructor
  · intro h
    obtain ⟨t, hrun, hstepn⟩ := h
    obtain ⟨hrunmat, hsuppt⟩ := (key (by norm_num) supp_two).1 hrun
    refine ⟨fun j => t.factorization (slot j), ?_, ?_⟩
    · rw [← vecOf_two hslot0 hslotinj]
      exact hrunmat
    · exact (matStep_none_iff hpos hsupp
        (state_ne_zero_of_run hpos (by norm_num) hrun) hsuppt).mpr
        (step_eq_none_iff.mp hstepn)
  · intro h
    obtain ⟨u, hrunmat, hstepmat⟩ := h
    rw [← vecOf_two hslot0 hslotinj] at hrunmat
    obtain ⟨t, hrun, rfl, hsuppt⟩ := (key (by norm_num) supp_two).2 hrunmat
    refine ⟨t, hrun, ?_⟩
    exact step_eq_none_iff.mpr
      ((matStep_none_iff hpos hsupp
        (state_ne_zero_of_run hpos (by norm_num) hrun) hsuppt).mp hstepmat)

def listsOfLength {α : Type*} : ℕ → List α → List (List α)
  | 0, _ => [[]]
  | n + 1, xs => xs.flatMap fun x => (listsOfLength n xs).map (x :: ·)

lemma mem_listsOfLength {α : Type*} {xs : List α} :
    ∀ {n : ℕ} {l : List α}, l ∈ listsOfLength n xs ↔ l.length = n ∧ ∀ x ∈ l, x ∈ xs := by
  intro n
  induction n with
  | zero =>
    intro l
    cases l with
    | nil => simp [listsOfLength]
    | cons a l => simp [listsOfLength]
  | succ n ih =>
    intro l
    cases l with
    | nil => simp [listsOfLength]
    | cons a l =>
      simp only [listsOfLength, List.mem_flatMap, List.mem_map, List.length_cons,
        List.mem_cons]
      constructor
      · rintro ⟨x, hx, y, hy, hxy⟩
        injection hxy with hax hyl
        subst hax
        subst hyl
        rw [ih] at hy
        refine ⟨by simp [hy.1], ?_⟩
        intro z hz
        rcases hz with rfl | hz
        · exact hx
        · exact hy.2 z hz
      · rintro ⟨hlen, hmem⟩
        refine ⟨a, hmem a (by simp), l, ih.mpr ⟨by simpa using hlen,
          fun z hz => hmem z (Or.inr hz)⟩, rfl⟩

/-- All rows over `Fin (c+1)` slots with entries in `[-(c+1), c+1]`. -/
noncomputable def allRows (c : ℕ) : List (Fin (c + 1) → ℤ) :=
  (Finset.univ : Finset (Fin (c + 1) → Fin (2 * c + 3))).toList.map
    fun f j => ((f j : ℕ) : ℤ) - (c + 1)

lemma mem_allRows {c : ℕ} {r : Fin (c + 1) → ℤ} :
    r ∈ allRows c ↔ ∀ j, (-(c + 1 : ℤ)) ≤ r j ∧ r j ≤ (c + 1 : ℤ) := by
  constructor
  · intro hr j
    obtain ⟨f, -, hf⟩ := List.mem_map.mp hr
    have hfj := (f j).isLt
    have h1 : ((f j : ℕ) : ℤ) < 2 * c + 3 := by exact_mod_cast hfj
    have h2 : (0 : ℤ) ≤ (f j : ℕ) := by exact_mod_cast Nat.zero_le _
    have hrj : r j = ((f j : ℕ) : ℤ) - (c + 1) := by
      rw [← hf]
    omega
  · intro hr
    apply List.mem_map.mpr
    refine ⟨fun j => ⟨(r j + (c + 1)).toNat, by
      have hj := hr j
      omega⟩, by simp, ?_⟩
    funext j
    have hj := hr j
    have hcast : (((r j + (c + 1)).toNat : ℕ) : ℤ) = r j + (c + 1) :=
      Int.toNat_of_nonneg (by omega)
    simp only []
    omega

/-- All matrices with at most `D` rows and entries in `[-(c+1), c+1]`. -/
noncomputable def allMatsUpTo (c D : ℕ) : List (List (Fin (c + 1) → ℤ)) :=
  (List.range (D + 1)).flatMap fun r => listsOfLength r (allRows c)

lemma mem_allMatsUpTo {c D : ℕ} {mat : List (Fin (c + 1) → ℤ)} :
    mat ∈ allMatsUpTo c D ↔ mat.length ≤ D ∧
      ∀ row ∈ mat, ∀ j, (-(c + 1 : ℤ)) ≤ row j ∧ row j ≤ (c + 1 : ℤ) := by
  constructor
  · intro h
    obtain ⟨r, hr, hmat⟩ := List.mem_flatMap.mp h
    rw [mem_listsOfLength] at hmat
    refine ⟨by rw [hmat.1]; exact Nat.lt_succ_iff.mp (List.mem_range.mp hr), ?_⟩
    intro row hrow j
    exact mem_allRows.mp (hmat.2 row hrow) j
  · rintro ⟨hlen, hmem⟩
    apply List.mem_flatMap.mpr
    exact ⟨mat.length, List.mem_range.mpr (Nat.lt_succ_of_le hlen),
      mem_listsOfLength.mpr ⟨rfl, fun row hrow => mem_allRows.mpr (hmem row hrow)⟩⟩

/-- The halting time of a matrix (0 if it does not halt). -/
noncomputable def runtimeNatMat {c : ℕ} (mat : List (Fin (c + 1) → ℤ)) : ℕ := by
  classical
  exact if h : ∃ k, HaltsInMat mat k then Classical.choose h else 0

lemma runtimeNatMat_eq {c : ℕ} {mat : List (Fin (c + 1) → ℤ)} {k : ℕ}
    (h : HaltsInMat mat k) : runtimeNatMat mat = k := by
  unfold runtimeNatMat
  rw [dite_eq_left ⟨k, h⟩]
  exact matHaltsIn_unique (Classical.choose_spec ⟨k, h⟩) h

/-- The bound for offset `c`: maximum matrix runtime over all matrices
with at most `c + (c+2)^(c+1)` rows and entries bounded by `c+1`. -/
noncomputable def boundOf (c : ℕ) : ℕ :=
  (allMatsUpTo c (usedBound c)).foldr
    (fun mat acc => max (runtimeNatMat mat) acc) 0

lemma le_boundOf {c : ℕ} {mat : List (Fin (c + 1) → ℤ)} {k : ℕ}
    (hmem : mat ∈ allMatsUpTo c (usedBound c))
    (h : HaltsInMat mat k) : k ≤ boundOf c := by
  rw [← runtimeNatMat_eq h]
  have hle : ∀ (l : List (List (Fin (c + 1) → ℤ))), mat ∈ l →
      runtimeNatMat mat ≤ l.foldr (fun m acc => max (runtimeNatMat m) acc) 0 := by
    intro l
    induction l with
    | nil => intro hm; simp at hm
    | cons a l ih =>
      intro hm
      rcases List.mem_cons.mp hm with rfl | hm
      · simp only [List.foldr_cons]
        exact le_max_left _ _
      · simp only [List.foldr_cons]
        exact le_trans (ih hm) (le_max_right _ _)
  exact hle _ hmem

end Fractran
