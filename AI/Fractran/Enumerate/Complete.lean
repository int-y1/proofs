import AI.Fractran.Enumerate.Alg
import AI.Fractran.Bounded.Bounded
import Mathlib.Tactic

/-!
# Fractran busy beaver: completeness-cost pruning (verified enumerator)

A slot matrix is *complete* (`CompleteMat`) if every odd slot occurring
positively also occurs negatively and vice versa, and it has an `x/2`
row (`HasX2Mat`: slot-`0` entry `-1`, all other entries `≥ 0`).  By the
deletion lemmas in `Lemmas.lean` (`haltsIn_le_of_not_complete`), an
incomplete halting program at exact `(p, f)` with runtime `> v` is
impossible once the smaller-grid bounds `BBFractran p' f ≤ v` (`p' < p`)
and `BBFractran p' f' ≤ v` (`p' < p`, `f' < f`) are known.  Contraposing
`neededNat_le_of_complete_append` — the matrix form of the C++
completeness-cost lower bound, with the `+1/+2/+3` adjustment weakened
to `+2` (no `x/2` row yet) / `+1` (imperfect columns remain) — every
pre of a complete matrix satisfies `needed ≤ remaining budget`.
This lower bound is what the pruned enumerators prune by: the fast
packed enumerator in `Enumerate/Fast.lean` (proved sound in
`Enumerate/FastProof.lean`, in its exact C++ form).
-/

namespace Fractran

/-- Slot occurs with a positive entry in some row. -/
def colPosB {c : ℕ} (mat : List (Fin (c + 1) → ℤ)) (j : Fin (c + 1)) : Bool :=
  mat.any fun r => decide (0 < r j)

/-- Slot occurs with a negative entry in some row. -/
def colNegB {c : ℕ} (mat : List (Fin (c + 1) → ℤ)) (j : Fin (c + 1)) : Bool :=
  mat.any fun r => decide (r j < 0)

lemma colPosB_eq_true_iff {c : ℕ} {mat : List (Fin (c + 1) → ℤ)}
    {j : Fin (c + 1)} :
    colPosB mat j = true ↔ ∃ r ∈ mat, 0 < r j := by
  simp [colPosB, List.any_eq_true]

lemma colNegB_eq_true_iff {c : ℕ} {mat : List (Fin (c + 1) → ℤ)}
    {j : Fin (c + 1)} :
    colNegB mat j = true ↔ ∃ r ∈ mat, r j < 0 := by
  simp [colNegB, List.any_eq_true]

/-- Row is of `x/2` form: slot-`0` entry `-1`, all other entries `≥ 0`. -/
def hasX2RowB {c : ℕ} (r : Fin (c + 1) → ℤ) : Bool :=
  decide (r 0 = -1) &&
    (List.finRange (c + 1)).all fun j => decide (j.val = 0 ∨ 0 ≤ r j)

lemma hasX2RowB_iff {c : ℕ} {r : Fin (c + 1) → ℤ} :
    hasX2RowB r = true ↔ r 0 = -1 ∧ ∀ j : Fin (c + 1), j ≠ 0 → 0 ≤ r j := by
  constructor
  · intro h
    simp only [hasX2RowB, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true] at h
    obtain ⟨h1, hall⟩ := h
    refine ⟨h1, ?_⟩
    intro j hj
    have hj' := hall j (List.mem_finRange j)
    rcases hj' with hval | hge
    · exfalso
      apply hj
      exact Fin.ext hval
    · exact hge
  · rintro ⟨h1, h2⟩
    simp only [hasX2RowB, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true]
    refine ⟨h1, ?_⟩
    intro j _
    by_cases hj : j = 0
    · left
      rw [hj]
      rfl
    · right
      exact h2 j hj

/-- The `x/2`-row predicate on matrices. -/
def HasX2Mat {c : ℕ} (mat : List (Fin (c + 1) → ℤ)) : Prop :=
  ∃ r ∈ mat, r 0 = -1 ∧ ∀ j : Fin (c + 1), j ≠ 0 → 0 ≤ r j

/-- Some row is of `x/2` form. -/
def hasX2B {c : ℕ} (mat : List (Fin (c + 1) → ℤ)) : Bool :=
  mat.any hasX2RowB

lemma hasX2B_eq_true_iff {c : ℕ} {mat : List (Fin (c + 1) → ℤ)} :
    hasX2B mat = true ↔ HasX2Mat mat := by
  simp [hasX2B, HasX2Mat, List.any_eq_true, hasX2RowB_iff]

/-- Every odd slot occurs positively iff it occurs negatively. -/
def CompleteMat {c : ℕ} (mat : List (Fin (c + 1) → ℤ)) : Prop :=
  ∀ j : Fin (c + 1), j ≠ 0 →
    ((∃ r ∈ mat, 0 < r j) ↔ (∃ r ∈ mat, r j < 0))

/-- Odd slot occurring with exactly one sign in `mat`. -/
def imperfectB {c : ℕ} (mat : List (Fin (c + 1) → ℤ)) (j : Fin (c + 1)) :
    Bool :=
  decide (j ≠ 0) &&
    ((colPosB mat j && !colNegB mat j) || (colNegB mat j && !colPosB mat j))

lemma imperfectB_iff {c : ℕ} {mat : List (Fin (c + 1) → ℤ)}
    {j : Fin (c + 1)} :
    imperfectB mat j = true ↔ j ≠ 0 ∧
      ((colPosB mat j = true ∧ colNegB mat j = false) ∨
        (colNegB mat j = true ∧ colPosB mat j = false)) := by
  simp [imperfectB]

/-- Number of imperfect odd slots. -/
def needCount {c : ℕ} (mat : List (Fin (c + 1) → ℤ)) : ℕ :=
  (List.finRange (c + 1)).countP (imperfectB mat)

/-- The completeness cost of a row pre from its column summary:
`needCount` plus marginally `2` if no `x/2` row is present yet (one
prime for its slot-`0` entry, one fraction for the row itself), else
`1` if imperfect columns still need a future row. -/
def neededOfSummary {c : ℕ} (pos neg : Fin (c + 1) → Bool) (hx2 : Bool) :
    ℕ :=
  let need := (List.finRange (c + 1)).countP fun j =>
    decide (j ≠ 0) && ((pos j && !neg j) || (neg j && !pos j))
  need + (if hx2 then (if 0 < need then 1 else 0) else 2)

/-- The completeness cost of a matrix pre. -/
def neededNat {c : ℕ} (mat : List (Fin (c + 1) → ℤ)) : ℕ :=
  neededOfSummary (colPosB mat) (colNegB mat) (hasX2B mat)

lemma neededNat_eq {c : ℕ} (mat : List (Fin (c + 1) → ℤ)) :
    neededNat mat = needCount mat +
      (if hasX2B mat then (if 0 < needCount mat then 1 else 0) else 2) :=
  rfl

lemma countP_le_sum_map {α : Type*} {l : List α} {P : α → Bool}
    {f : α → ℕ} (h : ∀ j ∈ l, P j = true → 1 ≤ f j) :
    l.countP P ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ih' := ih (fun j hj hP => h j (List.mem_cons_of_mem a hj) hP)
    by_cases ha : P a = true
    · have h1 : 1 ≤ f a := h a (by simp) ha
      simp only [List.countP_cons, ha, ↓reduceIte, List.map_cons,
        List.sum_cons]
      omega
    · have ha' : P a = false := Bool.eq_false_iff.mpr ha
      simp only [List.countP_cons, ha', Bool.false_eq_true, ↓reduceIte,
        List.map_cons, List.sum_cons]
      omega

lemma totalL1_eq_sum_finRange {c : ℕ} (mat : List (Fin (c + 1) → ℤ)) :
    totalL1 mat =
      ((List.finRange (c + 1)).map fun j =>
        (mat.map fun r => (r j).natAbs).sum).sum := by
  induction mat with
  | nil => simp [totalL1]
  | cons r rest ih =>
    have hcons : ((List.finRange (c + 1)).map fun j =>
          ((r :: rest).map fun row => (row j).natAbs).sum) =
        ((List.finRange (c + 1)).map fun j =>
          (r j).natAbs + (rest.map fun row => (row j).natAbs).sum) := by
      apply List.map_congr_left
      intro j _
      simp
    calc totalL1 (r :: rest) = rowL1 r + totalL1 rest := rfl
      _ = ((List.finRange (c + 1)).map fun j => (r j).natAbs).sum +
            ((List.finRange (c + 1)).map fun j =>
              (rest.map fun row => (row j).natAbs).sum).sum := by
          rw [rowL1_eq_sum, Fin.sum_univ_def, ih]
      _ = ((List.finRange (c + 1)).map fun j =>
            ((r :: rest).map fun row => (row j).natAbs).sum).sum := by
          rw [hcons, List.sum_map_add]

/-- An imperfect slot of the pre occurs (with the missing sign) in
the suffix of a complete completion. -/
lemma exists_suffix_ne_of_imperfect {c : ℕ}
    {pre suffix : List (Fin (c + 1) → ℤ)}
    (hcomp : CompleteMat (pre ++ suffix)) {j : Fin (c + 1)}
    (hj : imperfectB pre j = true) :
    ∃ r ∈ suffix, r j ≠ 0 := by
  rw [imperfectB_iff] at hj
  obtain ⟨hj0, hcase⟩ := hj
  rcases hcase with ⟨hpos, hnegf⟩ | ⟨hneg, hposf⟩
  · obtain ⟨r0, hr0mem, hr0pos⟩ := colPosB_eq_true_iff.mp hpos
    obtain ⟨r1, hr1mem, hr1neg⟩ :=
      (hcomp j hj0).mp ⟨r0, List.mem_append_left _ hr0mem, hr0pos⟩
    refine ⟨r1, ?_, ne_of_lt hr1neg⟩
    rcases List.mem_append.mp hr1mem with h | h
    · exfalso
      have ht : colNegB pre j = true :=
        colNegB_eq_true_iff.mpr ⟨r1, h, hr1neg⟩
      rw [hnegf] at ht
      exact Bool.false_ne_true ht
    · exact h
  · obtain ⟨r0, hr0mem, hr0neg⟩ := colNegB_eq_true_iff.mp hneg
    obtain ⟨r1, hr1mem, hr1pos⟩ :=
      (hcomp j hj0).mpr ⟨r0, List.mem_append_left _ hr0mem, hr0neg⟩
    refine ⟨r1, ?_, ne_of_gt hr1pos⟩
    rcases List.mem_append.mp hr1mem with h | h
    · exfalso
      have ht : colPosB pre j = true :=
        colPosB_eq_true_iff.mpr ⟨r1, h, hr1pos⟩
      rw [hposf] at ht
      exact Bool.false_ne_true ht
    · exact h

lemma needCount_le_totalL1_of_complete {c : ℕ}
    {pre suffix : List (Fin (c + 1) → ℤ)}
    (hcomp : CompleteMat (pre ++ suffix)) :
    needCount pre ≤ totalL1 suffix := by
  rw [totalL1_eq_sum_finRange]
  apply countP_le_sum_map
  intro j _ hj
  obtain ⟨r, hr, hrne⟩ := exists_suffix_ne_of_imperfect hcomp hj
  exact le_trans (Int.natAbs_pos.mpr hrne)
    (List.single_le_sum (fun x _ => Nat.zero_le x) _
      (List.mem_map_of_mem hr))

lemma countP_or_of_disjoint {α : Type*} {l : List α} {P Q : α → Bool}
    (hdisj : ∀ j ∈ l, ¬(P j = true ∧ Q j = true)) :
    l.countP (fun j => P j || Q j) = l.countP P + l.countP Q := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ih' := ih (fun j hj => hdisj j (List.mem_cons_of_mem a hj))
    have hdisja := hdisj a (by simp)
    by_cases hPa : P a = true
    · have hQa : Q a = false := Bool.eq_false_iff.mpr
        (fun hQ => hdisja ⟨hPa, hQ⟩)
      simp only [List.countP_cons, hPa, hQa, Bool.true_or,
        Bool.false_eq_true, ↓reduceIte] at ih' ⊢
      omega
    · have hPa' : P a = false := Bool.eq_false_iff.mpr hPa
      by_cases hQa : Q a = true
      · simp only [List.countP_cons, hPa', hQa, Bool.or_true,
          Bool.false_eq_true, ↓reduceIte] at ih' ⊢
        omega
      · have hQa' : Q a = false := Bool.eq_false_iff.mpr hQa
        simp only [List.countP_cons, hPa', hQa', Bool.false_or,
          Bool.false_eq_true, ↓reduceIte] at ih' ⊢
        omega

lemma countP_finRange_zero : ∀ c : ℕ,
    (List.finRange (c + 1)).countP (fun j => decide (j = 0)) = 1
  | 0 => by decide
  | c + 1 => by
    rw [List.finRange_succ]
    simp

lemma exists_of_countP_pos {α : Type*} {l : List α} {P : α → Bool}
    (h : 0 < l.countP P) : ∃ j ∈ l, P j = true := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    by_cases ha : P a = true
    · exact ⟨a, by simp, ha⟩
    · have ha' : P a = false := Bool.eq_false_iff.mpr ha
      simp only [List.countP_cons, ha', Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨j, hj, hP⟩ := ih (by omega)
      exact ⟨j, List.mem_cons_of_mem a hj, hP⟩

/-- **Matrix `needed` lower bound.** If `pre ++ suffix` is complete
with an `x/2` row, the completeness cost of the pre is at most the
remaining prime-plus-fraction budget of the suffix. -/
lemma neededNat_le_of_complete_append {c : ℕ}
    {pre suffix : List (Fin (c + 1) → ℤ)}
    (hcomp : CompleteMat (pre ++ suffix))
    (hx2 : HasX2Mat (pre ++ suffix)) :
    neededNat pre ≤ totalL1 suffix + suffix.length := by
  have hneed : needCount pre ≤ totalL1 suffix :=
    needCount_le_totalL1_of_complete hcomp
  rw [neededNat_eq]
  by_cases hx2pre : hasX2B pre = true
  · rw [ite_eq_left hx2pre]
    by_cases hneedpos : 0 < needCount pre
    · rw [ite_eq_left hneedpos]
      have hlen : 1 ≤ suffix.length := by
        have hpos' : 0 < (List.finRange (c + 1)).countP
            (imperfectB pre) := hneedpos
        obtain ⟨j, -, hj⟩ := exists_of_countP_pos hpos'
        obtain ⟨r, hr, -⟩ := exists_suffix_ne_of_imperfect hcomp hj
        exact List.length_pos_of_mem hr
      omega
    · rw [ite_eq_right hneedpos]
      omega
  · rw [ite_eq_right hx2pre]
    obtain ⟨r, hrfull, hr0⟩ := hx2
    have hrpre : r ∉ pre := fun hrpre =>
      hx2pre (hasX2B_eq_true_iff.mpr ⟨r, hrpre, hr0⟩)
    have hrsuf : r ∈ suffix :=
      (List.mem_append.mp hrfull).resolve_left hrpre
    have hlen : 1 ≤ suffix.length := List.length_pos_of_mem hrsuf
    have hneed1 : needCount pre + 1 ≤ totalL1 suffix := by
      have hcount : (List.finRange (c + 1)).countP
          (fun j => imperfectB pre j || decide (j = 0)) =
          needCount pre + 1 := by
        rw [countP_or_of_disjoint (P := imperfectB pre)
          (Q := fun j => decide (j = 0)) (by
          intro j _ ⟨himp, hzeq⟩
          rw [imperfectB_iff] at himp
          exact himp.1 (of_decide_eq_true hzeq)),
          countP_finRange_zero]
        rfl
      rw [totalL1_eq_sum_finRange, ← hcount]
      apply countP_le_sum_map
      intro j _ hj
      by_cases hj0 : j = 0
      · subst hj0
        have hr0j : r 0 = -1 := hr0.1
        have h1 : (1 : ℕ) ≤ (r 0).natAbs := by
          rw [hr0j]
          simp
        exact le_trans h1
          (List.single_le_sum (fun x _ => Nat.zero_le x) _
            (List.mem_map_of_mem hrsuf))
      · have himp : imperfectB pre j = true := by
          by_contra hcon
          have hf : imperfectB pre j = false := Bool.eq_false_iff.mpr hcon
          have hz : decide (j = 0) = false := decide_eq_false hj0
          rw [hf, hz] at hj
          simp at hj
        obtain ⟨r', hr', hr'ne⟩ := exists_suffix_ne_of_imperfect hcomp himp
        exact le_trans (Int.natAbs_pos.mpr hr'ne)
          (List.single_le_sum (fun x _ => Nat.zero_le x) _
            (List.mem_map_of_mem hr'))
    omega

lemma rowOf_pos_iff {c : ℕ} {slot : Fin (c + 1) → ℕ} {q : ℚ} (hq : 0 < q)
    (j : Fin (c + 1)) :
    0 < rowOf slot q j ↔ q.num.natAbs.factorization (slot j) ≠ 0 := by
  have hcop := num_den_factorization_eq_zero_or hq (slot j)
  unfold rowOf
  rcases hcop with hnum | hden
  · constructor
    · intro h
      omega
    · intro h
      exact (h hnum).elim
  · constructor
    · intro h
      omega
    · intro h
      omega

lemma rowOf_neg_iff {c : ℕ} {slot : Fin (c + 1) → ℕ} {q : ℚ} (hq : 0 < q)
    (j : Fin (c + 1)) :
    rowOf slot q j < 0 ↔ q.den.factorization (slot j) ≠ 0 := by
  have hcop := num_den_factorization_eq_zero_or hq (slot j)
  unfold rowOf
  rcases hcop with hnum | hden
  · constructor
    · intro h
      omega
    · intro h
      omega
  · constructor
    · intro h
      omega
    · intro h
      exact (h hden).elim

/-- Completeness and the `x/2` row transfer from a program to its slot
matrix. -/
lemma completeMat_map_rowOf {c : ℕ} {slot : Fin (c + 1) → ℕ}
    (hinj : Function.Injective slot) (hslot0 : slot 0 = 2)
    (hprime : ∀ j, (slot j).Prime)
    {prog : List ℚ} (hpos : ∀ q ∈ prog, 0 < q)
    (hcomp : IsCompleteProg prog) :
    CompleteMat (prog.map (rowOf slot)) ∧
      HasX2Mat (prog.map (rowOf slot)) := by
  have hne2 : ∀ j : Fin (c + 1), j ≠ 0 → slot j ≠ 2 := by
    intro j hj h
    apply hj
    apply hinj
    rw [h, hslot0]
  constructor
  · intro j hj0
    have hiff : posOccurs prog (slot j) ↔ negOccurs prog (slot j) :=
      hcomp.1 (slot j) (hprime j) (hne2 j hj0)
    have hposmat : (∃ r ∈ prog.map (rowOf slot), 0 < r j) ↔
        posOccurs prog (slot j) := by
      constructor
      · rintro ⟨r, hr, hrpos⟩
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
        exact ⟨q, hq, (rowOf_pos_iff (hpos q hq) j).mp hrpos⟩
      · rintro ⟨q, hq, hqfact⟩
        exact ⟨rowOf slot q, List.mem_map_of_mem hq,
          (rowOf_pos_iff (hpos q hq) j).mpr hqfact⟩
    have hnegmat : (∃ r ∈ prog.map (rowOf slot), r j < 0) ↔
        negOccurs prog (slot j) := by
      constructor
      · rintro ⟨r, hr, hrneg⟩
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
        exact ⟨q, hq, (rowOf_neg_iff (hpos q hq) j).mp hrneg⟩
      · rintro ⟨q, hq, hqfact⟩
        exact ⟨rowOf slot q, List.mem_map_of_mem hq,
          (rowOf_neg_iff (hpos q hq) j).mpr hqfact⟩
    exact hposmat.trans (hiff.trans hnegmat.symm)
  · obtain ⟨q, hq, hden2⟩ := hcomp.2
    have hqpos : 0 < q := hpos q hq
    refine ⟨rowOf slot q, List.mem_map_of_mem hq, ?_, ?_⟩
    · have hdenfact2 : q.den.factorization 2 = 1 := by
        rw [hden2]
        simp [Nat.prime_two.factorization]
      have hnumfact2 : q.num.natAbs.factorization 2 = 0 := by
        rcases num_den_factorization_eq_zero_or hqpos 2 with h | h
        · exact h
        · rw [h] at hdenfact2
          simp at hdenfact2
      show rowOf slot q 0 = -1
      unfold rowOf
      rw [hslot0, hnumfact2, hdenfact2]
      norm_num
    · intro j hj
      have hdenfact : q.den.factorization (slot j) = 0 := by
        rw [hden2, Nat.prime_two.factorization]
        exact Finsupp.single_eq_of_ne (hne2 j hj)
      show 0 ≤ rowOf slot q j
      unfold rowOf
      rw [hdenfact]
      simp

/-- Completeness is invariant under odd-slot permutation. -/
lemma completeMat_permMat {c : ℕ} {σ : Equiv.Perm (Fin (c + 1))}
    (hσ : σ 0 = 0) {mat : List (Fin (c + 1) → ℤ)} (h : CompleteMat mat) :
    CompleteMat (permMat σ mat) := by
  intro j hj0
  have hσj : σ j ≠ 0 := fun h0 => hj0 (σ.injective (by rw [h0, hσ]))
  have hpos : (∃ r ∈ permMat σ mat, 0 < r j) ↔
      ∃ r ∈ mat, 0 < r (σ j) := by
    constructor
    · rintro ⟨r, hr, hrpos⟩
      obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr
      exact ⟨r0, hr0, hrpos⟩
    · rintro ⟨r0, hr0, hrpos⟩
      exact ⟨permRow σ r0, List.mem_map_of_mem hr0, hrpos⟩
  have hneg : (∃ r ∈ permMat σ mat, r j < 0) ↔
      ∃ r ∈ mat, r (σ j) < 0 := by
    constructor
    · rintro ⟨r, hr, hrneg⟩
      obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr
      exact ⟨r0, hr0, hrneg⟩
    · rintro ⟨r0, hr0, hrneg⟩
      exact ⟨permRow σ r0, List.mem_map_of_mem hr0, hrneg⟩
  exact hpos.trans ((h (σ j) hσj).trans hneg.symm)

/-- The `x/2` row is invariant under odd-slot permutation. -/
lemma hasX2Mat_permMat {c : ℕ} {σ : Equiv.Perm (Fin (c + 1))}
    (hσ : σ 0 = 0) {mat : List (Fin (c + 1) → ℤ)} (h : HasX2Mat mat) :
    HasX2Mat (permMat σ mat) := by
  obtain ⟨r, hr, hr0, hrj⟩ := h
  refine ⟨permRow σ r, List.mem_map_of_mem hr, ?_, ?_⟩
  · show permRow σ r 0 = -1
    simp [permRow, hσ, hr0]
  · intro j hj
    have hσj : σ j ≠ 0 := fun h0 => hj (σ.injective (by rw [h0, hσ]))
    show 0 ≤ permRow σ r j
    simp only [permRow]
    exact hrj (σ j) hσj

/-- Slot-matrix transfer with the program and slots exposed. -/
lemma exists_slot_matrix_of_attains {p f n : ℕ} (h : Attains p f n) :
    ∃ (prog : List ℚ) (slot : Fin (p + 1) → ℕ),
      prog.length = f ∧ primesUsed prog = p ∧ (∀ q ∈ prog, 0 < q) ∧
      HaltsIn prog n ∧ Function.Injective slot ∧ slot 0 = 2 ∧
      (∀ j, (slot j).Prime) ∧
      (∀ q ∈ prog, ∀ prime, q.num.natAbs.factorization prime ≠ 0 ∨
        q.den.factorization prime ≠ 0 → ∃ j, slot j = prime) ∧
      (prog.map (rowOf slot)).length = f ∧
      totalL1 (prog.map (rowOf slot)) = p ∧
      HaltsInMat (prog.map (rowOf slot)) n := by
  obtain ⟨prog, hlen, hp, hpos, hhalt⟩ := h
  set Sall : Finset ℕ := insert 2 (prog.toFinset.biUnion fun q =>
    q.num.natAbs.primeFactors ∪ q.den.primeFactors) with hSalldef
  have hcardSall : Sall.card ≤ p + 1 := by
    have h1 : (prog.toFinset.biUnion fun q =>
        q.num.natAbs.primeFactors ∪ q.den.primeFactors).card ≤
        primesUsed prog := by
      calc (prog.toFinset.biUnion fun q =>
            q.num.natAbs.primeFactors ∪ q.den.primeFactors).card
          ≤ ∑ q ∈ prog.toFinset,
              (q.num.natAbs.primeFactors ∪ q.den.primeFactors).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ q ∈ prog.toFinset,
              (q.num.natAbs.primeFactors.card + q.den.primeFactors.card) := by
            apply Finset.sum_le_sum
            intro q _
            exact Finset.card_union_le _ _
        _ = (∑ q ∈ prog.toFinset, q.num.natAbs.primeFactors.card) +
              (∑ q ∈ prog.toFinset, q.den.primeFactors.card) :=
            Finset.sum_add_distrib
        _ ≤ ((prog.map fun q => omega q.num.natAbs).sum) +
              ((prog.map fun q => omega q.den).sum) := by
            have ha := le_trans
              (Finset.sum_le_sum fun (q : ℚ) _ => card_primeFactors_le_omega q.num.natAbs)
              (sum_toFinset_le_sum_list (l := prog)
                (f := fun q => omega q.num.natAbs))
            have hb := le_trans
              (Finset.sum_le_sum fun (q : ℚ) _ => card_primeFactors_le_omega q.den)
              (sum_toFinset_le_sum_list (l := prog)
                (f := fun q => omega q.den))
            omega
        _ = (prog.map fun q => omega q.num.natAbs + omega q.den).sum := by
            rw [List.sum_map_add]
        _ = primesUsed prog := by
            rw [primesUsed_eq_sum_add, List.sum_map_add]
    have hSle : Sall.card ≤
        (prog.toFinset.biUnion fun q =>
          q.num.natAbs.primeFactors ∪ q.den.primeFactors).card + 1 :=
      Finset.card_insert_le _ _
    omega
  have hS2 : 2 ∈ Sall := Finset.mem_insert_self _ _
  have hSprime : ∀ prime ∈ Sall, prime.Prime := by
    intro prime hprime
    rcases Finset.mem_insert.mp hprime with rfl | hprime
    · exact Nat.prime_two
    · obtain ⟨q, -, hq⟩ := Finset.mem_biUnion.mp hprime
      rcases Finset.mem_union.mp hq with hq | hq
      · exact (Nat.mem_primeFactors.mp hq).1
      · exact (Nat.mem_primeFactors.mp hq).1
  obtain ⟨slot, hslotinj, hslot0, hslotS, hslotprime⟩ :=
    exists_slots (c := p) (S := Sall) hS2 hSprime hcardSall
  have hmemS : ∀ {q : ℚ}, q ∈ prog → ∀ {prime : ℕ},
      q.num.natAbs.factorization prime ≠ 0 ∨ q.den.factorization prime ≠ 0 →
      prime ∈ Sall := by
    intro q hq prime hprime
    apply Finset.mem_insert_of_mem
    apply Finset.mem_biUnion.mpr
    refine ⟨q, List.mem_toFinset.mpr hq, ?_⟩
    rcases hprime with h0 | h0
    · apply Finset.mem_union_left
      apply Nat.mem_primeFactors.mpr
      refine ⟨?_, prime_dvd_of_factorization_ne_zero
        (Int.natAbs_pos.mpr (Rat.num_pos.mpr (hpos q hq)).ne').ne' h0, ?_⟩
      · by_contra hnp
        exact h0 (Nat.factorization_eq_zero_of_not_prime _ hnp)
      · exact (Int.natAbs_pos.mpr (Rat.num_pos.mpr (hpos q hq)).ne').ne'
    · apply Finset.mem_union_right
      apply Nat.mem_primeFactors.mpr
      refine ⟨?_, prime_dvd_of_factorization_ne_zero q.den_pos.ne' h0, q.den_pos.ne'⟩
      by_contra hnp
      exact h0 (Nat.factorization_eq_zero_of_not_prime _ hnp)
  have hsupp : ∀ q ∈ prog, ∀ prime, q.num.natAbs.factorization prime ≠ 0 ∨
      q.den.factorization prime ≠ 0 → ∃ j, slot j = prime :=
    fun q hq prime hprime => hslotS prime (hmemS hq hprime)
  have hmatHalts : HaltsInMat (prog.map (rowOf slot)) n :=
    (haltsIn_iff_haltsInMat hslotinj hslot0 hpos hsupp).mp hhalt
  have hmatmem : prog.map (rowOf slot) ∈ matsEnum p f := by
    rw [mem_matsEnum]
    refine ⟨by simp [hlen], ?_⟩
    have htot : totalL1 (prog.map (rowOf slot)) =
        (prog.map fun q => omega q.num.natAbs + omega q.den).sum := by
      unfold totalL1
      rw [List.map_map]
      congr 1
      exact List.map_congr_left (fun q hq =>
        rowL1_rowOf hslotinj hslotprime (hpos q hq) (hsupp q hq))
    rw [htot]
    have hsum : (prog.map fun q => omega q.num.natAbs + omega q.den).sum =
        primesUsed prog := by
      rw [primesUsed_eq_sum_add, List.sum_map_add]
    rw [hsum, hp]
  exact ⟨prog, slot, hlen, hp, hpos, hhalt, hslotinj, hslot0, hslotprime,
    hsupp, (mem_matsEnum.mp hmatmem).1, (mem_matsEnum.mp hmatmem).2,
    hmatHalts⟩

/-- Permutation form of `exists_canon`: the canonical representative is
exhibited as an explicit odd-slot permutation. -/
lemma exists_canon_perm {p f : ℕ} {mat : List (Fin (p + 1) → ℤ)}
    (hlen : mat.length = f) (htot : totalL1 mat = p) :
    ∃ σ : Equiv.Perm (Fin (p + 1)), σ 0 = 0 ∧
      permMat σ mat ∈ matsEnumCanon p f := by
  classical
  set key : Fin p → ℕ ×ₗ ℕ := fun k =>
    toLex (firstKey mat (Fin.succ k), (Fin.succ k).val) with hkeydef
  set τ : Equiv.Perm (Fin p) := Tuple.sort key with hτdef
  set σ : Equiv.Perm (Fin (p + 1)) := extendPerm τ with hσdef
  refine ⟨σ, extendPerm_zero τ, ?_⟩
  rw [mem_matsEnumCanon]
  refine ⟨by simp [permMat, hlen], by rw [totalL1_permMat, htot], ?_⟩
  intro a b hab
  rw [firstKey_permMat, firstKey_permMat]
  have hσa : σ (Fin.succ a) = Fin.succ (τ a) := extendPerm_succ τ a
  have hσb : σ (Fin.succ b) = Fin.succ (τ b) := extendPerm_succ τ b
  rw [hσa, hσb]
  have hmono : (key ∘ τ) a ≤ (key ∘ τ) b :=
    Tuple.monotone_sort key hab
  have hkeyle : firstKey mat (Fin.succ (τ a)) ≤ firstKey mat (Fin.succ (τ b)) :=
    (Prod.Lex.toLex_le_toLex'.mp hmono).1
  have hvalle : (Fin.succ a).val ≤ (Fin.succ b).val := by
    exact Nat.succ_le_succ hab
  have hlt_a : (Fin.succ a).val < p + 1 := (Fin.succ a).isLt
  have hlt_b : (Fin.succ b).val < p + 1 := (Fin.succ b).isLt
  have hlt_τa : (Fin.succ (τ a)).val < p + 1 := (Fin.succ (τ a)).isLt
  have hlt_τb : (Fin.succ (τ b)).val < p + 1 := (Fin.succ (τ b)).isLt
  by_cases hocc_a : firstIdx mat (Fin.succ (τ a)) < mat.length
  · by_cases hocc_b : firstIdx mat (Fin.succ (τ b)) < mat.length
    · rw [ite_eq_left hocc_a, ite_eq_left hocc_b]
      have hblockle : blockKey mat (Fin.succ (τ a)) ≤
          blockKey mat (Fin.succ (τ b)) := by
        by_contra hgt
        push Not at hgt
        have hsucc : blockKey mat (Fin.succ (τ b)) + 1 ≤
            blockKey mat (Fin.succ (τ a)) := hgt
        have hmul := Nat.mul_le_mul_right (p + 1) hsucc
        have hid1 : (blockKey mat (Fin.succ (τ b)) + 1) * (p + 1) =
            blockKey mat (Fin.succ (τ b)) * (p + 1) + (p + 1) := by ring
        have hfa : firstKey mat (Fin.succ (τ a)) =
            blockKey mat (Fin.succ (τ a)) * (p + 1) + (Fin.succ (τ a)).val := by
          unfold firstKey
          rw [ite_eq_left hocc_a]
        have hfb : firstKey mat (Fin.succ (τ b)) =
            blockKey mat (Fin.succ (τ b)) * (p + 1) + (Fin.succ (τ b)).val := by
          unfold firstKey
          rw [ite_eq_left hocc_b]
        omega
      rcases eq_or_lt_of_le hblockle with hbeq | hblt
      · rw [hbeq]
        omega
      · have hsucc : blockKey mat (Fin.succ (τ a)) + 1 ≤
            blockKey mat (Fin.succ (τ b)) := hblt
        have hmul := Nat.mul_le_mul_right (p + 1) hsucc
        have hid1 : (blockKey mat (Fin.succ (τ a)) + 1) * (p + 1) =
            blockKey mat (Fin.succ (τ a)) * (p + 1) + (p + 1) := by ring
        omega
    · have hocc_b' : slotOccurs mat (Fin.succ (τ b)) = false :=
        Bool.eq_false_iff.mpr (fun ht => hocc_b (slotOccurs_iff_firstIdx_lt.mp ht))
      rw [ite_eq_left hocc_a, ite_eq_right hocc_b]
      have hblock_a := blockKey_lt_of_occurs (slotOccurs_iff_firstIdx_lt.mpr hocc_a)
      have hblock_b : blockKey mat (Fin.succ (τ b)) = 2 * mat.length :=
        blockKey_of_not_occurs hocc_b'
      have hmul := Nat.mul_le_mul_right (p + 1) hblock_a
      have hid1 : (blockKey mat (Fin.succ (τ a)) + 1) * (p + 1) =
          blockKey mat (Fin.succ (τ a)) * (p + 1) + (p + 1) := by ring
      have hle2 : blockKey mat (Fin.succ (τ a)) + 1 ≤ 2 * mat.length := hblock_a
      have hmul2 := Nat.mul_le_mul_right (p + 1) hle2
      have hid2 : blockKey mat (Fin.succ (τ b)) * (p + 1) =
          2 * mat.length * (p + 1) := by rw [hblock_b]
      omega
  · have hocc_a' : slotOccurs mat (Fin.succ (τ a)) = false :=
      Bool.eq_false_iff.mpr (fun ht => hocc_a (slotOccurs_iff_firstIdx_lt.mp ht))
    have hocc_b : ¬firstIdx mat (Fin.succ (τ b)) < mat.length := by
      intro hltb
      have hfb := firstKey_lt_of_occurs (slotOccurs_iff_firstIdx_lt.mpr hltb)
      have hfa := firstKey_of_not_occurs hocc_a'
      omega
    have hocc_b' : slotOccurs mat (Fin.succ (τ b)) = false :=
      Bool.eq_false_iff.mpr (fun ht => hocc_b (slotOccurs_iff_firstIdx_lt.mp ht))
    rw [ite_eq_right hocc_a, ite_eq_right hocc_b, blockKey_of_not_occurs hocc_a',
      blockKey_of_not_occurs hocc_b']

lemma hasX2B_append_singleton {c : ℕ} (pre : List (Fin (c + 1) → ℤ))
    (r : Fin (c + 1) → ℤ) :
    hasX2B (pre ++ [r]) = (hasX2B pre || hasX2RowB r) := by
  by_cases hpre : hasX2B pre = true
  · have hL : hasX2B (pre ++ [r]) = true := by
      rw [hasX2B_eq_true_iff] at hpre ⊢
      obtain ⟨r0, hr0mem, hr0pat⟩ := hpre
      exact ⟨r0, List.mem_append_left _ hr0mem, hr0pat⟩
    simp [hpre, hL]
  · by_cases hr : hasX2RowB r = true
    · have hL : hasX2B (pre ++ [r]) = true :=
        hasX2B_eq_true_iff.mpr ⟨r, by simp, hasX2RowB_iff.mp hr⟩
      simp [hr, hL]
    · have hf1 : hasX2B pre = false := Bool.eq_false_iff.mpr hpre
      have hf2 : hasX2RowB r = false := Bool.eq_false_iff.mpr hr
      have hL : hasX2B (pre ++ [r]) = false := by
        apply Bool.eq_false_iff.mpr
        intro ht
        rw [hasX2B_eq_true_iff] at ht
        obtain ⟨r0, hmem, hr0pat⟩ := ht
        rcases List.mem_append.mp hmem with h | h
        · exact hpre (hasX2B_eq_true_iff.mpr ⟨r0, h, hr0pat⟩)
        · simp only [List.mem_singleton] at h
          subst h
          exact hr (hasX2RowB_iff.mpr hr0pat)
      simp [hf1, hf2, hL]

/-- If `p < f`, no program attains `(p, f)` (every denominator in a
halting program contributes a prime), so the value is `0`. -/
lemma BBFractran_le_of_lt_length {p f v : ℕ} (h : p < f) :
    BBFractran p f ≤ (v : ℕ∞) := by
  apply BBFractran_le
  intro n hn
  obtain ⟨prog, hlen, hp, hpos, hhalt⟩ := hn
  exfalso
  have hge : prog.length ≤ primesUsed prog :=
    length_le_sum_map (l := prog)
      (f := fun q => omega q.num.natAbs + omega q.den)
      (fun q hq => by
        have h1 := one_le_omega_den_of_haltsIn hhalt hq
        omega)
  omega

/-- Offset-`0` bound: `BBFractran n n ≤ 1` for `n ≥ 1`. -/
lemma BBFractran_self_le_one {n : ℕ} (_hn : 1 ≤ n) :
    BBFractran n n ≤ ((1 : ℕ) : ℕ∞) := by
  apply BBFractran_le
  intro k hk
  obtain ⟨prog, hlen, hp, hpos, hhalt⟩ := hk
  have hp' : primesUsed prog = prog.length := by rw [hp, hlen]
  exact haltsIn_le_one_c0 hpos hp' hhalt

/-- No fractions: the empty program halts only in `0` steps. -/
lemma BBFractran_length_zero_le {p v : ℕ} : BBFractran p 0 ≤ (v : ℕ∞) := by
  apply BBFractran_le
  intro n hn
  obtain ⟨prog, hlen, -, -, hhalt⟩ := hn
  have hprog : prog = [] := (List.length_eq_zero_iff).mp hlen
  subst hprog
  obtain ⟨t, hrun, -⟩ := hhalt
  rcases n with _ | k
  · exact Nat.zero_le _
  · simp [run, step] at hrun

/-- A single-fraction halting program halts in at most one step:
the applied fraction has denominator `2`, sends `2` to the (odd)
numerator, and cannot apply again. -/
lemma haltsIn_singleton_le_one {q : ℚ} {n : ℕ} (hq : 0 < q)
    (h : HaltsIn [q] n) : n ≤ 1 := by
  rcases n with _ | _ | k
  · exact Nat.zero_le _
  · omega
  · exfalso
    have hden2 : q.den = 2 := by
      obtain ⟨q', hqmem, hden⟩ := exists_den_eq_two_of_haltsIn
        (prog := [q]) (n := k + 2)
        (by
          intro x hx
          simp at hx
          rw [hx]
          exact hq) h (by omega)
      simp at hqmem
      rw [hqmem] at hden
      exact hden
    have hnumne : q.num.natAbs ≠ 0 :=
      (Int.natAbs_pos.mpr (Rat.num_pos.mpr hq).ne').ne'
    have hodd : ¬(2 : ℕ) ∣ q.num.natAbs := by
      intro hdvd
      have h1 : 1 ≤ q.num.natAbs.factorization 2 :=
        (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two
          hnumne).mp hdvd
      rcases num_den_factorization_eq_zero_or hq 2 with hnum | hdenf
      · omega
      · rw [hden2] at hdenf
        simp [Nat.prime_two.factorization] at hdenf
    have hstep1 : step [q] 2 = some q.num.natAbs := by
      rw [step_cons_of_dvd_left (by rw [hden2]), hden2]
      congr 1
      exact Nat.mul_div_cancel_left _ (by norm_num)
    obtain ⟨t, hrun, -⟩ := h
    have h2 : run [q] (k + 2) 2 = some t := hrun
    rw [show k + 2 = 2 + k by omega, run_add] at h2
    obtain ⟨u, hu2, -⟩ := Option.bind_eq_some_iff.mp h2
    rw [run_two, hstep1] at hu2
    simp only [Option.bind_some] at hu2
    obtain ⟨q', hqmem, hdvdnum, -⟩ := exists_mem_of_step_eq_some hu2
    simp at hqmem
    rw [hqmem, hden2] at hdvdnum
    exact hodd hdvdnum

/-- Every length-`1` value is at most `1`. -/
lemma BBFractran_length_one_le {p : ℕ} : BBFractran p 1 ≤ ((1 : ℕ) : ℕ∞) := by
  apply BBFractran_le
  intro n hn
  obtain ⟨prog, hlen, -, hpos, hhalt⟩ := hn
  obtain ⟨q, hqprog⟩ : ∃ q, prog = [q] := by
    cases prog with
    | nil => simp at hlen
    | cons a l =>
      simp only [List.length_cons] at hlen
      have hl : l = [] := (List.length_eq_zero_iff).mp (by omega)
      subst hl
      exact ⟨a, rfl⟩
  subst hqprog
  exact haltsIn_singleton_le_one (hpos q (by simp)) hhalt

lemma BBFractran_le_of_eq_nat {p f u v : ℕ}
    (h : BBFractran p f = (u : ℕ∞)) (huv : u ≤ v) :
    BBFractran p f ≤ (v : ℕ∞) := by
  rw [h]
  exact_mod_cast huv

end Fractran
