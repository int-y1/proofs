import AI.Fractran.Enumerate.Fast
import AI.Fractran.Enumerate.Complete
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic

/-!
# Fractran busy beaver: soundness of the fast packed enumerator

This file bridges `Enumerate/Fast.lean` (list rows, SWAR-packed
simulator, streaming traversal with completeness pruning) to the
verified `Fin`-matrix semantics of `Enumerate/Decider.lean` and the
pruned enumerator of `Enumerate/Complete.lean`, culminating in
`BBFractran_eq_of_computeFastPackedPruned`: a complete pruned fast
fold plus grid bounds plus a champion gives the exact `BBFractran`
value.  The packed simulator is proved equivalent to the list
simulator, which is proved equivalent to the `Fin` simulator, and the
fast traversal is proved complete for canonical matrices.
-/

namespace Fractran

/-! ## Bitwise helpers -/

lemma bit_eq (bb : Bool) (a : ℕ) :
    Nat.bit bb a = 2 * a + (if bb then 1 else 0) := by
  cases bb <;> simp [Nat.bit]

lemma testBit_bit_zero (bb : Bool) (a : ℕ) :
    (Nat.bit bb a).testBit 0 = bb := by
  rw [bit_eq, Nat.testBit_zero]
  cases bb <;> simp

lemma testBit_bit_succ (bb : Bool) (a i : ℕ) :
    (Nat.bit bb a).testBit (i + 1) = a.testBit i := by
  have hshift : (Nat.bit bb a) >>> 1 = a := by
    rw [bit_eq, Nat.shiftRight_eq_div_pow]
    cases bb <;> simp <;> omega
  have h := Nat.testBit_shiftRight (x := Nat.bit bb a) (i := 1) (j := i)
  rw [hshift] at h
  rw [show i + 1 = 1 + i by omega]
  exact h.symm

lemma zero_testBit (i : ℕ) : (0 : ℕ).testBit i = false := by
  simp [Nat.testBit]

lemma add_eq_or_of_and_eq_zero {a b : ℕ} (h : a &&& b = 0) :
    a + b = a ||| b := by
  induction a using Nat.binaryRec generalizing b with
  | zero => simp
  | bit bb a ih =>
    have hb' : ∀ i, (b / 2).testBit i = b.testBit (i + 1) := by
      intro i
      have hshift : b >>> 1 = b / 2 := by
        rw [Nat.shiftRight_eq_div_pow]
      have h := Nat.testBit_shiftRight (x := b) (i := 1) (j := i)
      rw [hshift] at h
      rwa [show 1 + i = i + 1 by omega] at h
    have h' : a &&& (b / 2) = 0 := by
      apply Nat.eq_of_testBit_eq (y := 0)
      intro i
      have hi := congrArg (fun x => x.testBit (i + 1)) h
      rw [Nat.testBit_and, zero_testBit, ← hb' i, testBit_bit_succ] at hi
      rw [Nat.testBit_and, zero_testBit]
      exact hi
    have ih' := ih h'
    have hsum : Nat.bit bb a + b =
        2 * (a + b / 2) + (if bb then 1 else 0) + b % 2 := by
      rw [bit_eq]
      have hdecomp : b = 2 * (b / 2) + b % 2 := (Nat.div_add_mod b 2).symm
      omega
    have hnotboth : ¬(bb = true ∧ b % 2 = 1) := by
      rintro ⟨hbb, hm1⟩
      have h0 := congrArg (fun x => x.testBit 0) h
      rw [Nat.testBit_and, testBit_bit_zero, hbb] at h0
      have hb0 : b.testBit 0 = true := by
        simp [Nat.testBit_zero, hm1]
      rw [hb0, zero_testBit] at h0
      simp at h0
    have hle1 : (if bb then 1 else 0) + b % 2 ≤ 1 := by
      rcases Nat.mod_two_eq_zero_or_one b with hm | hm
      · cases bb <;> simp [hm]
      · have hbb : bb = false := by
          by_contra hne
          exact hnotboth ⟨by cases bb <;> simp_all, hm⟩
        simp [hbb, hm]
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      rw [Nat.testBit_or, testBit_bit_zero, Nat.testBit_zero, Nat.testBit_zero,
        hsum]
      rcases Nat.mod_two_eq_zero_or_one b with hm | hm
      · cases bb <;> simp [hm]
      · have hbb : bb = false := by
          by_contra hne
          exact hnotboth ⟨by cases bb <;> simp_all, hm⟩
        simp [hm, hbb]
    | succ i =>
      have hshift_sum : (Nat.bit bb a + b) >>> 1 = a + b / 2 := by
        rw [hsum, Nat.shiftRight_eq_div_pow]
        have hpow : (2 : ℕ) ^ 1 = 2 := by norm_num
        rw [hpow]
        omega
      have hL : (Nat.bit bb a + b).testBit (i + 1) = (a + b / 2).testBit i := by
        have h := Nat.testBit_shiftRight (x := Nat.bit bb a + b) (i := 1) (j := i)
        rw [hshift_sum] at h
        rw [show 1 + i = i + 1 by omega] at h
        exact h.symm
      rw [hL, ih']
      simp only [Nat.testBit_or, testBit_bit_succ, hb']

lemma testBit_add_two_pow_of_false {a k i : ℕ} (hk : a.testBit k = false) :
    (a + 2 ^ k).testBit i = (if i = k then true else a.testBit i) := by
  have h0 : a &&& 2 ^ k = 0 := by
    apply Nat.eq_of_testBit_eq (y := 0)
    intro j
    rw [Nat.testBit_and, Nat.testBit_two_pow, zero_testBit]
    by_cases hj : j = k
    · subst hj
      simp [hk]
    · rw [decide_eq_false (show ¬(k = j) from fun h => hj h.symm)]
      simp
  rw [add_eq_or_of_and_eq_zero h0, Nat.testBit_or, Nat.testBit_two_pow]
  by_cases hi : i = k
  · subst hi
    simp [hk]
  · rw [if_neg hi, decide_eq_false (show ¬(k = i) from fun h => hi h.symm)]
    simp

lemma lt_two_pow_of_testBit_false {x m : ℕ}
    (h : ∀ i ≥ m, x.testBit i = false) : x < 2 ^ m := by
  by_contra hx
  push Not at hx
  have hx0 : x ≠ 0 := by
    have hpos : 0 < 2 ^ m := pow_pos (by norm_num) m
    omega
  have hlog : m ≤ Nat.log2 x := (Nat.le_log2 hx0).mpr hx
  have hbit := h (Nat.log2 x) hlog
  rw [Nat.testBit_log2 hx0] at hbit
  simp at hbit

/-- `popcountNat` agrees with counting set bits below `m` (for
`x < 2^m`, `m ≤ 16`), checked over all inputs by finite computation. -/
lemma popcountNat_eq_countP {x m : ℕ} (hx : x < 2 ^ m) (hm : m ≤ 16) :
    popcountNat x = (List.finRange m).countP (fun j => x.testBit j.val) := by
  have hall : ((List.range 65536).all fun x =>
      ((List.range 17).all fun m =>
        decide (x < 2 ^ m →
          popcountNat x =
            (List.finRange m).countP (fun j => x.testBit j.val)))) = true := by
    native_decide
  have hx16 : x < 65536 := by
    have h1 : 2 ^ m ≤ 2 ^ 16 := Nat.pow_le_pow_right (by norm_num) hm
    omega
  have h1 := (List.all_eq_true.mp hall) x (List.mem_range.mpr hx16)
  have h2 := (List.all_eq_true.mp h1) m
    (List.mem_range.mpr (by omega : m < 17))
  exact of_decide_eq_true h2 hx

lemma testBit_65535 {i : ℕ} (hi : i < 16) : (65535 : ℕ).testBit i = true := by
  have hall : ((List.range 16).all fun i => (65535 : ℕ).testBit i) = true := by
    native_decide
  exact (List.all_eq_true.mp hall) i (List.mem_range.mpr hi)

/-! ## Row masks -/

lemma foldl_zipIdx_mask_bound {p : ℤ → Prop} [DecidablePred p] :
    ∀ (l : List ℤ) (k acc : ℕ), acc < 2 ^ k →
      ((l.zipIdx k).foldl
        (fun a je => if je.2 ≠ 0 ∧ p je.1 then a + (1 <<< je.2) else a)
        acc) < 2 ^ (k + l.length) := by
  intro l
  induction l with
  | nil =>
    intro k acc hacc
    simpa using hacc
  | cons a l ih =>
    intro k acc hacc
    rw [List.zipIdx_cons]
    simp only [List.foldl_cons, List.length_cons]
    have hstep : (if k ≠ 0 ∧ p a then acc + (1 <<< k) else acc) < 2 ^ (k + 1) := by
      split
      · have h2 : (1 : ℕ) <<< k = 2 ^ k := by
          rw [Nat.shiftLeft_eq, one_mul]
        rw [h2]
        have hpow : (2 : ℕ) ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
        omega
      · have hpow : (2 : ℕ) ^ k ≤ 2 ^ (k + 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
    have := ih (k + 1) _ hstep
    have heq : k + 1 + l.length = k + (l.length + 1) := by ring
    rwa [heq] at this

lemma posMaskList_lt (l : List ℤ) : posMaskList l < 2 ^ l.length := by
  unfold posMaskList
  have := foldl_zipIdx_mask_bound (p := fun e => (0 : ℤ) < e) l 0 0
    (by norm_num)
  simpa using this

lemma negMaskList_lt (l : List ℤ) : negMaskList l < 2 ^ l.length := by
  unfold negMaskList
  have := foldl_zipIdx_mask_bound (p := fun e => e < (0 : ℤ)) l 0 0
    (by norm_num)
  simpa using this

lemma testBit_foldl_zipIdx_mask {p : ℤ → Prop} [DecidablePred p] :
    ∀ (l : List ℤ) (k acc : ℕ),
      (∀ t, Nat.testBit acc (k + t) = false) → ∀ i,
      Nat.testBit
        ((l.zipIdx k).foldl
          (fun a je => if je.2 ≠ 0 ∧ p je.1 then a + (1 <<< je.2) else a)
          acc) i =
        (Nat.testBit acc i ||
          decide (k ≤ i ∧ i < k + l.length ∧ p (l.getD (i - k) 0) ∧ i ≠ 0)) := by
  intro l
  induction l with
  | nil =>
    intro k acc _ i
    simp only [List.zipIdx_nil, List.foldl_nil, List.length_nil, Nat.add_zero,
      List.getD_nil]
    have hdec : ¬(k ≤ i ∧ i < k ∧ p 0 ∧ i ≠ 0) := by
      rintro ⟨h1, h2, -, -⟩
      omega
    simp [hdec]
  | cons a l ih =>
    intro k acc hinv i
    have hacc0 : Nat.testBit acc k = false := by
      have := hinv 0
      simpa using this
    have hpow : (1 : ℕ) <<< k = 2 ^ k := by
      rw [Nat.shiftLeft_eq, one_mul]
    -- The updated accumulator's bit `i`: old bit, plus the newly set bit
    -- at `k` when the condition holds.
    have hacc1 : Nat.testBit (if k ≠ 0 ∧ p a then acc + (1 <<< k) else acc) i =
        (Nat.testBit acc i || (decide (k ≠ 0 ∧ p a) && decide (i = k))) := by
      by_cases hcond : k ≠ 0 ∧ p a
      · rw [if_pos hcond, hpow, testBit_add_two_pow_of_false hacc0]
        by_cases hik : i = k
        · subst hik
          simp [hcond]
        · simp [hik, hcond]
      · rw [if_neg hcond]
        by_cases hik : i = k
        · subst hik
          simp [hcond, hacc0]
        · simp [hik]
    have hinv' : ∀ t, Nat.testBit
        (if k ≠ 0 ∧ p a then acc + (1 <<< k) else acc) (k + 1 + t) = false := by
      intro t
      by_cases hcond : k ≠ 0 ∧ p a
      · rw [if_pos hcond, hpow, testBit_add_two_pow_of_false hacc0]
        rw [if_neg (by omega : ¬(k + 1 + t = k))]
        have := hinv (t + 1)
        have heq : k + (t + 1) = k + 1 + t := by ring
        rwa [heq] at this
      · rw [if_neg hcond]
        have := hinv (t + 1)
        have heq : k + (t + 1) = k + 1 + t := by ring
        rwa [heq] at this
    rw [List.zipIdx_cons]
    simp only [List.foldl_cons, List.length_cons]
    rw [ih (k + 1) _ hinv' i, hacc1]
    simp only [Bool.or_assoc]
    congr 1
    by_cases hik : i = k
    · cases hik
      rw [decide_eq_false (show ¬(k + 1 ≤ k ∧ k < k + 1 + l.length ∧
          p (l.getD (k - (k + 1)) 0) ∧ k ≠ 0) by
        rintro ⟨h1, -, -, -⟩; omega)]
      simp only [Nat.sub_self, List.getD_cons_zero, Nat.sub_zero, Bool.or_false,
        decide_true, Bool.and_true]
      apply decide_eq_decide.mpr
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨le_refl k, by omega, h2, h1⟩
      · rintro ⟨-, -, hpa, hk0⟩
        exact ⟨hk0, hpa⟩
    · rw [decide_eq_false hik]
      simp only [Bool.and_false, Bool.or_false]
      apply decide_eq_decide.mpr
      by_cases hki : k < i
      · have hget : (a :: l).getD (i - k) 0 = l.getD (i - (k + 1)) 0 := by
          obtain ⟨t, ht⟩ : ∃ t, i = k + 1 + t := ⟨i - (k + 1), by omega⟩
          rw [ht]
          have e1 : k + 1 + t - k = t + 1 := by omega
          rw [e1, List.getD_cons_succ]
          congr 1
          omega
        rw [hget]
        constructor
        · rintro ⟨h1, h2, h3, h4⟩
          exact ⟨by omega, by omega, h3, h4⟩
        · rintro ⟨h1, h2, h3, h4⟩
          exact ⟨by omega, by omega, h3, h4⟩
      · have hlt : i < k := by omega
        constructor
        · rintro ⟨h1, -, -, -⟩
          omega
        · rintro ⟨h1, -, -, -⟩
          omega

/-! ## Matrix masks and need counts -/

lemma getD_ofFn {α : Type*} {m : ℕ} (r : Fin m → α)
    (j : Fin m) (d : α) :
    (List.ofFn r).getD j.val d = r j := by
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simp [j.isLt])]
  simp only [List.getElem_ofFn, Fin.eta, Option.getD_some]

lemma testBit_posMaskList_ofFn {c : ℕ} (r : Fin (c + 1) → ℤ)
    (j : Fin (c + 1)) :
    Nat.testBit (posMaskList (List.ofFn r)) j.val =
      (decide (0 < r j) && decide (j ≠ 0)) := by
  have h := testBit_foldl_zipIdx_mask (p := fun e => (0 : ℤ) < e)
    (List.ofFn r) 0 0 (fun t => zero_testBit (0 + t)) j.val
  unfold posMaskList
  rw [h]
  simp only [zero_testBit, Bool.false_or, Nat.sub_zero, List.length_ofFn,
    Nat.zero_le, true_and, getD_ofFn]
  by_cases hj : j = 0
  · subst hj
    simp
  · have hne : j.val ≠ 0 := by
      intro hv
      apply hj
      exact Fin.ext hv
    simp [hne, j.isLt, hj]

lemma testBit_negMaskList_ofFn {c : ℕ} (r : Fin (c + 1) → ℤ)
    (j : Fin (c + 1)) :
    Nat.testBit (negMaskList (List.ofFn r)) j.val =
      (decide (r j < 0) && decide (j ≠ 0)) := by
  have h := testBit_foldl_zipIdx_mask (p := fun e => e < (0 : ℤ))
    (List.ofFn r) 0 0 (fun t => zero_testBit (0 + t)) j.val
  unfold negMaskList
  rw [h]
  simp only [zero_testBit, Bool.false_or, Nat.sub_zero, List.length_ofFn,
    Nat.zero_le, true_and, getD_ofFn]
  by_cases hj : j = 0
  · subst hj
    simp
  · have hne : j.val ≠ 0 := by
      intro hv
      apply hj
      exact Fin.ext hv
    simp [hne, j.isLt, hj]

/-- Bitwise-OR fold of the rows' positive masks. -/
def posMaskOfMatF {c : ℕ} (mat : List (Fin (c + 1) → ℤ)) : ℕ :=
  mat.foldl (fun acc r => acc ||| posMaskList (List.ofFn r)) 0

/-- Bitwise-OR fold of the rows' negative masks. -/
def negMaskOfMatF {c : ℕ} (mat : List (Fin (c + 1) → ℤ)) : ℕ :=
  mat.foldl (fun acc r => acc ||| negMaskList (List.ofFn r)) 0

lemma testBit_posMaskOfMatF {c : ℕ} (mat : List (Fin (c + 1) → ℤ))
    (j : Fin (c + 1)) :
    Nat.testBit (posMaskOfMatF mat) j.val =
      (colPosB mat j && decide (j ≠ 0)) := by
  have key : ∀ (mat : List (Fin (c + 1) → ℤ)) (acc : ℕ),
      Nat.testBit
          (mat.foldl (fun acc r => acc ||| posMaskList (List.ofFn r)) acc)
          j.val =
        (Nat.testBit acc j.val || (colPosB mat j && decide (j ≠ 0))) := by
    intro mat
    induction mat with
    | nil =>
      intro acc
      simp [colPosB]
    | cons r rest ih =>
      intro acc
      simp only [List.foldl_cons]
      rw [ih, Nat.testBit_or, testBit_posMaskList_ofFn]
      simp only [colPosB, List.any_cons]
      generalize Nat.testBit acc j.val = a
      generalize decide (0 < r j) = b
      generalize (rest.any fun r => decide (0 < r j)) = c
      generalize decide (j ≠ 0) = d
      cases a <;> cases b <;> cases c <;> cases d <;> rfl
  unfold posMaskOfMatF
  rw [key]
  simp [zero_testBit]

lemma testBit_negMaskOfMatF {c : ℕ} (mat : List (Fin (c + 1) → ℤ))
    (j : Fin (c + 1)) :
    Nat.testBit (negMaskOfMatF mat) j.val =
      (colNegB mat j && decide (j ≠ 0)) := by
  have key : ∀ (mat : List (Fin (c + 1) → ℤ)) (acc : ℕ),
      Nat.testBit
          (mat.foldl (fun acc r => acc ||| negMaskList (List.ofFn r)) acc)
          j.val =
        (Nat.testBit acc j.val || (colNegB mat j && decide (j ≠ 0))) := by
    intro mat
    induction mat with
    | nil =>
      intro acc
      simp [colNegB]
    | cons r rest ih =>
      intro acc
      simp only [List.foldl_cons]
      rw [ih, Nat.testBit_or, testBit_negMaskList_ofFn]
      simp only [colNegB, List.any_cons]
      generalize Nat.testBit acc j.val = a
      generalize decide (r j < 0) = b
      generalize (rest.any fun r => decide (r j < 0)) = c
      generalize decide (j ≠ 0) = d
      cases a <;> cases b <;> cases c <;> cases d <;> rfl
  unfold negMaskOfMatF
  rw [key]
  simp [zero_testBit]

lemma posMaskOfMatF_lt {c : ℕ} (mat : List (Fin (c + 1) → ℤ)) :
    posMaskOfMatF mat < 2 ^ (c + 1) := by
  have key : ∀ (mat : List (Fin (c + 1) → ℤ)) (acc : ℕ),
      acc < 2 ^ (c + 1) →
      mat.foldl (fun acc r => acc ||| posMaskList (List.ofFn r)) acc <
        2 ^ (c + 1) := by
    intro mat
    induction mat with
    | nil =>
      intro acc hacc
      simpa using hacc
    | cons r rest ih =>
      intro acc hacc
      simp only [List.foldl_cons]
      apply ih
      apply Nat.or_lt_two_pow hacc
      have := posMaskList_lt (List.ofFn r)
      rwa [List.length_ofFn] at this
  unfold posMaskOfMatF
  exact key mat 0 (by norm_num)

lemma negMaskOfMatF_lt {c : ℕ} (mat : List (Fin (c + 1) → ℤ)) :
    negMaskOfMatF mat < 2 ^ (c + 1) := by
  have key : ∀ (mat : List (Fin (c + 1) → ℤ)) (acc : ℕ),
      acc < 2 ^ (c + 1) →
      mat.foldl (fun acc r => acc ||| negMaskList (List.ofFn r)) acc <
        2 ^ (c + 1) := by
    intro mat
    induction mat with
    | nil =>
      intro acc hacc
      simpa using hacc
    | cons r rest ih =>
      intro acc hacc
      simp only [List.foldl_cons]
      apply ih
      apply Nat.or_lt_two_pow hacc
      have := negMaskList_lt (List.ofFn r)
      rwa [List.length_ofFn] at this
  unfold negMaskOfMatF
  exact key mat 0 (by norm_num)

lemma posMaskOfMatF_append_singleton {c : ℕ}
    (pre : List (Fin (c + 1) → ℤ)) (r : Fin (c + 1) → ℤ) :
    posMaskOfMatF (pre ++ [r]) =
      (posMaskOfMatF pre ||| posMaskList (List.ofFn r)) := by
  unfold posMaskOfMatF
  rw [List.foldl_append]
  simp

lemma negMaskOfMatF_append_singleton {c : ℕ}
    (pre : List (Fin (c + 1) → ℤ)) (r : Fin (c + 1) → ℤ) :
    negMaskOfMatF (pre ++ [r]) =
      (negMaskOfMatF pre ||| negMaskList (List.ofFn r)) := by
  unfold negMaskOfMatF
  rw [List.foldl_append]
  simp

/-- Odd slots occurring only negatively (need a future numerator). -/
def negOnlyB {c : ℕ} (mat : List (Fin (c + 1) → ℤ)) (j : Fin (c + 1)) :
    Bool :=
  colNegB mat j && !colPosB mat j

/-- Odd slots occurring only positively (need a future denominator). -/
def posOnlyB {c : ℕ} (mat : List (Fin (c + 1) → ℤ)) (j : Fin (c + 1)) :
    Bool :=
  colPosB mat j && !colNegB mat j

def needPosCount {c : ℕ} (mat : List (Fin (c + 1) → ℤ)) : ℕ :=
  (List.finRange (c + 1)).countP fun j => decide (j ≠ 0) && negOnlyB mat j

def needNegCount {c : ℕ} (mat : List (Fin (c + 1) → ℤ)) : ℕ :=
  (List.finRange (c + 1)).countP fun j => decide (j ≠ 0) && posOnlyB mat j

lemma needCount_eq_add {c : ℕ} (mat : List (Fin (c + 1) → ℤ)) :
    needCount mat = needPosCount mat + needNegCount mat := by
  unfold needCount needPosCount needNegCount
  have hfun : imperfectB mat =
      (fun j => (decide (j ≠ 0) && negOnlyB mat j) ||
        (decide (j ≠ 0) && posOnlyB mat j)) := by
    funext j
    unfold imperfectB negOnlyB posOnlyB
    generalize colPosB mat j = a
    generalize colNegB mat j = b
    generalize decide (j ≠ 0) = d
    cases a <;> cases b <;> cases d <;> rfl
  rw [hfun, countP_or_of_disjoint]
  intro j _ hboth
  obtain ⟨h1, h2⟩ := hboth
  simp only [Bool.and_eq_true, negOnlyB, posOnlyB, Bool.not_eq_true] at h1 h2
  obtain ⟨-, -, h1c⟩ := h1
  obtain ⟨-, h2c, -⟩ := h2
  rw [h2c] at h1c
  simp at h1c

lemma popcountNat_negMask_and_not_pos {c : ℕ} (hc : c + 1 ≤ 16)
    (mat : List (Fin (c + 1) → ℤ)) :
    popcountNat (negMaskOfMatF mat &&& (65535 ^^^ posMaskOfMatF mat)) =
      needPosCount mat := by
  have hlt : negMaskOfMatF mat &&& (65535 ^^^ posMaskOfMatF mat) <
      2 ^ (c + 1) := by
    apply lt_two_pow_of_testBit_false
    intro i hi
    rw [Nat.testBit_and]
    have h1 : Nat.testBit (negMaskOfMatF mat) i = false :=
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (negMaskOfMatF_lt mat)
        (Nat.pow_le_pow_right (by norm_num) hi))
    rw [h1]
    rfl
  rw [popcountNat_eq_countP hlt hc]
  unfold needPosCount
  apply List.countP_congr
  intro j _
  have hj16 : j.val < 16 := by
    have := j.isLt
    omega
  rw [Nat.testBit_and, Nat.testBit_xor, testBit_65535 hj16,
    testBit_negMaskOfMatF, testBit_posMaskOfMatF]
  simp only [negOnlyB]
  generalize colPosB mat j = a
  generalize colNegB mat j = b
  generalize decide (j ≠ 0) = d
  cases a <;> cases b <;> cases d <;> decide

lemma popcountNat_posMask_and_not_neg {c : ℕ} (hc : c + 1 ≤ 16)
    (mat : List (Fin (c + 1) → ℤ)) :
    popcountNat (posMaskOfMatF mat &&& (65535 ^^^ negMaskOfMatF mat)) =
      needNegCount mat := by
  have hlt : posMaskOfMatF mat &&& (65535 ^^^ negMaskOfMatF mat) <
      2 ^ (c + 1) := by
    apply lt_two_pow_of_testBit_false
    intro i hi
    rw [Nat.testBit_and]
    have h1 : Nat.testBit (posMaskOfMatF mat) i = false :=
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (posMaskOfMatF_lt mat)
        (Nat.pow_le_pow_right (by norm_num) hi))
    rw [h1]
    rfl
  rw [popcountNat_eq_countP hlt hc]
  unfold needNegCount
  apply List.countP_congr
  intro j _
  have hj16 : j.val < 16 := by
    have := j.isLt
    omega
  rw [Nat.testBit_and, Nat.testBit_xor, testBit_65535 hj16,
    testBit_posMaskOfMatF, testBit_negMaskOfMatF]
  simp only [posOnlyB]
  generalize colPosB mat j = a
  generalize colNegB mat j = b
  generalize decide (j ≠ 0) = d
  cases a <;> cases b <;> cases d <;> decide

lemma neededFast_eq_counts {c : ℕ} (hc : c + 1 ≤ 16)
    (mat : List (Fin (c + 1) → ℤ)) :
    neededFast (posMaskOfMatF mat) (negMaskOfMatF mat) (hasX2B mat) =
      needPosCount mat + needNegCount mat +
        (if hasX2B mat then
          (if 0 < needNegCount mat then 1
           else if 0 < needPosCount mat then 2 else 0)
         else if 0 < needNegCount mat then 3 else 2) := by
  unfold neededFast
  dsimp only
  rw [popcountNat_negMask_and_not_pos hc, popcountNat_posMask_and_not_neg hc]

lemma exists_suffix_neg_of_posOnly {c : ℕ}
    {pre suffix : List (Fin (c + 1) → ℤ)}
    (hcomp : CompleteMat (pre ++ suffix)) {j : Fin (c + 1)}
    (hj0 : j ≠ 0) (h : posOnlyB pre j = true) :
    ∃ r ∈ suffix, r j < 0 := by
  have hpos : colPosB pre j = true := (Eq.mp (Bool.and_eq_true _ _) h).1
  have hnegf : colNegB pre j = false := by
    have := (Eq.mp (Bool.and_eq_true _ _) h).2
    simpa using this
  obtain ⟨r0, hr0mem, hr0pos⟩ := colPosB_eq_true_iff.mp hpos
  obtain ⟨r1, hr1mem, hr1neg⟩ :=
    (hcomp j hj0).mp ⟨r0, List.mem_append_left _ hr0mem, hr0pos⟩
  refine ⟨r1, ?_, hr1neg⟩
  rcases List.mem_append.mp hr1mem with hmem | hmem
  · exfalso
    have ht : colNegB pre j = true :=
      colNegB_eq_true_iff.mpr ⟨r1, hmem, hr1neg⟩
    rw [hnegf] at ht
    exact Bool.false_ne_true ht
  · exact hmem

lemma exists_suffix_pos_of_negOnly {c : ℕ}
    {pre suffix : List (Fin (c + 1) → ℤ)}
    (hcomp : CompleteMat (pre ++ suffix)) {j : Fin (c + 1)}
    (hj0 : j ≠ 0) (h : negOnlyB pre j = true) :
    ∃ r ∈ suffix, 0 < r j := by
  have hneg : colNegB pre j = true := (Eq.mp (Bool.and_eq_true _ _) h).1
  have hposf : colPosB pre j = false := by
    have := (Eq.mp (Bool.and_eq_true _ _) h).2
    simpa using this
  obtain ⟨r0, hr0mem, hr0neg⟩ := colNegB_eq_true_iff.mp hneg
  obtain ⟨r1, hr1mem, hr1pos⟩ :=
    (hcomp j hj0).mpr ⟨r0, List.mem_append_left _ hr0mem, hr0neg⟩
  refine ⟨r1, ?_, hr1pos⟩
  rcases List.mem_append.mp hr1mem with hmem | hmem
  · exfalso
    have ht : colPosB pre j = true :=
      colPosB_eq_true_iff.mpr ⟨r1, hmem, hr1pos⟩
    rw [hposf] at ht
    exact Bool.false_ne_true ht
  · exact hmem

lemma countP_finRange_eq_singleton {c : ℕ} : ∀ a : Fin (c + 1),
    (List.finRange (c + 1)).countP (fun j => decide (j = a)) = 1 := by
  induction c with
  | zero =>
    intro a
    have ha : a = 0 := Fin.eq_zero a
    subst ha
    decide
  | succ c ih =>
    intro a
    rw [List.finRange_succ]
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩
    · rw [List.countP_cons_of_pos (by simp), List.countP_map]
      have h0 : (List.finRange (c + 1)).countP
          ((fun j => decide (j = (0 : Fin (c + 2)))) ∘ Fin.succ) = 0 := by
        rw [List.countP_eq_zero]
        intro j _
        simp
      rw [h0]
    · have hneg : ¬((0 : Fin (c + 2)) = Fin.succ a') :=
        fun h => (Fin.succ_ne_zero a') h.symm
      simp only [List.countP_cons, hneg, ↓reduceIte, zero_add,
        add_zero, List.countP_map]
      have hcong : ((fun j => decide (j = Fin.succ a')) ∘ Fin.succ) =
          (fun j => decide (j = a')) := by
        funext j
        simp
      rw [hcong]
      exact ih a'

lemma countP_eq_sum_ite {α : Type*} (p : α → Bool) (l : List α) :
    l.countP p = (l.map fun a => if p a then 1 else 0).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases ha : p a = true
    · simp only [List.countP_cons_of_pos ha, List.map_cons, List.sum_cons,
        ha, ↓reduceIte]
      omega
    · have ha' : p a = false := Bool.eq_false_iff.mpr ha
      simp only [List.countP_cons_of_neg ha, List.map_cons, List.sum_cons,
        ha', Bool.false_eq_true, ↓reduceIte, zero_add]
      exact ih

lemma sum_map_ge_add_of_mem_ne {α : Type*} {f : α → ℕ} {l : List α}
    {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) :
    f a + f b ≤ (l.map f).sum := by
  induction l with
  | nil => simp at ha
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact absurd rfl hne
      · have hle : f b ≤ (l.map f).sum :=
          List.single_le_sum (fun y _ => Nat.zero_le y) _
            (List.mem_map_of_mem hb')
        try simp only [List.map_cons, List.sum_cons]
        omega
    · rcases List.mem_cons.mp hb with rfl | hb'
      · have hle : f a ≤ (l.map f).sum :=
          List.single_le_sum (fun y _ => Nat.zero_le y) _
            (List.mem_map_of_mem ha')
        try simp only [List.map_cons, List.sum_cons]
        omega
      · have := ih ha' hb'
        try simp only [List.map_cons, List.sum_cons]
        omega

lemma two_le_length_of_mem_ne {α : Type*} {l : List α} {a b : α}
    (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) : 2 ≤ l.length := by
  induction l with
  | nil => simp at ha
  | cons x l ih =>
    simp only [List.length_cons]
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact absurd rfl hne
      · have : 0 < l.length := List.length_pos_of_mem hb'
        try simp only [List.length_cons]
        omega
    · rcases List.mem_cons.mp hb with rfl | hb'
      · have : 0 < l.length := List.length_pos_of_mem ha'
        try simp only [List.length_cons]
        omega
      · have := ih ha' hb'
        try simp only [List.length_cons]
        omega

/-- Weighted counting for the `hx2 ∧ needNeg = 0 ∧ needPos > 0` case:
a suffix row supplying a needed positive entry also has a negative
entry somewhere (not denominator-1), contributing one extra prime
beyond the imperfect-column count. -/
lemma needCount_add_one_le_totalL1 {c : ℕ}
    {pre suffix : List (Fin (c + 1) → ℤ)}
    (hcomp : CompleteMat (pre ++ suffix))
    (hneedNeg0 : needNegCount pre = 0)
    {rstar : Fin (c + 1) → ℤ} (hrstar : rstar ∈ suffix)
    {s1 : Fin (c + 1)} (hs1ne : s1 ≠ 0) (hs1pos : 0 < rstar s1)
    (hs1negonly : negOnlyB pre s1 = true)
    {s2 : Fin (c + 1)} (hs2neg : rstar s2 < 0) :
    needCount pre + 1 ≤ totalL1 suffix := by
  have hcol : ∀ j : Fin (c + 1),
      (if imperfectB pre j then 1 else 0) + (if j = s2 then 1 else 0) ≤
        (suffix.map fun r => (r j).natAbs).sum := by
    intro j
    by_cases hj2 : j = s2
    · subst hj2
      by_cases himp : imperfectB pre j = true
      · -- `j` imperfect and `needNeg = 0`: it is neg-only, so a second
        -- suffix row has a positive entry at `j`.
        have hnotpos : posOnlyB pre j ≠ true := by
          intro hpos
          have hge : 1 ≤ needNegCount pre := by
            unfold needNegCount
            rw [countP_eq_sum_ite]
            have hmem : j ∈ List.finRange (c + 1) := List.mem_finRange j
            have hle : (if decide (j ≠ 0) && posOnlyB pre j then 1 else 0) ≤
                ((List.finRange (c + 1)).map fun t =>
                  if decide (t ≠ 0) && posOnlyB pre t then 1 else 0).sum :=
              List.single_le_sum (fun x _ => Nat.zero_le x) _
                (List.mem_map_of_mem hmem)
            have hjne : j ≠ 0 := (imperfectB_iff.mp himp).1
            have hle1 : (if decide (j ≠ 0) && posOnlyB pre j then 1 else 0) =
                1 := by
              simp [hjne, hpos]
            omega
          omega
        have hnegonly : negOnlyB pre j = true := by
          rw [imperfectB_iff] at himp
          rcases himp.2 with ⟨hpos, hnegf⟩ | ⟨hneg, hposf⟩
          · exfalso
            apply hnotpos
            simp [posOnlyB, hpos, hnegf]
          · simp [negOnlyB, hneg, hposf]
        obtain ⟨r2, hr2, hr2pos⟩ :=
          exists_suffix_pos_of_negOnly hcomp (imperfectB_iff.mp himp).1 hnegonly
        have hne : r2 ≠ rstar := by
          intro heq
          rw [heq] at hr2pos
          omega
        have hge := sum_map_ge_add_of_mem_ne (f := fun r => (r j).natAbs)
          hr2 hrstar hne
        have h1 : 1 ≤ (rstar j).natAbs := Int.natAbs_pos.mpr (ne_of_lt hs2neg)
        have h2 : 1 ≤ (r2 j).natAbs := Int.natAbs_pos.mpr (ne_of_gt hr2pos)
        simp only [himp, ↓reduceIte, ↓reduceIte]
        omega
      · have h1 : 1 ≤ (rstar j).natAbs := Int.natAbs_pos.mpr (ne_of_lt hs2neg)
        have hle : (rstar j).natAbs ≤
            (suffix.map fun r => (r j).natAbs).sum :=
          List.single_le_sum (fun x _ => Nat.zero_le x) _
            (List.mem_map_of_mem hrstar)
        simp only [himp, Bool.false_eq_true, ↓reduceIte]
        omega
    · by_cases himp : imperfectB pre j = true
      · obtain ⟨r, hr, hrne⟩ := exists_suffix_ne_of_imperfect hcomp himp
        have hle : (r j).natAbs ≤ (suffix.map fun r => (r j).natAbs).sum :=
          List.single_le_sum (fun x _ => Nat.zero_le x) _
            (List.mem_map_of_mem hr)
        simp only [himp, ↓reduceIte, hj2]
        have h1 : 1 ≤ (r j).natAbs := Int.natAbs_pos.mpr hrne
        omega
      · simp [himp, hj2]
  rw [totalL1_eq_sum_finRange]
  have hsum : (((List.finRange (c + 1)).map fun j =>
        (suffix.map fun r => (r j).natAbs).sum).sum) ≥
      ((List.finRange (c + 1)).map fun j =>
        (if imperfectB pre j then 1 else 0) + (if j = s2 then 1 else 0)).sum :=
    List.sum_le_sum (fun j _ => hcol j)
  have hsplit : ((List.finRange (c + 1)).map fun j =>
        (if imperfectB pre j then 1 else 0) + (if j = s2 then 1 else 0)).sum =
      ((List.finRange (c + 1)).map fun j => if imperfectB pre j then 1 else 0).sum +
        ((List.finRange (c + 1)).map fun j => if j = s2 then 1 else 0).sum :=
    List.sum_map_add
  have h1 : ((List.finRange (c + 1)).map fun j =>
        if imperfectB pre j then 1 else 0).sum = needCount pre := by
    unfold needCount
    rw [countP_eq_sum_ite]
  have h2 : ((List.finRange (c + 1)).map fun j =>
        if j = s2 then 1 else 0).sum = 1 := by
    have h := countP_finRange_eq_singleton (c := c) s2
    rw [countP_eq_sum_ite] at h
    have hfun : (fun j => if j = s2 then (1 : ℕ) else 0) =
        (fun j => if decide (j = s2) = true then 1 else 0) := by
      funext j
      by_cases hj : j = s2 <;> simp [hj]
    rw [hfun]
    exact h
  omega

/-- **Exact C++ `needed` lower bound** (matrix form): for a complete
completion with an `x/2` row and no denominator-1 suffix row, the
completeness cost of the prefix fits the remaining budget. -/
lemma neededFast_le_of_complete_append {c : ℕ} (hc : c + 1 ≤ 16)
    {pre suffix : List (Fin (c + 1) → ℤ)}
    (hcomp : CompleteMat (pre ++ suffix))
    (hx2 : HasX2Mat (pre ++ suffix))
    (hnden1 : ∀ r ∈ suffix, ∃ j, r j < 0) :
    neededFast (posMaskOfMatF pre) (negMaskOfMatF pre) (hasX2B pre) ≤
      totalL1 suffix + suffix.length := by
  rw [neededFast_eq_counts hc]
  have hNC : needCount pre = needPosCount pre + needNegCount pre :=
    needCount_eq_add pre
  have hneed : needCount pre ≤ totalL1 suffix :=
    needCount_le_totalL1_of_complete hcomp
  by_cases hx2pre : hasX2B pre = true
  · rw [if_pos hx2pre]
    by_cases hNN : 0 < needNegCount pre
    · rw [if_pos hNN]
      have hpos' : 0 < (List.finRange (c + 1)).countP
          (fun j => decide (j ≠ 0) && posOnlyB pre j) := hNN
      obtain ⟨j, -, hj⟩ := exists_of_countP_pos hpos'
      have hj0 : j ≠ 0 := by
        have := (Eq.mp (Bool.and_eq_true _ _) hj).1
        simpa using of_decide_eq_true this
      have hposonly : posOnlyB pre j = true := (Eq.mp (Bool.and_eq_true _ _) hj).2
      obtain ⟨r, hr, -⟩ := exists_suffix_neg_of_posOnly hcomp hj0 hposonly
      have hlen : 1 ≤ suffix.length := List.length_pos_of_mem hr
      omega
    · rw [if_neg hNN]
      by_cases hNP : 0 < needPosCount pre
      · rw [if_pos hNP]
        have hpos' : 0 < (List.finRange (c + 1)).countP
            (fun j => decide (j ≠ 0) && negOnlyB pre j) := hNP
        obtain ⟨s1, -, hs1⟩ := exists_of_countP_pos hpos'
        have hs1ne : s1 ≠ 0 := by
          have := (Eq.mp (Bool.and_eq_true _ _) hs1).1
          simpa using of_decide_eq_true this
        have hs1negonly : negOnlyB pre s1 = true := (Eq.mp (Bool.and_eq_true _ _) hs1).2
        obtain ⟨rstar, hrstar, hrstarpos⟩ :=
          exists_suffix_pos_of_negOnly hcomp hs1ne hs1negonly
        obtain ⟨s2, hs2neg⟩ := hnden1 rstar hrstar
        have hNN0 : needNegCount pre = 0 := by omega
        have htotal1 := needCount_add_one_le_totalL1 hcomp hNN0 hrstar
          hs1ne hrstarpos hs1negonly hs2neg
        have hlen : 1 ≤ suffix.length := List.length_pos_of_mem hrstar
        omega
      · rw [if_neg hNP]
        omega
  · rw [if_neg hx2pre]
    obtain ⟨rx, hrfull, hrx0, hrxodd⟩ := hx2
    have hrxpre : rx ∉ pre := fun h =>
      hx2pre (hasX2B_eq_true_iff.mpr ⟨rx, h, hrx0, hrxodd⟩)
    have hrxsuf : rx ∈ suffix :=
      (List.mem_append.mp hrfull).resolve_left hrxpre
    have htotal1 : needCount pre + 1 ≤ totalL1 suffix := by
      have hcount : (List.finRange (c + 1)).countP
          (fun j => imperfectB pre j || decide (j = 0)) =
          needCount pre + 1 := by
        unfold needCount
        rw [countP_or_of_disjoint (P := imperfectB pre)
          (Q := fun j => decide (j = 0)) (by
          intro j _ ⟨himp, hzeq⟩
          exact (imperfectB_iff.mp himp).1 (of_decide_eq_true hzeq)),
          countP_finRange_zero]
      rw [totalL1_eq_sum_finRange, ← hcount]
      apply countP_le_sum_map
      intro j _ hj
      by_cases hj0 : j = 0
      · subst hj0
        have h1 : (1 : ℕ) ≤ (rx 0).natAbs := by
          rw [hrx0]
          simp
        exact le_trans h1
          (List.single_le_sum (fun x _ => Nat.zero_le x) _
            (List.mem_map_of_mem hrxsuf))
      · have himp : imperfectB pre j = true := by
          by_contra hcon
          have hf : imperfectB pre j = false := Bool.eq_false_iff.mpr hcon
          have hz : decide (j = 0) = false := decide_eq_false hj0
          rw [hf, hz] at hj
          simp at hj
        obtain ⟨r, hr, hrne⟩ := exists_suffix_ne_of_imperfect hcomp himp
        exact le_trans (Int.natAbs_pos.mpr hrne)
          (List.single_le_sum (fun x _ => Nat.zero_le x) _
            (List.mem_map_of_mem hr))
    by_cases hNN : 0 < needNegCount pre
    · rw [if_pos hNN]
      have hpos' : 0 < (List.finRange (c + 1)).countP
          (fun j => decide (j ≠ 0) && posOnlyB pre j) := hNN
      obtain ⟨s, -, hs⟩ := exists_of_countP_pos hpos'
      have hsne : s ≠ 0 := by
        have := (Eq.mp (Bool.and_eq_true _ _) hs).1
        simpa using of_decide_eq_true this
      have hsposonly : posOnlyB pre s = true := (Eq.mp (Bool.and_eq_true _ _) hs).2
      obtain ⟨rn, hrn, hrnneg⟩ :=
        exists_suffix_neg_of_posOnly hcomp hsne hsposonly
      have hne : rn ≠ rx := by
        intro heq
        subst heq
        have := hrxodd s hsne
        omega
      have hlen : 2 ≤ suffix.length :=
        two_le_length_of_mem_ne hrn hrxsuf hne
      omega
    · rw [if_neg hNN]
      have hlen : 1 ≤ suffix.length := List.length_pos_of_mem hrxsuf
      omega

/-! ## List simulator vs `Fin` simulator -/

lemma applList_ofFn {m : ℕ} (s : Fin m → ℕ) (r : Fin m → ℤ) :
    applList (List.ofFn s) (List.ofFn r) = applicableRow s r := by
  induction m with
  | zero => simp [applicableRow, applList]
  | succ m ih =>
    rw [List.ofFn_succ, List.ofFn_succ]
    simp only [applList, ih]
    unfold applicableRow
    simp only [Fin.forall_fin_succ]
    by_cases h0 : (0 : ℤ) ≤ (s 0 : ℤ) + r 0 <;>
      by_cases hs : (∀ j : Fin m, 0 ≤ ((s j.succ : ℕ) : ℤ) + r j.succ) <;>
      simp [h0, hs]

lemma applZ_ofFn {m : ℕ} (z r : Fin m → ℤ) :
    applZ (List.ofFn z) (List.ofFn r) = decide (∀ j, 0 ≤ z j + r j) := by
  induction m with
  | zero => simp [applZ]
  | succ m ih =>
    rw [List.ofFn_succ, List.ofFn_succ]
    simp only [applZ, ih]
    simp only [Fin.forall_fin_succ]
    by_cases h0 : (0 : ℤ) ≤ z 0 + r 0 <;>
      by_cases hs : (∀ j : Fin m, 0 ≤ z j.succ + r j.succ) <;>
      simp [h0, hs]

lemma all_ofFn {m : ℕ} {α : Type*} (f : Fin m → α) (P : α → Bool) :
    (List.ofFn f).all P = decide (∀ j, P (f j) = true) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ]
    simp only [List.all_cons, ih]
    simp only [Fin.forall_fin_succ]
    by_cases h0 : P (f 0) = true <;>
      by_cases hs : (∀ j : Fin m, P (f j.succ) = true) <;>
      simp [h0, hs]

lemma applyList_ofFn {m : ℕ} (s : Fin m → ℕ) (r : Fin m → ℤ) :
    applyList (List.ofFn s) (List.ofFn r) = List.ofFn (applyRow r s) := by
  induction m with
  | zero => simp [applyList]
  | succ m ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ]
    simp only [applyList, ih]
    rfl

lemma stepIdxList_ofFn {m : ℕ} :
    ∀ (mat : List (Fin m → ℤ)) (s : Fin m → ℕ) (acc : ℕ),
      stepIdxList (mat.map List.ofFn) (List.ofFn s) acc =
        (stepIdx mat s acc).map (fun p => (p.1, List.ofFn p.2)) := by
  intro mat
  induction mat with
  | nil =>
    intro s acc
    simp [stepIdxList, stepIdx]
  | cons r rest ih =>
    intro s acc
    by_cases happ : applicableRow s r = true
    · have happ' : ∀ j, 0 ≤ (s j : ℤ) + r j :=
        applicableRow_eq_true_iff.mp happ
      simp only [List.map_cons, stepIdxList, stepIdx, happ, happ',
        applList_ofFn, applyList_ofFn]
      simp [happ']
    · have happ' : ¬∀ j, 0 ≤ (s j : ℤ) + r j := by
        intro hh
        rw [applicableRow_eq_true_iff.mpr hh] at happ
        exact happ rfl
      have happF : applicableRow s r = false :=
        Bool.eq_false_iff.mpr happ
      simp [stepIdxList, stepIdx, happF, applList_ofFn, ih]

lemma rowAtList_map_ofFn {c : ℕ} {mat : List (Fin (c + 1) → ℤ)} {i : ℕ}
    (hi : i < mat.length) :
    rowAtList (mat.map List.ofFn) i = List.ofFn (rowAt mat i) := by
  unfold rowAtList rowAt
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simp [hi]), List.getElem_map,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  simp only [Option.getD_some]

lemma zipMap_ofFn_add {m : ℕ} (z r : Fin m → ℤ) :
    ((List.ofFn z).zip (List.ofFn r)).map (fun xy => xy.1 + xy.2) =
      List.ofFn (fun j => z j + r j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ]
    simp only [List.zip_cons_cons, List.map_cons, ih]

lemma zipAny_ofFn {m : ℕ} (z r d : Fin m → ℤ) (P : ℤ → ℤ → ℤ → Bool) :
    (((List.ofFn z).zip (List.ofFn r)).zip (List.ofFn d)).any
        (fun xy => P xy.1.1 xy.1.2 xy.2) =
      (List.finRange m).any (fun j => P (z j) (r j) (d j)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.finRange_succ]
    simp only [List.zip_cons_cons, List.any_cons, List.any_map, ih]
    rfl

lemma foldl_zipAdd_ofFn {c : ℕ} {mat : List (Fin (c + 1) → ℤ)} :
    ∀ (B : List ℕ) (accf : Fin (c + 1) → ℤ),
      (∀ i ∈ B, i < mat.length) →
      B.foldl (fun a i =>
          (a.zip (rowAtList (mat.map List.ofFn) i)).map
            (fun xy => xy.1 + xy.2)) (List.ofFn accf) =
        List.ofFn (fun j => accf j + (B.map fun i => rowAt mat i j).sum) := by
  intro B
  induction B with
  | nil =>
    intro accf _
    simp
  | cons i B ih =>
    intro accf hB
    simp only [List.foldl_cons]
    have hi : i < mat.length := hB i (by simp)
    have hB' : ∀ i' ∈ B, i' < mat.length :=
      fun i' hi' => hB i' (List.mem_cons_of_mem i hi')
    rw [rowAtList_map_ofFn hi, zipMap_ofFn_add, ih _ hB']
    congr 1
    funext j
    simp only [List.map_cons, List.sum_cons]
    ring

lemma sumRowsList_ofFn {c : ℕ} {mat : List (Fin (c + 1) → ℤ)} {B : List ℕ}
    (hB : ∀ i ∈ B, i < mat.length) :
    sumRowsList (mat.map List.ofFn) B (c + 1) =
      List.ofFn (sumRows mat B) := by
  unfold sumRowsList
  have hrep : List.replicate (c + 1) (0 : ℤ) =
      List.ofFn (fun _ : Fin (c + 1) => (0 : ℤ)) := by
    simp [List.ofFn_const, List.replicate_succ]
  rw [hrep, foldl_zipAdd_ofFn B _ hB]
  congr 1
  funext j
  simp [sumRows]

lemma BlockOK_of_blockOKListBool {c : ℕ} {mat : List (Fin (c + 1) → ℤ)}
    {delta zf : Fin (c + 1) → ℤ} :
    ∀ {B : List ℕ}, (∀ i ∈ B, i < mat.length) →
      blockOKListBool (mat.map List.ofFn) (List.ofFn delta) (List.ofFn zf) B =
        true →
      BlockOK mat delta zf B := by
  intro B
  induction B generalizing zf with
  | nil =>
    intro _ _
    trivial
  | cons i B ih =>
    intro hB hcert
    have hi : i < mat.length := hB i (by simp)
    have hB' : ∀ i' ∈ B, i' < mat.length :=
      fun i' hi' => hB i' (List.mem_cons_of_mem i hi')
    rw [blockOKListBool] at hcert
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert
    have hilen := hcert.1.1.1.1
    have hzall := hcert.1.1.1.2
    have happz := hcert.1.1.2
    have hblocked := hcert.1.2
    have htail := hcert.2
    have hzge : ∀ j, 0 ≤ zf j := by
      have hall := all_ofFn zf (fun e => decide (0 ≤ e))
      rw [hall] at hzall
      have := of_decide_eq_true hzall
      intro j
      simpa using this j
    have happ : ∀ j, 0 ≤ zf j + rowAt mat i j := by
      have hrow : rowAtList (mat.map List.ofFn) i =
          List.ofFn (rowAt mat i) := rowAtList_map_ofFn hi
      rw [hrow, applZ_ofFn] at happz
      exact of_decide_eq_true happz
    have hblock : ∀ h : ℕ, h < i →
        ∃ j, delta j = 0 ∧ zf j + rowAt mat h j < 0 := by
      intro h hh
      have hlt : h < mat.length := lt_of_lt_of_le hh hi.le
      have hall := (List.all_eq_true.mp hblocked) h (List.mem_range.mpr hh)
      have hrow : rowAtList (mat.map List.ofFn) h =
          List.ofFn (rowAt mat h) := rowAtList_map_ofFn hlt
      rw [hrow] at hall
      have hall2 : ((((List.ofFn zf).zip (List.ofFn (rowAt mat h))).zip
            (List.ofFn delta)).any
          (fun xy => (fun a b c => decide (c = 0 ∧ a + b < 0)) xy.1.1 xy.1.2
            xy.2)) = true := hall
      have hzip := zipAny_ofFn zf (rowAt mat h) delta
        (fun a b c => decide (c = 0 ∧ a + b < 0))
      rw [hzip] at hall2
      obtain ⟨j, -, hj⟩ := List.any_eq_true.mp hall2
      exact ⟨j, by simpa using hj⟩
    have htail' : BlockOK mat delta (fun j => zf j + rowAt mat i j) B := by
      apply ih hB'
      have hrow : rowAtList (mat.map List.ofFn) i =
          List.ofFn (rowAt mat i) := rowAtList_map_ofFn hi
      rw [hrow, zipMap_ofFn_add] at htail
      exact htail
    exact ⟨hi, hzge, happ, hblock, htail'⟩

lemma affineCertOKList_ofFn {c : ℕ} {mat : List (Fin (c + 1) → ℤ)}
    {s0 : Fin (c + 1) → ℕ} {B : List ℕ}
    (h : affineCertOKList (mat.map List.ofFn) (List.ofFn s0) B = true) :
    B ≠ [] ∧ (∀ i ∈ B, i < mat.length) ∧
      (∀ j, 0 ≤ sumRows mat B j) ∧
      BlockOK mat (sumRows mat B) (fun j => (s0 j : ℤ)) B := by
  simp only [affineCertOKList, Bool.and_eq_true, decide_eq_true_eq] at h
  have hBne : B ≠ [] := by
    have h0 := h.1.1.1
    simpa using h0
  have hidx := h.1.1.2
  have hdelta := h.1.2
  have hblock := h.2
  have hB : ∀ i ∈ B, i < mat.length := by
    intro i hi
    have := (List.all_eq_true.mp hidx) i hi
    simpa using of_decide_eq_true this
  have hlen : (List.ofFn s0).length = c + 1 := List.length_ofFn
  rw [hlen, sumRowsList_ofFn hB] at hdelta hblock
  have hnonneg : ∀ j, 0 ≤ sumRows mat B j := by
    intro j
    have hall := all_ofFn (sumRows mat B) (fun e => decide (0 ≤ e))
    rw [hall] at hdelta
    have := of_decide_eq_true hdelta
    simpa using this j
  refine ⟨hBne, hB, hnonneg, ?_⟩
  have hmap : (List.ofFn s0).map (fun x => (x : ℤ)) =
      List.ofFn (fun j => (s0 j : ℤ)) := by
    have key : ∀ {c : ℕ} (t : Fin (c + 1) → ℕ),
        (List.ofFn t).map (fun x => (x : ℤ)) =
          List.ofFn (fun j => (t j : ℤ)) := by
      intro c
      induction c with
      | zero =>
        intro t
        simp [List.ofFn_succ]
      | succ c ih =>
        intro t
        simp [List.ofFn_succ]
        rw [← List.map_eq_flatMap]
        exact List.map_ofFn
    exact key s0
  rw [hmap] at hblock
  exact BlockOK_of_blockOKListBool hB hblock

lemma affineCertOKList_of_findAffineAuxList {c : ℕ}
    {mat : List (Fin (c + 1) → ℤ)} {s0 : Fin (c + 1) → ℕ} {seqRev : List ℕ}
    {B : List ℕ} :
    ∀ (L n : ℕ),
      findAffineAuxList (mat.map List.ofFn) (List.ofFn s0) seqRev L n =
        some B →
      affineCertOKList (mat.map List.ofFn) (List.ofFn s0) B = true := by
  intro L n
  induction n generalizing L with
  | zero =>
    intro h
    simp [findAffineAuxList] at h
  | succ n ih =>
    intro h
    by_cases heq : eqBlocks seqRev (seqRev.drop L) L = true
    · by_cases hcert : affineCertOKList (mat.map List.ofFn) (List.ofFn s0)
          ((seqRev.take L).reverse) = true
      · simp only [findAffineAuxList, heq, hcert, ↓reduceIte,
          Option.some.injEq] at h
        rw [← h]
        exact hcert
      · simp only [findAffineAuxList, heq, hcert, ↓reduceIte, Bool.false_eq_true,
          reduceCtorEq] at h
        exact ih (L + 1) h
    · simp only [findAffineAuxList, heq, ↓reduceIte, Bool.false_eq_true,
        reduceCtorEq] at h
      exact ih (L + 1) h

lemma affineCertOKList_of_findAffineList {c : ℕ}
    {mat : List (Fin (c + 1) → ℤ)} {s0 : Fin (c + 1) → ℕ} {seqRev B : List ℕ}
    (h : findAffineList (mat.map List.ofFn) (List.ofFn s0) seqRev = some B) :
    affineCertOKList (mat.map List.ofFn) (List.ofFn s0) B = true :=
  affineCertOKList_of_findAffineAuxList 1 24 h

lemma runSearchList_halt_sound {c : ℕ} {mat : List (Fin (c + 1) → ℤ)}
    {init : MatState c} :
    ∀ (fuel : ℕ) {s : MatState c} {hist : List (MatState c)} {a steps n : ℕ}
      {seq : List ℕ},
      matRun mat a init = some s → steps = a →
      runSearchList (mat.map List.ofFn) fuel (List.ofFn s)
          (hist.map List.ofFn) steps seq = .halt n →
      ∃ t, matRun mat n init = some t ∧ matStep mat t = none := by
  intro fuel
  induction fuel with
  | zero =>
    intro s hist a steps n seq ha hsteps h
    simp only [runSearchList] at h
    by_cases hstep : stepIdx mat s 0 = none
    · have hstepL : stepIdxList (mat.map List.ofFn) (List.ofFn s) 0 = none := by
        rw [stepIdxList_ofFn, hstep]
        rfl
      rw [if_pos hstepL] at h
      injection h with hn
      have hmat : matStep mat s = none := by
        have h2 := stepIdx_snd mat s 0
        rw [hstep] at h2
        simpa using h2.symm
      exact ⟨s, by rw [← hn, hsteps]; exact ha, hmat⟩
    · have hstepL : ¬stepIdxList (mat.map List.ofFn) (List.ofFn s) 0 = none := by
        rw [stepIdxList_ofFn]
        exact fun hh => hstep (Option.map_eq_none_iff.mp hh)
      rw [if_neg hstepL] at h
      exact absurd h (by simp)
  | succ fuel ih =>
    intro s hist a steps n seq ha hsteps h
    by_cases hstep : stepIdx mat s 0 = none
    · have hstepL : stepIdxList (mat.map List.ofFn) (List.ofFn s) 0 = none := by
        rw [stepIdxList_ofFn, hstep]
        rfl
      have hmat : matStep mat s = none := by
        have h2 := stepIdx_snd mat s 0
        rw [hstep] at h2
        simpa using h2.symm
      simp only [runSearchList, hstepL] at h
      injection h with hn
      exact ⟨s, by rw [← hn, hsteps]; exact ha, hmat⟩
    · obtain ⟨⟨i, s'⟩, hstep⟩ := Option.ne_none_iff_exists.mp hstep
      have hmatstep : matStep mat s = some s' := by
        have h2 := stepIdx_snd mat s 0
        rw [← hstep] at h2
        simpa using h2.symm
      have hreach' : matRun mat (a + 1) init = some s' := by
        rw [matRun_add, ha]
        simp [matRun, hmatstep]
      have hstepL : stepIdxList (mat.map List.ofFn) (List.ofFn s) 0 =
          some (i, List.ofFn s') := by
        rw [stepIdxList_ofFn, ← hstep]
        rfl
      simp only [runSearchList, hstepL] at h
      by_cases hmem : List.ofFn s' ∈ hist.map List.ofFn
      · simp only [hmem, ↓reduceIte] at h
        exact absurd h (by simp)
      · by_cases hgate : (steps + 1) % 8 = 0
        · by_cases haff : findAffineList (mat.map List.ofFn) (List.ofFn s')
              (i :: seq) = none
          · simp only [hmem, ↓reduceIte, hgate, haff] at h
            have h2 : runSearchList (mat.map List.ofFn) fuel (List.ofFn s')
                ((s' :: hist).map List.ofFn) (steps + 1) (i :: seq) =
                .halt n := by
              simpa only [List.map_cons] using h
            exact ih (a := a + 1) (steps := steps + 1) (n := n) hreach'
              (by omega) h2
          · obtain ⟨B, hB⟩ := Option.ne_none_iff_exists.mp haff
            simp only [hmem, ↓reduceIte, hgate, ← hB] at h
            exact absurd h (by simp)
        · simp only [hmem, ↓reduceIte, hgate] at h
          have h2 : runSearchList (mat.map List.ofFn) fuel (List.ofFn s')
              ((s' :: hist).map List.ofFn) (steps + 1) (i :: seq) =
              .halt n := by
            simpa only [List.map_cons] using h
          exact ih (a := a + 1) (steps := steps + 1) (n := n) hreach'
            (by omega) h2

lemma runSearchList_loop_sound {c : ℕ} {mat : List (Fin (c + 1) → ℤ)}
    {init : MatState c} :
    ∀ (fuel : ℕ) {s : MatState c} {hist : List (MatState c)} {a steps : ℕ}
      {seq : List ℕ},
      matRun mat a init = some s → HistInv mat init a (hist.map List.ofFn) →
      runSearchList (mat.map List.ofFn) fuel (List.ofFn s)
          (hist.map List.ofFn) steps seq = .loop →
      ∀ n, ∃ t, matRun mat n init = some t := by
  intro fuel
  induction fuel with
  | zero =>
    intro s hist a steps seq _ _ h
    simp only [runSearchList] at h
    split at h <;> simp at h
  | succ fuel ih =>
    intro s hist a steps seq ha hhist h
    by_cases hstep : stepIdx mat s 0 = none
    · have hstepL : stepIdxList (mat.map List.ofFn) (List.ofFn s) 0 = none := by
        rw [stepIdxList_ofFn, hstep]
        rfl
      simp only [runSearchList, hstepL] at h
      exact absurd h (by simp)
    · obtain ⟨⟨i, s'⟩, hstep⟩ := Option.ne_none_iff_exists.mp hstep
      have hmatstep : matStep mat s = some s' := by
        have h2 := stepIdx_snd mat s 0
        rw [← hstep] at h2
        simpa using h2.symm
      have hreach' : matRun mat (a + 1) init = some s' := by
        rw [matRun_add, ha]
        simp [matRun, hmatstep]
      have hstepL : stepIdxList (mat.map List.ofFn) (List.ofFn s) 0 =
          some (i, List.ofFn s') := by
        rw [stepIdxList_ofFn, ← hstep]
        rfl
      simp only [runSearchList, hstepL] at h
      by_cases hmem : List.ofFn s' ∈ hist.map List.ofFn
      · have hmem' : s' ∈ hist := by
          rw [List.mem_map] at hmem
          obtain ⟨x, hx, hxx⟩ := hmem
          rwa [List.ofFn_injective hxx] at hx
        obtain ⟨s0, a', ha'le, ha'run, hofFn⟩ :=
          hhist _ (List.mem_map.mpr ⟨s', hmem', rfl⟩)
        have hs0 : s0 = s' := List.ofFn_injective hofFn
        rw [hs0] at ha'run
        have hper : matRun mat (a + 1 - a') s' = some s' := by
          have hdecomp : matRun mat (a' + (a + 1 - a')) init = some s' := by
            rw [show a' + (a + 1 - a') = a + 1 by omega]
            exact hreach'
          rw [matRun_add, ha'run] at hdecomp
          simpa using hdecomp
        exact exists_matRun_all_of_periodic (by omega : 0 < a + 1 - a')
          hreach' hper
      · have hhist' : HistInv mat init (a + 1)
            ((s' :: hist).map List.ofFn) := by
          intro l hl
          rw [List.mem_map] at hl
          obtain ⟨x, hxmem, hxx⟩ := hl
          rcases List.mem_cons.mp hxmem with rfl | hxmem
          · exact ⟨x, a + 1, Nat.le_refl _, hreach', hxx⟩
          · have hl2 : l ∈ hist.map List.ofFn :=
              List.mem_map.mpr ⟨x, hxmem, hxx⟩
            obtain ⟨u, a', ha'le, hrun, hofFn⟩ := hhist l hl2
            exact ⟨u, a', by omega, hrun, hofFn⟩
        by_cases hgate : (steps + 1) % 8 = 0
        · by_cases haff : findAffineList (mat.map List.ofFn) (List.ofFn s')
              (i :: seq) = none
          · simp only [hmem, ↓reduceIte, hgate, haff] at h
            have h2 : runSearchList (mat.map List.ofFn) fuel (List.ofFn s')
                ((s' :: hist).map List.ofFn) (steps + 1) (i :: seq) =
                .loop := by
              simpa only [List.map_cons] using h
            exact ih (a := a + 1) (steps := steps + 1) (seq := i :: seq)
              hreach' hhist' h2
          · obtain ⟨B, hB⟩ := Option.ne_none_iff_exists.mp haff
            have hcert := affineCertOKList_ofFn
              (affineCertOKList_of_findAffineList hB.symm)
            obtain ⟨hBne, -, hdelta, hBlockOK⟩ := hcert
            have hL : 0 < B.length := by
              cases B with
              | nil => exact absurd rfl hBne
              | cons _ _ => simp
            have hstepblock : ∀ r : ℕ,
                matRun mat B.length
                    (shiftState s' (sumRows mat B) (fun _ => 0) r) =
                  some (shiftState s' (sumRows mat B) (fun _ => 0) (r + 1)) := by
              intro r
              have hOK0 : BlockOK mat (sumRows mat B)
                  (fun j => (s' j : ℤ) + (fun _ => (0 : ℤ)) j) B := by
                simpa using hBlockOK
              have hbr := block_run hdelta B s' (fun _ => 0) r hOK0
              rw [hbr]
              congr 1
              funext j
              unfold shiftState
              congr 1
              simp only [Nat.cast_add, Nat.cast_one]
              ring
            have hblockall : ∀ r : ℕ, matRun mat (r * B.length) s' =
                some (shiftState s' (sumRows mat B) (fun _ => 0) r) := by
              intro r
              induction r with
              | zero =>
                rw [Nat.zero_mul]
                show some s' = some (shiftState s' (sumRows mat B) (fun _ => 0) 0)
                congr 1
                funext j
                simp [shiftState]
              | succ r ihr =>
                rw [show (r + 1) * B.length = r * B.length + B.length by ring,
                  matRun_add, ihr]
                simp only [Option.bind_some]
                exact hstepblock r
            exact exists_matRun_all_of_affine hL hreach' hblockall hstepblock
        · simp only [hmem, ↓reduceIte, hgate] at h
          have h2 : runSearchList (mat.map List.ofFn) fuel (List.ofFn s')
              ((s' :: hist).map List.ofFn) (steps + 1) (i :: seq) =
              .loop := by
            simpa only [List.map_cons] using h
          exact ih (a := a + 1) (steps := steps + 1) (seq := i :: seq)
            hreach' hhist' h2

lemma initList_ofFn {c : ℕ} {mat : List (Fin (c + 1) → ℤ)} (hmat : mat ≠ []) :
    initList (mat.map List.ofFn) = List.ofFn (matInit c) := by
  cases mat with
  | nil => exact absurd rfl hmat
  | cons r rest =>
    apply List.ext_getElem
    · simp [initList, List.length_ofFn]
    · intro j hj1 hj2
      by_cases hj : j = 0
      · subst hj
        simp [initList, matInit, List.length_ofFn]
      · have hjlt : j < c + 1 := by
          have h2 := hj2
          simp only [List.length_ofFn] at h2
          exact h2
        have hjne : (⟨j, hjlt⟩ : Fin (c + 1)) ≠ 0 := by
          intro hbad
          apply hj
          have := congrArg Fin.val hbad
          simpa using this
        simp [initList, matInit, hj, hjne, List.length_ofFn]

lemma halt_of_decideListNoDen1 {c : ℕ} {mat : List (Fin (c + 1) → ℤ)}
    {fuel n : ℕ} (h : decideListNoDen1 fuel (mat.map List.ofFn) = .halt n) :
    HaltsInMat mat n := by
  cases mat with
  | nil =>
    have hn : n = 0 := by
      cases fuel <;> simp [decideListNoDen1, runSearchList, stepIdxList,
        initList] at h <;> omega
    subst hn
    exact ⟨matInit c, rfl, by simp [matStep]⟩
  | cons r rest =>
    have hne : (r :: rest) ≠ [] := by simp
    rw [decideListNoDen1, initList_ofFn hne] at h
    exact runSearchList_halt_sound fuel (init := matInit c) (s := matInit c)
      (hist := [matInit c]) (a := 0) (steps := 0) rfl rfl h

lemma loop_of_decideListNoDen1 {c : ℕ} {mat : List (Fin (c + 1) → ℤ)}
    {fuel : ℕ} (h : decideListNoDen1 fuel (mat.map List.ofFn) = .loop) :
    ¬∃ k, HaltsInMat mat k := by
  cases mat with
  | nil =>
    cases fuel <;> simp [decideListNoDen1, runSearchList, stepIdxList,
      initList] at h
  | cons r rest =>
    have hne : (r :: rest) ≠ [] := by simp
    rw [decideListNoDen1, initList_ofFn hne] at h
    have hhist : HistInv (r :: rest) (matInit c) 0 [List.ofFn (matInit c)] := by
      intro l hl
      have hl2 : l = List.ofFn (matInit c) := by simpa using hl
      exact ⟨matInit c, 0, Nat.le_refl _, rfl, hl2.symm⟩
    exact not_haltsInMat_of_exists_all (runSearchList_loop_sound fuel
      (init := matInit c) (s := matInit c) (hist := [matInit c]) (a := 0)
      (steps := 0) rfl hhist h)

/-! ## Packed simulator vs list simulator -/

/-- Packed (16-bit fields) form of a list state. -/
def packState (s : List ℕ) : ℕ :=
  (s.zipIdx).foldl (fun a je => a + (je.1 <<< (16 * je.2))) 0

lemma foldl_zipIdx_add_eq_sum {α : Type*} [Inhabited α] (f : α → ℕ → ℕ) :
    ∀ (l : List α) (k acc : ℕ),
      ((l.zipIdx k).foldl (fun a je => a + f je.1 je.2) acc) =
        acc + ((List.range l.length).map
          (fun i => f (l.getD i default) (k + i))).sum := by
  intro l
  induction l using List.reverseRecOn with
  | nil =>
    intro k acc
    simp
  | append_singleton l a ih =>
    intro k acc
    rw [List.zipIdx_append]
    simp only [List.foldl_append]
    have hlast : ∀ acc' : ℕ, (([a].zipIdx (k + l.length)).foldl
        (fun a je => a + f je.1 je.2) acc') =
        acc' + f a (k + l.length) := by
      intro acc'
      simp [List.zipIdx_cons]
    rw [hlast, ih]
    have hget : (l ++ [a]).getD l.length default = a := by
      simp [List.getD_eq_getElem?_getD]
    have hlen : (l ++ [a]).length = l.length + 1 := by simp
    rw [hlen, List.range_succ]
    simp only [List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, hget]
    have hmap : ((List.range l.length).map fun i =>
          f ((l ++ [a]).getD i default) (k + i)) =
        ((List.range l.length).map fun i => f (l.getD i default) (k + i)) := by
      apply List.map_congr_left
      intro i hi
      rw [List.getD_append _ _ _ _ (List.mem_range.mp hi)]
    rw [hmap]
    ring

lemma packState_eq_sum_range (s : List ℕ) :
    packState s =
      ((List.range s.length).map fun i => s.getD i 0 * 2 ^ (16 * i)).sum := by
  have h := foldl_zipIdx_add_eq_sum (f := fun (e : ℕ) (j : ℕ) => e * 2 ^ (16 * j))
    s 0 0
  unfold packState
  simp only [Nat.shiftLeft_eq]
  rw [h]
  simp only [Nat.zero_add]
  congr 1

lemma posPackedList_eq_sum_range (r : List ℤ) :
    posPackedList r =
      ((List.range r.length).map fun i =>
        (if (0 : ℤ) < r.getD i 0 then r.getD i 0 else 0).toNat *
          2 ^ (16 * i)).sum := by
  have h := foldl_zipIdx_add_eq_sum
    (f := fun (e : ℤ) (j : ℕ) => (if (0 : ℤ) < e then e else 0).toNat *
      2 ^ (16 * j)) r 0 0
  unfold posPackedList
  simp only [Nat.shiftLeft_eq]
  rw [h]
  simp only [Nat.zero_add]
  congr 1

lemma negPackedList_eq_sum_range (r : List ℤ) :
    negPackedList r =
      ((List.range r.length).map fun i =>
        (if r.getD i 0 < (0 : ℤ) then -(r.getD i 0) else 0).toNat *
          2 ^ (16 * i)).sum := by
  have h := foldl_zipIdx_add_eq_sum
    (f := fun (e : ℤ) (j : ℕ) => (if e < (0 : ℤ) then -e else 0).toNat *
      2 ^ (16 * j)) r 0 0
  unfold negPackedList
  simp only [Nat.shiftLeft_eq]
  rw [h]
  simp only [Nat.zero_add]
  congr 1

lemma biasConstOf_eq_sum_range (m : ℕ) :
    biasConstOf m =
      ((List.range m).map fun j => 32768 * 2 ^ (16 * j)).sum := by
  induction m with
  | zero => simp [biasConstOf]
  | succ m ih =>
    have hstep : biasConstOf (m + 1) = biasConstOf m + 32768 * 2 ^ (16 * m) := by
      unfold biasConstOf
      rw [List.range_succ, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      have hpow : (1 : ℕ) <<< (15 + 16 * m) = 32768 * 2 ^ (16 * m) := by
        rw [Nat.shiftLeft_eq, one_mul, show 15 + 16 * m = 15 + 16 * m from rfl,
          pow_add]
        norm_num
      rw [hpow]
    rw [hstep, ih, List.range_succ]
    simp

lemma geom_sum_range_pow16 : ∀ k : ℕ,
    ((List.range k).map fun i => 2 ^ (16 * i)).sum * 65535 =
      2 ^ (16 * k) - 1 := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hpow : (2 : ℕ) ^ (16 * (k + 1)) = 65536 * 2 ^ (16 * k) := by
      rw [show 16 * (k + 1) = 16 * k + 16 from by ring, pow_add]
      ring_nf
    have hpos : 0 < 2 ^ (16 * k) := pow_pos (by norm_num) _
    rw [List.range_succ]
    simp only [List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, add_mul]
    rw [ih, hpow]
    omega

lemma sum_range_pow16_field {m : ℕ} (t : ℕ → ℕ) (ht : ∀ i < m, t i < 65536)
    {k : ℕ} (hk : k < m) :
    (((List.range m).map fun i => t i * 2 ^ (16 * i)).sum >>> (16 * k)) %
        65536 =
      t k := by
  have hsplit : ((List.range m).map fun i => t i * 2 ^ (16 * i)).sum =
      ((List.range k).map fun i => t i * 2 ^ (16 * i)).sum +
        t k * 2 ^ (16 * k) +
        ((List.range (m - k - 1)).map fun i =>
          t (k + 1 + i) * 2 ^ (16 * (k + 1 + i))).sum := by
    have hm : m = k + 1 + (m - k - 1) := by omega
    conv_lhs => rw [hm]
    rw [List.range_add, List.map_append, List.sum_append, List.range_succ,
      List.map_append, List.sum_append]
    simp only [List.map_singleton, List.sum_singleton, List.map_map,
      Function.comp_def]
  have hlow : ((List.range k).map fun i => t i * 2 ^ (16 * i)).sum <
      2 ^ (16 * k) := by
    have hle : ((List.range k).map fun i => t i * 2 ^ (16 * i)).sum ≤
        ((List.range k).map fun i => 65535 * 2 ^ (16 * i)).sum := by
      apply List.sum_le_sum
      intro i hi
      have hi' : i < k := List.mem_range.mp hi
      have := ht i (by omega)
      apply Nat.mul_le_mul_right
      omega
    have heq : ((List.range k).map fun i => 65535 * 2 ^ (16 * i)).sum =
        65535 * ((List.range k).map fun i => 2 ^ (16 * i)).sum :=
      List.sum_map_mul_left ..
    have hgeom := geom_sum_range_pow16 k
    have hpos : 0 < 2 ^ (16 * k) := pow_pos (by norm_num) _
    omega
  have hhigh : ((List.range (m - k - 1)).map fun i =>
        t (k + 1 + i) * 2 ^ (16 * (k + 1 + i))).sum =
      2 ^ (16 * k) * 65536 *
        ((List.range (m - k - 1)).map fun i =>
          t (k + 1 + i) * 2 ^ (16 * i)).sum := by
    have hterm : ∀ i ∈ List.range (m - k - 1),
        t (k + 1 + i) * 2 ^ (16 * (k + 1 + i)) =
          (2 ^ (16 * k) * 65536) * (t (k + 1 + i) * 2 ^ (16 * i)) := by
      intro i _
      rw [show 16 * (k + 1 + i) = 16 * k + 16 + 16 * i from by ring,
        pow_add, pow_add]
      ring_nf
    rw [List.map_congr_left hterm, List.sum_map_mul_left]
  rw [hsplit, hhigh, Nat.shiftRight_eq_div_pow]
  have htotal : ((List.range k).map fun i => t i * 2 ^ (16 * i)).sum +
        t k * 2 ^ (16 * k) +
        2 ^ (16 * k) * 65536 *
          ((List.range (m - k - 1)).map fun i =>
            t (k + 1 + i) * 2 ^ (16 * i)).sum =
      ((List.range k).map fun i => t i * 2 ^ (16 * i)).sum +
        2 ^ (16 * k) * (t k + 65536 *
          ((List.range (m - k - 1)).map fun i =>
            t (k + 1 + i) * 2 ^ (16 * i)).sum) := by ring
  rw [htotal, Nat.add_mul_div_left _ _ (pow_pos (by norm_num) _),
    Nat.div_eq_of_lt hlow, zero_add, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (ht k hk)]

lemma testBit_biasConstOf (m i : ℕ) :
    (biasConstOf m).testBit i = decide (∃ j < m, i = 15 + 16 * j) := by
  induction m generalizing i with
  | zero =>
    simp [biasConstOf, zero_testBit]
  | succ m ih =>
    have hstep : biasConstOf (m + 1) =
        biasConstOf m + 2 ^ (15 + 16 * m) := by
      unfold biasConstOf
      rw [List.range_succ, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      rw [Nat.shiftLeft_eq, one_mul]
    have hbitfalse : (biasConstOf m).testBit (15 + 16 * m) = false := by
      rw [ih]
      apply decide_eq_false
      rintro ⟨j, hj, heq⟩
      omega
    rw [hstep, testBit_add_two_pow_of_false hbitfalse, ih]
    by_cases hi : i = 15 + 16 * m
    · subst hi
      simp [show ∃ j < m + 1, 15 + 16 * m = 15 + 16 * j from
        ⟨m, by omega, rfl⟩]
    · rw [if_neg hi]
      apply decide_eq_decide.mpr
      constructor
      · rintro ⟨j, hj, heq⟩
        exact ⟨j, by omega, heq⟩
      · rintro ⟨j, hj, heq⟩
        have hjm : j ≠ m := by
          intro hbad
          apply hi
          rw [heq, hbad]
        exact ⟨j, by omega, heq⟩

lemma applList_getD_iff {m : ℕ} :
    ∀ (s : List ℕ) (r : List ℤ), s.length = m → r.length = m →
      (applList s r = true ↔
        ∀ j : Fin m, 0 ≤ (s.getD j.val 0 : ℤ) + r.getD j.val 0) := by
  induction m with
  | zero =>
    intro s r hs hr
    have hs0 : s = [] := List.length_eq_zero_iff.mp hs
    have hr0 : r = [] := List.length_eq_zero_iff.mp hr
    subst hs0
    subst hr0
    simp [applList]
  | succ m ih =>
    intro s r hs hr
    cases s with
    | nil => simp at hs
    | cons a s =>
      cases r with
      | nil => simp at hr
      | cons b r =>
        simp only [List.length_cons] at hs hr
        have hs' : s.length = m := by omega
        have hr' : r.length = m := by omega
        have hih := ih s r hs' hr'
        simp only [applList, Bool.and_eq_true, decide_eq_true_eq]
        rw [Fin.forall_fin_succ]
        constructor
        · rintro ⟨h0, hrest⟩
          refine ⟨?_, ?_⟩
          · simpa using h0
          · intro j
            have := hih.mp hrest j
            simpa [List.getD_cons_succ] using this
        · rintro ⟨h0, hrest⟩
          refine ⟨?_, ?_⟩
          · simpa using h0
          · apply hih.mpr
            intro j
            have := hrest j
            simpa [List.getD_cons_succ] using this

lemma applyList_length {m : ℕ} :
    ∀ (s : List ℕ) (r : List ℤ), r.length = s.length →
      (applyList s r).length = s.length := by
  intro s
  induction s with
  | nil =>
    intro r _
    rfl
  | cons a s ih =>
    intro r hr
    cases r with
    | nil => simp at hr
    | cons b r =>
      simp only [applyList, List.length_cons]
      rw [ih r (by simpa using hr)]

lemma applyList_getD {m : ℕ} :
    ∀ (s : List ℕ) (r : List ℤ), s.length = m → r.length = m →
      ∀ j : Fin m, (applyList s r).getD j.val 0 =
        (((s.getD j.val 0 : ℕ) : ℤ) + r.getD j.val 0).toNat := by
  induction m with
  | zero =>
    intro s r _ _ j
    exact absurd j.isLt (by simp)
  | succ m ih =>
    intro s r hs hr j
    cases s with
    | nil => simp at hs
    | cons a s =>
      cases r with
      | nil => simp at hr
      | cons b r =>
        simp only [List.length_cons] at hs hr
        have hs' : s.length = m := by omega
        have hr' : r.length = m := by omega
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
        · simp [applyList]
        · have := ih s r hs' hr' j'
          simpa [applyList, List.getD_cons_succ] using this

lemma biasedPack_eq_sum {m : ℕ} {s : List ℕ} (hs : s.length = m) :
    biasConstOf m + packState s =
      ((List.range m).map fun i => (32768 + s.getD i 0) * 2 ^ (16 * i)).sum := by
  rw [biasConstOf_eq_sum_range, packState_eq_sum_range, hs,
    ← List.sum_map_add]
  congr 1
  apply List.map_congr_left
  intro i _
  ring

lemma natAbs_cast_of_neg {e : ℤ} (he : e < 0) :
    ((e.natAbs : ℕ) : ℤ) = -e := by
  rw [Int.natCast_natAbs, abs_of_neg he]

def negPartZ (e : ℤ) : ℕ := (if e < 0 then -e else 0).toNat

def posPartZ (e : ℤ) : ℕ := (if 0 < e then e else 0).toNat

lemma negPartZ_of_nonneg {e : ℤ} (he : 0 ≤ e) : negPartZ e = 0 := by
  simp [negPartZ, show ¬e < 0 by omega]

lemma negPartZ_of_neg {e : ℤ} (he : e < 0) : negPartZ e = e.natAbs := by
  unfold negPartZ
  rw [if_pos he]
  apply Nat.cast_injective (R := ℤ)
  rw [Int.toNat_of_nonneg (by omega), natAbs_cast_of_neg (by omega)]

lemma posPartZ_of_nonpos {e : ℤ} (he : e ≤ 0) : posPartZ e = 0 := by
  simp [posPartZ, show ¬(0 : ℤ) < e by omega]

lemma posPartZ_of_nonneg {e : ℤ} (he : 0 ≤ e) : posPartZ e = e.natAbs := by
  unfold posPartZ
  by_cases h0 : e = 0
  · subst h0
    simp
  · rw [if_pos (by omega : (0 : ℤ) < e)]
    apply Nat.cast_injective (R := ℤ)
    rw [Int.toNat_of_nonneg he, Int.natAbs_of_nonneg he]

lemma tmp_eq_sum {m P : ℕ} {r : List ℤ} {s : List ℕ}
    (hr : r.length = m) (hs : s.length = m)
    (hsb : ∀ j : Fin m, s.getD j.val 0 < 32768)
    (hrb : ∀ j : Fin m, (r.getD j.val 0).natAbs ≤ P) (hP : P ≤ 32768) :
    biasConstOf m + packState s - negPackedList r =
      ((List.range m).map fun i =>
        (32768 + s.getD i 0 - negPartZ (r.getD i 0)) * 2 ^ (16 * i)).sum := by
  have hneg_le : ∀ i < m, negPartZ (r.getD i 0) ≤ P := by
    intro i hi
    by_cases he : r.getD i 0 < 0
    · rw [negPartZ_of_neg he]
      exact hrb ⟨i, hi⟩
    · rw [negPartZ_of_nonneg (by omega)]
      exact Nat.zero_le P
  have hB : biasConstOf m + packState s =
      ((List.range m).map fun i => negPartZ (r.getD i 0) * 2 ^ (16 * i)).sum +
        ((List.range m).map fun i =>
          (32768 + s.getD i 0 - negPartZ (r.getD i 0)) *
            2 ^ (16 * i)).sum := by
    rw [biasedPack_eq_sum hs, ← List.sum_map_add]
    congr 1
    apply List.map_congr_left
    intro i hi
    have hi' : i < m := List.mem_range.mp hi
    have hle : negPartZ (r.getD i 0) ≤ 32768 + s.getD i 0 := by
      have h1 := hneg_le i hi'
      omega
    rw [← add_mul]
    congr 1
    omega
  rw [hB, negPackedList_eq_sum_range, hr]
  simp only [negPartZ]
  exact Nat.add_sub_cancel_left _ _

/-- The SWAR applicability test `(tmp &&& bias) == bias` is equivalent
to the list applicability condition, under the field bounds. -/
lemma packed_applicable_iff {m P : ℕ} {r : List ℤ} {s : List ℕ}
    (hr : r.length = m) (hs : s.length = m)
    (hsb : ∀ j : Fin m, s.getD j.val 0 < 32768)
    (hrb : ∀ j : Fin m, (r.getD j.val 0).natAbs ≤ P) (hP : P ≤ 32768) :
    ((biasConstOf m + packState s - negPackedList r) &&& biasConstOf m =
        biasConstOf m) ↔
      ∀ j : Fin m, 0 ≤ (s.getD j.val 0 : ℤ) + r.getD j.val 0 := by
  have hneg_le : ∀ i < m, negPartZ (r.getD i 0) ≤ P := by
    intro i hi
    by_cases he : r.getD i 0 < 0
    · rw [negPartZ_of_neg he]
      exact hrb ⟨i, hi⟩
    · rw [negPartZ_of_nonneg (by omega)]
      exact Nat.zero_le P
  have ht_lt : ∀ i < m,
      32768 + s.getD i 0 - negPartZ (r.getD i 0) < 65536 := by
    intro i hi
    have hb : s.getD i 0 < 32768 := hsb ⟨i, hi⟩
    omega
  have htmp := tmp_eq_sum hr hs (fun j => by
    have := hsb j
    omega) hrb hP
  have hfield : ∀ j : Fin m,
      ((biasConstOf m + packState s - negPackedList r) >>> (16 * j.val)) %
          65536 =
        32768 + s.getD j.val 0 - negPartZ (r.getD j.val 0) := by
    intro j
    rw [htmp]
    exact sum_range_pow16_field _ ht_lt j.isLt
  have hiffj : ∀ j : Fin m,
      (biasConstOf m + packState s - negPackedList r).testBit
          (16 * j.val + 15) = true ↔
        32768 ≤ 32768 + s.getD j.val 0 - negPartZ (r.getD j.val 0) := by
    intro j
    have hx : (biasConstOf m + packState s - negPackedList r) >>>
          (16 * j.val) =
        (32768 + s.getD j.val 0 - negPartZ (r.getD j.val 0)) +
          65536 * (((biasConstOf m + packState s - negPackedList r) >>>
            (16 * j.val)) / 65536) := by
      have h := Nat.div_add_mod
        ((biasConstOf m + packState s - negPackedList r) >>> (16 * j.val))
        65536
      rw [hfield j] at h
      omega
    have e1 : (biasConstOf m + packState s - negPackedList r).testBit
          (16 * j.val + 15) =
        (((biasConstOf m + packState s - negPackedList r) >>>
          (16 * j.val)) >>> 15).testBit 0 := by
      simp only [Nat.testBit_shiftRight, Nat.add_zero]
    rw [e1]
    simp only [Nat.testBit_zero, decide_eq_true_eq]
    have hdiv : ((biasConstOf m + packState s - negPackedList r) >>>
          (16 * j.val)) >>> 15 =
        (32768 + s.getD j.val 0 - negPartZ (r.getD j.val 0)) / 32768 +
          2 * (((biasConstOf m + packState s - negPackedList r) >>>
            (16 * j.val)) / 65536) := by
      calc ((biasConstOf m + packState s - negPackedList r) >>>
              (16 * j.val)) >>> 15 =
            ((32768 + s.getD j.val 0 - negPartZ (r.getD j.val 0)) +
              65536 * (((biasConstOf m + packState s - negPackedList r) >>>
                (16 * j.val)) / 65536)) / 32768 := by
            conv_lhs => rw [hx, Nat.shiftRight_eq_div_pow,
              show (2 : ℕ) ^ 15 = 32768 from by norm_num]
        _ = (32768 + s.getD j.val 0 - negPartZ (r.getD j.val 0)) / 32768 +
              2 * (((biasConstOf m + packState s - negPackedList r) >>>
                (16 * j.val)) / 65536) := by
            rw [show (65536 : ℕ) * (((biasConstOf m + packState s -
                negPackedList r) >>> (16 * j.val)) / 65536) =
                32768 * (2 * (((biasConstOf m + packState s -
                  negPackedList r) >>> (16 * j.val)) / 65536)) from by ring,
              Nat.add_mul_div_left _ _ (by norm_num)]
    rw [hdiv]
    have htj := ht_lt j.val j.isLt
    omega
  constructor
  · intro h j
    have hbit : (biasConstOf m + packState s - negPackedList r).testBit
        (16 * j.val + 15) = true := by
      have hh := congrArg (fun x => x.testBit (16 * j.val + 15)) h
      rw [Nat.testBit_and, testBit_biasConstOf] at hh
      have hex : ∃ j' < m, 16 * j.val + 15 = 15 + 16 * j' :=
        ⟨j.val, j.isLt, by ring⟩
      simpa [hex] using hh
    have htNge := (hiffj j).mp hbit
    by_cases he : (0 : ℤ) ≤ r.getD j.val 0
    · have hneg0 : negPartZ (r.getD j.val 0) = 0 := negPartZ_of_nonneg he
      have h1 : (0 : ℤ) ≤ (s.getD j.val 0 : ℤ) := Int.natCast_nonneg _
      omega
    · have he' : r.getD j.val 0 < 0 := by omega
      rw [negPartZ_of_neg he'] at htNge
      have hcast : ((r.getD j.val 0).natAbs : ℤ) = -(r.getD j.val 0) :=
        natAbs_cast_of_neg (by omega)
      omega
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, testBit_biasConstOf]
    by_cases hex : ∃ j < m, i = 15 + 16 * j
    · obtain ⟨j, hj, rfl⟩ := hex
      have htNge : 32768 ≤
          32768 + s.getD j 0 - negPartZ (r.getD j 0) := by
        have hjr : 0 ≤ (s.getD j 0 : ℤ) + r.getD j 0 := h ⟨j, hj⟩
        by_cases he : (0 : ℤ) ≤ r.getD j 0
        · rw [negPartZ_of_nonneg he]
          omega
        · have he' : r.getD j 0 < 0 := by omega
          rw [negPartZ_of_neg he']
          have hcast : ((r.getD j 0).natAbs : ℤ) = -(r.getD j 0) :=
            natAbs_cast_of_neg (by omega)
          omega
      have hbit := (hiffj ⟨j, hj⟩).mpr htNge
      simp [show ∃ j' < m, 15 + 16 * j = 15 + 16 * j' from ⟨j, hj, rfl⟩,
        show (15 + 16 * j) = 16 * j + 15 by ring, hbit]
    · simp [hex]

lemma stepPacked_correct {m P : ℕ} :
    ∀ (rows : List (List ℤ)),
      (∀ r ∈ rows, r.length = m) →
      ∀ (s : List ℕ), s.length = m →
        (∀ j : Fin m, s.getD j.val 0 + P < 32768) →
        (∀ r ∈ rows, ∀ j : Fin m, (r.getD j.val 0).natAbs ≤ P) →
        P ≤ 32768 →
        ∀ acc : ℕ,
          stepPacked (biasConstOf m)
              (rows.map fun r => (posPackedList r, negPackedList r))
              (biasConstOf m + packState s) acc =
            (stepIdxList rows s acc).map
              (fun p => (p.1, biasConstOf m + packState p.2)) := by
  intro rows
  induction rows with
  | nil =>
    intro _ s _ _ _ _ acc
    simp [stepPacked, stepIdxList]
  | cons r rest ih =>
    intro hlen s hs hsb hrb hP acc
    have hrlen : r.length = m := hlen r (by simp)
    have hlenrest : ∀ r' ∈ rest, r'.length = m :=
      fun r' hr' => hlen r' (List.mem_cons_of_mem r hr')
    have hrbr : ∀ j : Fin m, (r.getD j.val 0).natAbs ≤ P := hrb r (by simp)
    have ihr := ih hlenrest s hs hsb
      (fun r' hr' => hrb r' (List.mem_cons_of_mem r hr')) hP
    by_cases happ : ∀ j : Fin m, 0 ≤ (s.getD j.val 0 : ℤ) + r.getD j.val 0
    · have hpacked := (packed_applicable_iff hrlen hs
        (fun j => by have h1 := hsb j; omega) hrbr hP).mpr happ
      have hbeq : ((biasConstOf m + packState s - negPackedList r) &&&
          biasConstOf m) == biasConstOf m := by
        simp [hpacked]
      have happlist : applList s r = true :=
        (applList_getD_iff s r hs hrlen).mpr happ
      have htmp : biasConstOf m + packState s - negPackedList r =
          ((List.range m).map fun i =>
            (32768 + s.getD i 0 - negPartZ (r.getD i 0)) *
              2 ^ (16 * i)).sum :=
        tmp_eq_sum hrlen hs (fun j => by
          have := hsb j
          omega) hrbr hP
      have htmppos : (biasConstOf m + packState s - negPackedList r) +
            posPackedList r =
          biasConstOf m + packState (applyList s r) := by
        have hpos : posPackedList r =
            ((List.range m).map fun i =>
              posPartZ (r.getD i 0) * 2 ^ (16 * i)).sum := by
          rw [posPackedList_eq_sum_range, hrlen]
          congr 1
        have happlylen : (applyList s r).length = m := by
          have hlen2 := applyList_length (m := m) s r (by rw [hrlen, hs])
          rw [hlen2]
          exact hs
        calc (biasConstOf m + packState s - negPackedList r) +
              posPackedList r =
            (((List.range m).map fun i =>
              (32768 + s.getD i 0 - negPartZ (r.getD i 0)) *
                2 ^ (16 * i)).sum +
              ((List.range m).map fun i =>
                posPartZ (r.getD i 0) * 2 ^ (16 * i)).sum) := by
              rw [htmp, hpos]
          _ = ((List.range m).map fun i =>
                (32768 + s.getD i 0 - negPartZ (r.getD i 0) +
                  posPartZ (r.getD i 0)) * 2 ^ (16 * i)).sum := by
              rw [← List.sum_map_add]
              congr 1
              apply List.map_congr_left
              intro i _
              ring
          _ = biasConstOf m + packState (applyList s r) := by
              rw [biasedPack_eq_sum happlylen]
              congr 1
              apply List.map_congr_left
              intro i hi
              have hi' : i < m := List.mem_range.mp hi
              have hget := applyList_getD s r hs hrlen ⟨i, hi'⟩
              have happj := happ ⟨i, hi'⟩
              by_cases he : (0 : ℤ) ≤ r.getD i 0
              · rw [negPartZ_of_nonneg he, posPartZ_of_nonneg he]
                rw [hget]
                have htoNat : (((s.getD i 0 : ℕ) : ℤ) + r.getD i 0).toNat =
                    s.getD i 0 + (r.getD i 0).natAbs := by
                  rw [Int.toNat_add (Int.natCast_nonneg _) he,
                    Int.toNat_natCast]
                  congr 1
                  apply Nat.cast_injective (R := ℤ)
                  rw [Int.toNat_of_nonneg he, Int.natAbs_of_nonneg he]
                rw [htoNat]
                congr 1
                omega
              · have he' : r.getD i 0 < 0 := by omega
                rw [negPartZ_of_neg he', posPartZ_of_nonpos (by omega)]
                rw [hget]
                have happj' : 0 ≤ (s.getD i 0 : ℤ) + r.getD i 0 := happj
                have hcast : (((s.getD i 0 : ℕ) : ℤ) + r.getD i 0) =
                    ((s.getD i 0 - (r.getD i 0).natAbs : ℕ) : ℤ) := by
                  have hcast2 : ((r.getD i 0).natAbs : ℤ) =
                      -(r.getD i 0) := natAbs_cast_of_neg (by omega)
                  push_cast
                  omega
                rw [hcast, Int.toNat_natCast]
                have hle : (r.getD i 0).natAbs ≤ s.getD i 0 := by
                  have hcast2 : ((r.getD i 0).natAbs : ℤ) =
                      -(r.getD i 0) := natAbs_cast_of_neg (by omega)
                  omega
                congr 1
                omega
      simp only [stepPacked, stepIdxList, List.map_cons, happlist, hbeq,
        ↓reduceIte, htmppos]
      rfl
    · have hpacked : ¬((biasConstOf m + packState s - negPackedList r) &&&
          biasConstOf m = biasConstOf m) :=
        fun hh => happ ((packed_applicable_iff hrlen hs
          (fun j => by have h1 := hsb j; omega) hrbr hP).mp hh)
      have hbeq : ¬(((biasConstOf m + packState s - negPackedList r) &&&
          biasConstOf m) == biasConstOf m) = true := by
        simpa using hpacked
      have happlist : ¬applList s r = true :=
        fun hh => happ ((applList_getD_iff s r hs hrlen).mp hh)
      simp only [stepPacked, stepIdxList, List.map_cons, happlist, hbeq,
        ↓reduceIte, Bool.false_eq_true, if_false, ihr]

lemma and_65535_eq_mod (x : ℕ) : x &&& 65535 = x % 65536 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, show (65536 : ℕ) = 2 ^ 16 from by norm_num,
    Nat.testBit_mod_two_pow]
  by_cases hi : i < 16
  · simp [hi, testBit_65535 hi]
  · have h1 : (65535 : ℕ).testBit i = false := by
      apply Nat.testBit_eq_false_of_lt
      have h2 : 2 ^ 16 ≤ 2 ^ i :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      norm_num at h2 ⊢
      omega
    simp [h1, hi]

lemma stepPacked_eq_none_iff {m P : ℕ} {rows : List (List ℤ)}
    (hrowslen : ∀ r ∈ rows, r.length = m) {s : List ℕ} (hs : s.length = m)
    (hsb : ∀ j : Fin m, s.getD j.val 0 < 32768)
    (hrb : ∀ r ∈ rows, ∀ j : Fin m, (r.getD j.val 0).natAbs ≤ P)
    (hP : P ≤ 32768) :
    ∀ acc : ℕ,
      stepPacked (biasConstOf m)
          (rows.map fun r => (posPackedList r, negPackedList r))
          (biasConstOf m + packState s) acc = none ↔
        stepIdxList rows s acc = none := by
  induction rows with
  | nil =>
    intro acc
    simp [stepPacked, stepIdxList]
  | cons r rest ih =>
    intro acc
    have hrlen : r.length = m := hrowslen r (by simp)
    have hlenrest : ∀ r' ∈ rest, r'.length = m :=
      fun r' hr' => hrowslen r' (List.mem_cons_of_mem r hr')
    have hrbr : ∀ j : Fin m, (r.getD j.val 0).natAbs ≤ P := hrb r (by simp)
    have ihr := ih hlenrest (fun r' hr' => hrb r' (List.mem_cons_of_mem r hr'))
    by_cases happ : applList s r = true
    · have happF : ∀ j : Fin m, 0 ≤ (s.getD j.val 0 : ℤ) + r.getD j.val 0 :=
        (applList_getD_iff s r hs hrlen).mp happ
      have hpacked := (packed_applicable_iff hrlen hs hsb hrbr hP).mpr happF
      have hbeq : ((biasConstOf m + packState s - negPackedList r) &&&
          biasConstOf m) == biasConstOf m := by
        simp [hpacked]
      simp only [stepPacked, stepIdxList, List.map_cons, happ, hbeq,
        ↓reduceIte]
      constructor <;> intro h <;> simp at h
    · have hpacked : ¬((biasConstOf m + packState s - negPackedList r) &&&
          biasConstOf m = biasConstOf m) := by
        intro hh
        apply happ
        exact (applList_getD_iff s r hs hrlen).mpr
          ((packed_applicable_iff hrlen hs hsb hrbr hP).mp hh)
      have hbeq : ¬(((biasConstOf m + packState s - negPackedList r) &&&
          biasConstOf m) == biasConstOf m) = true := by
        simpa using hpacked
      simp only [stepPacked, stepIdxList, List.map_cons, happ, hbeq,
        ↓reduceIte]
      exact ihr (acc + 1)

lemma packState_inj {m : ℕ} {a b : List ℕ} (ha : a.length = m)
    (hb : b.length = m) (habound : ∀ j : Fin m, a.getD j.val 0 < 65536)
    (hbbound : ∀ j : Fin m, b.getD j.val 0 < 65536)
    (h : packState a = packState b) : a = b := by
  apply List.ext_getElem
  · rw [ha, hb]
  · intro j hj1 hj2
    have hja : (a.zipIdx).foldl (fun acc je => acc + (je.1 <<< (16 * je.2))) 0 =
        (b.zipIdx).foldl (fun acc je => acc + (je.1 <<< (16 * je.2))) 0 := h
    have hfa : ((packState a) >>> (16 * j)) % 65536 =
        a.getD j 0 := by
      rw [packState_eq_sum_range, ha]
      exact sum_range_pow16_field _ (fun i hi => habound ⟨i, hi⟩)
        (by rwa [ha] at hj1)
    have hfb : ((packState b) >>> (16 * j)) % 65536 =
        b.getD j 0 := by
      rw [packState_eq_sum_range, hb]
      exact sum_range_pow16_field _ (fun i hi => hbbound ⟨i, hi⟩)
        (by rwa [hb] at hj2)
    have hget : a.getD j 0 = b.getD j 0 := by
      rw [← hfa, ← hfb, h]
    have e1 : a[j]'hj1 = a.getD j 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj1]
      simp
    have e2 : b[j]'hj2 = b.getD j 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj2]
      simp
    rw [e1, e2, hget]

lemma decodePacked_packState {m : ℕ} {s : List ℕ} (hs : s.length = m)
    (hb : ∀ j : Fin m, s.getD j.val 0 < 32768) :
    decodePacked m (biasConstOf m + packState s) = s := by
  unfold decodePacked
  apply List.ext_getElem
  · simp [hs]
  · intro j hj1 hj2
    have hjm : j < m := by
      have := hj2
      rwa [hs] at this
    simp only [List.getElem_map, List.getElem_range]
    have hbiased : biasConstOf m + packState s =
        ((List.range m).map fun i => (32768 + s.getD i 0) * 2 ^ (16 * i)).sum :=
      biasedPack_eq_sum hs
    have hfield : ((biasConstOf m + packState s) >>> (16 * j)) % 65536 =
        32768 + s.getD j 0 := by
      rw [hbiased]
      exact sum_range_pow16_field _ (fun i hi => by
        have hb' : s.getD i 0 < 32768 := hb ⟨i, hi⟩
        omega) hjm
    have e1 : s[j]'hj2 = s.getD j 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj2]
      simp
    rw [e1, and_65535_eq_mod, hfield]
    omega

lemma findAffineAuxPacked_eq {m : ℕ} {rows : List (List ℤ)}
    {prefRev : List CanRow}
    (hpref : prefRev.reverse.map CanRow.row = rows)
    {s : List ℕ} (hs : s.length = m)
    (hb : ∀ j : Fin m, s.getD j.val 0 < 32768) :
    ∀ (seq : List ℕ) (L n : ℕ),
      findAffineAuxPacked prefRev (biasConstOf m) m
          (biasConstOf m + packState s) seq L n =
        findAffineAuxList rows s seq L n := by
  intro seq L n
  induction n generalizing L with
  | zero => simp [findAffineAuxPacked, findAffineAuxList]
  | succ n ih =>
    by_cases heq : eqBlocks seq (seq.drop L) L = true
    · simp only [findAffineAuxPacked, findAffineAuxList, heq, ↓reduceIte]
      by_cases hcert : affineCertOKList rows s ((seq.take L).reverse) = true
      · rw [hpref, decodePacked_packState hs hb]
        simp only [hcert, ↓reduceIte]
      · rw [hpref, decodePacked_packState hs hb]
        simp only [hcert, ↓reduceIte, Bool.false_eq_true, if_false]
        exact ih (L + 1)
    · simp only [findAffineAuxPacked, findAffineAuxList, heq, ↓reduceIte,
        Bool.false_eq_true, if_false]
      exact ih (L + 1)

lemma exists_applyList_of_stepIdxList_some {rows : List (List ℤ)}
    {s : List ℕ} :
    ∀ {acc i : ℕ} {s' : List ℕ}, stepIdxList rows s acc = some (i, s') →
      ∃ r ∈ rows, s' = applyList s r := by
  induction rows with
  | nil =>
    intro acc i s' h
    simp [stepIdxList] at h
  | cons r rest ih =>
    intro acc i s' h
    by_cases happ : applList s r = true
    · simp only [stepIdxList, happ, ↓reduceIte] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨r, by simp, h.2.symm⟩
    · simp only [stepIdxList, happ, ↓reduceIte] at h
      obtain ⟨r', hr', hs'⟩ := ih h
      exact ⟨r', List.mem_cons_of_mem r hr', hs'⟩

lemma runSearchPacked_eq_runSearchList {m P : ℕ} {rows : List (List ℤ)}
    (hrowslen : ∀ r ∈ rows, r.length = m)
    (hrb : ∀ r ∈ rows, ∀ j : Fin m, (r.getD j.val 0).natAbs ≤ P) (hP : P ≤ 32768)
    {prefRev : List CanRow}
    (hpref : prefRev.reverse.map CanRow.row = rows) :
    ∀ (fuel : ℕ) (s : List ℕ), s.length = m →
      (∀ j : Fin m, s.getD j.val 0 + fuel * P < 32768) →
      ∀ (histP : List ℕ) (histL : List (List ℕ)),
        histP = histL.map (fun t => biasConstOf m + packState t) →
        (∀ t ∈ histL, t.length = m) →
        (∀ t ∈ histL, ∀ j : Fin m, t.getD j.val 0 < 32768) →
        ∀ (steps : ℕ) (seq : List ℕ),
          runSearchPacked (rows.map fun r => (posPackedList r, negPackedList r))
              prefRev (biasConstOf m) m fuel (biasConstOf m + packState s)
              histP steps seq =
            runSearchList rows fuel s histL steps seq := by
  intro fuel
  induction fuel with
  | zero =>
    intro s hs hsb histP histL hhist hhistlen hhistb steps seq
    have hsb' : ∀ j : Fin m, s.getD j.val 0 < 32768 := by
      intro j
      have := hsb j
      simpa using this
    have hiff := stepPacked_eq_none_iff hrowslen hs hsb' hrb hP 0
    by_cases hstep : stepIdxList rows s 0 = none
    · have hpnone : stepPacked (biasConstOf m)
          (rows.map fun r => (posPackedList r, negPackedList r))
          (biasConstOf m + packState s) 0 = none := hiff.mpr hstep
      simp only [runSearchPacked, runSearchList, hpnone, hstep, ↓reduceIte]
    · have hpnone : ¬stepPacked (biasConstOf m)
          (rows.map fun r => (posPackedList r, negPackedList r))
          (biasConstOf m + packState s) 0 = none :=
        fun hh => hstep (hiff.mp hh)
      simp only [runSearchPacked, runSearchList, hpnone, hstep, ↓reduceIte]
  | succ fuel ih =>
    intro s hs hsb histP histL hhist hhistlen hhistb steps seq
    have hsbP : ∀ j : Fin m, s.getD j.val 0 + P < 32768 := by
      intro j
      have h1 := hsb j
      have hmul : P ≤ (fuel + 1) * P := by
        cases fuel with
        | zero => simp
        | succ f =>
          have h1 : (f + 1 + 1) * P = (f + 1) * P + P := by ring
          omega
      omega
    have hsb' : ∀ j : Fin m, s.getD j.val 0 < 32768 := by
      intro j
      have := hsb j
      omega
    have hmulP : P ≤ (fuel + 1) * P := by
      cases fuel with
      | zero => simp
      | succ f =>
        have h1 : (f + 1 + 1) * P = (f + 1) * P + P := by ring
        omega
    by_cases hstep : stepIdxList rows s 0 = none
    · have hpnone : stepPacked (biasConstOf m)
          (rows.map fun r => (posPackedList r, negPackedList r))
          (biasConstOf m + packState s) 0 = none :=
        (stepPacked_eq_none_iff hrowslen hs hsb' hrb hP 0).mpr hstep
      simp only [runSearchPacked, runSearchList, hpnone, hstep, ↓reduceIte]
    · obtain ⟨⟨i, s'⟩, hstep⟩ := Option.ne_none_iff_exists.mp hstep
      have hcorr := stepPacked_correct rows hrowslen s hs hsbP hrb hP 0
      have hstepP : stepPacked (biasConstOf m)
            (rows.map fun r => (posPackedList r, negPackedList r))
            (biasConstOf m + packState s) 0 =
          some (i, biasConstOf m + packState s') := by
        rw [hcorr, ← hstep]
        rfl
      obtain ⟨r', hr'mem, rfl⟩ := exists_applyList_of_stepIdxList_some hstep.symm
      have hs'len : (applyList s r').length = m := by
        have h1 := applyList_length (m := m) s r' (by
          rw [hrowslen r' hr'mem, hs])
        rwa [hs] at h1
      have hsbs' : ∀ j : Fin m,
          (applyList s r').getD j.val 0 < 32768 := by
        intro j
        have hget := applyList_getD s r' hs (hrowslen r' hr'mem) j
        have hbj := hsb j
        have hbjr := hrb r' hr'mem j
        rw [hget]
        have hle : (((s.getD j.val 0 : ℕ) : ℤ) + r'.getD j.val 0).toNat ≤
            s.getD j.val 0 + P := by
          have h1 : (((s.getD j.val 0 : ℕ) : ℤ) + r'.getD j.val 0) ≤
              (((s.getD j.val 0 + P : ℕ)) : ℤ) := by
            push_cast
            have h2 : (r'.getD j.val 0) ≤ ((r'.getD j.val 0).natAbs : ℤ) := by
              exact_mod_cast Int.le_natAbs
            omega
          have h2 := Int.toNat_le_toNat h1
          rw [Int.toNat_natCast] at h2
          exact h2
        omega
      have hsbnew : ∀ j : Fin m,
          (applyList s r').getD j.val 0 + fuel * P < 32768 := by
        intro j
        have hget := applyList_getD s r' hs (hrowslen r' hr'mem) j
        have hbj := hsb j
        have hbjr := hrb r' hr'mem j
        rw [hget]
        have hle : (((s.getD j.val 0 : ℕ) : ℤ) + r'.getD j.val 0).toNat ≤
            s.getD j.val 0 + P := by
          have h1 : (((s.getD j.val 0 : ℕ) : ℤ) + r'.getD j.val 0) ≤
              (((s.getD j.val 0 + P : ℕ)) : ℤ) := by
            push_cast
            have h2 : (r'.getD j.val 0) ≤ ((r'.getD j.val 0).natAbs : ℤ) := by
              exact_mod_cast Int.le_natAbs
            omega
          have h2 := Int.toNat_le_toNat h1
          rw [Int.toNat_natCast] at h2
          exact h2
        have hmul : (fuel + 1) * P = fuel * P + P := by ring
        omega
      simp only [runSearchPacked, runSearchList, hstepP, ← hstep]
      by_cases hmem : applyList s r' ∈ histL
      · have hmemP : biasConstOf m + packState (applyList s r') ∈ histP := by
          rw [hhist]
          exact List.mem_map.mpr ⟨applyList s r', hmem, rfl⟩
        simp only [hmem, hmemP, ↓reduceIte]
      · have hmemP : biasConstOf m + packState (applyList s r') ∉ histP := by
          intro hh
          rw [hhist, List.mem_map] at hh
          obtain ⟨t, htmem, ht⟩ := hh
          have ht_eq : t = applyList s r' := by
            apply packState_inj (hhistlen t htmem) hs'len
            · intro j
              have := hhistb t htmem j
              omega
            · intro j
              have := hsbs' j
              omega
            · exact Nat.add_left_cancel ht
          exact hmem (ht_eq ▸ htmem)
        have hhistlen2 : ∀ t ∈ applyList s r' :: histL, t.length = m := by
          intro t ht
          rcases List.mem_cons.mp ht with rfl | ht
          · exact hs'len
          · exact hhistlen t ht
        have hhistb2 : ∀ t ∈ applyList s r' :: histL,
            ∀ j : Fin m, t.getD j.val 0 < 32768 := by
          intro t ht j
          rcases List.mem_cons.mp ht with rfl | ht
          · exact hsbs' j
          · exact hhistb t ht j
        by_cases hgate : (steps + 1) % 8 = 0
        · have hfind : findAffineAuxPacked prefRev (biasConstOf m) m
                (biasConstOf m + packState (applyList s r')) (i :: seq) 1 24 =
              findAffineList rows (applyList s r') (i :: seq) := by
            unfold findAffineList
            exact findAffineAuxPacked_eq hpref hs'len hsbs'
              (i :: seq) 1 24
          by_cases haff : findAffineList rows (applyList s r') (i :: seq) = none
          · simp only [hmem, hmemP, ↓reduceIte, hgate, hfind]
            rw [haff]
            have hhist2 : (biasConstOf m + packState (applyList s r')) ::
                histP =
                (applyList s r' :: histL).map
                  (fun t => biasConstOf m + packState t) := by
              simp [hhist]
            rw [hhist2]
            exact ih (applyList s r') hs'len hsbnew _ _ rfl hhistlen2
              hhistb2 (steps + 1) (i :: seq)
          · obtain ⟨B, hB⟩ := Option.ne_none_iff_exists.mp haff
            simp only [hmem, hmemP, ↓reduceIte, hgate, hfind]
            rw [← hB]
        · simp only [hmem, hmemP, ↓reduceIte, hgate]
          have hhist2 : (biasConstOf m + packState (applyList s r')) ::
              histP =
              (applyList s r' :: histL).map
                (fun t => biasConstOf m + packState t) := by
            simp [hhist]
          rw [hhist2]
          exact ih (applyList s r') hs'len hsbnew _ _ rfl hhistlen2
            hhistb2 (steps + 1) (i :: seq)

lemma packState_ofFn_matInit {c : ℕ} :
    packState (List.ofFn (matInit c)) = 1 := by
  rw [packState_eq_sum_range]
  have hterm : ∀ i ∈ List.range (c + 1),
      (List.ofFn (matInit c)).getD i 0 * 2 ^ (16 * i) = if i = 0 then 1 else 0 := by
    intro i hi
    have hi' : i < c + 1 := List.mem_range.mp hi
    by_cases hi0 : i = 0
    · subst hi0
      simp [getD_ofFn, matInit]
    · have hne : (⟨i, hi'⟩ : Fin (c + 1)) ≠ 0 := by
        intro hbad
        apply hi0
        have := congrArg Fin.val hbad
        simpa using this
      have hgetD : (List.ofFn (matInit c)).getD i 0 =
          matInit c ⟨i, hi'⟩ := getD_ofFn (matInit c) ⟨i, hi'⟩ 0
      rw [hgetD]
      simp [matInit, hne, hi0]
  have hsum1 : ∀ n : ℕ,
      ((List.range (n + 1)).map fun i => if i = 0 then (1 : ℕ) else 0).sum = 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ]
      simp [List.map_append, List.sum_append, ih]
  rw [List.length_ofFn, List.map_congr_left hterm]
  exact hsum1 c

lemma decidePackedNoDen1_eq {c P : ℕ} {mat : List (Fin (c + 1) → ℤ)}
    {fuel : ℕ} (hmat : mat ≠ []) (hP : P ≤ 32768)
    (hfuel : 1 + fuel * P < 32768)
    (hent : ∀ r ∈ mat, ∀ j : Fin (c + 1), (r j).natAbs ≤ P) :
    decidePackedNoDen1 fuel (mat.map List.ofFn) =
      decideListNoDen1 fuel (mat.map List.ofFn) := by
  cases mat with
  | nil => exact absurd rfl hmat
  | cons r0 rest0 =>
    have hm : (((r0 :: rest0).map List.ofFn).head?.map List.length).getD 0 =
        c + 1 := by
      simp
    have hpref : ((((r0 :: rest0).map List.ofFn).map
          (fun r => ⟨r, 0, false, posPackedList r, negPackedList r,
            posMaskList r, negMaskList r, x2List r⟩)).reverse).reverse.map
          CanRow.row =
        (r0 :: rest0).map List.ofFn := by
      simp
    have hinitlen : (initList ((r0 :: rest0).map List.ofFn)).length = c + 1 := by
      rw [initList_ofFn (by simp)]
      exact List.length_ofFn
    have hstate : biasConstOf (c + 1) +
          packState (initList ((r0 :: rest0).map List.ofFn)) =
        biasConstOf (c + 1) + 1 := by
      rw [initList_ofFn (by simp), packState_ofFn_matInit]
    have hsb0 : ∀ j : Fin (c + 1),
        (initList ((r0 :: rest0).map List.ofFn)).getD j.val 0 +
          fuel * P < 32768 := by
      intro j
      have hget : (List.ofFn (matInit c)).getD j.val 0 = matInit c j :=
        getD_ofFn (matInit c) j 0
      rw [initList_ofFn (by simp), hget]
      have hle : matInit c j ≤ 1 := by
        unfold matInit
        split <;> omega
      omega
    have hrowslen : ∀ r ∈ (r0 :: rest0).map List.ofFn, r.length = c + 1 := by
      intro r hr
      obtain ⟨rF, _, rfl⟩ := List.mem_map.mp hr
      exact List.length_ofFn
    have hrb : ∀ r ∈ (r0 :: rest0).map List.ofFn,
        ∀ j : Fin (c + 1), (r.getD j.val 0).natAbs ≤ P := by
      intro r hr j
      obtain ⟨rF, hrF, rfl⟩ := List.mem_map.mp hr
      rw [getD_ofFn]
      exact hent rF hrF j
    unfold decidePackedNoDen1 decideListNoDen1
    simp only [hm]
    rw [← hstate]
    apply runSearchPacked_eq_runSearchList hrowslen hrb hP hpref
    · exact hinitlen
    · exact hsb0
    · rfl
    · intro t ht
      simp only [List.mem_singleton] at ht
      rw [ht]
      exact hinitlen
    · intro t ht j
      simp only [List.mem_singleton] at ht
      have hget : (List.ofFn (matInit c)).getD j.val 0 = matInit c j :=
        getD_ofFn (matInit c) j 0
      rw [ht, initList_ofFn (by simp), hget]
      unfold matInit
      split <;> omega

lemma halt_of_decidePackedNoDen1 {c P : ℕ} {mat : List (Fin (c + 1) → ℤ)}
    {fuel n : ℕ} (hP : P ≤ 32768) (hfuel : 1 + fuel * P < 32768)
    (hent : ∀ r ∈ mat, ∀ j : Fin (c + 1), (r j).natAbs ≤ P)
    (h : decidePackedNoDen1 fuel (mat.map List.ofFn) = .halt n) :
    HaltsInMat mat n := by
  cases mat with
  | nil =>
    have hn : n = 0 := by
      cases fuel <;> simp [decidePackedNoDen1, runSearchPacked, stepPacked] at h <;>
        omega
    subst hn
    exact ⟨matInit c, rfl, by simp [matStep]⟩
  | cons r0 rest0 =>
    have heq := decidePackedNoDen1_eq (mat := r0 :: rest0) (fuel := fuel)
      (P := P) (by simp) hP hfuel hent
    rw [heq] at h
    exact halt_of_decideListNoDen1 h

lemma loop_of_decidePackedNoDen1 {c P : ℕ} {mat : List (Fin (c + 1) → ℤ)}
    {fuel : ℕ} (hP : P ≤ 32768) (hfuel : 1 + fuel * P < 32768)
    (hent : ∀ r ∈ mat, ∀ j : Fin (c + 1), (r j).natAbs ≤ P)
    (h : decidePackedNoDen1 fuel (mat.map List.ofFn) = .loop) :
    ¬∃ k, HaltsInMat mat k := by
  cases mat with
  | nil =>
    cases fuel <;> simp [decidePackedNoDen1, runSearchPacked, stepPacked] at h
  | cons r0 rest0 =>
    have heq := decidePackedNoDen1_eq (mat := r0 :: rest0) (fuel := fuel)
      (P := P) (by simp) hP hfuel hent
    rw [heq] at h
    exact loop_of_decideListNoDen1 h

lemma foldl_zipIdx_max_ge_init {θ : ℕ} :
    ∀ (l : List ℤ) (k init : ℕ),
      init ≤ ((l.zipIdx k).foldl
        (fun acc je => if θ ≤ je.2 ∧ je.1 ≠ 0 then max acc (je.2 + 1)
          else acc) init) := by
  intro l
  induction l with
  | nil =>
    intro k init
    simp
  | cons a l ih =>
    intro k init
    rw [List.zipIdx_cons]
    simp only [List.foldl_cons]
    have h1 : init ≤ (if θ ≤ k ∧ a ≠ 0 then max init (k + 1) else init) := by
      split
      · exact le_max_left _ _
      · exact le_refl _
    have h2 := ih (k + 1) (if θ ≤ k ∧ a ≠ 0 then max init (k + 1) else init)
    omega

lemma foldl_zipIdx_max_ge_entry {θ : ℕ} :
    ∀ (l : List ℤ) (k init : ℕ) (i : ℕ), i < l.length → θ ≤ k + i →
      l.getD i 0 ≠ 0 →
      k + i + 1 ≤ ((l.zipIdx k).foldl
        (fun acc je => if θ ≤ je.2 ∧ je.1 ≠ 0 then max acc (je.2 + 1)
          else acc) init) := by
  intro l
  induction l with
  | nil =>
    intro k init i hi
    simp at hi
  | cons a l ih =>
    intro k init i hi hθ hne
    rw [List.zipIdx_cons]
    simp only [List.foldl_cons]
    cases i with
    | zero =>
      simp only [List.length_cons] at hi
      have hstep : (if θ ≤ k ∧ a ≠ 0 then max init (k + 1) else init) ≥
          k + 1 := by
        by_cases hcond : θ ≤ k ∧ a ≠ 0
        · rw [if_pos hcond]
          exact le_max_right _ _
        · exfalso
          simp only [List.getD_cons_zero] at hne
          exact hcond ⟨by omega, hne⟩
      have hmono := foldl_zipIdx_max_ge_init (θ := θ) l (k + 1)
        (if θ ≤ k ∧ a ≠ 0 then max init (k + 1) else init)
      omega
    | succ i =>
      have hlen : i < l.length := by
        simp only [List.length_cons] at hi
        omega
      have h0 : l.getD i 0 ≠ 0 := by
        have := hne
        rwa [List.getD_cons_succ] at this
      have hθ' : θ ≤ k + 1 + i := by omega
      have := ih (k + 1) (if θ ≤ k ∧ a ≠ 0 then max init (k + 1) else init)
        i hlen hθ' h0
      omega

lemma nextNxtList_le_iff {θ t : ℕ} :
    ∀ (l : List ℤ) (k init : ℕ),
      (((l.zipIdx k).foldl
          (fun acc je => if θ ≤ je.2 ∧ je.1 ≠ 0 then max acc (je.2 + 1)
            else acc) init) ≤ t) ↔
        init ≤ t ∧ ∀ i, i < l.length → t ≤ k + i → θ ≤ k + i →
          l.getD i 0 = 0 := by
  intro l
  induction l with
  | nil =>
    intro k init
    simp
  | cons a l ih =>
    intro k init
    rw [List.zipIdx_cons]
    simp only [List.foldl_cons, List.length_cons]
    rw [ih]
    constructor
    · rintro ⟨hmax, hrest⟩
      refine ⟨le_trans ?_ hmax, ?_⟩
      · by_cases hcond : θ ≤ k ∧ a ≠ 0
        · rw [if_pos hcond]
          exact le_max_left _ _
        · rw [if_neg hcond]
      · intro i hi ht hθ
        cases i with
        | zero =>
          simp only [List.getD_cons_zero]
          by_contra hne
          have hle : k + 1 ≤ max init (k + 1) := le_max_right _ _
          have hle2 : max init (k + 1) ≤ t := by
            have hmax' := hmax
            rw [if_pos ⟨hθ, hne⟩] at hmax'
            exact hmax'
          omega
        | succ i =>
          have hi' : i < l.length := by omega
          have := hrest i hi' (by omega) (by omega)
          rwa [List.getD_cons_succ]
    · rintro ⟨hinit, hall⟩
      have hstep : (if θ ≤ k ∧ a ≠ 0 then max init (k + 1) else init) ≤ t := by
        by_cases hcond : θ ≤ k ∧ a ≠ 0
        · rw [if_pos hcond]
          apply max_le_iff.mpr
          refine ⟨hinit, ?_⟩
          by_contra hgt
          push Not at hgt
          have h0 := hall 0 (by simp) (by omega) hcond.1
          simp only [List.getD_cons_zero] at h0
          exact hcond.2 h0
        · rw [if_neg hcond]
          exact hinit
      refine ⟨hstep, ?_⟩
      intro i hi ht hθ
      have := hall (i + 1) (by simp; omega) (by omega) (by omega)
      rwa [List.getD_cons_succ] at this

lemma nextNxtList_ofFn {c : ℕ} (nxt : ℕ) (hnxt : 1 ≤ nxt)
    (r : Fin (c + 1) → ℤ) :
    nextNxtList nxt (List.ofFn r) = nextNxt nxt r := by
  unfold nextNxtList nextNxt
  apply le_antisymm
  · rw [nextNxtList_le_iff]
    refine ⟨le_max_left _ _, ?_⟩
    intro i hi ht hθ
    have hi' : i < c + 1 := by
      rwa [List.length_ofFn] at hi
    have hspec : r ⟨i, hi'⟩ = 0 := by
      apply nextNxt_spec
      show max nxt (Nat.findGreatest
          (fun j => nxt ≤ j ∧ eOfRow r j ≠ 0) (c + 1 - 1) + 1) ≤ i
      omega
    have hget : (List.ofFn r).getD i 0 = r ⟨i, hi'⟩ :=
      getD_ofFn r ⟨i, hi'⟩ 0
    rw [hget, hspec]
  · apply max_le_iff.mpr
    constructor
    · exact foldl_zipIdx_max_ge_init (List.ofFn r) 0 nxt
    · have hfg : ∀ j : Fin (c + 1), nxt ≤ j.val →
          (List.ofFn r).getD j.val 0 ≠ 0 → j.val + 1 ≤
            (List.ofFn r).zipIdx.foldl
              (fun acc je => if nxt ≤ je.2 ∧ je.1 ≠ 0 then
                max acc (je.2 + 1) else acc) nxt := by
        intro j hj0 hjne
        have hle := foldl_zipIdx_max_ge_entry (θ := nxt) (List.ofFn r) 0 nxt
          j.val (by simp [j.isLt]) (by omega) hjne
        omega
      by_cases hex : ∃ j : Fin (c + 1), nxt ≤ j.val ∧ r j ≠ 0
      · obtain ⟨j0, hj0ge, hj0ne⟩ := hex
        have hfgP := Nat.findGreatest_spec (P :=
          fun j => nxt ≤ j ∧ eOfRow r j ≠ 0) (n := c + 1 - 1)
          (by have := j0.isLt; omega)
          ⟨hj0ge, by simp [eOfRow, j0.isLt, hj0ne]⟩
        obtain ⟨hfgge, hfgne⟩ := hfgP
        have hfglt : Nat.findGreatest
            (fun j => nxt ≤ j ∧ eOfRow r j ≠ 0) (c + 1 - 1) < c + 1 := by
          have h1 := Nat.findGreatest_le (c + 1 - 1)
            (P := fun j => nxt ≤ j ∧ eOfRow r j ≠ 0)
          omega
        have hjeq : r ⟨Nat.findGreatest
            (fun j => nxt ≤ j ∧ eOfRow r j ≠ 0) (c + 1 - 1), hfglt⟩ ≠ 0 := by
          have h2 := hfgne
          rw [eOfRow_of_lt _ _ hfglt] at h2
          exact h2
        have hjne' : (List.ofFn r).getD
            ((⟨Nat.findGreatest
              (fun j => nxt ≤ j ∧ eOfRow r j ≠ 0) (c + 1 - 1), hfglt⟩ :
              Fin (c + 1))).val
              0 ≠ 0 := by
          rw [getD_ofFn r ⟨Nat.findGreatest
            (fun j => nxt ≤ j ∧ eOfRow r j ≠ 0) (c + 1 - 1), hfglt⟩ 0]
          exact hjeq
        have hle := hfg ⟨Nat.findGreatest
            (fun j => nxt ≤ j ∧ eOfRow r j ≠ 0) (c + 1 - 1), hfglt⟩
          hfgge hjne'
        have heq : (⟨Nat.findGreatest
            (fun j => nxt ≤ j ∧ eOfRow r j ≠ 0) (c + 1 - 1),
            hfglt⟩ : Fin (c + 1)).val =
            Nat.findGreatest
              (fun j => nxt ≤ j ∧ eOfRow r j ≠ 0) (c + 1 - 1) := rfl
        omega
      · have hfg0 : Nat.findGreatest
            (fun j => nxt ≤ j ∧ eOfRow r j ≠ 0) (c + 1 - 1) = 0 := by
          rw [Nat.findGreatest_eq_zero_iff]
          intro j _ hjle
          by_contra hc
          apply hex
          have hjlt : j < c + 1 := by omega
          exact ⟨⟨j, hjlt⟩, hc.1, by
            have h2 := hc.2
            rwa [eOfRow_of_lt _ _ hjlt] at h2⟩
        rw [hfg0]
        simp only [Nat.zero_add]
        exact le_trans hnxt (foldl_zipIdx_max_ge_init (θ := nxt)
          (List.ofFn r) 0 nxt)

/-- Expected next new slot after processing `j` slots of `row`. -/
def expectedAt (row : List ℤ) (nxt : ℕ) : ℕ → ℕ
  | 0 => nxt
  | j + 1 =>
      let e := expectedAt row nxt j
      if nxt ≤ j ∧ row.getD j 0 ≠ 0 then max e (j + 1) else e

/-- Phase after processing `j` slots: `2` if the expected slot was
passed with `0`, `1` if a negative new slot was seen, else `0`. -/
def phaseAt (row : List ℤ) (nxt : Nat) (m : ℕ) (j : ℕ) : ℕ :=
  if expectedAt row nxt j < j then 2
  else if (List.finRange m).any (fun t =>
      decide (nxt ≤ t.val ∧ t.val < j ∧ t.val < expectedAt row nxt j ∧
        row.getD t.val 0 < 0)) then 1
  else 0

lemma expectedAt_ge (row : List ℤ) (nxt : ℕ) :
    ∀ j : ℕ, nxt ≤ expectedAt row nxt j := by
  intro j
  induction j with
  | zero => simp [expectedAt]
  | succ j ih =>
    unfold expectedAt
    split
    · exact le_trans ih (le_max_left _ _)
    · exact ih

lemma expectedAt_le_max (row : List ℤ) (nxt : ℕ) :
    ∀ j : ℕ, expectedAt row nxt j ≤ max nxt j := by
  intro j
  induction j with
  | zero => simp [expectedAt]
  | succ j ih =>
    unfold expectedAt
    split
    · apply max_le_iff.mpr
      refine ⟨le_trans ih (by
        apply max_le_iff.mpr
        exact ⟨le_max_left _ _, by omega⟩), by omega⟩
    · exact le_trans ih (by
        apply max_le_iff.mpr
        exact ⟨le_max_left _ _, by omega⟩)

lemma take_succ_getD {α : Type*} (l : List α) (j : ℕ) (hj : j < l.length)
    (d : α) :
    l.take (j + 1) = l.take j ++ [l.getD j d] := by
  apply List.ext_getElem
  · simp [hj]
  · intro i hi1 hi2
    by_cases hij : i < j
    · simp [List.getElem_take, List.getElem_append, hij, hj]
    · have heq : i = j := by
        have h1 : i < j + 1 := by
          have := hi1
          simp only [List.length_take] at this
          omega
        omega
      subst heq
      simp [List.getElem_append_right, List.getD_eq_getElem?_getD, hj]

lemma expectedAt_eq_nextNxtList_take (row : List ℤ) (nxt j : ℕ) :
    expectedAt row nxt j =
      ((row.take j).zipIdx).foldl
        (fun acc je => if nxt ≤ je.2 ∧ je.1 ≠ 0 then max acc (je.2 + 1)
          else acc) nxt := by
  induction j with
  | zero => simp [expectedAt]
  | succ j ih =>
    by_cases hj : j < row.length
    · dsimp only [expectedAt]
      rw [ih, take_succ_getD row j hj 0, List.zipIdx_append]
      simp only [List.foldl_append]
      have hsingle : ([row.getD j 0].zipIdx (0 + (row.take j).length)).foldl
          (fun acc je => if nxt ≤ je.2 ∧ je.1 ≠ 0 then max acc (je.2 + 1)
            else acc) ((row.take j).zipIdx.foldl
              (fun acc je => if nxt ≤ je.2 ∧ je.1 ≠ 0 then max acc (je.2 + 1)
                else acc) nxt) =
          (if nxt ≤ (row.take j).length ∧ row.getD j 0 ≠ 0 then
            max (((row.take j).zipIdx).foldl
              (fun acc je => if nxt ≤ je.2 ∧ je.1 ≠ 0 then max acc (je.2 + 1)
                else acc) nxt) ((row.take j).length + 1)
           else ((row.take j).zipIdx).foldl
              (fun acc je => if nxt ≤ je.2 ∧ je.1 ≠ 0 then max acc (je.2 + 1)
                else acc) nxt) := by
        simp [List.zipIdx_cons]
      rw [hsingle]
      have hlen : (row.take j).length = j := by
        simp only [List.length_take, Nat.min_eq_left hj.le]
      rw [hlen]
    · have htake : row.take (j + 1) = row.take j := by
        have h1 : row.length ≤ j := by omega
        rw [List.take_of_length_le (by omega : row.length ≤ j + 1),
          List.take_of_length_le h1]
      dsimp only [expectedAt]
      rw [ih, htake]
      have hnone : row[j]? = none :=
        List.getElem?_eq_none_iff.mpr (by omega : row.length ≤ j)
      simp [hnone]

/-- List-domain form of `canRowProp`: new slots (`≥ nxt`) are
downward-closed contiguous entries and occur positive-before-negative. -/
def canRowPropList (nxt : ℕ) (row : List ℤ) : Prop :=
  (∀ a b : ℕ, nxt ≤ a → a ≤ b → b < row.length →
    row.getD b 0 ≠ 0 → row.getD a 0 ≠ 0) ∧
  (∀ a b : ℕ, nxt ≤ a → a < b → b < row.length →
    row.getD a 0 < 0 → ¬ 0 < row.getD b 0)

lemma canRowPropList_ofFn {m nxt : ℕ} {r : Fin m → ℤ}
    (h : canRowProp nxt r) : canRowPropList nxt (List.ofFn r) := by
  constructor
  · intro a b ha hab hb hbne
    have hb' : b < m := by
      rwa [List.length_ofFn] at hb
    have ha' : a < m := lt_of_le_of_lt hab hb'
    have hbg : (List.ofFn r).getD b 0 = r ⟨b, hb'⟩ := getD_ofFn r ⟨b, hb'⟩ 0
    have hag : (List.ofFn r).getD a 0 = r ⟨a, ha'⟩ := getD_ofFn r ⟨a, ha'⟩ 0
    rw [hbg] at hbne
    rw [hag]
    exact h.1 ⟨a, ha'⟩ ⟨b, hb'⟩ ha hab hbne
  · intro a b ha hab hb haneg
    have hb' : b < m := by
      rwa [List.length_ofFn] at hb
    have ha' : a < m := lt_trans hab hb'
    have hbg : (List.ofFn r).getD b 0 = r ⟨b, hb'⟩ := getD_ofFn r ⟨b, hb'⟩ 0
    have hag : (List.ofFn r).getD a 0 = r ⟨a, ha'⟩ := getD_ofFn r ⟨a, ha'⟩ 0
    rw [hag] at haneg
    rw [hbg]
    exact h.2 ⟨a, ha'⟩ ⟨b, hb'⟩ ha hab haneg

lemma listL1_eq_zero_iff (l : List ℤ) :
    listL1 l = 0 ↔ ∀ e ∈ l, e = 0 := by
  induction l with
  | nil => simp [listL1]
  | cons a l ih =>
    have hcons : listL1 (a :: l) = a.natAbs + listL1 l := rfl
    rw [hcons, Nat.add_eq_zero_iff]
    constructor
    · rintro ⟨h1, h2⟩ e he
      rcases List.mem_cons.mp he with rfl | he
      · exact Int.natAbs_eq_zero.mp h1
      · exact (ih.mp h2) e he
    · intro hall
      refine ⟨?_, ih.mpr (fun e he => hall e (List.mem_cons_of_mem a he))⟩
      have := hall a (by simp)
      rw [this]
      simp

lemma drop_eq_cons_getD {row : List ℤ} {j : ℕ} (hj : j < row.length) :
    row.drop j = row.getD j 0 :: row.drop (j + 1) := by
  rw [List.drop_eq_getElem_cons hj, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hj]
  simp

lemma mem_drop_getD {row : List ℤ} {j : ℕ} {e : ℤ} (he : e ∈ row.drop j) :
    ∃ t, j ≤ t ∧ t < row.length ∧ row.getD t 0 = e := by
  obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.mp he
  have hlen : j + i < row.length := by
    have := hi
    simp only [List.length_drop] at this
    omega
  refine ⟨j + i, by omega, hlen, ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, ← hie,
    List.getElem_drop]
  simp

lemma getD_mem_drop {row : List ℤ} {j t : ℕ} (hjt : j ≤ t)
    (ht : t < row.length) : row.getD t 0 ∈ row.drop j := by
  rw [List.mem_iff_getElem]
  refine ⟨t - j, by simp only [List.length_drop]; omega, ?_⟩
  rw [List.getElem_drop, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem ht]
  simp only [Option.getD_some]
  congr 2
  omega

lemma drop_eq_replicate_of_getD_zero {row : List ℤ} {j r : ℕ}
    (hj : j + (r + 1) = row.length)
    (hzero : ∀ t, j ≤ t → t < row.length → row.getD t 0 = 0) :
    row.drop j = List.replicate (r + 1) 0 := by
  apply List.ext_getElem
  · simp only [List.length_drop, List.length_replicate]
    omega
  · intro i hi1 hi2
    rw [List.getElem_drop, List.getElem_replicate]
    have hidx : j + i < row.length := by
      have := hi1
      simp only [List.length_drop] at this
      omega
    have h := hzero (j + i) (by omega) hidx
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx] at h
    simpa using h

lemma expectedAt_succ (row : List ℤ) (nxt j : ℕ) :
    expectedAt row nxt (j + 1) =
      if nxt ≤ j ∧ row.getD j 0 ≠ 0 then
        max (expectedAt row nxt j) (j + 1)
      else expectedAt row nxt j := by
  dsimp only [expectedAt]

lemma expectedAt_succ_ge (row : List ℤ) (nxt j : ℕ) :
    expectedAt row nxt j ≤ expectedAt row nxt (j + 1) := by
  rw [expectedAt_succ]
  split
  · exact le_max_left _ _
  · exact le_refl _

lemma expectedAt_entry_le {row : List ℤ} {nxt : ℕ} :
    ∀ {j t : ℕ}, t < j → nxt ≤ t → row.getD t 0 ≠ 0 →
      t + 1 ≤ expectedAt row nxt j := by
  intro j
  induction j with
  | zero =>
    intro t ht
    omega
  | succ j ih =>
    intro t ht hnt hne
    by_cases hteq : t = j
    · subst hteq
      rw [expectedAt_succ, if_pos ⟨hnt, hne⟩]
      exact le_max_right _ _
    · have hlt : t < j := by omega
      exact le_trans (ih hlt hnt hne) (expectedAt_succ_ge row nxt j)

/-- Whether a negative new slot was already seen before index `j`. -/
def negBefore (row : List ℤ) (nxt m j : ℕ) : Bool :=
  (List.finRange m).any (fun t =>
    decide (nxt ≤ t.val ∧ t.val < j ∧ t.val < expectedAt row nxt j ∧
      row.getD t.val 0 < 0))

lemma phaseAt_eq (row : List ℤ) (nxt m j : ℕ) :
    phaseAt row nxt m j =
      if expectedAt row nxt j < j then 2
      else if negBefore row nxt m j then 1 else 0 := rfl

lemma phaseAt_eq_two_iff (row : List ℤ) (nxt m j : ℕ) :
    phaseAt row nxt m j = 2 ↔ expectedAt row nxt j < j := by
  cases hb : negBefore row nxt m j <;>
    by_cases h1 : expectedAt row nxt j < j <;>
    simp [phaseAt_eq, h1, hb]

lemma negBefore_true_iff {row : List ℤ} {nxt m j : ℕ} :
    negBefore row nxt m j = true ↔
      ∃ t : Fin m, nxt ≤ t.val ∧ t.val < j ∧
        t.val < expectedAt row nxt j ∧ row.getD t.val 0 < 0 := by
  simp [negBefore, List.any_eq_true]

lemma phaseAt_ne_two_of_ge {row : List ℤ} {nxt m j : ℕ}
    (h : ¬ expectedAt row nxt j < j) : phaseAt row nxt m j ≠ 2 := by
  intro h2
  exact h ((phaseAt_eq_two_iff row nxt m j).mp h2)

lemma mem_intRangeShared_of_natAbs_le {b : ℕ} {e : ℤ}
    (h : e.natAbs ≤ b) : e ∈ intRangeShared b := by
  unfold intRangeShared
  by_cases hb : b < 19
  · rw [if_pos hb]
    have hget : intRangeTable.getD b [] = intRange b := getD_map_range hb []
    rw [hget]
    exact mem_intRange.mpr h
  · rw [if_neg hb]
    exact mem_intRange.mpr h

lemma mem_negExplicit {b : ℕ} {e : ℤ} (he0 : e ≤ 0)
    (habs : e.natAbs ≤ b) :
    e ∈ (List.range (b + 1)).map (fun i => (i : ℤ) - (b : ℤ)) := by
  have h2 : (e.natAbs : ℤ) ≤ (b : ℤ) := by exact_mod_cast habs
  have h3 : -(e.natAbs : ℤ) ≤ e := by omega
  have hcast : (((e + (b : ℤ)).toNat : ℕ) : ℤ) = e + (b : ℤ) :=
    Int.toNat_of_nonneg (by omega)
  have hltz : (((e + (b : ℤ)).toNat : ℕ) : ℤ) < ((b + 1 : ℕ) : ℤ) := by
    rw [hcast]
    push_cast
    omega
  have hmem : (e + (b : ℤ)).toNat ∈ List.range (b + 1) :=
    List.mem_range.mpr (by exact_mod_cast hltz)
  have heq : (((e + (b : ℤ)).toNat : ℕ) : ℤ) - (b : ℤ) = e := by
    rw [hcast]
    ring
  have hbind : (do let a ← List.range (b + 1); pure (a : ℤ)) =
      List.flatMap (fun a : ℕ => [(a : ℤ)]) (List.range (b + 1)) := rfl
  rw [hbind]
  simp only [List.map_eq_flatMap, List.mem_flatMap, List.mem_singleton,
    List.mem_range]
  exact ⟨(((e + (b : ℤ)).toNat : ℕ) : ℤ),
    ⟨(e + (b : ℤ)).toNat, by exact_mod_cast hltz, rfl⟩, heq.symm⟩

lemma mem_negIntRangeShared_of_le {b : ℕ} {e : ℤ} (he0 : e ≤ 0)
    (habs : e.natAbs ≤ b) : e ∈ negIntRangeShared b := by
  unfold negIntRangeShared
  by_cases hb : b < 19
  · rw [if_pos hb]
    have hget : negIntRangeTable.getD b [] =
        (List.range (b + 1)).map (fun i => (i : ℤ) - (b : ℤ)) :=
      getD_map_range hb []
    rw [hget]
    exact mem_negExplicit he0 habs
  · rw [if_neg hb]
    exact mem_negExplicit he0 habs

lemma nextExpPhase_eq_of_canRowPropList {m nxt j : ℕ} {row : List ℤ}
    (hlen : row.length = m) (hcan : canRowPropList nxt row)
    (hj : j < row.length) :
    nextExpPhase j (expectedAt row nxt j) (phaseAt row nxt m j)
        (row.getD j 0) =
      some (expectedAt row nxt (j + 1), phaseAt row nxt m (j + 1)) := by
  have hexp_ge := expectedAt_ge row nxt j
  rcases lt_trichotomy j (expectedAt row nxt j) with hjexp | hjeq | hexplt
  · -- j < expected: expected and phase unchanged
    have hexp'eq : expectedAt row nxt (j + 1) = expectedAt row nxt j := by
      rw [expectedAt_succ]
      by_cases hc : nxt ≤ j ∧ row.getD j 0 ≠ 0
      · rw [if_pos hc]
        exact max_eq_left (by omega)
      · rw [if_neg hc]
    have hnxtj : j < nxt := by
      have hle := expectedAt_le_max row nxt j
      omega
    have hneg : negBefore row nxt m (j + 1) = negBefore row nxt m j := by
      apply Bool.eq_iff_iff.mpr
      rw [negBefore_true_iff, negBefore_true_iff]
      constructor
      · rintro ⟨t, ht1, ht2, ht3, ht4⟩
        rw [hexp'eq] at ht3
        refine ⟨t, ht1, by omega, ht3, ht4⟩
      · rintro ⟨t, ht1, ht2, ht3, ht4⟩
        refine ⟨t, ht1, by omega, by rwa [hexp'eq], ht4⟩
    have hph' : phaseAt row nxt m (j + 1) = phaseAt row nxt m j := by
      rw [phaseAt_eq, phaseAt_eq, hexp'eq, hneg]
      rw [if_neg (by omega : ¬ expectedAt row nxt j < j + 1),
        if_neg (by omega : ¬ expectedAt row nxt j < j)]
    rw [hexp'eq, hph']
    unfold nextExpPhase
    rw [if_pos hjexp]
  · -- j = expected
    have hnxtj : nxt ≤ j := by omega
    have hexp1 : expectedAt row nxt j + 1 = j + 1 := by omega
    by_cases he0 : row.getD j 0 = 0
    · have hexp'eq : expectedAt row nxt (j + 1) = expectedAt row nxt j := by
        rw [expectedAt_succ]
        rw [if_neg (by rintro ⟨-, h2⟩; exact h2 he0)]
      have hph'2 : phaseAt row nxt m (j + 1) = 2 := by
        rw [phaseAt_eq_two_iff, hexp'eq]
        omega
      rw [hexp'eq, hph'2]
      unfold nextExpPhase
      rw [if_neg (by omega : ¬ j < expectedAt row nxt j), if_pos hjeq,
        if_pos he0]
    · by_cases hepos : 0 < row.getD j 0
      · -- positive at expected slot: phase 0 -> 0
        have hexp'eq : expectedAt row nxt (j + 1) = j + 1 := by
          rw [expectedAt_succ, if_pos ⟨hnxtj, he0⟩]
          exact max_eq_right (by omega)
        have hnegf : negBefore row nxt m j ≠ true := by
          intro ht
          obtain ⟨t, ht1, ht2, -, ht4⟩ := negBefore_true_iff.mp ht
          exact hcan.2 t.val j ht1 ht2 hj ht4 hepos
        have hph0 : phaseAt row nxt m j = 0 := by
          rw [phaseAt_eq, if_neg (by omega : ¬ expectedAt row nxt j < j),
            if_neg hnegf]
        have hnegf' : negBefore row nxt m (j + 1) ≠ true := by
          intro ht
          obtain ⟨t, ht1, ht2, ht3, ht4⟩ := negBefore_true_iff.mp ht
          by_cases hteq : t.val = j
          · rw [hteq] at ht4
            omega
          · have ht2' : t.val < j := by omega
            exact hcan.2 t.val j ht1 ht2' hj ht4 hepos
        have hph'0 : phaseAt row nxt m (j + 1) = 0 := by
          rw [phaseAt_eq, hexp'eq,
            if_neg (by omega : ¬ j + 1 < j + 1), if_neg hnegf']
        rw [hexp'eq, hph'0, hph0]
        unfold nextExpPhase
        rw [if_neg (by omega : ¬ j < expectedAt row nxt j), if_pos hjeq,
          if_neg he0, if_pos ⟨rfl, hepos⟩, hexp1]
      · -- negative at expected slot: phase -> 1
        have heneg : row.getD j 0 < 0 := by omega
        have hexp'eq : expectedAt row nxt (j + 1) = j + 1 := by
          rw [expectedAt_succ, if_pos ⟨hnxtj, he0⟩]
          exact max_eq_right (by omega)
        have hjlt : j < m := by
          rw [← hlen]
          exact hj
        have hnegb' : negBefore row nxt m (j + 1) = true := by
          rw [negBefore_true_iff]
          exact ⟨⟨j, hjlt⟩, hnxtj, Nat.lt_succ_self j,
            by rw [hexp'eq]; exact Nat.lt_succ_self j, heneg⟩
        have hph'1 : phaseAt row nxt m (j + 1) = 1 := by
          rw [phaseAt_eq, hexp'eq,
            if_neg (by omega : ¬ j + 1 < j + 1), if_pos hnegb']
        have hphne2 : phaseAt row nxt m j ≠ 2 :=
          phaseAt_ne_two_of_ge (by omega)
        rw [hexp'eq, hph'1]
        unfold nextExpPhase
        rw [if_neg (by omega : ¬ j < expectedAt row nxt j), if_pos hjeq,
          if_neg he0,
          if_neg (by rintro ⟨-, h2⟩; omega : ¬ (phaseAt row nxt m j = 0 ∧
            0 < row.getD j 0)),
          if_pos ⟨hphne2, heneg⟩, hexp1]
  · -- expected < j: entry at j must be 0, phase stays 2
    have he0 : row.getD j 0 = 0 := by
      by_contra hne
      have h1 : row.getD (expectedAt row nxt j) 0 ≠ 0 :=
        hcan.1 _ _ hexp_ge (by omega) hj hne
      have h2 := expectedAt_entry_le (j := j) (t := expectedAt row nxt j)
        hexplt hexp_ge h1
      omega
    have hexp'eq : expectedAt row nxt (j + 1) = expectedAt row nxt j := by
      rw [expectedAt_succ]
      rw [if_neg (by rintro ⟨-, h2⟩; exact h2 he0)]
    have hph2 : phaseAt row nxt m j = 2 :=
      (phaseAt_eq_two_iff row nxt m j).mpr hexplt
    have hph'2 : phaseAt row nxt m (j + 1) = 2 := by
      rw [phaseAt_eq_two_iff, hexp'eq]
      omega
    rw [hexp'eq, hph'2, hph2]
    unfold nextExpPhase
    rw [if_neg (by omega : ¬ j < expectedAt row nxt j),
      if_neg (by omega : ¬ j = expectedAt row nxt j),
      if_pos ⟨rfl, he0⟩]

lemma mem_genCanRowAux {m nxt : ℕ} {row : List ℤ} (hlen : row.length = m)
    (hcan : canRowPropList nxt row) :
    ∀ (rem j : ℕ), j + rem = m →
      row.drop j ∈ genCanRowAux m rem j (listL1 (row.drop j))
        (expectedAt row nxt j) (phaseAt row nxt m j) := by
  intro rem
  induction rem with
  | zero =>
    intro j hj
    have hdrop : row.drop j = [] := by
      rw [List.drop_eq_nil_iff]
      omega
    rw [hdrop]
    simp [genCanRowAux, listL1]
  | succ rem ih =>
    intro j hj
    have hjlt : j < row.length := by omega
    have hdropcons : row.drop j =
        row.getD j 0 :: row.drop (j + 1) := drop_eq_cons_getD hjlt
    have hbudget : listL1 (row.drop j) =
        (row.getD j 0).natAbs + listL1 (row.drop (j + 1)) := by
      rw [hdropcons]
      rfl
    simp only [genCanRowAux]
    by_cases h1 : phaseAt row nxt m j = 2 ∧ expectedAt row nxt j < j
    · rw [if_pos h1]
      obtain ⟨-, hexplt⟩ := h1
      have hzero : ∀ t, j ≤ t → t < row.length → row.getD t 0 = 0 := by
        intro t htj ht
        by_contra hne
        have hexpge := expectedAt_ge row nxt j
        have h1' : row.getD (expectedAt row nxt j) 0 ≠ 0 :=
          hcan.1 _ _ hexpge (by omega) ht hne
        have h2 := expectedAt_entry_le (j := j)
          (t := expectedAt row nxt j) hexplt hexpge h1'
        omega
      have hrep : row.drop j = List.replicate (rem + 1) 0 :=
        drop_eq_replicate_of_getD_zero (by omega) hzero
      have hbud0 : listL1 (row.drop j) = 0 := by
        rw [hrep]
        simp [listL1]
      rw [if_pos hbud0, hrep]
      simp
    · rw [if_neg h1]
      by_cases h2 : listL1 (row.drop j) = 0 ∧
          (j ≤ expectedAt row nxt j ∨ phaseAt row nxt m j = 2)
      · rw [if_pos h2]
        have hzero : ∀ t, j ≤ t → t < row.length → row.getD t 0 = 0 := by
          intro t htj ht
          exact (listL1_eq_zero_iff _).mp h2.1 _ (getD_mem_drop htj ht)
        have hrep : row.drop j = List.replicate (rem + 1) 0 :=
          drop_eq_replicate_of_getD_zero (by omega) hzero
        rw [hrep]
        simp
      · rw [if_neg h2, List.mem_flatMap]
        refine ⟨row.getD j 0, ?_, ?_⟩
        · by_cases hph1 : j = expectedAt row nxt j ∧
              phaseAt row nxt m j = 1
          · rw [if_pos hph1]
            apply mem_negIntRangeShared_of_le
            · by_contra hgt
              push_neg at hgt
              have hnegtrue : negBefore row nxt m j = true := by
                have hph := hph1.2
                rw [phaseAt_eq,
                  if_neg (by omega : ¬ expectedAt row nxt j < j)] at hph
                by_cases hb : negBefore row nxt m j
                · exact hb
                · simp [hb] at hph
              obtain ⟨t, ht1, ht2, -, ht4⟩ := negBefore_true_iff.mp hnegtrue
              exact hcan.2 t.val j ht1 ht2 hjlt ht4 hgt
            · omega
          · rw [if_neg hph1]
            exact mem_intRangeShared_of_natAbs_le (by omega)
        · rw [nextExpPhase_eq_of_canRowPropList hlen hcan hjlt]
          dsimp only
          nth_rewrite 2 [hdropcons]
          apply List.mem_map.mpr
          refine ⟨row.drop (j + 1), ?_, rfl⟩
          have hih := ih (j + 1) (by omega)
          rw [show listL1 (row.drop j) - (row.getD j 0).natAbs =
            listL1 (row.drop (j + 1)) by omega]
          exact hih

lemma mem_canRowsList_of_canRowProp {m nxt : ℕ} {r : Fin m → ℤ}
    (hcan : canRowProp nxt r) :
    List.ofFn r ∈ canRowsList m nxt (rowL1 r) := by
  have hph0 : phaseAt (List.ofFn r) nxt m 0 = 0 := by
    have hneg0 : negBefore (List.ofFn r) nxt m 0 ≠ true := by
      intro ht
      obtain ⟨t, -, ht2, -, -⟩ := negBefore_true_iff.mp ht
      omega
    have hexp0 : expectedAt (List.ofFn r) nxt 0 = nxt := rfl
    rw [phaseAt_eq, hexp0, if_neg (by simp), if_neg hneg0]
  have hmem := mem_genCanRowAux (m := m) (row := List.ofFn r) (by simp)
    (canRowPropList_ofFn hcan) m 0 (by simp)
  rw [List.drop_zero] at hmem
  have hexp0 : expectedAt (List.ofFn r) nxt 0 = nxt := rfl
  rw [hexp0, hph0] at hmem
  exact hmem

lemma mem_insertGroupBy_self {α : Type*} [DecidableEq α] {f : CanRow → α} {gs : List (α × List CanRow)}
    (pr : CanRow) :
    ∃ sig rs, (sig, rs) ∈ insertGroupBy f gs pr ∧ pr ∈ rs := by
  induction gs with
  | nil =>
    exact ⟨f pr, [pr], by simp [insertGroupBy], by simp⟩
  | cons head gs ih =>
    obtain ⟨s, rs⟩ := head
    by_cases heq : s = f pr
    · subst heq
      refine ⟨f pr, pr :: rs, ?_, by simp⟩
      simp [insertGroupBy]
    · obtain ⟨sig, rs', hmem, hx⟩ := ih
      refine ⟨sig, rs', ?_, hx⟩
      simp only [insertGroupBy, heq, ↓reduceIte, List.mem_cons]
      exact Or.inr hmem

lemma mem_insertGroupBy_of_mem {α : Type*} [DecidableEq α] {f : CanRow → α} : ∀ {gs : List (α × List CanRow)}
    {sig : α} {rs : List CanRow} {pr x : CanRow},
    (sig, rs) ∈ gs → x ∈ rs →
    ∃ sig' rs', (sig', rs') ∈ insertGroupBy f gs pr ∧ x ∈ rs' := by
  intro gs
  induction gs with
  | nil =>
    intro sig rs pr x hmem hx
    simp at hmem
  | cons head gs ih =>
    obtain ⟨s, rs0⟩ := head
    intro sig rs pr x hmem hx
    by_cases heq : s = f pr
    · subst heq
      rcases List.mem_cons.mp hmem with h | h
      · injection h with h1 h2
        subst h1
        subst h2
        refine ⟨f pr, pr :: rs, ?_, List.mem_cons_of_mem _ hx⟩
        simp [insertGroupBy]
      · refine ⟨sig, rs, ?_, hx⟩
        simp only [insertGroupBy, ↓reduceIte, List.mem_cons]
        exact Or.inr h
    · rcases List.mem_cons.mp hmem with h | h
      · injection h with h1 h2
        subst h1
        subst h2
        refine ⟨sig, rs, ?_, hx⟩
        simp [insertGroupBy, heq]
      · obtain ⟨sig', rs', hmem', hx'⟩ := ih h hx
        refine ⟨sig', rs', ?_, hx'⟩
        simp only [insertGroupBy, heq, ↓reduceIte, List.mem_cons]
        exact Or.inr hmem'

lemma mem_of_mem_insertGroupBy {α : Type*} [DecidableEq α] {f : CanRow → α} {gs : List (α × List CanRow)}
    {pr x : CanRow} :
    ∀ {sig : α} {rs : List CanRow},
      (sig, rs) ∈ insertGroupBy f gs pr → x ∈ rs →
      x = pr ∨ ∃ sig' rs', (sig', rs') ∈ gs ∧ x ∈ rs' := by
  induction gs with
  | nil =>
    intro sig rs hmem hx
    simp [insertGroupBy] at hmem
    obtain ⟨rfl, rfl⟩ := hmem
    simp at hx
    exact Or.inl hx
  | cons head gs ih =>
    obtain ⟨s, rs0⟩ := head
    intro sig rs hmem hx
    by_cases heq : s = f pr
    · subst heq
      simp only [insertGroupBy, ↓reduceIte, List.mem_cons] at hmem
      rcases hmem with h | h
      · injection h with h1 h2
        subst h1
        subst h2
        rcases List.mem_cons.mp hx with h2 | h2
        · exact Or.inl h2
        · exact Or.inr ⟨f pr, rs0, by simp, h2⟩
      · exact Or.inr ⟨sig, rs, List.mem_cons_of_mem _ h, hx⟩
    · simp only [insertGroupBy, heq, ↓reduceIte, List.mem_cons] at hmem
      rcases hmem with h | h
      · injection h with h1 h2
        subst h1
        subst h2
        exact Or.inr ⟨sig, rs, by simp, hx⟩
      · rcases ih h hx with h2 | h2
        · exact Or.inl h2
        · obtain ⟨sig', rs', hmem', hx'⟩ := h2
          exact Or.inr ⟨sig', rs', List.mem_cons_of_mem _ hmem', hx'⟩

lemma mem_foldl_insertGroupBy_of_mem {α : Type*} [DecidableEq α] {f : CanRow → α} {rows : List CanRow} :
    ∀ {gs : List (α × List CanRow)}
      {sig : α} {rs : List CanRow} {x : CanRow},
      (sig, rs) ∈ gs → x ∈ rs →
      ∃ sig' rs', (sig', rs') ∈ rows.foldl (insertGroupBy f) gs ∧ x ∈ rs' := by
  induction rows with
  | nil =>
    intro gs sig rs x hmem hx
    exact ⟨sig, rs, hmem, hx⟩
  | cons y ys ih =>
    intro gs sig rs x hmem hx
    simp only [List.foldl_cons]
    obtain ⟨sig', rs', hmem', hx'⟩ := mem_insertGroupBy_of_mem (pr := y) hmem hx
    exact ih hmem' hx'

lemma mem_foldl_insertGroupBy {α : Type*} [DecidableEq α] {f : CanRow → α} {rows : List CanRow} :
    ∀ {gs : List (α × List CanRow)} {pr : CanRow},
      pr ∈ rows →
      ∃ sig rs, (sig, rs) ∈ rows.foldl (insertGroupBy f) gs ∧ pr ∈ rs := by
  induction rows with
  | nil =>
    intro gs pr hpr
    simp at hpr
  | cons y ys ih =>
    intro gs pr hpr
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hpr with rfl | hpr
    · obtain ⟨sig, rs, hmem, hx⟩ := mem_insertGroupBy_self (gs := gs) pr
      exact mem_foldl_insertGroupBy_of_mem hmem hx
    · exact ih hpr

lemma mem_of_mem_foldl_insertGroupBy {α : Type*} [DecidableEq α] {f : CanRow → α} {rows : List CanRow} :
    ∀ {gs : List (α × List CanRow)} {x : CanRow}
      {sig : α} {rs : List CanRow},
      (sig, rs) ∈ rows.foldl (insertGroupBy f) gs → x ∈ rs →
      x ∈ rows ∨ ∃ sig' rs', (sig', rs') ∈ gs ∧ x ∈ rs' := by
  induction rows with
  | nil =>
    intro gs x sig rs hmem hx
    exact Or.inr ⟨sig, rs, hmem, hx⟩
  | cons y ys ih =>
    intro gs x sig rs hmem hx
    simp only [List.foldl_cons] at hmem
    rcases ih hmem hx with h | ⟨sig', rs', hmem', hx'⟩
    · exact Or.inl (List.mem_cons_of_mem _ h)
    · rcases mem_of_mem_insertGroupBy hmem' hx' with h2 | h2
      · exact Or.inl (h2 ▸ by simp)
      · exact Or.inr h2

lemma mem_groupRowsBy_iff {α : Type*} [DecidableEq α] {f : CanRow → α} {rows : List CanRow} {pr : CanRow} :
    (∃ sig rs, (sig, rs) ∈ groupRowsBy f rows ∧ pr ∈ rs) ↔ pr ∈ rows := by
  unfold groupRowsBy
  constructor
  · rintro ⟨sig, rs, hmem, hx⟩
    rcases mem_of_mem_foldl_insertGroupBy hmem hx with h | ⟨sig', rs', h', -⟩
    · exact h
    · simp at h'
  · intro hpr
    exact mem_foldl_insertGroupBy hpr

/-- All rows in a group share the group's signature. -/
def GroupHomogBy {α : Type*} (f : CanRow → α) (gs : List (α × List CanRow)) : Prop :=
  ∀ sig rs, (sig, rs) ∈ gs → ∀ x ∈ rs, sig = f x

lemma groupHomogBy_insertGroupBy {α : Type*} [DecidableEq α] {f : CanRow → α} : ∀ {gs : List (α × List CanRow)},
    GroupHomogBy f gs → ∀ (pr : CanRow), GroupHomogBy f (insertGroupBy f gs pr) := by
  intro gs
  induction gs with
  | nil =>
    intro _ pr sig rs hmem x hx
    simp [insertGroupBy] at hmem
    obtain ⟨rfl, rfl⟩ := hmem
    simp at hx
    rw [hx]
  | cons head gs ih =>
    obtain ⟨s, rs0⟩ := head
    intro h pr sig rs hmem x hx
    have htail : GroupHomogBy f gs :=
      fun sig rs hm x hx => h sig rs (List.mem_cons_of_mem _ hm) x hx
    by_cases heq : s = f pr
    · subst heq
      simp only [insertGroupBy, ↓reduceIte, List.mem_cons] at hmem
      rcases hmem with hm | hm
      · injection hm with h1 h2
        subst h1
        subst h2
        rcases List.mem_cons.mp hx with rfl | hx
        · rfl
        · exact h _ _ (by simp) x hx
      · exact htail sig rs hm x hx
    · simp only [insertGroupBy, heq, ↓reduceIte, List.mem_cons] at hmem
      rcases hmem with hm | hm
      · injection hm with h1 h2
        subst h1
        subst h2
        exact h _ _ (by simp) x hx
      · exact ih htail pr sig rs hm x hx

lemma groupHomogBy_foldl_insertGroupBy {α : Type*} [DecidableEq α] {f : CanRow → α} {rows : List CanRow} :
    ∀ {gs : List (α × List CanRow)}, GroupHomogBy f gs →
      GroupHomogBy f (rows.foldl (insertGroupBy f) gs) := by
  induction rows with
  | nil =>
    intro gs h
    exact h
  | cons y ys ih =>
    intro gs h
    simp only [List.foldl_cons]
    exact ih (groupHomogBy_insertGroupBy h y)

lemma groupHomogBy_groupRowsBy {α : Type*} [DecidableEq α] {f : CanRow → α} (rows : List CanRow) : GroupHomogBy f (groupRowsBy f rows) :=
  groupHomogBy_foldl_insertGroupBy (by
    intro sig rs hmem
    simp at hmem)



lemma getD_canRowTablePacked {m p nxt k : ℕ} (hnxt : nxt ≤ m) (hk : k ≤ p) :
    ((canRowTablePacked m p).getD nxt []).getD k [] =
      if nxt = 0 then []
      else if k ≤ p + 1 - nxt then
        ((canRowsList m nxt k).map (canRowOfList nxt)).filter
          (fun pr => !pr.den1)
      else [] := by
  unfold canRowTablePacked
  rw [getD_map_range (by omega : nxt < m + 1)]
  by_cases hn0 : nxt = 0
  · rw [if_pos hn0, if_pos hn0, getD_map_range (by omega : k < p + 1)]
  · rw [if_neg hn0, if_neg hn0, getD_map_range (by omega : k < p + 1)]

lemma getD_canRowTablePackedGrouped {m p nxt k : ℕ} (hnxt : nxt ≤ m)
    (hk : k ≤ p) :
    ((canRowTablePackedGrouped m p).getD nxt []).getD k [] =
      groupRows (((canRowTablePacked m p).getD nxt []).getD k []) := by
  unfold canRowTablePackedGrouped
  show (((canRowTablePacked m p).map
        (fun (rowsForNxt : List (List CanRow)) => rowsForNxt.map groupRows)).getD nxt
      ((fun (rowsForNxt : List (List CanRow)) => rowsForNxt.map groupRows) [])).getD k
      (groupRows []) =
    groupRows (((canRowTablePacked m p).getD nxt []).getD k [])
  rw [List.getD_map, List.getD_map]

lemma foldl_proj {α β γ : Type*} (F : α → β) (step : α → γ → α)
    (stepF : β → γ → β) (h : ∀ a je, F (step a je) = stepF (F a) je) :
    ∀ (L : List γ) (a : α), F (L.foldl step a) = L.foldl stepF (F a) := by
  intro L
  induction L with
  | nil => intro a; rfl
  | cons x xs ih =>
    intro a
    simp only [List.foldl_cons, h, ih]

lemma foldl_and_zipIdx (l : List ℤ) (P : ℤ × ℕ → Bool) (a : Bool)
    (k : ℕ) :
    (l.zipIdx k).foldl (fun acc je => acc && P je) a =
      (a && (l.zipIdx k).all P) := by
  induction l generalizing k a with
  | nil => simp
  | cons x xs ih =>
    rw [List.zipIdx_cons]
    simp only [List.foldl_cons, List.all_cons, ih]
    cases a <;> cases P (x, k) <;> simp

lemma zipIdx_all_fst (l : List ℤ) (P : ℤ → Bool) (k : ℕ) :
    (l.zipIdx k).all (fun je => P je.1) = l.all P := by
  induction l generalizing k with
  | nil => simp
  | cons x xs ih =>
    rw [List.zipIdx_cons]
    simp only [List.all_cons, ih]

lemma canRowOfList_row (nxt : ℕ) (l : List ℤ) :
    (canRowOfList nxt l).row = l := by
  unfold canRowOfList
  rw [foldl_proj CanRow.row _ (fun acc _ => acc) (by intro a je; rfl)]
  simp

lemma canRowOfList_nextNxt (nxt : ℕ) (l : List ℤ) :
    (canRowOfList nxt l).nextNxt = nextNxtList nxt l := by
  unfold canRowOfList nextNxtList
  rw [foldl_proj CanRow.nextNxt _
    (fun acc je => if nxt ≤ je.2 ∧ je.1 ≠ 0 then max acc (je.2 + 1) else acc)
    (by intro a je; rfl)]

lemma canRowOfList_den1 (nxt : ℕ) (l : List ℤ) :
    (canRowOfList nxt l).den1 = den1List l := by
  unfold canRowOfList den1List
  rw [foldl_proj CanRow.den1 _
    (fun acc je => acc && decide ((0:ℤ) ≤ je.1)) (by intro a je; rfl),
    foldl_and_zipIdx]
  have hz : (l.zipIdx).all (fun je => decide ((0:ℤ) ≤ je.1)) =
      l.all (fun e => decide (0 ≤ e)) :=
    zipIdx_all_fst l (fun e => decide (0 ≤ e)) 0
  rw [hz]
  simp

lemma canRowOfList_posPacked (nxt : ℕ) (l : List ℤ) :
    (canRowOfList nxt l).posPacked = posPackedList l := by
  unfold canRowOfList posPackedList
  rw [foldl_proj CanRow.posPacked _
    (fun acc je => acc +
      (((if 0 < je.1 then je.1 else 0).toNat) <<< (16 * je.2)))
    (by intro a je; rfl)]

lemma canRowOfList_negPacked (nxt : ℕ) (l : List ℤ) :
    (canRowOfList nxt l).negPacked = negPackedList l := by
  unfold canRowOfList negPackedList
  rw [foldl_proj CanRow.negPacked _
    (fun acc je => acc +
      (((if je.1 < 0 then -je.1 else 0).toNat) <<< (16 * je.2)))
    (by intro a je; rfl)]

lemma canRowOfList_posMask (nxt : ℕ) (l : List ℤ) :
    (canRowOfList nxt l).posMask = posMaskList l := by
  unfold canRowOfList posMaskList
  rw [foldl_proj CanRow.posMask _
    (fun acc je => if je.2 ≠ 0 ∧ (0:ℤ) < je.1 then acc + (1 <<< je.2)
      else acc)
    (by intro a je; rfl)]

lemma canRowOfList_negMask (nxt : ℕ) (l : List ℤ) :
    (canRowOfList nxt l).negMask = negMaskList l := by
  unfold canRowOfList negMaskList
  rw [foldl_proj CanRow.negMask _
    (fun acc je => if je.2 ≠ 0 ∧ je.1 < (0:ℤ) then acc + (1 <<< je.2)
      else acc)
    (by intro a je; rfl)]

lemma canRowOfList_x2 (nxt : ℕ) (l : List ℤ) :
    (canRowOfList nxt l).x2 = x2List l := by
  unfold canRowOfList x2List
  rw [foldl_proj CanRow.x2 _
    (fun acc je => acc && decide (je.2 = 0 ∨ (0:ℤ) ≤ je.1))
    (by intro a je; rfl),
    foldl_and_zipIdx]

lemma den1List_ofFn_iff {c : ℕ} (r : Fin (c + 1) → ℤ) :
    den1List (List.ofFn r) = true ↔ ∀ j, 0 ≤ r j := by
  constructor
  · intro h j
    have h1 := (List.all_eq_true.mp h) (r j) (List.mem_ofFn.mpr ⟨j, rfl⟩)
    simpa using h1
  · intro h
    rw [den1List, List.all_eq_true]
    intro e he
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp he
    simp [h j]

lemma x2List_ofFn {c : ℕ} (r : Fin (c + 1) → ℤ) :
    x2List (List.ofFn r) = hasX2RowB r := by
  apply Bool.eq_iff_iff.mpr
  simp only [x2List, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    hasX2RowB_iff]
  constructor
  · rintro ⟨h1, hall⟩
    have hall' : ∀ je ∈ (List.ofFn r).zipIdx, je.2 = 0 ∨ (0:ℤ) ≤ je.1 := hall
    refine ⟨?_, ?_⟩
    · have h2 : (List.ofFn r).getD 0 0 = r 0 := getD_ofFn r 0 0
      rw [h2] at h1
      exact h1
    · intro j hj
      have h3 := (List.forall_mem_zipIdx'.mp hall') j.val (by simp [j.isLt])
      simp only [List.getElem_ofFn, Fin.eta] at h3
      rcases h3 with h0 | hge
      · exfalso
        apply hj
        exact Fin.ext h0
      · exact hge
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · have h2' : (List.ofFn r).getD 0 0 = r 0 := getD_ofFn r 0 0
      rw [h2']
      exact h1
    · rw [List.forall_mem_zipIdx']
      intro i hi
      simp only [List.getElem_ofFn]
      by_cases hi0 : i = 0
      · left
        exact hi0
      · right
        have hi' : i < c + 1 := by
          rwa [List.length_ofFn] at hi
        exact h2 ⟨i, hi'⟩ (by
          intro hcon
          apply hi0
          exact congrArg Fin.val hcon)

/-- Without an `x/2` row, the completeness cost is at least `2`
(the `+2`/`+3` adjustment in `neededFast`). -/
lemma two_le_neededFast_of_not_x2 {pos neg : ℕ} {hx2 : Bool}
    (h : hx2 = false) : 2 ≤ neededFast pos neg hx2 := by
  subst h
  show 2 ≤ popcountNat (neg &&& (65535 ^^^ pos)) +
      popcountNat (pos &&& (65535 ^^^ neg)) +
      (if 0 < popcountNat (pos &&& (65535 ^^^ neg)) then 3 else 2)
  split_ifs <;> omega

def FastLe (a b : FastResult) : Prop :=
  a.val ≤ b.val ∧ a.undecCount ≤ b.undecCount

lemma foldl_fast_mono {α : Type*} (step : FastResult → α → FastResult)
    (hstep : ∀ a a' x, FastLe a a' → FastLe (step a x) (step a' x)) :
    ∀ (L : List α) (a a' : FastResult),
      FastLe a a' → FastLe (L.foldl step a) (L.foldl step a') := by
  intro L
  induction L with
  | nil => intro a a' h; exact h
  | cons x xs ih =>
    intro a a' h
    simp only [List.foldl_cons]
    exact ih _ _ (hstep a a' x h)

lemma foldl_fast_ge {α : Type*} (step : FastResult → α → FastResult)
    (hstep : ∀ a x, FastLe a (step a x)) :
    ∀ (L : List α) (a : FastResult), FastLe a (L.foldl step a) := by
  intro L
  induction L with
  | nil => intro a; exact ⟨le_refl _, le_refl _⟩
  | cons x xs ih =>
    intro a
    simp only [List.foldl_cons]
    exact ⟨le_trans (hstep a x).1 (ih _).1, le_trans (hstep a x).2 (ih _).2⟩

lemma foldl_outer_mono {α : Type*}
    {outerStep : (FastResult × ℕ) → α → (FastResult × ℕ)}
    (hstep : ∀ ak ak' rows, ak.2 = ak'.2 → FastLe ak.1 ak'.1 →
      FastLe (outerStep ak rows).1 (outerStep ak' rows).1 ∧
      (outerStep ak rows).2 = ak.2 + 1 ∧
      (outerStep ak' rows).2 = ak'.2 + 1) :
    ∀ (L : List α) (ak ak' : FastResult × ℕ),
      ak.2 = ak'.2 → FastLe ak.1 ak'.1 →
      FastLe (L.foldl outerStep ak).1 (L.foldl outerStep ak').1 ∧
      (L.foldl outerStep ak).2 = ak.2 + L.length ∧
      (L.foldl outerStep ak').2 = ak'.2 + L.length := by
  intro L
  induction L with
  | nil =>
    intro ak ak' h2 h
    refine ⟨h, ?_, ?_⟩ <;> simp
  | cons rows L ihL =>
    intro ak ak' h2 h
    have hs := hstep ak ak' rows h2 h
    have h2' : (outerStep ak rows).2 = (outerStep ak' rows).2 := by
      rw [hs.2.1, hs.2.2, h2]
    have ht := ihL (outerStep ak rows) (outerStep ak' rows) h2' hs.1
    simp only [List.foldl_cons]
    refine ⟨?_, ?_, ?_⟩
    · exact ht.1
    · rw [ht.2.1, hs.2.1]
      simp only [List.length_cons]
      omega
    · rw [ht.2.2, hs.2.2]
      simp only [List.length_cons]
      omega

lemma foldl_outer_ge {α : Type*}
    {outerStep : (FastResult × ℕ) → α → (FastResult × ℕ)}
    (hge : ∀ ak rows, FastLe ak.1 (outerStep ak rows).1 ∧
      (outerStep ak rows).2 = ak.2 + 1) :
    ∀ (L : List α) (ak : FastResult × ℕ),
      FastLe ak.1 (L.foldl outerStep ak).1 ∧
      (L.foldl outerStep ak).2 = ak.2 + L.length := by
  intro L
  induction L with
  | nil =>
    intro ak
    exact ⟨⟨le_refl _, le_refl _⟩, by simp⟩
  | cons rows L ihL =>
    intro ak
    have hg := hge ak rows
    have ht := ihL (outerStep ak rows)
    simp only [List.foldl_cons]
    refine ⟨⟨le_trans hg.1.1 ht.1.1, le_trans hg.1.2 ht.1.2⟩, ?_⟩
    rw [ht.2, hg.2]
    simp only [List.length_cons]
    omega

lemma findAffineAuxPacked_congr {pref1 pref2 : List CanRow}
    (h : pref1.reverse.map (fun pr => pr.row) =
      pref2.reverse.map (fun pr => pr.row)) :
    ∀ (bias m b' : ℕ) (seq : List ℕ) (L n : ℕ),
      findAffineAuxPacked pref1 bias m b' seq L n =
        findAffineAuxPacked pref2 bias m b' seq L n := by
  intro bias m b' seq L n
  induction n generalizing L with
  | zero => simp [findAffineAuxPacked]
  | succ n ih =>
    by_cases heq : eqBlocks seq (seq.drop L) L = true
    · simp only [findAffineAuxPacked, heq, ↓reduceIte]
      rw [h]
      by_cases hcert : affineCertOKList (pref2.reverse.map (fun pr => pr.row))
          (decodePacked m b') ((seq.take L).reverse) = true <;>
        simp [hcert, ih]
    · simp only [findAffineAuxPacked, heq, ↓reduceIte, Bool.false_eq_true,
        if_false]
      exact ih (L + 1)

lemma runSearchPacked_congr {packed : List (ℕ × ℕ)}
    {pref1 pref2 : List CanRow}
    (h : pref1.reverse.map (fun pr => pr.row) =
      pref2.reverse.map (fun pr => pr.row)) :
    ∀ (fuel bias m b : ℕ) (hist : List ℕ) (steps : ℕ) (seq : List ℕ),
      runSearchPacked packed pref1 bias m fuel b hist steps seq =
        runSearchPacked packed pref2 bias m fuel b hist steps seq := by
  intro fuel
  induction fuel with
  | zero =>
    intro bias m b hist steps seq
    simp only [runSearchPacked]
  | succ fuel ih =>
    intro bias m b hist steps seq
    by_cases hstep : stepPacked bias packed b 0 = none
    · simp only [runSearchPacked, hstep, ↓reduceIte]
    · obtain ⟨⟨i, b'⟩, hstep⟩ := Option.ne_none_iff_exists.mp hstep
      have hstep' : stepPacked bias packed b 0 = some (i, b') := hstep.symm
      simp only [runSearchPacked, hstep']
      by_cases hmem : b' ∈ hist <;> simp only [hmem, ↓reduceIte]
      · by_cases hgate : (steps + 1) % 8 = 0
        · simp only [hgate, ↓reduceIte]
          have hcong := findAffineAuxPacked_congr h bias m b' (i :: seq) 1 24
          by_cases haff : findAffineAuxPacked pref1 bias m b' (i :: seq) 1 24 =
              none
          · rw [hcong] at haff
            simp only [hcong, haff]
            exact ih bias m b' (b' :: hist) (steps + 1) (i :: seq)
          · obtain ⟨B, hB⟩ := Option.ne_none_iff_exists.mp haff
            have hB2 : findAffineAuxPacked pref2 bias m b' (i :: seq) 1 24 =
                some B := by rw [← hcong]; exact hB.symm
            simp only [← hB, hB2]
        · simp only [hgate, ↓reduceIte]
          exact ih bias m b' (b' :: hist) (steps + 1) (i :: seq)

lemma runSearchPacked_leaf_eq_decidePacked {c fuel : ℕ}
    {mat : List (Fin (c + 1) → ℤ)} {prefRev : List CanRow}
    {packed : List (ℕ × ℕ)}
    (hpacked : packed =
      (mat.map List.ofFn).map (fun r => (posPackedList r, negPackedList r)))
    (hpref : prefRev.reverse.map CanRow.row = mat.map List.ofFn) :
    runSearchPacked packed prefRev (biasConstOf (c + 1)) (c + 1) fuel
        (biasConstOf (c + 1) + 1) [biasConstOf (c + 1) + 1] 0 [] =
      decidePackedNoDen1 fuel (mat.map List.ofFn) := by
  cases mat with
  | nil =>
    cases fuel <;>
      simp [hpacked, decidePackedNoDen1, runSearchPacked, stepPacked]
  | cons r0 rest =>
    have hm : (((r0 :: rest).map List.ofFn).head?.map List.length).getD 0 =
        c + 1 := by simp
    unfold decidePackedNoDen1
    simp only [hm]
    rw [hpacked]
    apply runSearchPacked_congr
    simp [hpref]

def FastOk {c : ℕ} (pos neg : ℕ) (hx2 : Bool) :
    ℕ → ℕ → List (Fin (c + 1) → ℤ) → Prop
  | _, _, [] => True
  | f, b, r :: rest =>
      neededFast (pos ||| posMaskList (List.ofFn r))
          (neg ||| negMaskList (List.ofFn r)) (hx2 || x2List (List.ofFn r)) ≤
        (b - rowL1 r) + (f - 1) ∧
      FastOk (pos ||| posMaskList (List.ofFn r))
        (neg ||| negMaskList (List.ofFn r)) (hx2 || x2List (List.ofFn r))
        (f - 1) (b - rowL1 r) rest

lemma FastOk_of_complete_append {c : ℕ} (hc : c + 1 ≤ 16) :
    ∀ (mat : List (Fin (c + 1) → ℤ)) (pre : List (Fin (c + 1) → ℤ))
      (pos neg : ℕ) (hx2 : Bool),
      pos = posMaskOfMatF pre → neg = negMaskOfMatF pre →
      hx2 = hasX2B pre →
      CompleteMat (pre ++ mat) → HasX2Mat (pre ++ mat) →
      (∀ r ∈ mat, ∃ j, r j < 0) →
      FastOk pos neg hx2 mat.length (totalL1 mat) mat := by
  intro mat
  induction mat with
  | nil =>
    intro pre pos neg hx2 _ _ _ _ _ _
    trivial
  | cons r rest ih =>
    intro pre pos neg hx2 hpos hneg hhx2 hcomp hx2mat hnegrows
    subst hpos
    subst hneg
    subst hhx2
    have happ : (pre ++ [r]) ++ rest = pre ++ (r :: rest) := by
      simp [List.append_assoc]
    have hhead : neededFast (posMaskOfMatF (pre ++ [r]))
        (negMaskOfMatF (pre ++ [r])) (hasX2B (pre ++ [r])) ≤
        totalL1 rest + rest.length :=
      neededFast_le_of_complete_append hc (pre := pre ++ [r]) (suffix := rest)
        (by rw [happ]; exact hcomp) (by rw [happ]; exact hx2mat)
        (fun row hrow => hnegrows row (List.mem_cons_of_mem r hrow))
    have htot : totalL1 (r :: rest) = rowL1 r + totalL1 rest := rfl
    simp only [FastOk, List.length_cons]
    constructor
    · rw [← posMaskOfMatF_append_singleton, ← negMaskOfMatF_append_singleton,
        x2List_ofFn, ← hasX2B_append_singleton]
      omega
    · have e1 : rest.length + 1 - 1 = rest.length := by omega
      have e2 : totalL1 (r :: rest) - rowL1 r = totalL1 rest := by omega
      rw [e1, e2]
      exact ih (pre ++ [r]) _ _ _
        (posMaskOfMatF_append_singleton pre r).symm
        (negMaskOfMatF_append_singleton pre r).symm
        (by rw [x2List_ofFn, hasX2B_append_singleton])
        (by rw [happ]; exact hcomp) (by rw [happ]; exact hx2mat)
        (fun row hrow => hnegrows row (List.mem_cons_of_mem r hrow))

lemma FastOk_of_complete {c : ℕ} (hc : c + 1 ≤ 16)
    {mat : List (Fin (c + 1) → ℤ)} (hcomp : CompleteMat mat)
    (hx2 : HasX2Mat mat) (hnegrows : ∀ r ∈ mat, ∃ j, r j < 0) :
    FastOk 0 0 false mat.length (totalL1 mat) mat :=
  FastOk_of_complete_append hc mat [] 0 0 false rfl rfl rfl
    (by simpa using hcomp) (by simpa using hx2) hnegrows

lemma natAbs_entry_le_totalL1 {c : ℕ} {mat : List (Fin (c + 1) → ℤ)}
    {r : Fin (c + 1) → ℤ} (hr : r ∈ mat) (j : Fin (c + 1)) :
    (r j).natAbs ≤ totalL1 mat := by
  have h1 : (r j).natAbs ≤ rowL1 r := by
    rw [rowL1_eq_sum]
    exact Finset.single_le_sum (f := fun k => (r k).natAbs)
      (fun k _ => Nat.zero_le _) (Finset.mem_univ j)
  have h2 : rowL1 r ≤ totalL1 mat := by
    unfold totalL1
    exact List.single_le_sum (fun x _ => Nat.zero_le _) (rowL1 r)
      (List.mem_map.mpr ⟨r, hr, rfl⟩)
  exact le_trans h1 h2

lemma foldl_inner_complete {α : Type*} {step : FastResult → α → FastResult}
    {fuel : ℕ} {rowsL : List (List ℤ)} {pr0 : α}
    (hstep_halt : ∀ a n, decidePackedNoDen1 fuel rowsL = .halt n →
      n ≤ (step a pr0).val)
    (hstep_unknown : ∀ a0 a, FastLe a0 a →
      decidePackedNoDen1 fuel rowsL = .unknown →
      a0.undecCount < (step a pr0).undecCount)
    (hge : ∀ a x, FastLe a (step a x)) :
    ∀ {L : List α} {a0 a : FastResult}, pr0 ∈ L → FastLe a0 a →
      (∀ n, decidePackedNoDen1 fuel rowsL = .halt n →
        n ≤ (L.foldl step a).val) ∧
      (decidePackedNoDen1 fuel rowsL = .unknown →
        a0.undecCount < (L.foldl step a).undecCount) := by
  intro L
  induction L with
  | nil =>
    intro a0 a hmem _
    simp at hmem
  | cons x L ih =>
    intro a0 a hmem h0a
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hmem with rfl | hmem
    · constructor
      · intro n hn
        exact le_trans (hstep_halt a n hn)
          (foldl_fast_ge step hge L (step a pr0)).1
      · intro hn
        exact lt_of_lt_of_le (hstep_unknown a0 a h0a hn)
          (foldl_fast_ge step hge L (step a pr0)).2
    · have h0a' : FastLe a0 (step a x) :=
        ⟨le_trans h0a.1 (hge a x).1, le_trans h0a.2 (hge a x).2⟩
      exact ih hmem h0a'

lemma foldl_outer_complete {α : Type*}
    {d : α} {outerStep : (FastResult × ℕ) → α → (FastResult × ℕ)}
    {acc0 : FastResult} {P : FastResult → Prop}
    (hPmono : ∀ a b, FastLe a b → P a → P b)
    (hge : ∀ ak rows, FastLe ak.1 (outerStep ak rows).1 ∧
      (outerStep ak rows).2 = ak.2 + 1)
    {k : ℕ} {block : α}
    (hstep : ∀ a, FastLe acc0 a → P (outerStep (a, k) block).1)
    (hblockne : block ≠ d) :
    ∀ (idx : ℕ) (L : List α) (a : FastResult) (i : ℕ),
      i + idx = k → L.getD idx d = block → FastLe acc0 a →
      P (L.foldl outerStep (a, i)).1 := by
  intro idx
  induction idx with
  | zero =>
    intro L a i hi hget h0a
    have hik : i = k := by omega
    subst hik
    cases L with
    | nil =>
      simp at hget
      exact absurd hget.symm hblockne
    | cons rows L =>
      simp only [List.getD_cons_zero] at hget
      subst hget
      simp only [List.foldl_cons]
      exact hPmono _ _ (foldl_outer_ge hge L (outerStep (a, i) rows)).1
        (hstep a h0a)
  | succ idx ih =>
    intro L a i hi hget h0a
    cases L with
    | nil =>
      simp at hget
      exact absurd hget.symm hblockne
    | cons rows L =>
      simp only [List.foldl_cons]
      have hg := hge (a, i) rows
      have h0a' : FastLe acc0 (outerStep (a, i) rows).1 :=
        ⟨le_trans h0a.1 hg.1.1, le_trans h0a.2 hg.1.2⟩
      have hget' : L.getD idx d = block := by
        rwa [List.getD_cons_succ] at hget
      have hi' : (outerStep (a, i) rows).2 + idx = k := by omega
      exact ih L (outerStep (a, i) rows).1 (outerStep (a, i) rows).2 hi' hget'
        h0a'

lemma mem_genPackedCompletions {p : ℕ} :
    ∀ (F nxt b : ℕ) (pre mat : List (Fin (p + 1) → ℤ))
      (pos neg : ℕ) (hx2 : Bool),
      nxt ≤ p + 1 → 1 ≤ nxt → b ≤ p → nxt + b ≤ p + 1 →
      mat.length = F → totalL1 mat = b → CanFrom nxt mat →
      pos = posMaskOfMatF pre → neg = negMaskOfMatF pre → hx2 = hasX2B pre →
      FastOk pos neg hx2 F b mat → (∀ r ∈ mat, ∃ j, r j < 0) →
      ∃ comp ∈ genPackedCompletions (canRowTablePackedGrouped (p + 1) p)
          nxt F b pos neg hx2,
        comp.map CanRow.row = mat.map List.ofFn ∧
        ∀ pr ∈ comp, pr.posPacked = posPackedList pr.row ∧
          pr.negPacked = negPackedList pr.row := by
  intro F
  induction F with
  | zero =>
    intro nxt b pre mat pos neg hx2 _ _ _ _ hlen htot _ _ _ _ _ _
    have hmat : mat = [] := List.length_eq_zero_iff.mp hlen
    subst hmat
    have hb0 : b = 0 := by
      simp [totalL1] at htot
      omega
    subst hb0
    refine ⟨[], ?_, rfl, by simp⟩
    simp [genPackedCompletions]
  | succ F ih =>
    intro nxt b pre mat pos neg hx2 hnxt hnxt1 hb hnxtb hlen htot hcan
      hpos hneg hhx2 hok hnegrows
    subst hpos
    subst hneg
    subst hhx2
    cases mat with
    | nil => simp at hlen
    | cons r rest =>
      obtain ⟨hcanr, hcanrest⟩ := hcan
      have hrestlen : rest.length = F := by
        simp only [List.length_cons] at hlen
        omega
      obtain ⟨hhead, htailOk⟩ := hok
      have htotcons : totalL1 (r :: rest) = rowL1 r + totalL1 rest := rfl
      have hk_le : rowL1 r ≤ b := by omega
      have hkle_p : rowL1 r ≤ p := by omega
      have hden1 : (canRowOfList nxt (List.ofFn r)).den1 = false := by
        rw [canRowOfList_den1]
        apply Bool.eq_false_iff.mpr
        intro ht
        obtain ⟨j, hj⟩ := hnegrows r (by simp)
        have hge := (den1List_ofFn_iff r).mp ht j
        omega
      have hpr0memBlock : canRowOfList nxt (List.ofFn r) ∈
          ((canRowTablePacked (p + 1) p).getD nxt []).getD (rowL1 r) [] := by
        rw [getD_canRowTablePacked hnxt hkle_p,
          if_neg (by omega : ¬ nxt = 0),
          if_pos (by omega : rowL1 r ≤ p + 1 - nxt)]
        exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨List.ofFn r,
          mem_canRowsList_of_canRowProp hcanr, rfl⟩, by
            simp only [hden1, Bool.not_false]⟩
      obtain ⟨sig0, rs0, hgrp0mem, hpr0in⟩ :
          ∃ sig rs, (sig, rs) ∈
            ((canRowTablePackedGrouped (p + 1) p).getD nxt []).getD
              (rowL1 r) [] ∧
            canRowOfList nxt (List.ofFn r) ∈ rs := by
        rw [getD_canRowTablePackedGrouped hnxt hkle_p]
        exact mem_groupRowsBy_iff.mpr hpr0memBlock
      have hsig0 : sig0 = rowSig (canRowOfList nxt (List.ofFn r)) := by
        have hgrp0mem' := hgrp0mem
        rw [getD_canRowTablePackedGrouped hnxt hkle_p] at hgrp0mem'
        exact groupHomogBy_groupRowsBy _ sig0 rs0 hgrp0mem' _ hpr0in
      have hsig01 : sig0.1 = (canRowOfList nxt (List.ofFn r)).posMask :=
        congrArg Prod.fst hsig0
      have hsig02 : sig0.2.1 =
          (canRowOfList nxt (List.ofFn r)).negMask :=
        congrArg (fun s => s.2.1) hsig0
      have hsig03 : sig0.2.2 = (canRowOfList nxt (List.ofFn r)).x2 :=
        congrArg (fun s => s.2.2) hsig0
      obtain ⟨nx0, subrows, hsubmem, hpr0inSub⟩ :
          ∃ nx sub, (nx, sub) ∈ groupRowsBy (fun pr => pr.nextNxt) rs0 ∧
            canRowOfList nxt (List.ofFn r) ∈ sub :=
        mem_groupRowsBy_iff.mpr hpr0in
      have hsigNext : nx0 = (canRowOfList nxt (List.ofFn r)).nextNxt :=
        groupHomogBy_groupRowsBy rs0 nx0 subrows hsubmem _ hpr0inSub
      have hneeded : neededFast
          (posMaskOfMatF pre ||| (canRowOfList nxt (List.ofFn r)).posMask)
          (negMaskOfMatF pre ||| (canRowOfList nxt (List.ofFn r)).negMask)
          (hasX2B pre || (canRowOfList nxt (List.ofFn r)).x2) ≤
          (b - rowL1 r) + F := by
        rw [canRowOfList_posMask, canRowOfList_negMask, canRowOfList_x2]
        exact hhead
      have happ : (pre ++ [r]) ++ rest = pre ++ (r :: rest) := by
        simp [List.append_assoc]
      have hkcond : rowL1 r ≤ b ∧ (F ≠ 0 ∨ rowL1 r = b) := by
        refine ⟨hk_le, ?_⟩
        by_cases hF0 : F = 0
        · right
          have hrest0 : rest = [] :=
            List.length_eq_zero_iff.mp (by omega)
          subst hrest0
          simp [totalL1] at htot
          omega
        · left
          exact hF0
      have hnxt'eq : (canRowOfList nxt (List.ofFn r)).nextNxt =
          nextNxt nxt r := by
        rw [canRowOfList_nextNxt, nextNxtList_ofFn nxt hnxt1]
      have hih := ih nx0 (b - rowL1 r) (pre ++ [r]) rest
        (posMaskOfMatF pre ||| (canRowOfList nxt (List.ofFn r)).posMask)
        (negMaskOfMatF pre ||| (canRowOfList nxt (List.ofFn r)).negMask)
        (hasX2B pre || (canRowOfList nxt (List.ofFn r)).x2)
        (by rw [hsigNext, hnxt'eq]; exact nextNxt_le (by omega) hnxt r)
        (by rw [hsigNext, hnxt'eq]; exact le_trans hnxt1 (nextNxt_ge r))
        (by omega)
        (by rw [hsigNext, hnxt'eq]; have h1 := nextNxt_le_of_canRow hnxt1 hcanr; omega)
        hrestlen
        (by omega)
        (by rw [hsigNext, hnxt'eq]; exact hcanrest)
        (by rw [canRowOfList_posMask, posMaskOfMatF_append_singleton])
        (by rw [canRowOfList_negMask, negMaskOfMatF_append_singleton])
        (by rw [canRowOfList_x2, x2List_ofFn, hasX2B_append_singleton])
        (by
          rw [canRowOfList_posMask, canRowOfList_negMask, canRowOfList_x2]
          exact htailOk)
        (fun row hrow => hnegrows row (List.mem_cons_of_mem r hrow))
      obtain ⟨compRest, hcompMem, hmapRest, hfieldsRest⟩ := hih
      have hblocklen :
          ((canRowTablePackedGrouped (p + 1) p).getD nxt []).length = p + 1 := by
        have e1 : ((canRowTablePackedGrouped (p + 1) p).getD nxt []) =
            (((canRowTablePacked (p + 1) p).getD nxt []).map groupRows) := by
          unfold canRowTablePackedGrouped
          show (((canRowTablePacked (p + 1) p).map
              (fun (rowsForNxt : List (List CanRow)) =>
                rowsForNxt.map groupRows)).getD nxt
            ((fun (rowsForNxt : List (List CanRow)) =>
              rowsForNxt.map groupRows) [])) =
            (((canRowTablePacked (p + 1) p).getD nxt []).map groupRows)
          rw [List.getD_map]
        rw [e1, List.length_map]
        unfold canRowTablePacked
        rw [getD_map_range (by omega : nxt < p + 1 + 1)]
        by_cases hn0 : nxt = 0 <;> simp [hn0]
      refine ⟨canRowOfList nxt (List.ofFn r) :: compRest, ?_, ?_, ?_⟩
      · simp only [genPackedCompletions]
        apply List.mem_flatMap.mpr
        refine ⟨?_, ?_, ?_⟩
        · exact Prod.mk (((canRowTablePackedGrouped (p + 1) p).getD nxt []).getD (rowL1 r) []) (rowL1 r)
        · have hlenk : rowL1 r <
              ((canRowTablePackedGrouped (p + 1) p).getD nxt []).length := by
            rw [hblocklen]; omega
          rw [List.mem_iff_getElem]
          refine ⟨rowL1 r, by rw [List.length_zipIdx]; exact hlenk, ?_⟩
          have hge : ((canRowTablePackedGrouped (p + 1) p).getD nxt [])[rowL1 r]'hlenk =
              ((canRowTablePackedGrouped (p + 1) p).getD nxt []).getD
                (rowL1 r) [] :=
            (List.getD_eq_getElem _ _ hlenk).symm
          simp only [List.getElem_zipIdx, Nat.zero_add]
          exact Prod.ext hge rfl
        · dsimp only
          simp only [hkcond, ↓reduceIte]
          apply List.mem_flatMap.mpr
          refine ⟨(sig0, rs0), hgrp0mem, ?_⟩
          dsimp only
          rw [hsig01, hsig02, hsig03]
          by_cases hskip : (b - rowL1 r) + F < 2 ∧
              !(hasX2B pre || (canRowOfList nxt (List.ofFn r)).x2)
          · exfalso
            obtain ⟨hb2, hx2f⟩ := hskip
            have h2le := two_le_neededFast_of_not_x2
              (pos := posMaskOfMatF pre |||
                (canRowOfList nxt (List.ofFn r)).posMask)
              (neg := negMaskOfMatF pre |||
                (canRowOfList nxt (List.ofFn r)).negMask)
              (hx2 := hasX2B pre || (canRowOfList nxt (List.ofFn r)).x2)
              (by simpa using hx2f)
            omega
          · simp only [hskip, ↓reduceIte]
            by_cases hn : neededFast
                (posMaskOfMatF pre ||| (canRowOfList nxt (List.ofFn r)).posMask)
                (negMaskOfMatF pre ||| (canRowOfList nxt (List.ofFn r)).negMask)
                (hasX2B pre || (canRowOfList nxt (List.ofFn r)).x2) ≤
              (b - rowL1 r) + F
            · simp only [hn, ↓reduceIte]
              apply List.mem_flatMap.mpr
              refine ⟨(nx0, subrows), hsubmem, ?_⟩
              dsimp only
              apply List.mem_flatMap.mpr
              refine ⟨canRowOfList nxt (List.ofFn r), hpr0inSub, ?_⟩
              exact List.mem_map.mpr ⟨compRest, hcompMem, rfl⟩
            · exfalso
              exact hn hneeded
      · simp [canRowOfList_row, hmapRest]
      · intro pr hpr
        rcases List.mem_cons.mp hpr with rfl | hpr
        · refine ⟨?_, ?_⟩
          · rw [canRowOfList_row]
            exact canRowOfList_posPacked _ _
          · rw [canRowOfList_row]
            exact canRowOfList_negPacked _ _
        · exact hfieldsRest pr hpr

lemma foldl_fast_ge_mem {α : Type*} {step : FastResult → α → FastResult}
    (hmono : ∀ a a' x, FastLe a a' → FastLe (step a x) (step a' x))
    (hge : ∀ a x, FastLe a (step a x)) :
    ∀ {L : List α} {a : FastResult} {x : α}, x ∈ L →
      FastLe (step a x) (L.foldl step a) := by
  intro L
  induction L with
  | nil =>
    intro a x hmem
    simp at hmem
  | cons y ys ih =>
    intro a x hmem
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact foldl_fast_ge step hge ys (step a x)
    · have h1 : FastLe (step a x) (step (step a y) x) :=
        hmono a (step a y) x (hge a y)
      have h2 := ih (a := step a y) (x := x) hmem
      exact ⟨le_trans h1.1 h2.1, le_trans h1.2 h2.2⟩

/-- Core bound for a complete canonical matrix, via the two-phase
pruned enumerator: the fold's value bounds every halting runtime of
`mat` (its completion is generated and simulated), and a simulated
`unknown` outcome makes the fold's undecided count positive. -/
lemma fold_bound_of_complete {fuel p f n : ℕ}
    (hp16 : p + 1 ≤ 16) (hP : p ≤ 32768) (hfuel : 1 + fuel * p < 32768)
    {mat : List (Fin (p + 1) → ℤ)}
    (hlen : mat.length = f) (htot : totalL1 mat = p) (hcan : CanFrom 1 mat)
    (hcomp : CompleteMat mat) (hx2 : HasX2Mat mat)
    (hhalt : HaltsInMat mat n) :
    (∀ n', decidePackedNoDen1 fuel (mat.map List.ofFn) = .halt n' →
      n' ≤ (computeFastPackedPruned fuel p f).val) ∧
    (decidePackedNoDen1 fuel (mat.map List.ofFn) = .unknown →
      0 < (computeFastPackedPruned fuel p f).undecCount) := by
  have hnegrows : ∀ r ∈ mat, ∃ j, r j < 0 := by
    intro r hr
    by_contra hcon
    push Not at hcon
    exact not_haltsInMat_of_denOne hr hcon ⟨n, hhalt⟩
  have hok : FastOk 0 0 false f p mat := by
    have h1 := FastOk_of_complete hp16 hcomp hx2 hnegrows
    rwa [hlen, htot] at h1
  obtain ⟨comp, hcompMem, hmap, hfields⟩ :=
    mem_genPackedCompletions f 1 p [] mat 0 0 false
      (by omega) (by norm_num) (le_refl p) (by omega)
      hlen htot hcan rfl rfl rfl hok hnegrows
  have hent : ∀ r ∈ mat, ∀ j : Fin (p + 1), (r j).natAbs ≤ p := by
    intro r hr j
    rw [← htot]
    exact natAbs_entry_le_totalL1 hr j
  have hpacked : comp.map (fun pr => (pr.posPacked, pr.negPacked)) =
      (mat.map List.ofFn).map
        (fun r => (posPackedList r, negPackedList r)) := by
    rw [← hmap, List.map_map]
    exact List.map_congr_left (fun pr hpr => by
      show (pr.posPacked, pr.negPacked) =
        (posPackedList pr.row, negPackedList pr.row)
      rw [(hfields pr hpr).1, (hfields pr hpr).2])
  have hpref : comp.reverse.reverse.map CanRow.row =
      mat.map List.ofFn := by
    rw [List.reverse_reverse]
    exact hmap
  have hsim := runSearchPacked_leaf_eq_decidePacked (fuel := fuel) (mat := mat)
    (prefRev := comp.reverse) hpacked hpref
  have hstep_mono : ∀ (a a' : FastResult) (x : List CanRow), FastLe a a' →
      FastLe ((fun (acc : FastResult) (mat : List CanRow) =>
        match runSearchPacked (mat.map fun (pr : CanRow) => (pr.posPacked, pr.negPacked))
            mat.reverse (biasConstOf (p + 1)) (p + 1) fuel
            (biasConstOf (p + 1) + 1) [biasConstOf (p + 1) + 1] 0 [] with
        | .halt n => { acc with val := max acc.val n }
        | .loop => acc
        | .unknown => { acc with undecCount := acc.undecCount + 1 }) a x)
        ((fun (acc : FastResult) (mat : List CanRow) =>
        match runSearchPacked (mat.map fun (pr : CanRow) => (pr.posPacked, pr.negPacked))
            mat.reverse (biasConstOf (p + 1)) (p + 1) fuel
            (biasConstOf (p + 1) + 1) [biasConstOf (p + 1) + 1] 0 [] with
        | .halt n => { acc with val := max acc.val n }
        | .loop => acc
        | .unknown => { acc with undecCount := acc.undecCount + 1 }) a' x) := by
    intro a a' x hle
    obtain ⟨h1, h2⟩ := hle
    cases hrun : runSearchPacked (x.map fun pr => (pr.posPacked, pr.negPacked))
        x.reverse (biasConstOf (p + 1)) (p + 1) fuel
        (biasConstOf (p + 1) + 1) [biasConstOf (p + 1) + 1] 0 [] <;>
      simp only [hrun] <;> refine ⟨?_, ?_⟩ <;> (try dsimp only) <;> omega
  have hstep_ge : ∀ (a : FastResult) (x : List CanRow),
      FastLe a ((fun (acc : FastResult) (mat : List CanRow) =>
        match runSearchPacked (mat.map fun (pr : CanRow) => (pr.posPacked, pr.negPacked))
            mat.reverse (biasConstOf (p + 1)) (p + 1) fuel
            (biasConstOf (p + 1) + 1) [biasConstOf (p + 1) + 1] 0 [] with
        | .halt n => { acc with val := max acc.val n }
        | .loop => acc
        | .unknown => { acc with undecCount := acc.undecCount + 1 }) a x) := by
    intro a x
    cases hrun : runSearchPacked (x.map fun pr => (pr.posPacked, pr.negPacked))
        x.reverse (biasConstOf (p + 1)) (p + 1) fuel
        (biasConstOf (p + 1) + 1) [biasConstOf (p + 1) + 1] 0 [] <;>
      simp only [hrun] <;> refine ⟨?_, ?_⟩ <;> (try dsimp only) <;> omega
  have hge := foldl_fast_ge_mem hstep_mono hstep_ge hcompMem
    (a := (⟨0, 0⟩ : FastResult)) (x := comp)
  have hfold : computeFastPackedPruned fuel p f =
      (genPackedCompletions (canRowTablePackedGrouped (p + 1) p)
        1 f p 0 0 false).foldl (fun (acc : FastResult) (mat : List CanRow) =>
        match runSearchPacked (mat.map fun (pr : CanRow) => (pr.posPacked, pr.negPacked))
            mat.reverse (biasConstOf (p + 1)) (p + 1) fuel
            (biasConstOf (p + 1) + 1) [biasConstOf (p + 1) + 1] 0 [] with
        | .halt n => { acc with val := max acc.val n }
        | .loop => acc
        | .unknown => { acc with undecCount := acc.undecCount + 1 }) ⟨0, 0⟩ :=
    rfl
  cases hdec : decidePackedNoDen1 fuel (mat.map List.ofFn) with
  | halt n' =>
    refine ⟨fun m hm => ?_, fun hu => by simp [hdec] at hu⟩
    injection hm with hm2
    subst hm2
    rw [hfold]
    have hstepval : ((fun (acc : FastResult) (mat : List CanRow) =>
        match runSearchPacked (mat.map fun (pr : CanRow) => (pr.posPacked, pr.negPacked))
            mat.reverse (biasConstOf (p + 1)) (p + 1) fuel
            (biasConstOf (p + 1) + 1) [biasConstOf (p + 1) + 1] 0 [] with
        | .halt n => { acc with val := max acc.val n }
        | .loop => acc
        | .unknown => { acc with undecCount := acc.undecCount + 1 })
        (⟨0, 0⟩ : FastResult) comp).val = n' := by
      simp only [hsim, hdec]
      exact Nat.max_eq_right (Nat.zero_le _)
    exact le_trans (le_of_eq hstepval.symm) hge.1
  | loop =>
    exfalso
    exact loop_of_decidePackedNoDen1 hP hfuel hent hdec ⟨n, hhalt⟩
  | unknown =>
    refine ⟨fun m hm => by simp [hdec] at hm, fun _ => ?_⟩
    rw [hfold]
    have hstepundec : ((fun (acc : FastResult) (mat : List CanRow) =>
        match runSearchPacked (mat.map fun (pr : CanRow) => (pr.posPacked, pr.negPacked))
            mat.reverse (biasConstOf (p + 1)) (p + 1) fuel
            (biasConstOf (p + 1) + 1) [biasConstOf (p + 1) + 1] 0 [] with
        | .halt n => { acc with val := max acc.val n }
        | .loop => acc
        | .unknown => { acc with undecCount := acc.undecCount + 1 })
        (⟨0, 0⟩ : FastResult) comp).undecCount = 1 := by
      simp [hsim, hdec]
    have h2 := hge.2
    rw [hstepundec] at h2
    omega


lemma le_of_attains_fastPruned {fuel p f v n : ℕ}
    (hval : (computeFastPackedPruned fuel p f).val = v)
    (hundec : (computeFastPackedPruned fuel p f).undecCount = 0)
    (hA : ∀ p' < p, BBFractran p' f ≤ (v : ℕ∞))
    (hB : ∀ p' < p, ∀ f' < f, BBFractran p' f' ≤ (v : ℕ∞))
    (hp16 : p + 1 ≤ 16) (hP : p ≤ 32768) (hfuel : 1 + fuel * p < 32768)
    (h : Attains p f n) : n ≤ v := by
  obtain ⟨prog, slot, hlen, hp, hpos, hhalt, hslotinj, hslot0, hslotprime,
    -, hmatlen, hmattot, hmathalt⟩ := exists_slot_matrix_of_attains h
  by_contra hnv
  have hcompProg : IsCompleteProg prog := by
    by_contra hc
    exact hnv (haltsIn_le_of_not_complete hpos hlen hp hhalt hA hB hc)
  obtain ⟨hcompMat0, hx2Mat0⟩ :=
    completeMat_map_rowOf hslotinj hslot0 hslotprime hpos hcompProg
  obtain ⟨σ, hσ0, hmemσ⟩ := exists_canon_perm hmatlen hmattot
  set mat' := permMat σ (prog.map (rowOf slot)) with hmat'def
  have hmat'Halt : HaltsInMat mat' n := HaltsInMat_perm hσ0 hmathalt
  have hmemCanon := mem_matsEnumCanon.mp hmemσ
  have hcanFrom : CanFrom 1 mat' :=
    canFrom_of_isCanonFrom 1 (isCanonFrom_one hmemCanon.2.2)
  have hcomp' : CompleteMat mat' := completeMat_permMat hσ0 hcompMat0
  have hx2' : HasX2Mat mat' := hasX2Mat_permMat hσ0 hx2Mat0
  have hent : ∀ r ∈ mat', ∀ j : Fin (p + 1), (r j).natAbs ≤ p := by
    intro r hr j
    rw [← hmemCanon.2.1]
    exact natAbs_entry_le_totalL1 hr j
  have hcore := fold_bound_of_complete hp16 hP hfuel hmemCanon.1
    hmemCanon.2.1 hcanFrom hcomp' hx2' hmat'Halt
  cases hdec : decidePackedNoDen1 fuel (mat'.map List.ofFn) with
  | halt n' =>
    have hle : n' ≤ v := by
      have h1 := hcore.1 n' hdec
      have h1' : n' ≤ (computeFastPackedPruned fuel p f).val := h1
      omega
    have huniq : n' = n :=
      matHaltsIn_unique (halt_of_decidePackedNoDen1 hP hfuel hent hdec)
        hmat'Halt
    omega
  | loop =>
    exact absurd ⟨n, hmat'Halt⟩
      (loop_of_decidePackedNoDen1 hP hfuel hent hdec)
  | unknown =>
    have h1 := hcore.2 hdec
    have h1' : 0 < (computeFastPackedPruned fuel p f).undecCount := h1
    omega

theorem BBFractran_eq_of_computeFastPackedPruned {fuel p f v : ℕ}
    (hval : (computeFastPackedPruned fuel p f).val = v)
    (hundec : (computeFastPackedPruned fuel p f).undecCount = 0)
    (hA : ∀ p' < p, BBFractran p' f ≤ (v : ℕ∞))
    (hB : ∀ p' < p, ∀ f' < f, BBFractran p' f' ≤ (v : ℕ∞))
    (hp16 : p + 1 ≤ 16) (hP : p ≤ 32768) (hfuel : 1 + fuel * p < 32768)
    (hchamp : Attains p f v) : BBFractran p f = (v : ℕ∞) := by
  apply le_antisymm
  · apply BBFractran_le
    intro n hn
    exact le_of_attains_fastPruned hval hundec hA hB hp16 hP hfuel hn
  · exact le_BBFractran hchamp

/-- Deletion bound, supremum form: an incomplete halting program at
exact `(p, f)` either runs `0` steps, or its runtime is at most the
`BBFractran` value at some entry `(p', f)` with `p' < p` (pos-only
prime deleted) or `(p', f')` with `p' < p`, `f' < f` (neg-only prime
deleted). -/
lemma le_max_of_not_complete {prog : List ℚ} {p f n : ℕ}
    (hpos : ∀ q ∈ prog, 0 < q) (hlen : prog.length = f)
    (hp : primesUsed prog = p) (hhalt : HaltsIn prog n)
    (hnot : ¬IsCompleteProg prog) :
    (n : ℕ∞) ≤ max (⨆ p', ⨆ _ : p' < p, BBFractran p' f)
      (⨆ p', ⨆ _ : p' < p, ⨆ f', ⨆ _ : f' < f, BBFractran p' f') := by
  by_cases hodd : CompleteOdd prog
  · have hden2 : ¬HasDen2Row prog :=
      fun hd2 => hnot ⟨hodd, hd2⟩
    by_cases hn : n = 0
    · subst hn
      exact zero_le
    · exfalso
      exact hden2 (exists_den_eq_two_of_haltsIn hpos hhalt
        (Nat.pos_of_ne_zero hn))
  · have hex : ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ≠ 2 ∧
        ¬(posOccurs prog ℓ ↔ negOccurs prog ℓ) := by
      by_contra hc
      apply hodd
      intro ℓ hℓ hℓ2
      by_contra hiff
      exact hc ⟨ℓ, hℓ, hℓ2, hiff⟩
    obtain ⟨ℓ, hℓ, hℓ2, hiff⟩ := hex
    by_cases hposocc : posOccurs prog ℓ
    · have hnegocc : ¬negOccurs prog ℓ :=
        fun hn => hiff (iff_of_true hposocc hn)
      have hden0 : ∀ q ∈ prog, q.den.factorization ℓ = 0 := by
        intro q hq
        by_contra hc
        exact hnegocc ⟨q, hq, hc⟩
      obtain ⟨prog', hlen', hp', hpos', hhalt'⟩ :=
        exists_of_posOnly hℓ hℓ2 hpos hden0 hposocc hhalt
      have hlt : primesUsed prog' < p := by omega
      have hle : (n : ℕ∞) ≤ BBFractran (primesUsed prog') f :=
        le_BBFractran ⟨prog', by rw [hlen', hlen], rfl, hpos', hhalt'⟩
      have h1 : BBFractran (primesUsed prog') f ≤
          ⨆ _ : primesUsed prog' < p, BBFractran (primesUsed prog') f :=
        le_iSup_of_le hlt le_rfl
      exact le_trans hle (le_trans
        (le_iSup_of_le (primesUsed prog') h1) (le_max_left _ _))
    · have hnegocc : negOccurs prog ℓ := by
        by_contra hn
        exact hiff (iff_of_false hposocc hn)
      have hnum0 : ∀ q ∈ prog, q.num.natAbs.factorization ℓ = 0 := by
        intro q hq
        by_contra hc
        exact hposocc ⟨q, hq, hc⟩
      obtain ⟨prog', hlen', hp', hpos', hhalt'⟩ :=
        exists_lt_of_negOnly hℓ2 hpos hnum0 hnegocc hhalt
      have hltp : primesUsed prog' < p := by omega
      have hltf : prog'.length < f := by omega
      have hle : (n : ℕ∞) ≤ BBFractran (primesUsed prog') prog'.length :=
        le_BBFractran ⟨prog', rfl, rfl, hpos', hhalt'⟩
      have h1 : BBFractran (primesUsed prog') prog'.length ≤
          ⨆ _ : prog'.length < f, BBFractran (primesUsed prog') prog'.length :=
        le_iSup_of_le hltf le_rfl
      have h2 : BBFractran (primesUsed prog') prog'.length ≤
          ⨆ f', ⨆ _ : f' < f, BBFractran (primesUsed prog') f' :=
        le_iSup_of_le prog'.length h1
      have h3 : BBFractran (primesUsed prog') prog'.length ≤
          ⨆ p', ⨆ _ : p' < p, ⨆ f', ⨆ _ : f' < f, BBFractran p' f' :=
        le_iSup_of_le (primesUsed prog') (le_iSup_of_le hltp h2)
      exact le_trans hle (le_trans h3 (le_max_right _ _))

/-- **Pruned fold upper bound, grid-free form.** Every attaining
runtime at `(p, f)` is at most the maximum of the pruned fold's value
(the attaining program is complete, so the fold's traversal finds its
canonical form) and the two smaller-grid suprema (the attaining
program is incomplete, so deletion reduces it to a smaller entry —
see `le_max_of_not_complete`).  No grid bounds are assumed; they are
only needed to identify this maximum with the fold value (see
`BBFractran_eq_of_computeFastPackedPruned_of_le`). -/
theorem BBFractran_le_of_computeFastPackedPruned_max {fuel p f : ℕ}
    (hundec : (computeFastPackedPruned fuel p f).undecCount = 0)
    (hp16 : p + 1 ≤ 16) (hP : p ≤ 32768) (hfuel : 1 + fuel * p < 32768) :
    BBFractran p f ≤ max ((computeFastPackedPruned fuel p f).val : ℕ∞)
      (max (⨆ p', ⨆ _ : p' < p, BBFractran p' f)
        (⨆ p', ⨆ _ : p' < p, ⨆ f', ⨆ _ : f' < f, BBFractran p' f')) := by
  unfold BBFractran
  apply iSup_le
  intro n
  apply iSup_le
  intro hn
  obtain ⟨prog, slot, hlen, hp, hpos, hhalt, hslotinj, hslot0, hslotprime,
    -, hmatlen, hmattot, hmathalt⟩ := exists_slot_matrix_of_attains hn
  by_cases hcompProg : IsCompleteProg prog
  · obtain ⟨hcompMat0, hx2Mat0⟩ :=
      completeMat_map_rowOf hslotinj hslot0 hslotprime hpos hcompProg
    obtain ⟨σ, hσ0, hmemσ⟩ := exists_canon_perm hmatlen hmattot
    set mat' := permMat σ (prog.map (rowOf slot)) with hmat'def
    have hmat'Halt : HaltsInMat mat' n := HaltsInMat_perm hσ0 hmathalt
    have hmemCanon := mem_matsEnumCanon.mp hmemσ
    have hcanFrom : CanFrom 1 mat' :=
      canFrom_of_isCanonFrom 1 (isCanonFrom_one hmemCanon.2.2)
    have hcomp' : CompleteMat mat' := completeMat_permMat hσ0 hcompMat0
    have hx2' : HasX2Mat mat' := hasX2Mat_permMat hσ0 hx2Mat0
    have hent : ∀ r ∈ mat', ∀ j : Fin (p + 1), (r j).natAbs ≤ p := by
      intro r hr j
      rw [← hmemCanon.2.1]
      exact natAbs_entry_le_totalL1 hr j
    have hcore := fold_bound_of_complete hp16 hP hfuel hmemCanon.1
      hmemCanon.2.1 hcanFrom hcomp' hx2' hmat'Halt
    cases hdec : decidePackedNoDen1 fuel (mat'.map List.ofFn) with
    | halt n' =>
      have hle : n' ≤ (computeFastPackedPruned fuel p f).val :=
        hcore.1 n' hdec
      have huniq : n' = n :=
        matHaltsIn_unique (halt_of_decidePackedNoDen1 hP hfuel hent hdec)
          hmat'Halt
      have hk : (n : ℕ∞) ≤ ((computeFastPackedPruned fuel p f).val : ℕ∞) := by
        rw [← huniq]
        exact_mod_cast hle
      exact le_trans hk (le_max_left _ _)
    | loop =>
      exact absurd ⟨n, hmat'Halt⟩
        (loop_of_decidePackedNoDen1 hP hfuel hent hdec)
    | unknown =>
      have h1 : 0 < (computeFastPackedPruned fuel p f).undecCount :=
        hcore.2 hdec
      omega
  · exact le_trans (le_max_of_not_complete hpos hlen hp hhalt
      hcompProg) (le_max_right _ _)

/-- Equality form: if in addition both smaller-grid suprema are at
most the fold value, and some program attains the fold value, then
`BBFractran p f` equals it.  (Without the suprema bounds the conclusion
is only the upper bound of
`BBFractran_le_of_computeFastPackedPruned_max`: the suprema can exceed
`BBFractran p f`, e.g. `BBFractran 5 2 = 4 > 3 = BBFractran 6 4`.) -/
theorem BBFractran_eq_of_computeFastPackedPruned_of_le {fuel p f v : ℕ}
    (hval : (computeFastPackedPruned fuel p f).val = v)
    (hundec : (computeFastPackedPruned fuel p f).undecCount = 0)
    (hp16 : p + 1 ≤ 16) (hP : p ≤ 32768) (hfuel : 1 + fuel * p < 32768)
    (hA : ∀ p' < p, BBFractran p' f ≤ (v : ℕ∞))
    (hB : ∀ p' < p, ∀ f' < f, BBFractran p' f' ≤ (v : ℕ∞))
    (hchamp : Attains p f v) : BBFractran p f = (v : ℕ∞) := by
  apply le_antisymm
  · have hle := BBFractran_le_of_computeFastPackedPruned_max
      hundec hp16 hP hfuel
    refine le_trans hle ?_
    rw [hval]
    apply max_le_iff.mpr
    refine ⟨le_rfl, max_le_iff.mpr ⟨?_, ?_⟩⟩
    · exact iSup_le fun p' => iSup_le fun hp' => hA p' hp'
    · exact iSup_le fun p' => iSup_le fun hp' =>
        iSup_le fun f' => iSup_le fun hf' => hB p' hp' f' hf'
  · exact le_BBFractran hchamp

lemma find?_erase_of_false {α : Type*} [DecidableEq α] (p : α → Bool) :
    ∀ (l : List α) (a : α), p a = false → (l.erase a).find? p = l.find? p := by
  intro l
  induction l with
  | nil => intro a _; simp
  | cons x xs ih =>
    intro a hpa
    by_cases hx : x = a
    · subst hx
      simp [List.erase_cons, List.find?_cons, hpa]
    · by_cases hpx : p x = true <;>
        simp [List.erase_cons, hx, List.find?_cons, hpx, ih a hpa]

lemma step_erase {prog : List ℚ} {q₀ : ℚ} {s : ℕ}
    (h : ¬ q₀.den ∣ s) :
    step (prog.erase q₀) s = step prog s := by
  unfold step
  rw [find?_erase_of_false _ prog q₀ (by exact decide_eq_false h)]

lemma run_erase {prog : List ℚ} {ℓ : ℕ} {q₀ : ℚ}
    (hpos : ∀ q ∈ prog, 0 < q)
    (hnum0 : ∀ q ∈ prog, q.num.natAbs.factorization ℓ = 0)
    (hq₀fact : q₀.den.factorization ℓ ≠ 0) :
    ∀ {k s t : ℕ}, s ≠ 0 → s.factorization ℓ = 0 → run prog k s = some t →
      step prog t = none →
      run (prog.erase q₀) k s = some t ∧ step (prog.erase q₀) t = none := by
  have hndvd : ∀ {s : ℕ}, s ≠ 0 → s.factorization ℓ = 0 → ¬ q₀.den ∣ s := by
    intro s hs hs0 hdvd
    have hle := (Nat.factorization_le_iff_dvd q₀.den_pos.ne' hs).mpr hdvd ℓ
    omega
  intro k
  induction k with
  | zero =>
    intro s t hs hs0 hrun hstepn
    have hst : s = t := Option.some.inj hrun
    subst hst
    rw [step_erase (hndvd hs hs0)]
    exact ⟨rfl, hstepn⟩
  | succ k ih =>
    intro s t hs hs0 hrun hstepn
    have hstep : ∃ s1, step prog s = some s1 ∧ run prog k s1 = some t := by
      have h2 : run prog (k + 1) s = (step prog s).bind (run prog k) := rfl
      rw [h2] at hrun
      exact Option.bind_eq_some_iff.mp hrun
    obtain ⟨s1, hstep1, hrun1⟩ := hstep
    have hs1ne : s1 ≠ 0 :=
      state_ne_zero_of_run hpos hs (by rw [run_one]; exact hstep1)
    have hs10 : s1.factorization ℓ = 0 := by
      obtain ⟨q, hqmem, hdvd, -, -, hfact⟩ :=
        step_arith hstep1 hs hpos (p := ℓ)
      have hden0 : q.den.factorization ℓ = 0 := by
        by_contra hc
        have hle := (Nat.factorization_le_iff_dvd q.den_pos.ne' hs).mpr hdvd ℓ
        omega
      have hnumq : q.num.natAbs.factorization ℓ = 0 := hnum0 q hqmem
      omega
    have hstep_erase : step (prog.erase q₀) s = some s1 := by
      rw [step_erase (hndvd hs hs0)]
      exact hstep1
    obtain ⟨h1, h2⟩ := ih hs1ne hs10 hrun1 hstepn
    refine ⟨?_, h2⟩
    have h2' : run (prog.erase q₀) (k + 1) s =
        (step (prog.erase q₀) s).bind (run (prog.erase q₀) k) := rfl
    rw [h2', hstep_erase]
    exact h1

/-- **Neg-only deletion, one fraction.** If `ℓ` occurs in some
denominator but in no numerator, deleting a single fraction whose
denominator contains `ℓ` (such a fraction is never applied, since no
reachable state contains `ℓ`) preserves the halting time, drops the
length by exactly `1`, and drops `primesUsed` by at least `1`. -/
lemma exists_erase_of_negOnly {prog : List ℚ} {ℓ n : ℕ} (hℓ2 : ℓ ≠ 2)
    (hpos : ∀ q ∈ prog, 0 < q)
    (hnum0 : ∀ q ∈ prog, q.num.natAbs.factorization ℓ = 0)
    (hdenEx : ∃ q ∈ prog, q.den.factorization ℓ ≠ 0)
    (hhalt : HaltsIn prog n) :
    ∃ prog', prog'.length = prog.length - 1 ∧
      primesUsed prog' < primesUsed prog ∧
      (∀ q ∈ prog', 0 < q) ∧ HaltsIn prog' n := by
  obtain ⟨q₀, hq₀mem, hq₀fact⟩ := hdenEx
  obtain ⟨t, hrun, hstepn⟩ := hhalt
  obtain ⟨hrun', hstepn'⟩ := run_erase hpos hnum0 hq₀fact
    (by norm_num) (factorization_two_of_ne hℓ2) hrun hstepn
  refine ⟨prog.erase q₀, List.length_erase_of_mem hq₀mem, ?_, ?_,
    t, hrun', hstepn'⟩
  · have hsum := List.sum_map_erase
      (f := fun q => omega q.num.natAbs + omega q.den) hq₀mem
    have hge : 1 ≤ omega q₀.num.natAbs + omega q₀.den := by
      have h1 : 1 ≤ omega q₀.den := one_le_omega_of_factorization_ne_zero hq₀fact
      omega
    unfold primesUsed at hsum ⊢
    omega
  · intro q hq
    exact hpos q (List.mem_of_mem_erase hq)

/-- Deletion bound, refined supremum form: an incomplete halting
program at exact `(p, f)` either runs `0` steps, or its runtime is at
most `BBFractran p' f` for some `p' < p` (pos-only prime deleted), or
at most `BBFractran p' (f - 1)` for some `p' < p` (one neg-only prime
fraction erased). -/
lemma le_max_of_not_complete_refined {prog : List ℚ} {p f n : ℕ}
    (hpos : ∀ q ∈ prog, 0 < q) (hlen : prog.length = f)
    (hp : primesUsed prog = p) (hhalt : HaltsIn prog n)
    (hnot : ¬IsCompleteProg prog) :
    (n : ℕ∞) ≤ max (⨆ p', ⨆ _ : p' < p, BBFractran p' f)
      (⨆ p', ⨆ _ : p' < p, BBFractran p' (f - 1)) := by
  by_cases hodd : CompleteOdd prog
  · have hden2 : ¬HasDen2Row prog :=
      fun hd2 => hnot ⟨hodd, hd2⟩
    by_cases hn : n = 0
    · subst hn
      exact zero_le
    · exfalso
      exact hden2 (exists_den_eq_two_of_haltsIn hpos hhalt
        (Nat.pos_of_ne_zero hn))
  · have hex : ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ≠ 2 ∧
        ¬(posOccurs prog ℓ ↔ negOccurs prog ℓ) := by
      by_contra hc
      apply hodd
      intro ℓ hℓ hℓ2
      by_contra hiff
      exact hc ⟨ℓ, hℓ, hℓ2, hiff⟩
    obtain ⟨ℓ, hℓ, hℓ2, hiff⟩ := hex
    by_cases hposocc : posOccurs prog ℓ
    · have hnegocc : ¬negOccurs prog ℓ :=
        fun hn => hiff (iff_of_true hposocc hn)
      have hden0 : ∀ q ∈ prog, q.den.factorization ℓ = 0 := by
        intro q hq
        by_contra hc
        exact hnegocc ⟨q, hq, hc⟩
      obtain ⟨prog', hlen', hp', hpos', hhalt'⟩ :=
        exists_of_posOnly hℓ hℓ2 hpos hden0 hposocc hhalt
      have hlt : primesUsed prog' < p := by omega
      have hle : (n : ℕ∞) ≤ BBFractran (primesUsed prog') f :=
        le_BBFractran ⟨prog', by rw [hlen', hlen], rfl, hpos', hhalt'⟩
      have h1 : BBFractran (primesUsed prog') f ≤
          ⨆ _ : primesUsed prog' < p, BBFractran (primesUsed prog') f :=
        le_iSup_of_le hlt le_rfl
      exact le_trans hle (le_trans
        (le_iSup_of_le (primesUsed prog') h1) (le_max_left _ _))
    · have hnegocc : negOccurs prog ℓ := by
        by_contra hn
        exact hiff (iff_of_false hposocc hn)
      have hnum0 : ∀ q ∈ prog, q.num.natAbs.factorization ℓ = 0 := by
        intro q hq
        by_contra hc
        exact hposocc ⟨q, hq, hc⟩
      obtain ⟨prog', hlen', hp', hpos', hhalt'⟩ :=
        exists_erase_of_negOnly hℓ2 hpos hnum0 hnegocc hhalt
      have hltp : primesUsed prog' < p := by omega
      have hlenf : prog'.length = f - 1 := by omega
      have hle : (n : ℕ∞) ≤ BBFractran (primesUsed prog') (f - 1) :=
        le_BBFractran ⟨prog', hlenf, rfl, hpos', hhalt'⟩
      have h1 : BBFractran (primesUsed prog') (f - 1) ≤
          ⨆ _ : primesUsed prog' < p, BBFractran (primesUsed prog') (f - 1) :=
        le_iSup_of_le hltp le_rfl
      exact le_trans hle (le_trans
        (le_iSup_of_le (primesUsed prog') h1) (le_max_right _ _))

/-- **Pruned fold upper bound, refined grid-free form.** Like
`BBFractran_le_of_computeFastPackedPruned_max`, but the second
supremum only ranges over the single smaller length `f - 1` (one
fraction deletion suffices for neg-only primes), which makes the
theorem applicable in cases like `(6, 4)` where the full grid-B
supremum exceeds the value. -/
theorem BBFractran_le_of_computeFastPackedPruned_max_refined
    {fuel p f : ℕ}
    (hundec : (computeFastPackedPruned fuel p f).undecCount = 0)
    (hp16 : p + 1 ≤ 16) (hP : p ≤ 32768) (hfuel : 1 + fuel * p < 32768) :
    BBFractran p f ≤ max ((computeFastPackedPruned fuel p f).val : ℕ∞)
      (max (⨆ p', ⨆ _ : p' < p, BBFractran p' f)
        (⨆ p', ⨆ _ : p' < p, BBFractran p' (f - 1))) := by
  unfold BBFractran
  apply iSup_le
  intro n
  apply iSup_le
  intro hn
  obtain ⟨prog, slot, hlen, hp, hpos, hhalt, hslotinj, hslot0, hslotprime,
    -, hmatlen, hmattot, hmathalt⟩ := exists_slot_matrix_of_attains hn
  by_cases hcompProg : IsCompleteProg prog
  · obtain ⟨hcompMat0, hx2Mat0⟩ :=
      completeMat_map_rowOf hslotinj hslot0 hslotprime hpos hcompProg
    obtain ⟨σ, hσ0, hmemσ⟩ := exists_canon_perm hmatlen hmattot
    set mat' := permMat σ (prog.map (rowOf slot)) with hmat'def
    have hmat'Halt : HaltsInMat mat' n := HaltsInMat_perm hσ0 hmathalt
    have hmemCanon := mem_matsEnumCanon.mp hmemσ
    have hcanFrom : CanFrom 1 mat' :=
      canFrom_of_isCanonFrom 1 (isCanonFrom_one hmemCanon.2.2)
    have hcomp' : CompleteMat mat' := completeMat_permMat hσ0 hcompMat0
    have hx2' : HasX2Mat mat' := hasX2Mat_permMat hσ0 hx2Mat0
    have hent : ∀ r ∈ mat', ∀ j : Fin (p + 1), (r j).natAbs ≤ p := by
      intro r hr j
      rw [← hmemCanon.2.1]
      exact natAbs_entry_le_totalL1 hr j
    have hcore := fold_bound_of_complete hp16 hP hfuel hmemCanon.1
      hmemCanon.2.1 hcanFrom hcomp' hx2' hmat'Halt
    cases hdec : decidePackedNoDen1 fuel (mat'.map List.ofFn) with
    | halt n' =>
      have hle : n' ≤ (computeFastPackedPruned fuel p f).val :=
        hcore.1 n' hdec
      have huniq : n' = n :=
        matHaltsIn_unique (halt_of_decidePackedNoDen1 hP hfuel hent hdec)
          hmat'Halt
      have hk : (n : ℕ∞) ≤ ((computeFastPackedPruned fuel p f).val : ℕ∞) := by
        rw [← huniq]
        exact_mod_cast hle
      exact le_trans hk (le_max_left _ _)
    | loop =>
      exact absurd ⟨n, hmat'Halt⟩
        (loop_of_decidePackedNoDen1 hP hfuel hent hdec)
    | unknown =>
      have h1 : 0 < (computeFastPackedPruned fuel p f).undecCount :=
        hcore.2 hdec
      omega
  · exact le_trans (le_max_of_not_complete_refined hpos hlen hp hhalt
      hcompProg) (le_max_right _ _)

/-- Equality form of the refined bound: if both suprema (the second
only at length `f - 1`) are at most the fold value, and some program
attains the fold value, then `BBFractran p f` equals it. -/
theorem BBFractran_eq_of_computeFastPackedPruned_of_le_refined
    {fuel p f v : ℕ}
    (hval : (computeFastPackedPruned fuel p f).val = v)
    (hundec : (computeFastPackedPruned fuel p f).undecCount = 0)
    (hp16 : p + 1 ≤ 16) (hP : p ≤ 32768) (hfuel : 1 + fuel * p < 32768)
    (hA : ∀ p' < p, BBFractran p' f ≤ (v : ℕ∞))
    (hB : ∀ p' < p, BBFractran p' (f - 1) ≤ (v : ℕ∞))
    (hchamp : Attains p f v) : BBFractran p f = (v : ℕ∞) := by
  apply le_antisymm
  · have hle := BBFractran_le_of_computeFastPackedPruned_max_refined
      hundec hp16 hP hfuel
    refine le_trans hle ?_
    rw [hval]
    apply max_le_iff.mpr
    refine ⟨le_refl _, max_le_iff.mpr ⟨?_, ?_⟩⟩
    · exact iSup_le fun p' => iSup_le fun hp' => hA p' hp'
    · exact iSup_le fun p' => iSup_le fun hp' => hB p' hp'
  · exact le_BBFractran hchamp

end Fractran
