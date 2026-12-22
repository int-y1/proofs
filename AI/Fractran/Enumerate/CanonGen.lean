import AI.Fractran.Enumerate.Canon
import Mathlib.Tactic

/-!
# Fractran busy beaver: direct generation of canonical matrices

Row-by-row canonicality: a row is canonical from threshold `nxt` if its
new prime slots (indices `≥ nxt`) form a contiguous
positive-then-negative block (`canRowProp`), with `nxt` advancing past
the new slots (`nextNxt`, via `Nat.findGreatest`).  This file proves
the threshold characterization `canRowProp_iff_thresh` and transports
first-appearance monotonicity of `IsCanon` row-by-row
(`canFrom_of_isCanonFrom`, via `IsCanonFrom`), as used by the fast
enumerator's generation completeness proof in
`Enumerate/FastProof.lean`.
-/

namespace Fractran

/-- Entry of a row at a natural index (`0` out of range). -/
def eOfRow {m : ℕ} (r : Fin m → ℤ) (j : ℕ) : ℤ :=
  if h : j < m then r ⟨j, h⟩ else 0

lemma eOfRow_of_lt {m : ℕ} (r : Fin m → ℤ) (j : ℕ) (h : j < m) :
    eOfRow r j = r ⟨j, h⟩ :=
  dite_eq_left h

/-- The next expected new slot after row `r` with threshold `nxt`:
one past the largest occurring slot `≥ nxt` (or `nxt` if none). -/
def nextNxt {m : ℕ} (nxt : ℕ) (r : Fin m → ℤ) : ℕ :=
  max nxt (Nat.findGreatest (fun j => nxt ≤ j ∧ eOfRow r j ≠ 0) (m - 1) + 1)

lemma nextNxt_ge {m nxt : ℕ} (r : Fin m → ℤ) : nxt ≤ nextNxt nxt r :=
  le_max_left _ _

lemma nextNxt_le {m nxt : ℕ} (hm : 0 < m) (hnxt : nxt ≤ m) (r : Fin m → ℤ) :
    nextNxt nxt r ≤ m := by
  unfold nextNxt
  refine max_le_iff.mpr ⟨hnxt, ?_⟩
  have h : Nat.findGreatest (fun j => nxt ≤ j ∧ eOfRow r j ≠ 0) (m - 1) ≤ m - 1 :=
    Nat.findGreatest_le _
  have hlt : Nat.findGreatest (fun j => nxt ≤ j ∧ eOfRow r j ≠ 0) (m - 1) < m :=
    lt_of_le_of_lt h (Nat.sub_lt hm one_pos)
  exact Nat.succ_le_of_lt hlt

lemma nextNxt_spec {m nxt : ℕ} {r : Fin m → ℤ} {j : Fin m}
    (h : nextNxt nxt r ≤ j.val) : r j = 0 := by
  by_contra hne
  have he : eOfRow r j.val = r j := by
    simp [eOfRow, j.isLt]
  have hP : nxt ≤ j.val ∧ eOfRow r j.val ≠ 0 :=
    ⟨le_trans (nextNxt_ge r) h, by rw [he]; exact hne⟩
  have hle : j.val ≤ Nat.findGreatest (fun j => nxt ≤ j ∧ eOfRow r j ≠ 0) (m - 1) :=
    Nat.le_findGreatest (by have := j.isLt; omega) hP
  unfold nextNxt at h
  omega

/-- A row is canonical from threshold `nxt` if its new slots (`≥ nxt`) are
downward-closed contiguous and occur positive-before-negative. -/
def canRowProp {m : ℕ} (nxt : ℕ) (r : Fin m → ℤ) : Prop :=
  (∀ a b : Fin m, nxt ≤ a.val → a ≤ b → r b ≠ 0 → r a ≠ 0) ∧
    (∀ a b : Fin m, nxt ≤ a.val → a < b → r a < 0 → ¬0 < r b)

/-- Decidable form of `canRowProp` (used in the shared row table). -/
lemma le_foldrMax_of_mem {x : ℤ} {l : List ℤ} (hx : x ∈ l) :
    x ≤ l.foldr max (-1) := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_max_left _ _
    · exact le_trans (ih hx) (le_max_right _ _)

lemma foldrMax_eq_or_mem (l : List ℤ) :
    l.foldr max (-1) = -1 ∨ l.foldr max (-1) ∈ l := by
  induction l with
  | nil => exact Or.inl rfl
  | cons a l ih =>
    simp only [List.foldr_cons]
    rcases max_choice a (l.foldr max (-1)) with h | h
    · exact Or.inr (by rw [h]; exact List.mem_cons_self)
    · rcases ih with ih | ih
      · exact Or.inl (by rw [h, ih])
      · exact Or.inr (by rw [h]; exact List.mem_cons_of_mem _ ih)

/-- Largest gap index (zero slot with an occurring slot above it), or `-1`. -/
def threshGap {m : ℕ} (r : Fin m → ℤ) : ℤ :=
  ((List.finRange m).filterMap (fun j =>
    if r j = 0 ∧ (List.finRange m).any (fun k => decide (j.val < k.val ∧ r k ≠ 0))
      then some (j.val : ℤ) else none)).foldr max (-1)

/-- Largest negative index below `b`, or `-1`. -/
def prevNegMax {m : ℕ} (r : Fin m → ℤ) (b : Fin m) : ℤ :=
  ((List.finRange m).filterMap (fun a =>
    if a.val < b.val ∧ r a < 0 then some (a.val : ℤ) else none)).foldr max (-1)

/-- Largest negative-before-positive obstruction, or `-1`. -/
def threshPhase {m : ℕ} (r : Fin m → ℤ) : ℤ :=
  ((List.finRange m).filterMap (fun b =>
    if 0 < r b then some (prevNegMax r b) else none)).foldr max (-1)

/-- Single threshold summarizing `canRowProp`: `canRowProp nxt r` iff
`(nxt : ℤ) > thresh r`. -/
def thresh {m : ℕ} (r : Fin m → ℤ) : ℤ :=
  max (threshGap r) (threshPhase r)

lemma threshGap_iff {m nxt : ℕ} {r : Fin m → ℤ} :
    (nxt : ℤ) > threshGap r ↔
      ∀ a b : Fin m, nxt ≤ a.val → a ≤ b → r b ≠ 0 → r a ≠ 0 := by
  constructor
  · intro h a b ha hab hb
    by_contra hra
    have hra0 : r a = 0 := by simpa using hra
    rcases eq_or_lt_of_le hab with heq | hlt
    · subst heq
      exact hb hra0
    · have hmem : (a.val : ℤ) ∈ (List.finRange m).filterMap (fun j =>
          if r j = 0 ∧ (List.finRange m).any (fun k => decide (j.val < k.val ∧ r k ≠ 0))
            then some (j.val : ℤ) else none) := by
        rw [List.mem_filterMap]
        refine ⟨a, List.mem_finRange a, ?_⟩
        have hany : (List.finRange m).any
            (fun k => decide (a.val < k.val ∧ r k ≠ 0)) = true := by
          rw [List.any_eq_true]
          exact ⟨b, List.mem_finRange b, by simp [hlt, hb]⟩
        simp only [hra0, hany]
        simp
      have hle := le_foldrMax_of_mem hmem
      have hcast : (nxt : ℤ) ≤ (a.val : ℤ) := by exact_mod_cast ha
      unfold threshGap at h
      omega
  · intro h
    by_contra hle
    have hge : (nxt : ℤ) ≤ threshGap r := not_lt.mp hle
    unfold threshGap at hge
    rcases foldrMax_eq_or_mem _ with h1 | h1
    · rw [h1] at hge
      have : (0 : ℤ) ≤ (nxt : ℤ) := Int.natCast_nonneg _
      omega
    · rw [List.mem_filterMap] at h1
      obtain ⟨j, -, hj⟩ := h1
      by_cases hjc : r j = 0 ∧ (List.finRange m).any
          (fun k => decide (j.val < k.val ∧ r k ≠ 0)) = true
      · rw [ite_eq_left hjc] at hj
        injection hj with hjval
        obtain ⟨hj0, hjany⟩ := hjc
        rw [List.any_eq_true] at hjany
        obtain ⟨k, -, hk⟩ := hjany
        simp only [decide_eq_true_eq] at hk
        have hkj : j.val ≤ k.val := hk.1.le
        have hcast : nxt ≤ j.val := by
          have : (nxt : ℤ) ≤ (j.val : ℤ) := by rw [hjval]; exact hge
          exact_mod_cast this
        exact h j k hcast hkj hk.2 hj0
      · rw [ite_eq_right (by simpa using hjc)] at hj
        simp at hj

lemma threshPhase_iff {m nxt : ℕ} {r : Fin m → ℤ} :
    (nxt : ℤ) > threshPhase r ↔
      ∀ a b : Fin m, nxt ≤ a.val → a < b → r a < 0 → ¬0 < r b := by
  constructor
  · intro h a b ha hablt haneg hbpos
    have hmem : prevNegMax r b ∈ (List.finRange m).filterMap (fun b' =>
        if 0 < r b' then some (prevNegMax r b') else none) := by
      rw [List.mem_filterMap]
      exact ⟨b, List.mem_finRange b, by simp [hbpos]⟩
    have hle1 := le_foldrMax_of_mem hmem
    have hmem2 : (a.val : ℤ) ∈ (List.finRange m).filterMap (fun a' =>
        if a'.val < b.val ∧ r a' < 0 then some (a'.val : ℤ) else none) := by
      rw [List.mem_filterMap]
      exact ⟨a, List.mem_finRange a, by simp [hablt, haneg]⟩
    have hle2 : (a.val : ℤ) ≤ prevNegMax r b := le_foldrMax_of_mem hmem2
    have hcast : (nxt : ℤ) ≤ (a.val : ℤ) := by exact_mod_cast ha
    unfold threshPhase at h
    omega
  · intro h
    by_contra hle
    have hge : (nxt : ℤ) ≤ threshPhase r := not_lt.mp hle
    unfold threshPhase at hge
    rcases foldrMax_eq_or_mem _ with h1 | h1
    · rw [h1] at hge
      have : (0 : ℤ) ≤ (nxt : ℤ) := Int.natCast_nonneg _
      omega
    · rw [List.mem_filterMap] at h1
      obtain ⟨b, -, hb⟩ := h1
      by_cases hbpos : 0 < r b
      · rw [ite_eq_left hbpos] at hb
        injection hb with hbval
        have hprev : (nxt : ℤ) ≤ prevNegMax r b := by rw [hbval]; exact hge
        have hprevne : prevNegMax r b ≠ -1 := by
          intro hc
          rw [hc] at hprev
          have : (0 : ℤ) ≤ (nxt : ℤ) := Int.natCast_nonneg _
          omega
        have hmem := foldrMax_eq_or_mem
          ((List.finRange m).filterMap (fun a' =>
            if a'.val < b.val ∧ r a' < 0 then some (a'.val : ℤ) else none))
        unfold prevNegMax at hprevne hmem
        rcases hmem with hm | hm
        · exact hprevne hm
        · rw [List.mem_filterMap] at hm
          obtain ⟨a, -, ha⟩ := hm
          by_cases hac : a.val < b.val ∧ r a < 0
          · rw [ite_eq_left hac] at ha
            injection ha with haval
            have ha2 : nxt ≤ a.val := by
              have : (nxt : ℤ) ≤ (a.val : ℤ) := by rw [haval]; exact hprev
              exact_mod_cast this
            exact h a b ha2 hac.1 hac.2 hbpos
          · rw [ite_eq_right hac] at ha
            simp at ha
      · rw [ite_eq_right hbpos] at hb
        simp at hb

lemma canRowProp_iff_thresh {m nxt : ℕ} {r : Fin m → ℤ} :
    canRowProp nxt r ↔ (nxt : ℤ) > thresh r := by
  unfold canRowProp thresh
  constructor
  · intro h
    have h1 := threshGap_iff.mpr h.1
    have h2 := threshPhase_iff.mpr h.2
    omega
  · intro h
    exact ⟨threshGap_iff.mp (by omega), threshPhase_iff.mp (by omega)⟩

/-- Shared-index-list variants of the threshold computations: entries
`(slot, value)` are materialized once per row and shared across all
threshold subcomputations (definitionally equal to the `finRange`
versions). -/
def threshWith {m : ℕ} (idxs : List (Fin m)) (r : Fin m → ℤ) : ℤ :=
  let entries := idxs.map (fun j => (j, r j))
  max ((entries.filterMap (fun je =>
      if je.2 = 0 ∧ entries.any (fun ke => decide (je.1.val < ke.1.val ∧ ke.2 ≠ 0))
        then some (je.1.val : ℤ) else none)).foldr max (-1))
    ((entries.filterMap (fun be =>
      if 0 < be.2 then
        some ((entries.filterMap (fun ae =>
          if ae.1.val < be.1.val ∧ ae.2 < 0
            then some (ae.1.val : ℤ) else none)).foldr max (-1))
      else none)).foldr max (-1))

lemma threshWith_finRange {m : ℕ} (r : Fin m → ℤ) :
    threshWith (List.finRange m) r = thresh r := by
  simp only [threshWith, thresh, threshGap, threshPhase, prevNegMax,
    List.filterMap_map, List.any_map, Function.comp_def]

/-- Row-by-row canonicality from threshold `nxt`. -/
def CanFrom {m : ℕ} (nxt : ℕ) : List (Fin m → ℤ) → Prop
  | [] => True
  | r :: rest => canRowProp nxt r ∧ CanFrom (nextNxt nxt r) rest

/-- First-appearance monotonicity above threshold `nxt`. -/
def IsCanonFrom {m : ℕ} (nxt : ℕ) (mat : List (Fin m → ℤ)) : Prop :=
  ∀ a b : Fin m, nxt ≤ a.val → a ≤ b → firstKey mat a ≤ firstKey mat b

lemma firstKey_cons_pos {m : ℕ} {r : Fin m → ℤ} {rest : List (Fin m → ℤ)}
    {j : Fin m} (h : 0 < r j) : firstKey (r :: rest) j = j.val := by
  have h0 : firstIdx (r :: rest) j = 0 := by
    rw [firstIdx_cons]
    exact ite_eq_left (ne_of_gt h)
  unfold firstKey blockKey
  rw [h0, List.getD_cons_zero, ite_eq_right (by omega : ¬r j < 0)]
  simp

lemma firstKey_cons_neg {m : ℕ} {r : Fin m → ℤ} {rest : List (Fin m → ℤ)}
    {j : Fin m} (h : r j < 0) : firstKey (r :: rest) j = m + j.val := by
  have h0 : firstIdx (r :: rest) j = 0 := by
    rw [firstIdx_cons]
    exact ite_eq_left (ne_of_lt h)
  unfold firstKey blockKey
  rw [h0, List.getD_cons_zero, ite_eq_left h]
  simp

lemma firstKey_cons_eq_zero_ge {m : ℕ} {r : Fin m → ℤ}
    {rest : List (Fin m → ℤ)} {j : Fin m} (h : r j = 0) :
    2 * m ≤ firstKey (r :: rest) j := by
  have hfi : 1 ≤ firstIdx (r :: rest) j := by
    rw [firstIdx_cons, ite_eq_right (by simp [h])]
    omega
  have hblock : 2 ≤ blockKey (r :: rest) j := by
    unfold blockKey
    omega
  unfold firstKey
  have hmul := Nat.mul_le_mul_right m hblock
  omega

lemma firstKey_cons_eq_zero {m : ℕ} {r : Fin m → ℤ}
    {rest : List (Fin m → ℤ)} {j : Fin m} (h : r j = 0) :
    firstKey (r :: rest) j = firstKey rest j + 2 * m := by
  have hfi : firstIdx (r :: rest) j = firstIdx rest j + 1 := by
    rw [firstIdx_cons, ite_eq_right (by simp [h])]
  unfold firstKey blockKey
  rw [hfi, List.getD_cons_succ]
  by_cases hlt : firstIdx rest j < rest.length <;> simp [hlt] <;> ring

/-- `IsCanon` is `IsCanonFrom 1`. -/
lemma isCanonFrom_one {p : ℕ} {mat : List (Fin (p + 1) → ℤ)}
    (h : IsCanon mat) : IsCanonFrom 1 mat := by
  intro a b ha hab
  have ha0 : a ≠ 0 := by
    intro h0
    rw [h0] at ha
    simp at ha
  have hb0 : b ≠ 0 := by
    intro h0
    have hle : a.val ≤ b.val := hab
    rw [h0] at hle
    simp at hle
    omega
  have hle : a.pred ha0 ≤ b.pred hb0 := by
    have h1 : (a.pred ha0).val ≤ (b.pred hb0).val := by
      simp [Fin.pred]
      omega
    exact h1
  have := h (a.pred ha0) (b.pred hb0) hle
  rwa [Fin.succ_pred, Fin.succ_pred] at this

/-- First-appearance monotonicity implies row-by-row canonicality. -/
lemma canFrom_of_isCanonFrom {m : ℕ} :
    ∀ (nxt : ℕ) {mat : List (Fin m → ℤ)},
      IsCanonFrom nxt mat → CanFrom nxt mat := by
  intro nxt mat
  induction mat generalizing nxt with
  | nil => intro _; trivial
  | cons r rest ih =>
    intro hmono
    refine ⟨⟨?_, ?_⟩, ih (nxt := nextNxt nxt r) ?_⟩
    · -- Contiguity of new slots in `r`.
      intro a b ha hab hbne
      by_contra hane
      have hra : r a = 0 := by simpa using hane
      have hkeya : 2 * m ≤ firstKey (r :: rest) a := firstKey_cons_eq_zero_ge hra
      have hkeyb : firstKey (r :: rest) b < 2 * m := by
        rcases lt_trichotomy (r b) 0 with hneg | hzero | hpos
        · rw [firstKey_cons_neg hneg]
          have := b.isLt
          omega
        · exact absurd hzero hbne
        · rw [firstKey_cons_pos hpos]
          have := b.isLt
          omega
      have hle := hmono a b ha hab
      omega
    · -- Positive-before-negative phases in `r`.
      intro a b ha hablt haneg hbpos
      have hkeya : firstKey (r :: rest) a = m + a.val := firstKey_cons_neg haneg
      have hkeyb : firstKey (r :: rest) b = b.val := firstKey_cons_pos hbpos
      have hle := hmono a b ha hablt.le
      have := b.isLt
      omega
    · -- Tail monotonicity above `nextNxt`.
      intro a b ha hab
      have hra : r a = 0 := nextNxt_spec ha
      have hrb : r b = 0 := nextNxt_spec (le_trans ha hab)
      have hle := hmono a b (le_trans (nextNxt_ge r) ha) hab
      rw [firstKey_cons_eq_zero hra, firstKey_cons_eq_zero hrb] at hle
      omega

lemma nextNxt_le_of_canRow {m nxt : ℕ} (hnxt : 1 ≤ nxt) {r : Fin m → ℤ}
    (hcan : canRowProp nxt r) : nextNxt nxt r ≤ nxt + rowL1 r := by
  classical
  unfold nextNxt
  by_cases hocc : ∃ j : Fin m, nxt ≤ j.val ∧ r j ≠ 0
  · obtain ⟨j0, hj0ge, hj0ne⟩ := hocc
    have hm : 0 < m := Nat.pos_of_ne_zero (fun h => by rw [h] at j0; exact absurd j0.isLt (by simp))
    have hfgP : nxt ≤ Nat.findGreatest (fun j => nxt ≤ j ∧ eOfRow r j ≠ 0) (m - 1) ∧
        eOfRow r (Nat.findGreatest (fun j => nxt ≤ j ∧ eOfRow r j ≠ 0) (m - 1)) ≠ 0 := by
      have hle : j0.val ≤ m - 1 := by have := j0.isLt; omega
      have hP0 : nxt ≤ j0.val ∧ eOfRow r j0.val ≠ 0 := by
        refine ⟨hj0ge, ?_⟩
        simp [eOfRow, j0.isLt, hj0ne]
      exact Nat.findGreatest_spec (P := fun j => nxt ≤ j ∧ eOfRow r j ≠ 0) hle hP0
    obtain ⟨hfgge, hfgne⟩ := hfgP
    set fg := Nat.findGreatest (fun j => nxt ≤ j ∧ eOfRow r j ≠ 0) (m - 1) with hfgdef
    have hfglt : fg < m := by
      have h1 := Nat.findGreatest_le (m - 1) (P := fun j => nxt ≤ j ∧ eOfRow r j ≠ 0)
      omega
    have hfgocc : r ⟨fg, hfglt⟩ ≠ 0 := by
      have : eOfRow r fg ≠ 0 := hfgne
      simpa [eOfRow, hfglt] using this
    -- All slots in [nxt, fg] occur (downward closure).
    have hocc_interval : ∀ a : Fin m, nxt ≤ a.val → a.val ≤ fg → r a ≠ 0 := by
      intro a ha1 ha2
      exact hcan.1 a ⟨fg, hfglt⟩ ha1 (by exact ha2) hfgocc
    -- Count: rowL1 ≥ number of slots in [nxt, fg], each contributing ≥ 1.
    have hcard : (Finset.univ.filter (fun j : Fin m => nxt ≤ j.val ∧ j.val ≤ fg)).card =
        fg - nxt + 1 := by
      have hcard0 : (Finset.univ.filter (fun j : Fin m => nxt ≤ j.val ∧ j.val ≤ fg)).card =
          (Finset.Icc nxt fg).card := by
        apply Finset.card_bij (fun j _ => j.val)
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact Finset.mem_Icc.mpr ⟨hj.1, hj.2⟩
        · intro j1 _ j2 _ h
          exact Fin.ext h
        · intro k hk
          simp only [Finset.mem_Icc] at hk
          refine ⟨⟨k, by omega⟩, by simp [hk.1, hk.2], rfl⟩
      rw [hcard0, Nat.card_Icc]
      omega
    have hsumge : fg - nxt + 1 ≤ rowL1 r := by
      have h1 : (∑ j ∈ Finset.univ.filter (fun j : Fin m => nxt ≤ j.val ∧ j.val ≤ fg), 1) ≤
          ∑ j ∈ Finset.univ.filter (fun j : Fin m => nxt ≤ j.val ∧ j.val ≤ fg),
            (r j).natAbs := by
        apply Finset.sum_le_sum
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact Int.natAbs_pos.mpr (hocc_interval j hj.1 hj.2)
      simp only [Finset.sum_const, smul_eq_mul, mul_one, hcard] at h1
      have h2 : (∑ j ∈ Finset.univ.filter (fun j : Fin m => nxt ≤ j.val ∧ j.val ≤ fg),
            (r j).natAbs) ≤ rowL1 r := by
        rw [rowL1_eq_sum]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun j _ _ => Nat.zero_le _)
      omega
    omega
  · -- No occurring slot ≥ nxt: findGreatest = 0, so nextNxt = max nxt 1 = nxt.
    have hfg0 : Nat.findGreatest (fun j => nxt ≤ j ∧ eOfRow r j ≠ 0) (m - 1) = 0 := by
      by_contra hne
      by_cases hex : ∃ j ≤ m - 1, nxt ≤ j ∧ eOfRow r j ≠ 0
      · obtain ⟨j, hjle, hjP⟩ := hex
        have hspec : nxt ≤ Nat.findGreatest (fun j => nxt ≤ j ∧ eOfRow r j ≠ 0) (m - 1) ∧
            eOfRow r (Nat.findGreatest (fun j => nxt ≤ j ∧ eOfRow r j ≠ 0) (m - 1)) ≠ 0 :=
          Nat.findGreatest_spec (P := fun j => nxt ≤ j ∧ eOfRow r j ≠ 0) hjle hjP
        have hle := Nat.findGreatest_le (m - 1)
          (P := fun j => nxt ≤ j ∧ eOfRow r j ≠ 0)
        have hfglt : Nat.findGreatest (fun j => nxt ≤ j ∧ eOfRow r j ≠ 0) (m - 1) < m := by
          rcases Nat.eq_zero_or_pos m with rfl | hmpos
          · exfalso
            have hfgz : Nat.findGreatest (fun j => nxt ≤ j ∧ eOfRow r j ≠ 0) (0 - 1) = 0 := by
              omega
            rw [hfgz] at hspec
            exact hspec.2 (dite_eq_right (Nat.not_lt_zero 0))
          · omega
        exact hocc ⟨⟨_, hfglt⟩, hspec.1, by
          have h2 := hspec.2
          rw [eOfRow_of_lt _ _ hfglt] at h2
          exact h2⟩
      · exfalso
        apply hne
        rw [Nat.findGreatest_eq_zero_iff]
        intro j hj0 hjle
        by_contra hc
        exact hex ⟨j, hjle, hc⟩
    omega

lemma getD_map_range {α : Type*} {n : ℕ} {f : ℕ → α} {k : ℕ}
    (hk : k < n) (d : α) :
    ((List.range n).map f).getD k d = f k := by
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simp [hk])]
  simp

end Fractran
