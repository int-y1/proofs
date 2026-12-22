import AI.Fractran.Enumerate.Basic
import AI.Fractran.Bounded.Matrix
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic

/-!
# Fractran busy beaver: prime-renaming symmetry (canonical matrices)

Odd prime slots are interchangeable: permuting coordinates `1, 2, …`
(slot `0` is the start prime `2` and stays fixed) does not change halting
(`HaltsInMat_perm`).  Every matrix therefore has a *canonical* representative
whose odd slots appear in first-appearance order
(`IsCanon`, `exists_canon`).  The enumerator `matsEnumCanon` keeps exactly
these representatives — for `(5, 3)` that is 18,708 of the 511,668 matrices
in `matsEnum` (the same symmetry slice as the C++ enumerator's
"columns in nonincreasing order" prune, in first-appearance normal form).
-/

namespace Fractran

/-- Permute the coordinates of a row by `σ`. -/
def permRow {m : ℕ} (σ : Fin m → Fin m) (r : Fin m → ℤ) : Fin m → ℤ :=
  fun j => r (σ j)

/-- Permute the coordinates of every row of a matrix by `σ`. -/
def permMat {m : ℕ} (σ : Fin m → Fin m) (mat : List (Fin m → ℤ)) :
    List (Fin m → ℤ) :=
  mat.map (permRow σ)

lemma matStep_perm {c : ℕ} {σ : Equiv.Perm (Fin (c + 1))} :
    ∀ (mat : List (Fin (c + 1) → ℤ)) (s : MatState c),
      matStep (permMat σ mat) (s ∘ σ) = (matStep mat s).map (· ∘ σ) := by
  intro mat s
  have happ : ∀ r : Fin (c + 1) → ℤ,
      (∀ j, 0 ≤ ((s ∘ σ) j : ℤ) + permRow σ r j) ↔
        ∀ j, 0 ≤ (s j : ℤ) + r j := by
    intro r
    constructor
    · intro h j
      obtain ⟨k, hk⟩ := σ.surjective j
      have hk2 := h k
      simpa [permRow, Function.comp_def, hk] using hk2
    · intro h j
      have hj := h (σ j)
      simpa [permRow, Function.comp_def] using hj
  have hfind : (permMat σ mat).find?
        (fun r => decide (∀ j, 0 ≤ ((s ∘ σ) j : ℤ) + r j)) =
      (mat.find? (fun r => decide (∀ j, 0 ≤ (s j : ℤ) + r j))).map
        (permRow σ) := by
    unfold permMat
    rw [List.find?_map]
    congr 1
    congr 1
    funext r
    exact decide_eq_decide.mpr (happ r)
  unfold matStep
  rw [hfind]
  simp only [Option.map_map, Function.comp_def]
  congr 1

lemma matRun_perm {c : ℕ} {σ : Equiv.Perm (Fin (c + 1))} :
    ∀ (k : ℕ) (mat : List (Fin (c + 1) → ℤ)) (s : MatState c),
      matRun (permMat σ mat) k (s ∘ σ) = (matRun mat k s).map (· ∘ σ) := by
  intro k
  induction k with
  | zero => intro mat s; simp [matRun]
  | succ k ih =>
    intro mat s
    simp only [matRun, matStep_perm, Option.bind_map, Option.map_bind]
    congr 1
    funext a
    exact ih mat a

lemma matInit_comp_perm {c : ℕ} {σ : Equiv.Perm (Fin (c + 1))}
    (hσ : σ 0 = 0) : matInit c ∘ σ = matInit c := by
  funext j
  have hiff : (σ j = 0) ↔ j = 0 := by
    constructor
    · intro hj
      apply σ.injective
      rw [hj, hσ]
    · intro hj
      rw [hj, hσ]
  simp [matInit, hiff]

lemma HaltsInMat_perm {c : ℕ} {σ : Equiv.Perm (Fin (c + 1))} (hσ : σ 0 = 0)
    {mat : List (Fin (c + 1) → ℤ)} {k : ℕ} (h : HaltsInMat mat k) :
    HaltsInMat (permMat σ mat) k := by
  obtain ⟨t, hrun, hstep⟩ := h
  refine ⟨t ∘ σ, ?_, ?_⟩
  · rw [← matInit_comp_perm hσ, matRun_perm, hrun]
    simp
  · rw [matStep_perm, hstep]
    simp

lemma rowL1_permRow {m : ℕ} {σ : Equiv.Perm (Fin m)} (r : Fin m → ℤ) :
    rowL1 (permRow σ r) = rowL1 r := by
  rw [rowL1_eq_sum, rowL1_eq_sum]
  exact Equiv.sum_comp σ (fun j => (r j).natAbs)

lemma totalL1_permMat {m : ℕ} {σ : Equiv.Perm (Fin m)}
    (mat : List (Fin m → ℤ)) :
    totalL1 (permMat σ mat) = totalL1 mat := by
  unfold totalL1 permMat
  rw [List.map_map]
  congr 1
  exact List.map_congr_left (fun r _ => rowL1_permRow r)

/-- Extend a permutation of the odd slots `Fin p` to `Fin (p+1)`, fixing `0`. -/
def extendPerm {p : ℕ} (τ : Equiv.Perm (Fin p)) : Equiv.Perm (Fin (p + 1)) where
  toFun j := if h : j = 0 then 0 else Fin.succ (τ (Fin.pred j h))
  invFun j := if h : j = 0 then 0 else Fin.succ (τ.symm (Fin.pred j h))
  left_inv j := by
    by_cases h : j = 0
    · simp [h]
    · simp [h, Fin.succ_pred]
  right_inv j := by
    by_cases h : j = 0
    · simp [h]
    · simp [h, Fin.succ_pred]

lemma extendPerm_zero {p : ℕ} (τ : Equiv.Perm (Fin p)) :
    extendPerm τ 0 = 0 := by simp [extendPerm]

lemma extendPerm_succ {p : ℕ} (τ : Equiv.Perm (Fin p)) (k : Fin p) :
    extendPerm τ (Fin.succ k) = Fin.succ (τ k) := by
  simp [extendPerm, Fin.succ_ne_zero, Fin.pred_succ]

/-- Does slot `j` occur (with nonzero exponent) in some row? -/
def slotOccurs {m : ℕ} (mat : List (Fin m → ℤ)) (j : Fin m) : Bool :=
  mat.any fun r => decide (r j ≠ 0)

lemma slotOccurs_eq_true_iff {m : ℕ} {mat : List (Fin m → ℤ)} {j : Fin m} :
    slotOccurs mat j = true ↔ ∃ r ∈ mat, r j ≠ 0 := by
  simp [slotOccurs, List.any_eq_true]

lemma slotOccurs_eq_false_iff {m : ℕ} {mat : List (Fin m → ℤ)} {j : Fin m} :
    slotOccurs mat j = false ↔ ∀ r ∈ mat, r j = 0 := by
  simp [slotOccurs, List.any_eq_false]

/-- Index of the first row in which slot `j` occurs (`mat.length` if none). -/
def firstIdx {m : ℕ} (mat : List (Fin m → ℤ)) (j : Fin m) : ℕ :=
  mat.findIdx fun r => decide (r j ≠ 0)

lemma firstIdx_cons {m : ℕ} (r : Fin m → ℤ) (rest : List (Fin m → ℤ))
    (j : Fin m) :
    firstIdx (r :: rest) j = if r j ≠ 0 then 0 else firstIdx rest j + 1 := by
  unfold firstIdx
  rw [List.findIdx_cons]
  by_cases h : r j ≠ 0 <;> simp [h]

lemma firstIdx_eq_length_of_not_occurs {m : ℕ} {mat : List (Fin m → ℤ)}
    {j : Fin m} (h : slotOccurs mat j = false) :
    firstIdx mat j = mat.length := by
  induction mat with
  | nil => rfl
  | cons r rest ih =>
    rw [slotOccurs_eq_false_iff] at h
    have h1 : r j = 0 := h r (by simp)
    have h2 : slotOccurs rest j = false :=
      slotOccurs_eq_false_iff.mpr (fun x hx => h x (List.mem_cons_of_mem r hx))
    rw [firstIdx_cons, ite_eq_right (by simp [h1]), ih h2]
    simp

lemma firstIdx_lt_length_of_occurs {m : ℕ} {mat : List (Fin m → ℤ)}
    {j : Fin m} (h : slotOccurs mat j = true) :
    firstIdx mat j < mat.length := by
  induction mat with
  | nil => simp [slotOccurs] at h
  | cons r rest ih =>
    by_cases hr : r j ≠ 0
    · rw [firstIdx_cons, ite_eq_left hr]
      simp
    · have h2 : slotOccurs rest j = true := by
        rw [slotOccurs_eq_true_iff] at h
        obtain ⟨x, hx, hxne⟩ := h
        rcases List.mem_cons.mp hx with rfl | hx
        · exact absurd hxne hr
        · exact slotOccurs_eq_true_iff.mpr ⟨x, hx, hxne⟩
      rw [firstIdx_cons, ite_eq_right hr]
      have := ih h2
      simp at this ⊢
      omega

/-- First-appearance block: `2 * (first row) + (1 if negative exponent)`. -/
def blockKey {m : ℕ} (mat : List (Fin m → ℤ)) (j : Fin m) : ℕ :=
  2 * firstIdx mat j +
    (if (mat.getD (firstIdx mat j) (fun _ => 0)) j < 0 then 1 else 0)

/-- First-appearance key of a slot: block times number of slots, plus slot.
(Occurrence is tested via `firstIdx < length`, avoiding a second scan.) -/
def firstKey {m : ℕ} (mat : List (Fin m → ℤ)) (j : Fin m) : ℕ :=
  blockKey mat j * m + (if firstIdx mat j < mat.length then j.val else 0)

lemma slotOccurs_iff_firstIdx_lt {m : ℕ} {mat : List (Fin m → ℤ)} {j : Fin m} :
    slotOccurs mat j = true ↔ firstIdx mat j < mat.length := by
  constructor
  · exact fun h => firstIdx_lt_length_of_occurs h
  · intro h
    suffices ∃ r ∈ mat, r j ≠ 0 by
      exact slotOccurs_eq_true_iff.mpr this
    induction mat with
    | nil => simp at h
    | cons r rest ih =>
      rw [firstIdx_cons] at h
      by_cases hr : r j ≠ 0
      · exact ⟨r, by simp, hr⟩
      · rw [ite_eq_right hr] at h
        have hlt : firstIdx rest j < rest.length := by
          simp at h
          omega
        obtain ⟨x, hx, hxne⟩ := ih hlt
        exact ⟨x, List.mem_cons_of_mem r hx, hxne⟩

lemma blockKey_lt_of_occurs {m : ℕ} {mat : List (Fin m → ℤ)} {j : Fin m}
    (h : slotOccurs mat j = true) : blockKey mat j < 2 * mat.length := by
  have hlt := firstIdx_lt_length_of_occurs h
  have hphase : (if (mat.getD (firstIdx mat j) (fun _ => 0)) j < 0 then 1 else 0) ≤ 1 := by
    split <;> simp
  unfold blockKey
  omega

lemma blockKey_of_not_occurs {m : ℕ} {mat : List (Fin m → ℤ)} {j : Fin m}
    (h : slotOccurs mat j = false) : blockKey mat j = 2 * mat.length := by
  unfold blockKey
  rw [firstIdx_eq_length_of_not_occurs h]
  have hget : (mat.getD mat.length (fun _ => 0)) j = 0 := by
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_none_iff.mpr (Nat.le_refl _)]
    rfl
  simp [hget]

lemma firstKey_of_not_occurs {m : ℕ} {mat : List (Fin m → ℤ)} {j : Fin m}
    (h : slotOccurs mat j = false) :
    firstKey mat j = 2 * mat.length * m := by
  unfold firstKey
  rw [blockKey_of_not_occurs h, firstIdx_eq_length_of_not_occurs h]
  simp

lemma firstKey_lt_of_occurs {m : ℕ} {mat : List (Fin m → ℤ)} {j : Fin m}
    (h : slotOccurs mat j = true) :
    firstKey mat j < 2 * mat.length * m := by
  have hblock := blockKey_lt_of_occurs h
  have hj : j.val < m := j.isLt
  unfold firstKey
  rw [ite_eq_left (firstIdx_lt_length_of_occurs h)]
  have hid : (blockKey mat j + 1) * m = blockKey mat j * m + m := by ring
  have hle : (blockKey mat j + 1) * m ≤ 2 * mat.length * m :=
    Nat.mul_le_mul_right m hblock
  omega

lemma slotOccurs_permMat {m : ℕ} {σ : Equiv.Perm (Fin m)}
    (mat : List (Fin m → ℤ)) (j : Fin m) :
    slotOccurs (permMat σ mat) j = slotOccurs mat (σ j) := by
  unfold slotOccurs permMat
  rw [List.any_map]
  congr 1

lemma firstIdx_permMat {m : ℕ} {σ : Equiv.Perm (Fin m)}
    (mat : List (Fin m → ℤ)) (j : Fin m) :
    firstIdx (permMat σ mat) j = firstIdx mat (σ j) := by
  unfold firstIdx permMat
  rw [List.findIdx_map]
  rfl

lemma getD_permMat {m : ℕ} {σ : Equiv.Perm (Fin m)}
    (mat : List (Fin m → ℤ)) (i : ℕ) (j : Fin m) :
    ((permMat σ mat).getD i (fun _ => 0)) j =
      (mat.getD i (fun _ => 0)) (σ j) := by
  by_cases hi : i < mat.length
  · have hi2 : i < (permMat σ mat).length := by simp [permMat, hi]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    simp [permMat, permRow]
  · have hi3 : mat.length ≤ i := Nat.le_of_not_lt hi
    have hi2 : (permMat σ mat).length ≤ i := by simp [permMat, hi3]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none_iff.mpr hi2,
      List.getD_eq_getElem?_getD, List.getElem?_eq_none_iff.mpr hi3]
    rfl

lemma blockKey_permMat {m : ℕ} {σ : Equiv.Perm (Fin m)}
    (mat : List (Fin m → ℤ)) (j : Fin m) :
    blockKey (permMat σ mat) j = blockKey mat (σ j) := by
  unfold blockKey
  rw [firstIdx_permMat, getD_permMat]

lemma firstKey_permMat {m : ℕ} {σ : Equiv.Perm (Fin m)}
    (mat : List (Fin m → ℤ)) (j : Fin m) :
    firstKey (permMat σ mat) j =
      blockKey mat (σ j) * m +
        (if firstIdx mat (σ j) < mat.length then j.val else 0) := by
  unfold firstKey
  rw [blockKey_permMat, firstIdx_permMat,
    show (permMat σ mat).length = mat.length by simp [permMat]]

/-- Canonical form: odd slots' first-appearance keys are nondecreasing. -/
def IsCanon {p : ℕ} (mat : List (Fin (p + 1) → ℤ)) : Prop :=
  ∀ a b : Fin p, a ≤ b →
    firstKey mat (Fin.succ a) ≤ firstKey mat (Fin.succ b)

instance {p : ℕ} (mat : List (Fin (p + 1) → ℤ)) : Decidable (IsCanon mat) := by
  unfold IsCanon
  infer_instance

/-- Computational canonicality check: odd-slot firstKeys (computed once)
are adjacent-nonincreasing... nondecreasing in slot order. -/
def isCanonBool {p : ℕ} (mat : List (Fin (p + 1) → ℤ)) : Bool :=
  let keys := (List.finRange p).map fun k => firstKey mat (Fin.succ k)
  (keys.zip keys.tail).all fun xy => decide (xy.1 ≤ xy.2)

lemma isCanonBool_eq_true_iff {p : ℕ} {mat : List (Fin (p + 1) → ℤ)} :
    isCanonBool mat = true ↔ IsCanon mat := by
  -- Adjacent characterization via getElem.
  have hadj : isCanonBool mat = true ↔
      ∀ i (hi : i + 1 < p),
        firstKey mat (Fin.succ ⟨i, by omega⟩) ≤
          firstKey mat (Fin.succ ⟨i + 1, hi⟩) := by
    unfold isCanonBool
    simp only [List.all_eq_true, decide_eq_true_eq]
    constructor
    · intro h i hi
      have hmem := (List.forall_mem_iff_getElem.mp h) i (by
        simp only [List.length_zip, List.length_tail, List.length_map,
          List.length_finRange]
        omega)
      simpa [List.getElem_zip, List.getElem_tail, List.getElem_map,
        List.getElem_finRange] using hmem
    · intro h
      rw [List.forall_mem_iff_getElem]
      intro i hi
      simp only [List.length_zip, List.length_tail, List.length_map,
        List.length_finRange] at hi
      have hi' : i + 1 < p := by omega
      have := h i hi'
      simpa [List.getElem_zip, List.getElem_tail, List.getElem_map,
        List.getElem_finRange] using this
  rw [hadj]
  unfold IsCanon
  constructor
  · intro h a b hab
    -- Induction on the gap `b.val - a.val`.
    set F : ℕ → ℕ := fun i => if hi : i < p then
      firstKey mat (Fin.succ ⟨i, hi⟩) else 0 with hFdef
    have hF : ∀ i (hi : i < p), F i = firstKey mat (Fin.succ ⟨i, hi⟩) :=
      fun i hi => dite_eq_left hi
    have hadjF : ∀ i (hi : i + 1 < p), F i ≤ F (i + 1) := by
      intro i hi
      rw [hF i (by omega), hF (i + 1) hi]
      exact h i hi
    have key : ∀ d i (hi : i + d < p), F i ≤ F (i + d) := by
      intro d
      induction d with
      | zero => intro i _; exact Nat.le_refl _
      | succ d ih =>
        intro i hi
        rw [show i + (d + 1) = (i + d) + 1 by ring]
        exact le_trans (ih i (by omega)) (hadjF (i + d) (by omega))
    have hFa : F a.val = firstKey mat (Fin.succ a) := by
      rw [hF a.val a.isLt]
    have hFb : F b.val = firstKey mat (Fin.succ b) := by
      rw [hF b.val b.isLt]
    have hab' : a.val ≤ b.val := hab
    have := key (b.val - a.val) a.val (by
      have hb := b.isLt
      omega)
    rw [hFa, show a.val + (b.val - a.val) = b.val by omega, hFb] at this
    exact this
  · intro h i hi
    exact h ⟨i, by omega⟩ ⟨i + 1, hi⟩ (by
      show (⟨i, by omega⟩ : Fin p) ≤ ⟨i + 1, hi⟩
      exact Nat.le_succ i)

/-- The canonical enumeration: matrices in `matsEnum p f` in first-appearance
normal form. -/
def matsEnumCanon (p f : ℕ) : List (List (Fin (p + 1) → ℤ)) :=
  (matsEnumFast p f).filter fun mat => isCanonBool mat

lemma mem_matsEnumCanon {p f : ℕ} {mat : List (Fin (p + 1) → ℤ)} :
    mat ∈ matsEnumCanon p f ↔
      mat.length = f ∧ totalL1 mat = p ∧ IsCanon mat := by
  simp only [matsEnumCanon, List.mem_filter, mem_matsEnumFast,
    isCanonBool_eq_true_iff]
  exact ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩

/-- Every matrix has a canonical column-permutation with the same halting
behavior, listed in `matsEnumCanon`. -/
lemma exists_canon {p f : ℕ} {mat : List (Fin (p + 1) → ℤ)}
    (hlen : mat.length = f) (htot : totalL1 mat = p) :
    ∃ mat' ∈ matsEnumCanon p f, ∀ n, HaltsInMat mat n → HaltsInMat mat' n := by
  classical
  -- Sort odd slots by (firstKey, slot index).
  set key : Fin p → ℕ ×ₗ ℕ := fun k =>
    toLex (firstKey mat (Fin.succ k), (Fin.succ k).val) with hkeydef
  set τ : Equiv.Perm (Fin p) := Tuple.sort key with hτdef
  set σ : Equiv.Perm (Fin (p + 1)) := extendPerm τ with hσdef
  refine ⟨permMat σ mat, ?_, fun n hn => HaltsInMat_perm (extendPerm_zero τ) hn⟩
  rw [mem_matsEnumCanon]
  refine ⟨by simp [permMat, hlen], by rw [totalL1_permMat, htot], ?_⟩
  -- Canonicality of the permuted matrix.
  intro a b hab
  rw [firstKey_permMat, firstKey_permMat]
  have hσa : σ (Fin.succ a) = Fin.succ (τ a) := extendPerm_succ τ a
  have hσb : σ (Fin.succ b) = Fin.succ (τ b) := extendPerm_succ τ b
  rw [hσa, hσb]
  -- Lexicographic key inequality from Tuple.monotone_sort.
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
    · -- Both occur: compare blocks.
      rw [ite_eq_left hocc_a, ite_eq_left hocc_b]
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
    · -- `a` occurs, `b` does not: `a`'s block is below the sentinel.
      have hocc_b' : slotOccurs mat (Fin.succ (τ b)) = false :=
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
  · -- `a` does not occur: then `b` does not either (key inequality).
    have hocc_a' : slotOccurs mat (Fin.succ (τ a)) = false :=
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

end Fractran
