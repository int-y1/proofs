import AI.Fractran.Enumerate.Basic
import AI.Fractran.Bounded.Matrix
import Mathlib.Tactic

/-!
# Fractran busy beaver: the matrix decider (denominator-1 + repeated-state + affine-loop certificates)

`decideMat fuel mat` simulates a slot matrix (`Bounded/Matrix.lean`:
`matStep`/`matRun`/`HaltsInMat`) from `matInit`, returning

* `.halt n`: the matrix halts in exactly `n` steps;
* `.loop`: certified non-halting, either because some row has no negative
  entry (denominator `1`: such a row applies at every state, so no state
  can halt) or because a state repeats (deterministic periodicity);
* `.unknown`: fuel exhausted.

Soundness (`halt_of_decideMat`, `loop_of_decideMat`) is proved by induction
on the fuel, mirroring the certificate-search pattern of
`Busybeaver/Deciders/TranslatedCyclers.lean` in mfornet/busybeaver.
-/

namespace Fractran

/-- Outcome of the matrix decider. -/
inductive Outcome : Type
  | halt (n : ℕ)
  | loop
  | unknown
deriving DecidableEq, Repr

/-- Does some row have all entries nonnegative (denominator `1`)? -/
def hasDenOneRow {c : ℕ} (mat : List (Fin (c + 1) → ℤ)) : Bool :=
  mat.any fun r => decide (∀ j, 0 ≤ r j)

lemma hasDenOneRow_eq_true_iff {c : ℕ} {mat : List (Fin (c + 1) → ℤ)} :
    hasDenOneRow mat = true ↔ ∃ r ∈ mat, ∀ j, 0 ≤ r j := by
  simp [hasDenOneRow, List.any_eq_true]

lemma not_haltsInMat_of_denOne {c : ℕ} {mat : List (Fin (c + 1) → ℤ)}
    {r : Fin (c + 1) → ℤ} (hr : r ∈ mat) (h : ∀ j, 0 ≤ r j) :
    ¬∃ k, HaltsInMat mat k := by
  rintro ⟨k, t, -, hstep⟩
  have happ : ∀ j, 0 ≤ (t j : ℤ) + r j := fun j => by
    have ht : (0 : ℤ) ≤ (t j : ℤ) := Int.natCast_nonneg _
    have hrj := h j
    omega
  have h2 := hstep
  simp only [matStep, Option.map_eq_none_iff, List.find?_eq_none,
    decide_eq_true_eq] at h2
  exact h2 r hr happ

lemma exists_matRun_of_le {c : ℕ} {mat : List (Fin (c + 1) → ℤ)}
    {x y : MatState c} {a n : ℕ} (h : matRun mat a x = some y) (hn : n ≤ a) :
    ∃ t, matRun mat n x = some t := by
  have h2 : matRun mat (n + (a - n)) x = some y := by
    rwa [show n + (a - n) = a by omega]
  rw [matRun_add] at h2
  obtain ⟨t, ht, -⟩ := Option.bind_eq_some_iff.mp h2
  exact ⟨t, ht⟩

lemma matRun_periodic {c : ℕ} {mat : List (Fin (c + 1) → ℤ)}
    {s : MatState c} {b : ℕ} (hper : matRun mat b s = some s) :
    ∀ q, matRun mat (q * b) s = some s := by
  intro q
  induction q with
  | zero => simp [matRun]
  | succ q ih =>
    have heq : (q + 1) * b = q * b + b := by ring
    rw [heq, matRun_add, ih]
    simp [hper]

/-- A reachable periodic point implies the run exists for every length,
hence never reaches a halting state. -/
lemma exists_matRun_all_of_periodic {c : ℕ} {mat : List (Fin (c + 1) → ℤ)}
    {init s : MatState c} {a b : ℕ} (hb : 0 < b)
    (ha : matRun mat a init = some s) (hper : matRun mat b s = some s) :
    ∀ n, ∃ t, matRun mat n init = some t := by
  intro n
  by_cases hn : n ≤ a
  · exact exists_matRun_of_le ha hn
  · have hdm : b * ((n - a) / b) + (n - a) % b = n - a := Nat.div_add_mod _ _
    have hr : (n - a) % b < b := Nat.mod_lt _ hb
    obtain ⟨u, hu⟩ := exists_matRun_of_le hper (Nat.le_of_lt hr)
    refine ⟨u, ?_⟩
    have hn_eq : n = a + (((n - a) / b) * b + (n - a) % b) := by
      rw [mul_comm b ((n - a) / b)] at hdm
      omega
    rw [hn_eq, matRun_add, ha]
    simp only [Option.bind_some]
    rw [matRun_add, matRun_periodic hper ((n - a) / b)]
    simp [hu]

lemma not_haltsInMat_of_periodic {c : ℕ} {mat : List (Fin (c + 1) → ℤ)}
    {s : MatState c} {a b : ℕ} (hb : 0 < b)
    (ha : matRun mat a (matInit c) = some s) (hper : matRun mat b s = some s) :
    ¬∃ k, HaltsInMat mat k := by
  rintro ⟨k, t, hrun, hstep⟩
  obtain ⟨u, hu⟩ := exists_matRun_all_of_periodic hb ha hper (k + 1)
  have hnone : matRun mat (k + 1) (matInit c) = none := by
    rw [show k + 1 = k + 1 from rfl, matRun_add, hrun]
    simp [matRun, hstep]
  rw [hu] at hnone
  exact Option.some_ne_none u hnone

/-- Is row `r` applicable at state `s`? -/
def applicableRow {m : ℕ} (s : Fin m → ℕ) (r : Fin m → ℤ) : Bool :=
  decide (∀ j, 0 ≤ (s j : ℤ) + r j)

lemma applicableRow_eq_true_iff {m : ℕ} {s : Fin m → ℕ} {r : Fin m → ℤ} :
    applicableRow s r = true ↔ ∀ j, 0 ≤ (s j : ℤ) + r j := by
  simp [applicableRow]

/-- Apply row `r` to state `s` (truncated at `0`; exact when applicable). -/
def applyRow {m : ℕ} (r : Fin m → ℤ) (s : Fin m → ℕ) : Fin m → ℕ :=
  fun j => (((s j : ℤ) + r j).toNat)

/-- One step returning the rule index as well as the next state. -/
def stepIdx {m : ℕ} : List (Fin m → ℤ) → (Fin m → ℕ) → ℕ →
    Option (ℕ × (Fin m → ℕ))
  | [], _, _ => none
  | r :: rest, s, acc =>
      if applicableRow s r then some (acc, applyRow r s)
      else stepIdx rest s (acc + 1)

lemma stepIdx_snd {c : ℕ} (mat : List (Fin (c + 1) → ℤ)) (s : MatState c)
    (acc : ℕ) :
    (stepIdx mat s acc).map Prod.snd = matStep mat s := by
  induction mat generalizing acc with
  | nil => simp [stepIdx, matStep]
  | cons r rest ih =>
    by_cases happ : applicableRow s r = true
    · have happ' : ∀ j, 0 ≤ (s j : ℤ) + r j :=
        applicableRow_eq_true_iff.mp happ
      simp [stepIdx, matStep, happ, happ', applyRow]
      rfl
    · have happ' : ¬∀ j, 0 ≤ (s j : ℤ) + r j := by
        intro hh
        rw [applicableRow_eq_true_iff.mpr hh] at happ
        exact happ rfl
      simp [stepIdx, matStep, happ, happ', ih]

/-- Row at index `i` (zero row out of range). -/
def rowAt {m : ℕ} (mat : List (Fin m → ℤ)) (i : ℕ) : Fin m → ℤ :=
  mat.getD i (fun _ => 0)

/-- If row `i` is applicable and all earlier rows are blocked, `stepIdx`
selects it. -/
lemma stepIdx_of_first {m : ℕ} :
    ∀ (mat : List (Fin m → ℤ)) (s : Fin m → ℕ) (acc i : ℕ),
      i < mat.length →
      (∀ j, 0 ≤ (s j : ℤ) + rowAt mat i j) →
      (∀ h : ℕ, h < i → ¬∀ j, 0 ≤ (s j : ℤ) + rowAt mat h j) →
      stepIdx mat s acc = some (acc + i, applyRow (rowAt mat i) s) := by
  intro mat
  induction mat with
  | nil => intro s acc i hi; simp at hi
  | cons r rest ih =>
    intro s acc i hi happ hblock
    cases i with
    | zero =>
      have happ' : applicableRow s r = true :=
        applicableRow_eq_true_iff.mpr happ
      simp [stepIdx, happ', rowAt, applyRow]
    | succ i =>
      have hhead : ¬∀ j, 0 ≤ (s j : ℤ) + r j := by
        have h0 := hblock 0 (by omega)
        have e0 : rowAt (r :: rest) 0 = r := by
          simp [rowAt, List.getD_cons_zero]
        rwa [e0] at h0
      have hheadapp : applicableRow s r = false :=
        Bool.eq_false_iff.mpr (fun ht => hhead (applicableRow_eq_true_iff.mp ht))
      have hrest : stepIdx (r :: rest) s acc =
          stepIdx rest s (acc + 1) := by
        simp [stepIdx, hheadapp]
      rw [hrest]
      have hlen : i < rest.length := by
        simp at hi
        omega
      have happ' : ∀ j, 0 ≤ (s j : ℤ) + rowAt rest i j := by
        have e1 : rowAt (r :: rest) (i + 1) = rowAt rest i := by
          simp [rowAt, List.getD_cons_succ]
        rwa [e1] at happ
      have hblock' : ∀ h : ℕ, h < i →
          ¬∀ j, 0 ≤ (s j : ℤ) + rowAt rest h j := by
        intro h hh
        have e2 : rowAt (r :: rest) (h + 1) = rowAt rest h := by
          simp [rowAt, List.getD_cons_succ]
        have := hblock (h + 1) (by omega)
        rwa [e2] at this
      have := ih s (acc + 1) i hlen happ' hblock'
      rwa [show acc + 1 + i = acc + (i + 1) by ring] at this

lemma matStep_eq_some_of_first {c : ℕ} {mat : List (Fin (c + 1) → ℤ)}
    {s : MatState c} {i : ℕ} (hi : i < mat.length)
    (happ : ∀ j, 0 ≤ (s j : ℤ) + rowAt mat i j)
    (hblock : ∀ h : ℕ, h < i → ¬∀ j, 0 ≤ (s j : ℤ) + rowAt mat h j) :
    matStep mat s = some (applyRow (rowAt mat i) s) := by
  have h1 := stepIdx_of_first mat s 0 i hi happ hblock
  have h2 := stepIdx_snd mat s 0
  rw [h1] at h2
  simpa using h2.symm

/-- Sum of the rows in block `B`, pointwise. -/
def sumRows {m : ℕ} (mat : List (Fin m → ℤ)) (B : List ℕ) : Fin m → ℤ :=
  fun j => (B.map fun i => rowAt mat i j).sum

lemma sumRows_cons {m : ℕ} (mat : List (Fin m → ℤ)) (i : ℕ) (B : List ℕ) :
    sumRows mat (i :: B) = fun j => rowAt mat i j + sumRows mat B j := by
  funext j
  simp [sumRows]

/-- Affine-loop conditions for a block `B` at integer state `z`, with total
displacement `delta`: each chosen row is applicable, each earlier row is
blocked by a coordinate where `delta` is zero. -/
def BlockOK {m : ℕ} (mat : List (Fin m → ℤ)) (delta : Fin m → ℤ) :
    (Fin m → ℤ) → List ℕ → Prop
  | _, [] => True
  | z, i :: B' =>
      i < mat.length ∧ (∀ j, 0 ≤ z j) ∧ (∀ j, 0 ≤ z j + rowAt mat i j) ∧
        (∀ h : ℕ, h < i → ∃ j, delta j = 0 ∧ z j + rowAt mat h j < 0) ∧
        BlockOK mat delta (fun j => z j + rowAt mat i j) B'

/-- Decidable form of the applicable-row predicate over all slots, as a
`Bool` over `finRange` (avoids the `Fintype` decidable-forall instance). -/
def allFin {m : ℕ} (P : Fin m → Bool) : Bool :=
  (List.finRange m).all P

lemma allFin_eq_true_iff {m : ℕ} {P : Fin m → Prop} [DecidablePred P] :
    allFin (fun j => decide (P j)) = true ↔ ∀ j, P j := by
  simp [allFin, List.all_eq_true]

lemma anyFin_eq_true_iff {m : ℕ} {P : Fin m → Prop} [DecidablePred P] :
    (List.finRange m).any (fun j => decide (P j)) = true ↔ ∃ j, P j := by
  simp [List.any_eq_true]

/-- Decidable affine-block checker (mirrors `BlockOK`). -/
def blockOKBool {m : ℕ} (mat : List (Fin m → ℤ)) (delta : Fin m → ℤ) :
    (Fin m → ℤ) → List ℕ → Bool
  | _, [] => true
  | z, i :: B' =>
      decide (i < mat.length) &&
        allFin (fun j => decide (0 ≤ z j)) &&
        allFin (fun j => decide (0 ≤ z j + rowAt mat i j)) &&
        (List.range i).all (fun h =>
          (List.finRange m).any (fun j =>
            decide (delta j = 0 ∧ z j + rowAt mat h j < 0))) &&
        blockOKBool mat delta (fun j => z j + rowAt mat i j) B'

lemma blockOKBool_iff {m : ℕ} (mat : List (Fin m → ℤ)) (delta : Fin m → ℤ) :
    ∀ (z : Fin m → ℤ) (B : List ℕ),
      blockOKBool mat delta z B = true ↔ BlockOK mat delta z B := by
  intro z B
  induction B generalizing z with
  | nil => simp [blockOKBool, BlockOK]
  | cons i B' ih =>
    change (blockOKBool mat delta z (i :: B') = true) ↔
      (i < mat.length ∧ (∀ j, 0 ≤ z j) ∧ (∀ j, 0 ≤ z j + rowAt mat i j) ∧
        (∀ h : ℕ, h < i → ∃ j, delta j = 0 ∧ z j + rowAt mat h j < 0) ∧
        BlockOK mat delta (fun j => z j + rowAt mat i j) B')
    simp only [blockOKBool, Bool.and_eq_true, allFin_eq_true_iff,
      List.all_eq_true, List.mem_range, anyFin_eq_true_iff, decide_eq_true_eq]
    rw [ih]
    tauto

/-- The affine certificate check: nonempty block of valid indices with
nonnegative total displacement satisfying `BlockOK` at `s0`. -/
def affineCertOK {m : ℕ} (mat : List (Fin m → ℤ)) (s0 : Fin m → ℕ)
    (B : List ℕ) : Bool :=
  (!B.isEmpty) &&
    B.all (fun i => decide (i < mat.length)) &&
    allFin (fun j => decide (0 ≤ sumRows mat B j)) &&
    blockOKBool mat (sumRows mat B) (fun j => (s0 j : ℤ)) B

lemma affineCertOK_true {m : ℕ} {mat : List (Fin m → ℤ)} {s0 : Fin m → ℕ}
    {B : List ℕ} (h : affineCertOK mat s0 B = true) :
    B ≠ [] ∧ (∀ i ∈ B, i < mat.length) ∧
      (∀ j, 0 ≤ sumRows mat B j) ∧
      BlockOK mat (sumRows mat B) (fun j => (s0 j : ℤ)) B := by
  have h' : ((¬B = [] ∧ ∀ i ∈ B, i < mat.length) ∧
      (∀ j, 0 ≤ sumRows mat B j)) ∧
      BlockOK mat (sumRows mat B) (fun j => (s0 j : ℤ)) B := by
    simpa [affineCertOK, Bool.and_eq_true, List.all_eq_true,
      allFin_eq_true_iff, blockOKBool_iff] using h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h'
  exact ⟨h1, h2, h3, h4⟩

/-- Compare the first `L` entries of two index lists without allocating. -/
def eqBlocks : List ℕ → List ℕ → ℕ → Bool
  | _, _, 0 => true
  | [], _, _ + 1 => false
  | _, [], _ + 1 => false
  | x :: xs, y :: ys, n + 1 => decide (x = y) && eqBlocks xs ys n

/-- Search the reversed rule history for a repeated suffix block whose
affine certificate checks at the current state. -/
def findAffineAux {m : ℕ} (mat : List (Fin m → ℤ)) (s0 : Fin m → ℕ)
    (seqRev : List ℕ) : ℕ → ℕ → Option (List ℕ)
  | _, 0 => none
  | L, n + 1 =>
      if eqBlocks seqRev (seqRev.drop L) L then
        let B := (seqRev.take L).reverse
        if affineCertOK mat s0 B then some B
        else findAffineAux mat s0 seqRev (L + 1) n
      else findAffineAux mat s0 seqRev (L + 1) n

def findAffine {m : ℕ} (mat : List (Fin m → ℤ)) (s0 : Fin m → ℕ)
    (seqRev : List ℕ) : Option (List ℕ) :=
  findAffineAux mat s0 seqRev 1 24

lemma affineCertOK_of_findAffineAux {m : ℕ} {mat : List (Fin m → ℤ)}
    {s0 : Fin m → ℕ} {seqRev : List ℕ} {B : List ℕ} :
    ∀ (L n : ℕ), findAffineAux mat s0 seqRev L n = some B →
      affineCertOK mat s0 B = true := by
  intro L n
  induction n generalizing L with
  | zero => intro h; simp [findAffineAux] at h
  | succ n ih =>
    intro h
    by_cases heq : eqBlocks seqRev (seqRev.drop L) L = true
    · by_cases hcert :
          affineCertOK mat s0 ((seqRev.take L).reverse) = true
      · simp [findAffineAux, heq, hcert] at h
        rw [← h]
        exact hcert
      · simp [findAffineAux, heq, hcert] at h
        exact ih (L + 1) h
    · simp [findAffineAux, heq] at h
      exact ih (L + 1) h

lemma affineCertOK_of_findAffine {m : ℕ} {mat : List (Fin m → ℤ)}
    {s0 : Fin m → ℕ} {seqRev : List ℕ} {B : List ℕ}
    (h : findAffine mat s0 seqRev = some B) :
    affineCertOK mat s0 B = true := by
  unfold findAffine at h
  exact affineCertOK_of_findAffineAux 1 24 h

/-- The fuel-bounded simulation search.  The history lists previously
visited states (encoded as `List.ofFn`); `seqRev` is the reversed list of
applied rule indices. -/
def runSearch {c : ℕ} (mat : List (Fin (c + 1) → ℤ)) :
    ℕ → MatState c → List (List ℕ) → ℕ → List ℕ → Outcome
  | 0, s, _, steps, _ =>
      if stepIdx mat s 0 = none then .halt steps else .unknown
  | fuel + 1, s, hist, steps, seqRev =>
      match stepIdx mat s 0 with
      | none => .halt steps
      | some (i, s') =>
          if List.ofFn s' ∈ hist then .loop
          else if (steps + 1) % 8 = 0 then
            match findAffine mat s' (i :: seqRev) with
            | some _ => .loop
            | none => runSearch mat fuel s' (List.ofFn s' :: hist)
                (steps + 1) (i :: seqRev)
          else runSearch mat fuel s' (List.ofFn s' :: hist)
            (steps + 1) (i :: seqRev)

/-- Every history entry is a state visited within the first `a` steps. -/
def HistInv {c : ℕ} (mat : List (Fin (c + 1) → ℤ)) (init : MatState c)
    (a : ℕ) (hist : List (List ℕ)) : Prop :=
  ∀ l ∈ hist, ∃ s a', a' ≤ a ∧ matRun mat a' init = some s ∧ List.ofFn s = l

/-- State obtained by shifting integer state `s0 + pref` by `r • delta`,
truncated to naturals. -/
def shiftState {c : ℕ} (s0 : MatState c) (delta pref : Fin (c + 1) → ℤ)
    (r : ℕ) : MatState c :=
  fun j => (((s0 j : ℤ) + (r : ℤ) * delta j + pref j).toNat)

/-- Core affine lemma: a certified block, repeated with displacement
`delta ≥ 0`, applies at every repetition.  Induction on the block, with
the first-applicable characterization at each step (applicability and
blockedness transfer from repetition `0` to repetition `r` because
`delta ≥ 0` and blockers sit on `delta`-zero coordinates). -/
lemma block_run {c : ℕ} {mat : List (Fin (c + 1) → ℤ)}
    {delta : Fin (c + 1) → ℤ} (hdelta : ∀ j, 0 ≤ delta j) :
    ∀ (B : List ℕ) (s0 : MatState c) (pref : Fin (c + 1) → ℤ) (r : ℕ),
      BlockOK mat delta (fun j => (s0 j : ℤ) + pref j) B →
      matRun mat B.length (shiftState s0 delta pref r) =
        some (shiftState s0 delta (fun j => pref j + sumRows mat B j) r) := by
  intro B
  induction B with
  | nil =>
    intro s0 pref r _
    simp [matRun, shiftState, sumRows]
  | cons i B' ih =>
    intro s0 pref r hOK
    have hOK2 : i < mat.length ∧ (∀ j, 0 ≤ (s0 j : ℤ) + pref j) ∧
        (∀ j, 0 ≤ ((s0 j : ℤ) + pref j) + rowAt mat i j) ∧
        (∀ h : ℕ, h < i → ∃ j, delta j = 0 ∧
          ((s0 j : ℤ) + pref j) + rowAt mat h j < 0) ∧
        BlockOK mat delta (fun j => (s0 j : ℤ) + pref j + rowAt mat i j) B' :=
      hOK
    obtain ⟨hi_len, hz_nonneg, happ, hblocked, htail⟩ := hOK2
    have hcast : ∀ j, ((shiftState s0 delta pref r) j : ℤ) =
        (s0 j : ℤ) + (r : ℤ) * delta j + pref j := by
      intro j
      have h2 : (0 : ℤ) ≤ (r : ℤ) * delta j :=
        mul_nonneg (Int.natCast_nonneg r) (hdelta j)
      have h1 := hz_nonneg j
      unfold shiftState
      exact Int.toNat_of_nonneg (by omega)
    have happ_r : ∀ j, 0 ≤ ((shiftState s0 delta pref r) j : ℤ) +
        rowAt mat i j := by
      intro j
      rw [hcast j]
      have h1 := happ j
      have h2 : (0 : ℤ) ≤ (r : ℤ) * delta j :=
        mul_nonneg (Int.natCast_nonneg r) (hdelta j)
      omega
    have hblock_r : ∀ h : ℕ, h < i →
        ¬∀ j, 0 ≤ ((shiftState s0 delta pref r) j : ℤ) + rowAt mat h j := by
      intro h hh happ_h
      obtain ⟨j, hj0, hlt⟩ := hblocked h hh
      have hj := happ_h j
      rw [hcast j] at hj
      have h3 : (r : ℤ) * delta j = 0 := by rw [hj0]; simp
      omega
    have hstep := matStep_eq_some_of_first hi_len happ_r hblock_r
    have htail' : BlockOK mat delta
        (fun j => (s0 j : ℤ) + (pref j + rowAt mat i j)) B' := by
      have e : (fun j => (s0 j : ℤ) + pref j + rowAt mat i j) =
          (fun j => (s0 j : ℤ) + (pref j + rowAt mat i j)) := by
        funext j; ring
      rwa [e] at htail
    have happly : applyRow (rowAt mat i) (shiftState s0 delta pref r) =
        shiftState s0 delta (fun j => pref j + rowAt mat i j) r := by
      funext j
      show (((shiftState s0 delta pref r) j : ℤ) + rowAt mat i j).toNat =
        (((s0 j : ℤ) + (r : ℤ) * delta j + (pref j + rowAt mat i j)).toNat)
      rw [hcast j]
      congr 1
      ring
    have hrun := ih s0 (fun j => pref j + rowAt mat i j) r htail'
    have hsum : (fun j => pref j + sumRows mat (i :: B') j) =
        (fun j => (pref j + rowAt mat i j) + sumRows mat B' j) := by
      funext j
      simp [sumRows]
      ring
    show matRun mat (B'.length + 1) (shiftState s0 delta pref r) =
      some (shiftState s0 delta (fun j => pref j + sumRows mat (i :: B') j) r)
    have h1 : matRun mat (B'.length + 1) (shiftState s0 delta pref r) =
        (matStep mat (shiftState s0 delta pref r)).bind
          (matRun mat B'.length) := rfl
    rw [h1, hstep, Option.bind_some, happly, hrun, hsum]

/-- From a certified affine block reachable from `init`, runs of every
length exist. -/
lemma exists_matRun_all_of_affine {c : ℕ} {mat : List (Fin (c + 1) → ℤ)}
    {init s0 : MatState c} {delta : Fin (c + 1) → ℤ} {a L : ℕ}
    (hL : 0 < L) (ha : matRun mat a init = some s0)
    (hblock : ∀ r, matRun mat (r * L) s0 =
      some (shiftState s0 delta (fun _ => 0) r))
    (hstep : ∀ r, matRun mat L (shiftState s0 delta (fun _ => 0) r) =
      some (shiftState s0 delta (fun _ => 0) (r + 1))) :
    ∀ n, ∃ t, matRun mat n init = some t := by
  intro n
  by_cases hn : n ≤ a
  · exact exists_matRun_of_le ha hn
  · have hdm : L * ((n - a) / L) + (n - a) % L = n - a := Nat.div_add_mod _ _
    have hr : (n - a) % L < L := Nat.mod_lt _ hL
    obtain ⟨u, hu⟩ := exists_matRun_of_le (hstep ((n - a) / L)) (Nat.le_of_lt hr)
    refine ⟨u, ?_⟩
    have hn_eq : n = a + (((n - a) / L) * L + (n - a) % L) := by
      rw [mul_comm L ((n - a) / L)] at hdm
      omega
    rw [hn_eq, matRun_add, ha]
    simp only [Option.bind_some]
    rw [matRun_add, hblock ((n - a) / L)]
    simpa using hu

lemma not_haltsInMat_of_exists_all {c : ℕ} {mat : List (Fin (c + 1) → ℤ)}
    (h : ∀ n, ∃ t, matRun mat n (matInit c) = some t) :
    ¬∃ k, HaltsInMat mat k := by
  rintro ⟨k, t, hrun, hstep⟩
  obtain ⟨u, hu⟩ := h (k + 1)
  have hnone : matRun mat (k + 1) (matInit c) = none := by
    rw [show k + 1 = k + 1 from rfl, matRun_add, hrun]
    simp [matRun, hstep]
  rw [hu] at hnone
  exact Option.some_ne_none u hnone

lemma runSearch_halt_sound {c : ℕ} {mat : List (Fin (c + 1) → ℤ)}
    {init : MatState c} :
    ∀ (fuel : ℕ) {s : MatState c} {hist : List (List ℕ)} {a steps n : ℕ}
      {seq : List ℕ},
      matRun mat a init = some s → steps = a →
      runSearch mat fuel s hist steps seq = .halt n →
      ∃ t, matRun mat n init = some t ∧ matStep mat t = none := by
  intro fuel
  induction fuel with
  | zero =>
    intro s hist a steps n seq ha hsteps h
    simp only [runSearch] at h
    by_cases hstep : stepIdx mat s 0 = none
    · rw [if_pos hstep] at h
      injection h with hn
      have hmat : matStep mat s = none := by
        have h2 := stepIdx_snd mat s 0
        rw [hstep] at h2
        simpa using h2.symm
      exact ⟨s, by rw [← hn, hsteps]; exact ha, hmat⟩
    · rw [if_neg hstep] at h
      exact absurd h (by simp)
  | succ fuel ih =>
    intro s hist a steps n seq ha hsteps h
    by_cases hstep : stepIdx mat s 0 = none
    · simp only [runSearch, hstep] at h
      injection h with hn
      have hmat : matStep mat s = none := by
        have h2 := stepIdx_snd mat s 0
        rw [hstep] at h2
        simpa using h2.symm
      exact ⟨s, by rw [← hn, hsteps]; exact ha, hmat⟩
    · obtain ⟨⟨i, s'⟩, hstep⟩ := Option.ne_none_iff_exists.mp hstep
      have hmatstep : matStep mat s = some s' := by
        have h2 := stepIdx_snd mat s 0
        rw [← hstep] at h2
        simpa using h2.symm
      have hreach' : matRun mat (a + 1) init = some s' := by
        rw [matRun_add, ha]
        simp [matRun, hmatstep]
      simp only [runSearch] at h
      rw [← hstep] at h
      by_cases hmem : List.ofFn s' ∈ hist
      · simp only [hmem, if_true] at h
        exact absurd h (by simp)
      · by_cases hgate : (steps + 1) % 8 = 0
        · by_cases haff : findAffine mat s' (i :: seq) = none
          · simp only [hmem, if_false, hgate, haff] at h
            exact ih (a := a + 1) (steps := steps + 1) (n := n) hreach'
              (by omega) h
          · obtain ⟨B, hB⟩ := Option.ne_none_iff_exists.mp haff
            simp only [hmem, if_false, hgate, ← hB] at h
            exact absurd h (by simp)
        · simp only [hmem, if_false, hgate] at h
          exact ih (a := a + 1) (steps := steps + 1) (n := n) hreach'
            (by omega) h

lemma runSearch_loop_sound {c : ℕ} {mat : List (Fin (c + 1) → ℤ)}
    {init : MatState c} :
    ∀ (fuel : ℕ) {s : MatState c} {hist : List (List ℕ)} {a steps : ℕ}
      {seq : List ℕ},
      matRun mat a init = some s → HistInv mat init a hist →
      runSearch mat fuel s hist steps seq = .loop →
      ∀ n, ∃ t, matRun mat n init = some t := by
  intro fuel
  induction fuel with
  | zero =>
    intro s hist a steps seq ha _ h
    simp only [runSearch] at h
    split at h <;> simp at h
  | succ fuel ih =>
    intro s hist a steps seq ha hhist h
    by_cases hstep : stepIdx mat s 0 = none
    · simp only [runSearch, hstep] at h
      exact absurd h (by simp)
    · obtain ⟨⟨i, s'⟩, hstep⟩ := Option.ne_none_iff_exists.mp hstep
      have hmatstep : matStep mat s = some s' := by
        have h2 := stepIdx_snd mat s 0
        rw [← hstep] at h2
        simpa using h2.symm
      have hreach' : matRun mat (a + 1) init = some s' := by
        rw [matRun_add, ha]
        simp [matRun, hmatstep]
      simp only [runSearch] at h
      rw [← hstep] at h
      by_cases hmem : List.ofFn s' ∈ hist
      · obtain ⟨s0, a', ha'le, ha'run, hofFn⟩ := hhist _ hmem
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
      · have hhist' : HistInv mat init (a + 1) (List.ofFn s' :: hist) := by
          intro l hl
          rcases List.mem_cons.mp hl with rfl | hl
          · exact ⟨s', a + 1, Nat.le_refl _, hreach', rfl⟩
          · obtain ⟨u, a', ha'le, hrun, hofFn⟩ := hhist l hl
            exact ⟨u, a', by omega, hrun, hofFn⟩
        by_cases hgate : (steps + 1) % 8 = 0
        · by_cases haff : findAffine mat s' (i :: seq) = none
          · simp only [hmem, if_false, hgate, haff] at h
            exact ih (a := a + 1) (steps := steps + 1) (seq := i :: seq)
              hreach' hhist' h
          · obtain ⟨B, hB⟩ := Option.ne_none_iff_exists.mp haff
            -- Affine certificate at reachable state `s'`.
            have hcert := affineCertOK_true
              (affineCertOK_of_findAffine hB.symm)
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
        · simp only [hmem, if_false, hgate] at h
          exact ih (a := a + 1) (steps := steps + 1) (seq := i :: seq)
            hreach' hhist' h

/-- The decider: denominator-1 rows loop outright; otherwise simulate
with repeated-state and affine-loop detection up to `fuel` steps. -/
def decideMat {c : ℕ} (fuel : ℕ) (mat : List (Fin (c + 1) → ℤ)) : Outcome :=
  if hasDenOneRow mat = true then .loop
  else runSearch mat fuel (matInit c) [List.ofFn (matInit c)] 0 []

lemma halt_of_decideMat {c : ℕ} {fuel n : ℕ} {mat : List (Fin (c + 1) → ℤ)}
    (h : decideMat fuel mat = .halt n) : HaltsInMat mat n := by
  unfold decideMat at h
  by_cases hden : hasDenOneRow mat = true
  · rw [if_pos hden] at h
    exact absurd h (by simp)
  · rw [if_neg hden] at h
    obtain ⟨t, hrun, hstep⟩ := runSearch_halt_sound fuel (init := matInit c)
      (s := matInit c) (a := 0) (steps := 0) rfl rfl h
    exact ⟨t, hrun, hstep⟩

lemma loop_of_decideMat {c : ℕ} {fuel : ℕ} {mat : List (Fin (c + 1) → ℤ)}
    (h : decideMat fuel mat = .loop) : ¬∃ k, HaltsInMat mat k := by
  unfold decideMat at h
  by_cases hden : hasDenOneRow mat = true
  · rw [if_pos hden] at h
    obtain ⟨r, hr, hr0⟩ := hasDenOneRow_eq_true_iff.mp hden
    exact not_haltsInMat_of_denOne hr hr0
  · rw [if_neg hden] at h
    have hhist : HistInv mat (matInit c) 0 [List.ofFn (matInit c)] := by
      intro l hl
      have hl2 : l = List.ofFn (matInit c) := by simpa using hl
      exact ⟨matInit c, 0, Nat.le_refl _, rfl, hl2.symm⟩
    exact not_haltsInMat_of_exists_all (runSearch_loop_sound fuel
      (init := matInit c) (s := matInit c) (a := 0) (steps := 0) rfl hhist h)

/-- Simulation without the upfront denominator-1 check (used when the
enumeration supplies a precomputed denominator-1 flag). -/
def decideMatNoDen1 {c : ℕ} (fuel : ℕ) (mat : List (Fin (c + 1) → ℤ)) : Outcome :=
  runSearch mat fuel (matInit c) [List.ofFn (matInit c)] 0 []

lemma halt_of_decideMatNoDen1 {c : ℕ} {fuel n : ℕ}
    {mat : List (Fin (c + 1) → ℤ)}
    (h : decideMatNoDen1 fuel mat = .halt n) : HaltsInMat mat n := by
  unfold decideMatNoDen1 at h
  obtain ⟨t, hrun, hstep⟩ := runSearch_halt_sound fuel (init := matInit c)
    (s := matInit c) (a := 0) (steps := 0) rfl rfl h
  exact ⟨t, hrun, hstep⟩

lemma loop_of_decideMatNoDen1 {c : ℕ} {fuel : ℕ}
    {mat : List (Fin (c + 1) → ℤ)}
    (h : decideMatNoDen1 fuel mat = .loop) : ¬∃ k, HaltsInMat mat k := by
  unfold decideMatNoDen1 at h
  have hhist : HistInv mat (matInit c) 0 [List.ofFn (matInit c)] := by
    intro l hl
    have hl2 : l = List.ofFn (matInit c) := by simpa using hl
    exact ⟨matInit c, 0, Nat.le_refl _, rfl, hl2.symm⟩
  exact not_haltsInMat_of_exists_all (runSearch_loop_sound fuel
    (init := matInit c) (s := matInit c) (a := 0) (steps := 0) rfl hhist h)

end Fractran
