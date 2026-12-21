import AI.Fractran.Enumerate.Basic
import AI.Fractran.Enumerate.Decider
import Mathlib.Tactic

/-!
# Fractran busy beaver: fast enumerator (native_decide-oriented)

A from-scratch fast path to `BBFractran p f` values, designed for
`native_decide` throughput rather than proof reuse (correctness is
proved in `Enumerate/FastProof.lean`, bridging to the `Fin`-function
semantics in `Decider.lean`):

* **On-demand canonical rows**: canonical exponent lists per `(nxt, k)`
  generated directly by coordinate recursion (`genCanRowAux`, the
  phase machine of the Python enumerator), only for the
  budget-feasible combos `k ≤ p+1-nxt` (36 combos for `(7,3)`, vs
  tagging all 108,545 rows of `rowsByK`).
* **Two-phase grouped generation with prefix pruning**: surviving
  completions are enumerated first (rows grouped by prune signature,
  duplicate subtrees shared per `(signature, nextNxt)` subgroup, and
  subtrees whose updated completeness cost exceeds the remaining
  budget pruned — sound since an incomplete program deletes to a
  smaller entry; see `FastProof.lean`), then the packed simulator is
  folded over the completions.  Denominator-1 rows are omitted from
  the table, as they can never appear in a halting program.
* **List-based simulator**: state and rows as `List`s with a recursive
  (non-zip) step, measured ~3.5× faster than the `Fin`-function
  simulator proper; affine detection reuses the same suffix-block
  search with a list-domain certificate checker.
-/

namespace Fractran

/-- Phase transition for canonical row generation at slot `j` with
next-expected-new slot `expected` and phase `0/1/2` (POS/NEG/DONE). -/
def nextExpPhase (j expected phase : ℕ) (e : ℤ) : Option (ℕ × ℕ) :=
  if j < expected then some (expected, phase)
  else if j = expected then
    if e = 0 then some (expected, 2)
    else if phase = 0 ∧ 0 < e then some (expected + 1, 0)
    else if phase ≠ 2 ∧ e < 0 then some (expected + 1, 1)
    else none
  else if phase = 2 ∧ e = 0 then some (expected, 2)
  else none

/-- Shared `intRange` lists for budgets `< 19`, avoiding per-node
allocation in row generation. -/
def intRangeTable : List (List ℤ) := (List.range 19).map intRange

def intRangeShared (b : ℕ) : List ℤ :=
  if b < 19 then intRangeTable.getD b [] else intRange b

/-- Shared nonpositive int ranges `[-b, …, 0]` (ascending, as in
`intRange`) for budgets `< 19`. -/
def negIntRangeTable : List (List ℤ) :=
  (List.range 19).map fun b =>
    (List.range (b + 1)).map fun i => (i : ℤ) - (b : ℤ)

def negIntRangeShared (b : ℕ) : List ℤ :=
  if b < 19 then negIntRangeTable.getD b []
  else (List.range (b + 1)).map fun i => (i : ℤ) - (b : ℤ)

/-- Canonical exponent lists for the last `remaining` slots starting at
slot `j`, with given `budget`, `expected`, `phase`.  Shortcuts: in
phase `2` past `expected` all remaining slots are forced to `0`; with
budget `0` (and `j ≤ expected` or phase `2`) likewise.  At the expected
slot in phase `1`, only `e ≤ 0` survives `nextExpPhase`, so the range
is restricted accordingly. -/
def genCanRowAux (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → List (List ℤ)
  | 0, _, budget, _, _ => if budget = 0 then [[]] else []
  | r + 1, j, budget, expected, phase =>
      if phase = 2 ∧ expected < j then
        if budget = 0 then [List.replicate (r + 1) 0] else []
      else if budget = 0 ∧ (j ≤ expected ∨ phase = 2) then
        [List.replicate (r + 1) 0]
      else
        (if j = expected ∧ phase = 1 then negIntRangeShared budget
         else intRangeShared budget).flatMap fun e =>
          match nextExpPhase j expected phase e with
          | none => []
          | some (exp', ph') =>
              (genCanRowAux m r (j + 1) (budget - e.natAbs) exp' ph').map
                (e :: ·)

/-- Canonical rows (as lists) for threshold `nxt` and `L1` norm `k`
over `m` slots. -/
def canRowsList (m nxt k : ℕ) : List (List ℤ) :=
  genCanRowAux m m 0 k nxt 0

/-- Next threshold after list row `r` at slot index `j` (one past the
largest occurring slot `≥ nxt`, or `nxt`). -/
def nextNxtList (nxt : ℕ) (r : List ℤ) : ℕ :=
  r.zipIdx.foldl (fun acc je => if nxt ≤ je.2 ∧ je.1 ≠ 0 then max acc (je.2 + 1)
    else acc) nxt

/-- Denominator-1 check for a list row. -/
def den1List (r : List ℤ) : Bool :=
  r.all fun e => decide (0 ≤ e)

/-- List row applicability (recursive, no zip allocation). -/
def applList : List ℕ → List ℤ → Bool
  | [], [] => true
  | x :: xs, y :: ys => (decide (0 ≤ (x : ℤ) + y)) && applList xs ys
  | _, _ => true

/-- Apply a list row to a list state (recursive). -/
def applyList : List ℕ → List ℤ → List ℕ
  | [], _ => []
  | x :: xs, [] => x :: applyList xs []
  | x :: xs, y :: ys => (((x : ℤ) + y).toNat) :: applyList xs ys

/-- One list step returning the rule index. -/
def stepIdxList : List (List ℤ) → List ℕ → ℕ → Option (ℕ × List ℕ)
  | [], _, _ => none
  | r :: rest, s, acc =>
      if applList s r then some (acc, applyList s r)
      else stepIdxList rest s (acc + 1)

/-- Row at index `i` of a list of list-rows. -/
def rowAtList (rows : List (List ℤ)) (i : ℕ) : List ℤ :=
  rows.getD i []

/-- Sum of block rows (list domain), zero-filled to length `m`. -/
def sumRowsList (rows : List (List ℤ)) (B : List ℕ) (m : ℕ) : List ℤ :=
  B.foldl (fun acc i => (acc.zip (rowAtList rows i)).map (fun xy => xy.1 + xy.2))
    (List.replicate m 0)

/-- Integer-state applicability for the block checker. -/
def applZ : List ℤ → List ℤ → Bool
  | [], [] => true
  | x :: xs, y :: ys => (decide (0 ≤ x + y)) && applZ xs ys
  | _, _ => true

/-- List-domain affine block checker (mirrors `blockOKBool`). -/
def blockOKListBool (rows : List (List ℤ)) (delta : List ℤ) :
    List ℤ → List ℕ → Bool
  | _, [] => true
  | z, i :: B' =>
      decide (i < rows.length) &&
        z.all (fun e => decide (0 ≤ e)) &&
        applZ z (rowAtList rows i) &&
        (List.range i).all (fun h =>
          ((z.zip (rowAtList rows h)).zip delta).any (fun xy =>
            decide (xy.2 = 0 ∧ xy.1.1 + xy.1.2 < 0))) &&
        blockOKListBool rows delta
          ((z.zip (rowAtList rows i)).map (fun xy => xy.1 + xy.2)) B'

/-- List-domain affine certificate check at state `s0`. -/
def affineCertOKList (rows : List (List ℤ)) (s0 : List ℕ) (B : List ℕ) : Bool :=
  let delta := sumRowsList rows B s0.length
  (!B.isEmpty) &&
    B.all (fun i => decide (i < rows.length)) &&
    delta.all (fun e => decide (0 ≤ e)) &&
    blockOKListBool rows delta (s0.map (fun x => (x : ℤ))) B

/-- Ascending-length suffix-block affine search (list domain). -/
def findAffineAuxList (rows : List (List ℤ)) (s0 : List ℕ) (seqRev : List ℕ) :
    ℕ → ℕ → Option (List ℕ)
  | _, 0 => none
  | L, n + 1 =>
      if eqBlocks seqRev (seqRev.drop L) L then
        let B := (seqRev.take L).reverse
        if affineCertOKList rows s0 B then some B
        else findAffineAuxList rows s0 seqRev (L + 1) n
      else findAffineAuxList rows s0 seqRev (L + 1) n

def findAffineList (rows : List (List ℤ)) (s0 : List ℕ) (seqRev : List ℕ) :
    Option (List ℕ) :=
  findAffineAuxList rows s0 seqRev 1 24

/-- Initial list state for a matrix (1 at slot 0, 0 elsewhere). -/
def initList (rows : List (List ℤ)) : List ℕ :=
  match rows with
  | r :: _ => if r.length = 0 then [1] else 1 :: List.replicate (r.length - 1) 0
  | [] => [1]

/-- List-domain simulation search with repeated-state and affine-loop
detection (mirrors `runSearch`). -/
def runSearchList (rows : List (List ℤ)) :
    ℕ → List ℕ → List (List ℕ) → ℕ → List ℕ → Outcome
  | 0, s, _, steps, _ =>
      if stepIdxList rows s 0 = none then .halt steps else .unknown
  | fuel + 1, s, hist, steps, seqRev =>
      match stepIdxList rows s 0 with
      | none => .halt steps
      | some (i, s') =>
          if s' ∈ hist then .loop
          else if (steps + 1) % 8 = 0 then
            match findAffineList rows s' (i :: seqRev) with
            | some _ => .loop
            | none => runSearchList rows fuel s' (s' :: hist)
                (steps + 1) (i :: seqRev)
          else runSearchList rows fuel s' (s' :: hist)
            (steps + 1) (i :: seqRev)

/-- List simulator entry point (no den1 pre-check; generation prunes
denominator-1 rows before calling). -/
def decideListNoDen1 (fuel : ℕ) (rows : List (List ℤ)) : Outcome :=
  runSearchList rows fuel (initList rows) [initList rows] 0 []

/-- Fast fold result (value + undecided count). -/
structure FastResult where
  val : ℕ
  undecCount : ℕ
deriving DecidableEq, Repr

/-- A canonical row with precomputed simulation data.  The masks have
bit `j` set iff slot `j ≥ 1` occurs with that sign (`posMask`/`negMask`),
for the completeness prune in `foldGenAuxPackedPruned`. -/
structure CanRow where
  row : List ℤ
  nextNxt : ℕ
  den1 : Bool
  posPacked : ℕ
  negPacked : ℕ
  posMask : ℕ
  negMask : ℕ
  x2 : Bool
deriving DecidableEq

/-- Packed positive parts of a list row (16-bit fields, slot `j` at
bits `[16j, 16j+16)`). -/
def posPackedList (r : List ℤ) : ℕ :=
  r.zipIdx.foldl (fun acc je =>
    acc + (((if 0 < je.1 then je.1 else 0).toNat) <<< (16 * je.2))) 0

/-- Packed negative magnitudes of a list row. -/
def negPackedList (r : List ℤ) : ℕ :=
  r.zipIdx.foldl (fun acc je =>
    acc + (((if je.1 < 0 then -je.1 else 0).toNat) <<< (16 * je.2))) 0

/-- Bitmask of odd slots occurring positively in a list row. -/
def posMaskList (r : List ℤ) : ℕ :=
  r.zipIdx.foldl (fun acc je =>
    if je.2 ≠ 0 ∧ (0 : ℤ) < je.1 then acc + (1 <<< je.2) else acc) 0

/-- Bitmask of odd slots occurring negatively in a list row. -/
def negMaskList (r : List ℤ) : ℕ :=
  r.zipIdx.foldl (fun acc je =>
    if je.2 ≠ 0 ∧ je.1 < (0 : ℤ) then acc + (1 <<< je.2) else acc) 0

/-- `x/2` form of a list row: first entry `-1`, all others `≥ 0`. -/
def x2List (r : List ℤ) : Bool :=
  decide (r.getD 0 0 = -1) &&
    r.zipIdx.all (fun je => decide (je.2 = 0 ∨ (0 : ℤ) ≤ je.1))

/-- Popcount of a nibble (input taken mod 16). -/
def popcount4Nat (x : ℕ) : ℕ :=
  match x % 16 with
  | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2 | 4 => 1 | 5 => 2 | 6 => 2
  | 7 => 3 | 8 => 1 | 9 => 2 | 10 => 2 | 11 => 3 | 12 => 2 | 13 => 3
  | 14 => 3 | 15 => 4 | _ => 0

/-- Popcount for masks below `2^16` (covers slot counts `p + 1 ≤ 16`). -/
def popcountNat (x : ℕ) : ℕ :=
  popcount4Nat x + popcount4Nat (x >>> 4) + popcount4Nat (x >>> 8) +
    popcount4Nat (x >>> 12)

/-- The completeness cost of a prefix summary `pos`/`neg` (odd-slot
occurrence masks) with `x2` flag: the C++ adjustment, exact form. -/
def neededFast (pos neg : ℕ) (hx2 : Bool) : ℕ :=
  let needPos := popcountNat (neg &&& (65535 ^^^ pos))
  let needNeg := popcountNat (pos &&& (65535 ^^^ neg))
  needPos + needNeg +
    (if hx2 then (if 0 < needNeg then 1 else if 0 < needPos then 2 else 0)
     else if 0 < needNeg then 3 else 2)

/-- Bias constant: bit 15 of each 16-bit field set.  Packed biased
states keep every field in `[32768, 32768 + 18001] ⊂ [0, 65536)` under
fuel ≤ 1000 (each step changes a field by at most the row's `L1` ≤ 18
for the domains considered), so biased subtraction of negative parts
never borrows across fields and biased addition of positive parts
never carries. -/
def biasConstOf (m : ℕ) : ℕ :=
  (List.range m).foldl (fun acc j => acc + (1 <<< (15 + 16 * j))) 0

/-- All precomputed fields of a canonical row, in one fold pass
(single-pass equivalent of `nextNxtList`/`den1List`/`posPackedList`/
`negPackedList`/`posMaskList`/`negMaskList`/`x2List`). -/
def canRowOfList (nxt : ℕ) (r : List ℤ) : CanRow :=
  r.zipIdx.foldl (fun acc je =>
    let e := je.1
    let j := je.2
    { acc with
      nextNxt := if nxt ≤ j ∧ e ≠ 0 then max acc.nextNxt (j + 1)
        else acc.nextNxt,
      den1 := acc.den1 && decide ((0 : ℤ) ≤ e),
      posPacked := acc.posPacked +
        (((if (0 : ℤ) < e then e else 0).toNat) <<< (16 * j)),
      negPacked := acc.negPacked +
        (((if e < (0 : ℤ) then -e else 0).toNat) <<< (16 * j)),
      posMask := if j ≠ 0 ∧ (0 : ℤ) < e then acc.posMask + (1 <<< j)
        else acc.posMask,
      negMask := if j ≠ 0 ∧ e < (0 : ℤ) then acc.negMask + (1 <<< j)
        else acc.negMask,
      x2 := acc.x2 && decide (j = 0 ∨ (0 : ℤ) ≤ e) })
    { row := r, nextNxt := nxt, den1 := true, posPacked := 0,
      negPacked := 0, posMask := 0, negMask := 0,
      x2 := decide (r.getD 0 0 = -1) }

/-- Packed table of canonical rows indexed by `(nxt, k)`.
Denominator-1 rows are omitted: both streaming folds skip them
unconditionally (`if pr.den1 then acc`), so storing them only costs
traversal time at every node. -/
def canRowTablePacked (m p : ℕ) : List (List (List CanRow)) :=
  (List.range (m + 1)).map fun nxt =>
    if nxt = 0 then (List.range (p + 1)).map (fun _ => [])
    else (List.range (p + 1)).map fun k =>
      if k ≤ p + 1 - nxt then
        ((canRowsList m nxt k).map (canRowOfList nxt)).filter
          (fun pr => !pr.den1)
      else []

/-- Prune signature of a row: the masks and `x/2` flag that determine
the `neededFast` decision at any node. -/
def rowSig (pr : CanRow) : ℕ × ℕ × Bool :=
  (pr.posMask, pr.negMask, pr.x2)

/-- Insert a row into a list of key groups, prepending it to the
group with its key (creating that group at the end if absent). -/
def insertGroupBy {α : Type*} [DecidableEq α] (f : CanRow → α)
    (groups : List (α × List CanRow)) (pr : CanRow) :
    List (α × List CanRow) :=
  match groups with
  | [] => [(f pr, [pr])]
  | (s, rs) :: gs =>
      if s = f pr then (s, pr :: rs) :: gs
      else (s, rs) :: insertGroupBy f gs pr

/-- Group rows by key, preserving first-occurrence order of keys. -/
def groupRowsBy {α : Type*} [DecidableEq α] (f : CanRow → α)
    (rows : List CanRow) : List (α × List CanRow) :=
  rows.foldl (insertGroupBy f) []

/-- Group rows by prune signature. -/
def groupRows (rows : List CanRow) : List ((ℕ × ℕ × Bool) × List CanRow) :=
  groupRowsBy rowSig rows

/-- Packed table with each block grouped by prune signature.  Grouping
lets the pruned fold evaluate `neededFast` once per signature per node
and skip pruned groups without iterating their rows. -/
def canRowTablePackedGrouped (m p : ℕ) :
    List (List (List ((ℕ × ℕ × Bool) × List CanRow))) :=
  (canRowTablePacked m p).map fun rowsForNxt =>
    rowsForNxt.map groupRows

/-- One packed step: find the first applicable row (SWAR check
`(tmp &&& bias) == bias` for `tmp = biased - neg`). -/
def stepPacked (bias : ℕ) :
    List (ℕ × ℕ) → ℕ → ℕ → Option (ℕ × ℕ)
  | [], _, _ => none
  | (pos, ng) :: rest, b, acc =>
      let tmp := b - ng
      if tmp &&& bias == bias then some (acc, tmp + pos)
      else stepPacked bias rest b (acc + 1)

/-- Decode a biased packed state to a list state. -/
def decodePacked (m : ℕ) (b : ℕ) : List ℕ :=
  (List.range m).map (fun j => ((b >>> (16 * j)) &&& 65535) - 32768)

/-- Ascending suffix-block affine search over packed simulator traces;
certificate checked in the list domain after decoding. -/
def findAffineAuxPacked (prefRev : List CanRow) (bias m b' : ℕ) :
    List ℕ → ℕ → ℕ → Option (List ℕ)
  | _, _, 0 => none
  | seqRev, L, n + 1 =>
      if eqBlocks seqRev (seqRev.drop L) L then
        let B := (seqRev.take L).reverse
        if affineCertOKList ((prefRev.reverse).map (fun pr => pr.row))
            (decodePacked m b') B then
          some B
        else findAffineAuxPacked prefRev bias m b' seqRev (L + 1) n
      else findAffineAuxPacked prefRev bias m b' seqRev (L + 1) n

/-- Packed simulation search (mirrors `runSearchList`, on biased packed
states; history stores packed states). -/
def runSearchPacked (packedRows : List (ℕ × ℕ)) (prefRev : List CanRow)
    (bias m : ℕ) :
    ℕ → ℕ → List ℕ → ℕ → List ℕ → Outcome
  | 0, b, _, steps, _ =>
      if stepPacked bias packedRows b 0 = none then .halt steps else .unknown
  | fuel + 1, b, hist, steps, seqRev =>
      match stepPacked bias packedRows b 0 with
      | none => .halt steps
      | some (i, b') =>
          if b' ∈ hist then .loop
          else if (steps + 1) % 8 = 0 then
            match findAffineAuxPacked prefRev bias m b' (i :: seqRev) 1 24 with
            | some _ => .loop
            | none => runSearchPacked packedRows prefRev bias m fuel b'
                (b' :: hist) (steps + 1) (i :: seqRev)
          else runSearchPacked packedRows prefRev bias m fuel b'
            (b' :: hist) (steps + 1) (i :: seqRev)

/-- Packed simulator entry point on list rows (validation wrapper). -/
def decidePackedNoDen1 (fuel : ℕ) (rows : List (List ℤ)) : Outcome :=
  let m := (rows.head?.map List.length).getD 0
  let bias := biasConstOf m
  runSearchPacked (rows.map (fun r => (posPackedList r, negPackedList r)))
    ((rows.map (fun r => ⟨r, 0, false, posPackedList r, negPackedList r,
      posMaskList r, negMaskList r, x2List r⟩)).reverse)
    bias m fuel (bias + 1) [bias + 1] 0 []

/-- Enumerate surviving packed completions (rows in forward order)
for the remaining `F` rows at threshold `nxt`, remaining budget `b`
and prefix summary `(pos, neg, hx2)`, by the grouped pruned
traversal: blocks with `k > b` (and, for the last row, `k ≠ b`) are
skipped, signature groups failing the bound<2 skip or the
`neededFast` bound are dropped wholesale, and within a passing group
the subtree below each `(signature, nextNxt)` subgroup is generated
once and shared by all rows of the subgroup. -/
def genPackedCompletions
    (table : List (List (List ((ℕ × ℕ × Bool) × List CanRow))))
    (nxt F b pos neg : ℕ) (hx2 : Bool) : List (List CanRow) :=
  match F with
  | 0 => if b = 0 then [[]] else []
  | F + 1 =>
      ((table.getD nxt []).zipIdx).flatMap fun kg =>
        let k := kg.2
        if k ≤ b ∧ (F ≠ 0 ∨ k = b) then
          kg.1.flatMap fun grp =>
            let pos' := pos ||| grp.1.1
            let neg' := neg ||| grp.1.2.1
            let hx2' := hx2 || grp.1.2.2
            if (b - k) + F < 2 ∧ !hx2' then []
            else if neededFast pos' neg' hx2' ≤ (b - k) + F then
              (groupRowsBy (fun pr => pr.nextNxt) grp.2).flatMap fun ng =>
                let below := genPackedCompletions table ng.1 F (b - k)
                  pos' neg' hx2'
                ng.2.flatMap (fun pr => below.map (pr :: ·))
            else []
        else []

/-- The packed fast enumerator with completeness-cost pruning:
generate all surviving completions (two-phase, sharing duplicate
subtrees), then fold the packed simulator over them. -/
def computeFastPackedPruned (fuel p f : ℕ) : FastResult :=
  let table := canRowTablePackedGrouped (p + 1) p
  (genPackedCompletions table 1 f p 0 0 false).foldl (fun acc mat =>
    match runSearchPacked (mat.map fun pr => (pr.posPacked, pr.negPacked))
        mat.reverse (biasConstOf (p + 1)) (p + 1) fuel
        (biasConstOf (p + 1) + 1) [biasConstOf (p + 1) + 1] 0 [] with
    | .halt n => { acc with val := max acc.val n }
    | .loop => acc
    | .unknown => { acc with undecCount := acc.undecCount + 1 }) ⟨0, 0⟩

end Fractran
