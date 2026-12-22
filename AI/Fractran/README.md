# Fractran busy beaver (`BBFractran`)

`BBFractran p f` is the maximum runtime of a halting Fractran program with
`p` primes used (`Σ Ω(num)+Ω(den)`) and `f` fractions, starting from state
`2` (`Basic.lean`, `Lemmas.lean`).  The championship table is in
`../tmp/fractran.txt`.  The full plan for the enumerator work is in
`../tmp/enumerator_plan.md`.

## Python enumerator (`../tmp/enumerate.py`)

Canonical-program enumeration (odd primes renamed by first appearance)
with three sound non-halting certificates — denominator-1 row, repeated
state, affine loop — and `--jobs` multiprocessing sharded by first
fraction.

```sh
python3 ../tmp/enumerate.py 3 2                 # BBFractran 3 2 = 2 (188 programs)
python3 ../tmp/enumerate.py 8 3                 # = 10 (2,230,920 programs, ~6 s)
python3 ../tmp/enumerate.py 9 4 --jobs 12       # = 11 (103,153,944 programs, ~32 s)
python3 ../tmp/enumerate.py 3 2 --bound 2       # check no program exceeds 2 (exit 1 if it does)
```

## Lean verified enumerator (`Enumerate/`)

Mirrors `../tmp/busybeaver/` (BB(5)): computable enumeration of abstract
slot matrices + certificate-carrying decider + fold correctness.

| File | Contents |
|---|---|
| `Enumerate/Basic.lean` | `matsEnum p f`: `f` rows over `p+1` slots, total `L1 = p`; membership characterization |
| `Enumerate/Decider.lean` | `decideMat`: simulation with denominator-1 and repeated-state loop certificates; soundness by fuel induction |
| `Enumerate/Canon.lean` | Odd-slot permutation invariance (`HaltsInMat_perm`) + canonical representatives (`exists_canon`, via `Tuple.sort`) |
| `Enumerate/CanonGen.lean` | Row-by-row canonicality (`canRowProp`, `CanFrom`, `nextNxt` threshold characterization) used by the fast enumerator proofs |
| `Enumerate/Alg.lean` | Slot-matrix transfer lemma (`rowL1_rowOf`) |
| `Enumerate/Complete.lean` | Completeness (`CompleteMat`, `x/2` row), column summaries and cost bounds, grid-bound lemmas |
| `Enumerate/Fast.lean` | Fast packed enumerator (`computeFastPackedPruned`): SWAR simulator, on-demand canonical rows, completeness-cost pruning |
| `Enumerate/FastProof.lean` | Soundness of the fast enumerator; `BBFractran_eq_of_computeFastPackedPruned` |
| `Diagonal/Values.lean` | Computed values `BBFractran p f` not in the offset files below (pruned fast enumerator checks + explicit champions via `BBFractran_eq_of_computeFastPackedPruned_of_le_refined`) |
| `Diagonal/Diag0.lean`–`Diag4.lean` | Values of `BBFractran (n + c) n` by offset `c = 0, 1, 2, 3, 4` (small cases + computed entries; constancy for `c = 0, 1, 2, 3` with values `1, 2, 3, 5` from `n ≥ 1, 2, 2, 3` respectively) |
| `Diagonal/F0.lean`–`F2.lean` | Slices by fixed fraction count `f = 0, 1, 2` (`F0`: all `p`; `F1`: all `p`; `F2`: all `p`) |

Proved entries: `BBFractran 3 2 = 2` (also the hand proof in `Small.lean`),
`BBFractran 4 2 = 3`, `BBFractran 4 3 = 2`, `BBFractran 5 3 = 3`,
`BBFractran 5 2 = 4`, `BBFractran 6 2 = 5`, `BBFractran 6 3 = 5`,
`BBFractran 7 2 = 6`, `BBFractran 7 3 = 7` (affine-loop decider in
`Enumerate/Decider.lean`), `BBFractran 8 2 = 7`, `BBFractran 8 3 = 10`.

The `(5, 3)` check enumerates only the 18,708 canonical matrices
(odd-prime renaming symmetry) instead of all 511,668 matrices:
generation ~0.55 s + simulation ~0.1 s under `native_decide`
(previously ~20 s uncanonical).

Timings (`native_decide` profiler): `(5, 2)` ~0.13 s, `(6, 3)` ~0.85 s,
`(7, 3)` ~5.5 s (table construction ~2.4 s, generation recursion ~0.3 s,
hard-core simulation ~2.7 s; denominator-1-flagged matrices, 77% of
finals, are skipped without simulation).

## Fast enumerator (`Enumerate/Fast.lean`)

The fast path used for all proved entries: on-demand canonical
list-rows by coordinate generation, streaming fold with
denominator-1 and completeness-cost prefix pruning, list simulator,
and a SWAR packed-integer simulator (biased 16-bit fields in one
`Nat`).  Soundness is proved in `Enumerate/FastProof.lean`
(`BBFractran_eq_of_computeFastPackedPruned`).  Timings: `(7, 3)` ~0.9 s,
`(8, 3)` ~4.3 s (table ~0.45 s, traversal ~2.8 s, simulation ~1 s).
`(8, 3)` generation alone was 25.3 s with the previous architecture
(2,230,920 canonical matrices).
