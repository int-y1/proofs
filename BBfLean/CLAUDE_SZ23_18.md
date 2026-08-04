# Taxonomy of the 18 Size-23 Potential Cryptids Needing a Proof

This is the taxonomy expressed through the `Hydra` Cryptid predicate
from `BBfLean/Cryptid.lean`. For **16** of the groups we proved a machine-checked
equivalence

```lean
theorem nonhalt_iff_hydra : ¬halts fm c₀ ↔ Hydra r_num r_den geo_offset walk_offset init
```

reducing that machine's
non-halting to a single Collatz-like positivity statement about a `def Hydra` odometer walk.
The remaining **2** groups are not expressible as a `def Hydra`. That is `16 + 2 = 18`
groups.

`Hydra r_num r_den geo_offset walk_offset init` iterates

```
(x, y)  ↦  (r_num · (x / r_den) + geo_offset[x % r_den],   y + walk_offset[x % r_den])
```

from `init`, and asserts the walk `y` stays `≥ 0` forever. So `x` is a base-`r_den`
odometer of ratio `r_num / r_den` (the *size*), `y` is a random walk (the *counter*) whose
step is chosen by the current digit `x % r_den`, and the machine halts iff the walk ever
goes negative. This is exactly the `(S, C) ↦ (f(S), C + δ(S))` shape,
now written as a single reusable definition. Every prop below has `gcd(r_num, r_den) = 1`.

The list has been narrowed three times, and no pass proved anything non-halting: **92 → 29**
(equivalences), **29 → 21** (implications), **21 → 18** (shared Hydra props). All four
history sections below record the details.

## Layer 1 — Expressibility (3 classes)

| Class | Description | Count |
|-------|-------------|------:|
| **I. Hydra-expressible** | `¬halts fm c₀ ↔ Hydra …` proven; size is a single finite-residue odometer, counter a digit-driven walk | **16** |
| **II. Not expressible** | size map is not a single finite-residue odometer | **1** |
| **III. Race** | counter set by subtraction, no residue table | **1** |

Not expressible:

- **`#163`** — the **mixed-base hybrid**: a `~5/3` macro is a base-2 size drain composed
  with a base-3 carry drain, so there is no single finite residue table. Covered instead by
  a large-carry regime (`d mod 6`) plus a small-carry reset regime — not a `def Hydra`.
- **`#601`** — the **race / two-regime** exception: `S` and `C` *race*, `C` is set by
  subtraction (no finite residue table) and the branch depends on which quantity is ahead.
  Halts iff the two collide on an exact affine line. Its file states the residual gap as a
  bespoke `nonhalt_iff : ¬halts fm c₀ ↔ ∀ n, ¬Fatal (orbit n)` over a two-integer
  recurrence, not a `Hydra` prop.

Two Hydra-expressible members needed a coordinate change before the `Hydra` shape was
visible:

- **`#26`** is the **gap variant**: both `a` and `c` grow, and the walk is the *gap*
  `g = a − c`. In `(c, g)` coordinates it is a clean `×7/2` odometer.
- The parity-locked machines (`#218`, `#207`, `#152`, `#151`) keep their size in a register
  that stays even/odd, so the `Hydra` size is the halved register (`x/2` or `(x−1)/2`); and
  `#159`'s base-6 digit is deterministic mod 2, so its `Hydra` size is base 3.

## Layer 2 — Growth engine (ratio `r_num/r_den`, base `r_den`)

Ratios are measured from the size sequence over 16 canonical steps.

### Class I — Hydra odometer + walk (16)

| Engine | Base | Count | Groups (Layer 3) |
|--------|:----:|------:|------------------|
| `×3/2` | 2 | 1 | #323 |
| `×5/2` | 2 | 1 | #17 |
| `×7/2` | 2 | 1 | #26 |
| `×4/3` | 3 | 2 | #218, #304 |
| `×5/3` | 3 | 3 | #47, #48, #159 |
| `×5/4` | 4 | 2 | #317, #319 |
| `×7/4` | 4 | 3 | #11, #77, #155 |
| `×6/5` | 5 | 1 | #207 |
| `×8/5` | 5 | 2 | #152, #151 |

Subtotal: **16**.

### Class II / III — not Hydra (2)

| Engine | Base | Count | Group |
|--------|:----:|------:|-------|
| `×5/3` mixed-base hybrid | 2+3 | 1 | #163 |
| `×3/2` race (counter set by subtraction) | 2 | 1 | #601 |

Subtotal: **2**.

## Layer 3 — Hydra props (16 groups)

Each entry gives the machine(s), the fraction list, the size/counter registers, and the
proven `Hydra` prop. `geo_offset` and `walk_offset` are indexed by the digit `x % r_den`.

### `×3/2`, base 2

- **#323** `[4/15, 1/6, 21/2, 1331/3, 5/7, 2/11]` — size `d`, counter `e`
  - `Hydra 3 2 [1, 2] [2, -1] (1, 2)`

### `×5/2`, base 2

- **#17** `[1/15, 27/77, 49/3, 10/49, 33/2]` — size `d`, counter `a`. This is Size-23's
  Fenrir: the machine is byte-identical to Size-22 `#29`.
  - `Hydra 5 2 [2, 0] [-1, 2] (1, 0)`

### `×7/2`, base 2

- **#26** — same `Hydra` prop as #30, so their non-halting is provably equivalent (each
  file proves `nonhalt_iff_hydra` with this identical RHS):
  - `Hydra 7 2 [-1, 8] [3, -1] (1, 2)`

### `×4/3`, base 3

- **#218** — same `Hydra` prop as #220 (provably equivalent):
  - `Hydra 4 3 [1, 2, 3] [3, 1, -1] (1, 3)`
- **#304** `[4/15, 1/12, 21/2, 121/3, 5/7, 2/11]` — size `d`, counter `e`
  - `Hydra 4 3 [1, 3, 3] [1, 3, -1] (1, 1)`

### `×5/3`, base 3

- **#47** `[1/18, 4/15, 21/2, 121/3, 5/7, 2/11]` — size `d`, counter `e`
  - `Hydra 5 3 [1, 3, 4] [1, 3, -1] (1, 1)`
- **#48** `[1/18, 4/15, 21/2, 121/3, 5/7, 3/11]` — size `c`, counter `e`
  - `Hydra 5 3 [0, 2, 3] [1, 3, -1] (1, 1)`
- **#159** `[14/15, 1/6, 121/3, 63/2, 5/7, 2/11]` — size `c`, counter `e`. (Register `c` is
  mod 6, but its low bit is deterministic, so the `Hydra` size is base 3.)
  - `Hydra 5 3 [1, 2, 4] [3, -1, 1] (1, 3)`

`#47` and `#48` share the walk `[1,3,-1]` but differ in `geo_offset` by a constant, so they
are different abstract machines.

### `×5/4`, base 4

- **#317** `[4/15, 1/18, 63/2, 11/3, 5/7, 2/11]` — size `d`, counter `e`
  - `Hydra 5 4 [1, 2, 3, 5] [1, 0, -1, 2] (1, 1)`
- **#319** `[4/15, 1/24, 21/2, 11/3, 5/7, 3/11]` — size `c`, counter `e`
  - `Hydra 5 4 [0, 2, 4, 3] [0, 1, 2, -1] (1, 0)`

### `×7/4`, base 4

- **#11** `[1/135, 25/21, 33/5, 2/3, 7/11, 5/2]` — size `e`, counter `a`
  - `Hydra 7 4 [1, 3, 5, 6] [0, 1, 2, -1] (1, 0)`
- **#77** `[1/54, 4/15, 21/2, 11/3, 5/7, 3/11]` — size `c`, counter `e`
  - `Hydra 7 4 [0, 2, 4, 5] [0, 1, 2, -1] (1, 0)`
- **#155** `[14/15, 1/18, 11/3, 63/2, 5/7, 2/11]` — size `c`, counter `e`
  - `Hydra 7 4 [1, 3, 4, 6] [1, 2, -1, 0] (1, 1)`

`#11` and `#77` share the walk `[0,1,2,-1]` but differ in `geo_offset` by a constant.

### `×6/5`, base 5

- **#207** — same `Hydra` prop as #208 (provably equivalent):
  - `Hydra 6 5 [1, 3, 3, 5, 5] [1, 3, 0, 2, -1] (1, 1)`

### `×8/5`, base 5

- **#152** `[14/15, 1/12, 11/3, 63/2, 5/7, 3/11]` — size `c` (always even), counter `e`
  - `Hydra 8 5 [0, 2, 3, 5, 7] [0, 2, -1, 1, 3] (2, 4)`
- **#151** `[14/15, 1/12, 11/3, 63/2, 5/7, 2/11]` — size `d` (always odd), counter `e`
  - `Hydra 8 5 [1, 2, 4, 6, 7] [2, -1, 1, 3, 0] (0, 1)`

## Halting-risk simulation

Carried over from the 92-list, where one representative of each of the old groups was
iterated with its high-level macro rules until the size register passed `10^3000`–`10^5000`,
tracking the counter: **all are unlikely to halt** — every Class I odometer and the race
machine reach `>10^1000` with the counter running away, giving a residual halt probability
from ~`10^-750` down to ~`10^-44000`. (Those runs predate the regrouping, so they cover
these machines but are indexed by the old group labels.)

`#601` was pushed much further: `3.1·10⁶` macro steps, `e` past `10^684330`. Its growth
rate is `log₁₀ e_n = 0.22031·n` (`λ ≈ 1.6607`), regimes fire at `S 56% / E 25% / O 19%`, and
the per-step hit model `P ≈ 1/(3e_n)` calibrates to within ≈2× of the observed near-miss
counts. Total expected hits over all time ≈ `0.66`, essentially all of it in the first ~15
macro steps (every `|e−2d| < 1000` event is at `n ≤ 13` and every `|e−2d| < 10⁶` event at
`n ≤ 29`). Residual after `n` steps ≈ `0.53/e_n`.

## History: 113 → 92

The taxonomy originally covered **113** potential Cryptids. Twenty-one of them, in seven groups,
have since been given full machine-checked non-halting proofs and removed. In every case
the "Collatz-hard" reputation came from something present but un-inspected, not from real
number-theoretic difficulty.

| removed group | machines | how it behaved | invariant that closed it |
|---|---|---|---|
| `R6` (old) | #216, #472 | counter `M = e−3d+5`, halts iff `M = 0`; naive collision heuristic *diverges* (`≈(3/8)·log T` expected hits) | An exact conservation law hiding in the macro table: `t = (e−d−1)/2` increments by **exactly 1** per macro. Splitting on `t mod 2` gives two alternating families with `3j ≤ k` / `k+2 ≤ 3j ≤ 3k`; the halt is excluded by the first and by parity in the second. |
| `T` | #573 | the "one genuinely Collatz-hard" machine: size map is not a finite residue table, it recurses on `v₂(D−3)` (unbounded depth) | The unbounded recursion is only iteration of `B ↦ B/2+3`, which **strictly decreases while `B > 6`** — a halving measure, not an obstruction. Strong induction on `B` carrying `7 ≤ B ∧ 2B ≤ E+2`. |
| `D` | #131, #528, #534 | residual counter `a1` documented as having "no closed form" | It already *did*: every branch of the file's own `finishGen0` returns an explicit witness, giving `a1 = a₀ + ⌊D/3⌋ + D%3`, so `a1 = 0` iff `4d = 5c`. That is exactly the *boundary* of the regime `5c ≤ 8a` already carried — making the inequality **strict** is the whole proof. |
| `R1`, `R2`, `R3` | #122, #125, #126, #306, #604, #644 | size/counter race, halt on `ρ = c/e → 1/3` | Attracting-ratio wedge (see below): `9e ≤ 25c ∧ 2c ≤ e` / `3e ≤ 200c ∧ 500c ≤ 51e`, floor `801 ≤ e`. |
| `R4` | #215, #367, #471 | halt from a *branch parameter* going negative, not an output hitting 0 | Same wedge idea, keyed on counter **parity** so alternation is automatic. |
| `R5` | #214, #368, #470 | halt is a *collision line* `c = 3d−5` **between** the two regimes | Wedge straddling the line, with `c = 3d−5` strictly between the two windows. |
| `R6` (new) | #325, #590, #659 | halt line `e = 3d−4` sits just under the regime boundary | Wedge `7e ≤ 20d ∧ 2d ≤ e` / `e ≤ 200d ∧ 100d ≤ 13e`, floor `320 ≤ e`. |

The four race groups all fell to one idea — an **attracting ratio**: the two regimes
strictly alternate and `ρ = counter/size` converges to an attracting period-2 cycle, so the
halt line sits at a ratio the orbit is exponentially repelled from and the safety margin is
`Θ(size)` rather than a random walk. The composite maps and their fixed points are
`(8−9ρ)/(11−3ρ)` → `(10−2√19)/3` (R1–R3), `(2−7ρ)/(8−4ρ)` → `(15−√193)/8` (R4),
`(8ρ−8)/(ρ−7)` → `(15+√193)/2` (R5), `(7−9ρ)/(10−6ρ)` → `(19−√193)/12` (R6). Two
by-products: R1/R2/R3 induce the *literally identical* integer map (one group, not three),
and the R4/R5/R6 fixed points all lie in `ℚ(√193)` — so the Layer-3 partition is finer than
the dynamics warrants. The one race machine with no attracting ratio, `#601`, is
genuinely chaotic (1807 distinct ratios in 2000 macro steps) and survives.

All 21 proofs are `theorem nonhalt : ¬halts fm c₀`, each depending only on
`[propext, Classical.choice, Quot.sound]`.

## History: 92 → 29

Sixty-three of the 92 were removed by proving them **equivalent** to another machine on the
list, rather than by proving them non-halting. Each removed file now carries

```lean
theorem halts_iff_<rep> : halts fm c₀ ↔ halts fm<rep> c<rep>₀
```

so it halts exactly when its representative does. All 63 depend only on
`[propext, Classical.choice, Quot.sound]` (9 need only `propext`). Nothing was *solved*:
the open question count drops from 92 to 29 because the duplicates were identified.

Two reusable tools do the work, both in `BBfLean/Size23/Conjugacy.lean`.

**Tool 1 — `Conj.halts_conj` (44 reductions).** If a register permutation `σ` intertwines
two machines as an identity of **total** functions, `fm₂ (σ q) = (fm₁ q).map σ`, then
`halts fm₂ (σ q) ↔ halts fm₁ q`. Totality is what makes it transport halting rather than
merely orbits: halting *is* the statement that the orbit reaches a configuration where the
step function is `none`, so the correspondence must hold at the dead configurations too. A
priority flip between two rules is harmless exactly when their guards are disjoint once the
higher rules are excluded. `Conj.halts_iff_of_stepStar` discards a finite prefix when the
two start configurations correspond only after a few steps.

Two independent conditions are needed, and both were checked by brute force over all 120
register permutations: the conjugacy itself, **and** that the `σ`-image of one orbit merges
with the other. Of 107 conjugate pairs inside the groups, only 68 merge.

**Tool 2 — `Conj.halts_iff_of_driver` (19 reductions).** For machines that are *not*
relabelings but whose proven macro tables are the same abstract map. Exhibit one abstract
state space with a total successor `next` and a dead predicate `D`, embed it into both
machines, and check that a live driver step is a `⊢⁺` on both sides while a dead driver
state halts on both. Then the two halt together: the driver either reaches a dead state or
it doesn't, and each case transfers to both machines at once. This needs **no shared
arithmetic proposition** — the driver's own `D` plays that role and is never analysed —
which makes it much shorter than the Size-22 Fenrir route of proving both sides equal a
common `prop_hydra`.

The driver reductions, with the change of size variable each needed:

| reduction | note |
|---|---|
| `#25 → #17`, `#247 → #17` | Size-23's Fenrir. `#25`'s size is `(d₁₇ − 2)/5`; `#247`'s docstring relabel swaps two rules whose guards *overlap*, so the conjugacy genuinely fails on the reachable orbit. |
| `#587 → #10`, `#316 → #48`, `#320 → #319`, `#322 → #77`, `#209 → #207` | identical tables, counter-zero state immediately dead |
| `#315 → #47`, `#305 → #304`, `#593 → #592`, `#318 → #317`, `#158 → #156`, `#157 → #155`, `#210 → #208`, `#153 → #151` | counter-zero state drains the size register and dies |
| `#586 → #30` | counter is register `a`; death needs an *even* size, so `D` carries the parity |
| `#321 → #11`, `#154 → #152`, `#658 → #47` | found by the cross-group audit below |

**A correction to the earlier taxonomy.** The audit that produced the last three
reductions derived each machine's macro map by *simulation* rather than from its docstring,
and compared all pairs **across** groups. That exposed a misfiling: `#658` was listed under
`×4/3` in the 92-list, but its size sequence is `0, 1, 3, 6, 11, 19, 33, 56` with ratio
`1.6667` — it is a `×5/3` machine, and it turned out to be equivalent to `#47`.

The equivalence classes, with representatives:

```
[ 10]←587                     [ 11]←52,76,321,600,648      [ 17]←25,247
[ 26] alone                   [ 30]←586                    [ 47]←72,315,658
[ 48]←316                     [ 77]←322                    [151]←153,278,279,552,553
[152]←154                     [155]←157,276,277,556,557    [156]←158
[159]←161,554,555             [160]←162                    [163] alone
[207]←209,363,366,460,461     [208]←210,364,365,462,463    [218]←219,465,466
[220]←221,467,469             [273]←274                    [304]←305,650,651
[317]←318,588,589,656,657     [319]←320                    [323]←324,642,643
[359]←362                     [360]←361                    [592]←593
[601] alone                   [602]←603
```

## History: 29 → 21

Eight of the 29 were removed by proving an **implication** rather than an equivalence. In
each case two machines run the *same* abstract macro map but start with different counters,
so their orbits run in lockstep on the size while the counter of one stays a fixed amount
above the other's and the two never meet. The machine with the lower counter is the one
that would die first, so its non-halting forces the other's:

| theorem (in the implied machine's file) | statement | gap |
|---|---|---:|
| `Sz23_694_unofficial_602.nonhalt_323_imp_nonhalt` | `#323` non-halting ⟹ `#602` non-halting | 2 |
| `Sz23_694_unofficial_592.nonhalt_304_imp_nonhalt` | `#304` ⟹ `#592` | 1 |
| `Sz23_694_unofficial_360.nonhalt_220_imp_nonhalt` | `#220` ⟹ `#360` | 1 |
| `Sz23_694_unofficial_359.nonhalt_218_imp_nonhalt` | `#218` ⟹ `#359` | 1 |
| `Sz23_694_unofficial_10.nonhalt_47_imp_nonhalt`   | `#47`  ⟹ `#10`  | 1 |
| `Sz23_694_unofficial_160.nonhalt_48_imp_nonhalt`  | `#48`  ⟹ `#160` | 2 |
| `Sz23_694_unofficial_273.nonhalt_159_imp_nonhalt` | `#159` ⟹ `#273` | 1 |
| `Sz23_694_unofficial_156.nonhalt_77_imp_nonhalt`  | `#77`  ⟹ `#156` | 1 |

Note the direction is not always from the lower-numbered machine: in X47 it is `#47` that
implies `#10`.

Each proof is `progress_nonhalt` over the predicate

```
P q  :=  ∃ m e,  q = HIcanon(size m, e + gap + 1)  ∧  ¬halts fmLO (LOcanon(size m, e + 1))
```

which carries the lower machine's non-halting along as part of the invariant. A case on the
size residue applies the lower machine's macro at counter argument `e` and the higher
machine's at `e + gap`; because the counter increment depends on the size alone, the gap
propagates by itself and nothing has to be said about it. The one subtlety is the
decrementing digit, where the successor's counter is `e` and must be shown `≥ 1` to fit the
invariant — that comes by contradiction from a `halts<lo>_of_counter_zero` lemma, so the
"counter cannot go below zero" reasoning enters exactly once per pair.

All eight depend only on `[propext, Quot.sound]`.

The eight implied machines — `#602, #592, #360, #359, #10, #160, #273, #156` — remain open
problems in their own right, since the converse implications do not hold. What the pass
establishes is that they need no *separate* argument: a proof of the 21 machines listed
above settles all 29.

## History: 21 → 18

This pass introduced no new non-halting result — it is a **reformulation**. Each of the 19
Hydra-expressible machines was given a machine-checked
`theorem nonhalt_iff_hydra : ¬halts fm c₀ ↔ Hydra r_num r_den geo_offset walk_offset init`
(clean axioms `[propext, Classical.choice, Quot.sound]`), turning the per-file macro table
into a single `def Hydra` prop. Two effects then reduced 21 groups to 18.

**1. gcd reduction.** Five props were first written with `gcd(r_num, r_den) = 2`, because
the machine's literal register doubled the odometer base. Dividing out the common factor
gives the canonical `gcd = 1` form with the **identical** walk orbit (verified by
simulation), so the `nonhalt_iff_hydra` statement is unchanged as a proposition:

| machine | as-measured (`gcd 2`) | canonical (`gcd 1`) |
|---|---|---|
| #218 | `Hydra 8 6 [2,0,4,0,6,0] [3,0,1,0,-1,0] (2,3)` | `Hydra 4 3 [1,2,3] [3,1,-1] (1,3)` |
| #159 | `Hydra 10 6 [1,2,4,6,7,9] [3,-1,1,3,-1,1] (1,3)` | `Hydra 5 3 [1,2,4] [3,-1,1] (1,3)` |
| #207 | `Hydra 12 10 [2,0,6,0,6,0,10,0,10,0] [1,0,3,0,0,0,2,0,-1,0] (2,1)` | `Hydra 6 5 [1,3,3,5,5] [1,3,0,2,-1] (1,1)` |
| #152 | `Hydra 16 10 [0,0,4,0,6,0,10,0,14,0] [0,0,2,0,-1,0,1,0,3,0] (4,4)` | `Hydra 8 5 [0,2,3,5,7] [0,2,-1,1,3] (2,4)` |
| #151 | `Hydra 16 10 [0,3,0,5,0,9,0,13,0,15] [0,2,0,-1,0,1,0,3,0,0] (1,1)` | `Hydra 8 5 [1,2,4,6,7] [2,-1,1,3,0] (0,1)` |

For the four parity-locked machines the reduction substitutes `x = 2u` (or `2u+1`) — the
size register stays even/odd, so the halved register is a clean `gcd = 1` odometer; in Lean
this is a lemma `iterate_eq_s` reusing the file's existing `dseq_even` / `dseq_odd`
invariant. For `#159` (which visits all residues) the two iterates are the **same function**
on `ℤ × ℤ` — its base-6 digit is deterministic mod 2, so `hydra_iterate 10 6 …` and
`hydra_iterate 5 3 …` are equal by `funext` (`hydra_funeq`).

**2. Conjugacy exposed.** With every prop in canonical form, three pairs turn out to have
**identical** `Hydra` props. Since both files prove `nonhalt_iff_hydra` with the same RHS,
each pair's non-halting reduces to the *same* positivity statement — the two machines are
conjugate:

| pair | shared `Hydra` prop | change of coordinates |
|---|---|---|
| `#26 ≡ #30` | `Hydra 7 2 [-1, 8] [3, -1] (1, 2)` | #26's counter is the gap `a − c`; #30's is register `a` (via its E-snapshot) |
| `#207 ≡ #208` | `Hydra 6 5 [1, 3, 3, 5, 5] [1, 3, 0, 2, -1] (1, 1)` | #207 tracks the size in `c` (even, halved); #208 tracks it in `d` |
| `#218 ≡ #220` | `Hydra 4 3 [1, 2, 3] [3, 1, -1] (1, 3)` | #218 tracks the size in `d` (even, halved); #220 in `e`, with counter `d` |

Collapsing the three pairs takes the 19 expressible machines to **16** distinct `Hydra`
props; with `#163` and `#601` (not `Hydra`-expressible) that is **18** groups.

Unlike the `92 → 29` and `29 → 21` passes (which used `Conj.halts_conj`,
`Conj.halts_iff_of_driver`, and `progress_nonhalt` to *remove* open questions), `21 → 18`
does not reduce the number of open problems: all 21 machines — and the eight they imply —
remain open. It only records that three pairs are the same Cryptid and so need not be
attacked separately, and that the surviving obstruction for each of the 16 props is exactly
"the walk of a fixed `def Hydra` odometer never goes negative."
