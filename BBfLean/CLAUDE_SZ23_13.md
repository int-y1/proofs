# Taxonomy of the 13 Size-23 Potential Cryptids Needing a Proof

This is the taxonomy expressed through the `Hydra` Cryptid predicate
from `BBfLean/Cryptid.lean`. For **12** of the groups we proved a machine-checked
equivalence

```lean
theorem nonhalt_iff_hydra : ¬halts fm c₀ ↔ Hydra r_num r_den geo_offset walk_offset init
```

reducing that machine's
non-halting to a single Collatz-like positivity statement about a `def Hydra` odometer walk.
The remaining **1** group (`#601`) is not expressible as a `def Hydra`. That is `12 + 1 = 13`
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

The list has been narrowed four times. The first three proved nothing non-halting — **92 → 29**
(equivalences), **29 → 21** (implications), **21 → 14** (shared and conjugate Hydra props) — but
the fourth, **14 → 13**, *did*: `#163` is now proven non-halting. See the history sections below
for more details.

## Layer 1 — Expressibility (2 classes)

| Class | Description | Count |
|-------|-------------|------:|
| **I. Hydra-expressible** | `¬halts fm c₀ ↔ Hydra …` proven; size is a single finite-residue odometer, counter a digit-driven walk | **12** |
| **II. Race** | `#601`: counter set by subtraction, no residue table | **1** |

The one remaining non-`Hydra` holdout:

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

Ratios are measured from the size sequence and confirmed by the `def Hydra` formalization.

### Class I — Hydra odometer + walk (12)

| Engine | Base | Count | Groups (Layer 3) |
|--------|:----:|------:|------------------|
| `×3/2` | 2 | 1 | #323 |
| `×5/2` | 2 | 1 | #17 |
| `×7/2` | 2 | 1 | #26 |
| `×4/3` | 3 | 1 | #218 |
| `×5/3` | 3 | 2 | #47, #159 |
| `×5/4` | 4 | 2 | #317, #319 |
| `×7/4` | 4 | 2 | #11, #77 |
| `×6/5` | 5 | 1 | #207 |
| `×8/5` | 5 | 1 | #151 |

Subtotal: **12**.

### Class II — not Hydra (1)

| Engine | Base | Count | Group |
|--------|:----:|------:|-------|
| `×3/2` race (counter set by subtraction) | 2 | 1 | #601 |

Subtotal: **1**.

## Layer 3 — Hydra props (12 groups)

Each entry gives the machine(s), the fraction list, the size/counter registers, and the
proven `Hydra` prop. `geo_offset` and `walk_offset` are indexed by the digit `x % r_den`.

Seven further machines are listed under their representative rather than on their own;
see `History: 21 → 14` for a breakdown of these seven machines.

The 12 do not collapse any further. Such a conjugacy preserves the growth ratio, so only the
three same-ratio pairs (`#47`/`#159`, `#317`/`#319`, `#11`/`#77`) could be related and all
three match only at chance; statistically all 66 pairs look independent (over `10⁶` aligned
steps, max mutual information between digit streams `1.6·10⁻⁵` bits and max walk-increment
correlation `0.003`, both at the finite-sample floor), so these need 12 separate proofs.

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
  - Implies **#304** `[4/15, 1/12, 21/2, 121/3, 5/7, 2/11]` (size `d`, counter `e`,
    `Hydra 4 3 [1, 3, 3] [1, 3, -1] (1, 1)`), whose odometer is this one *doubled*:
    `x₃₀₄ (n+1) = 2·x₂₁₈ n + 1`.

### `×5/3`, base 3

- **#47** `[1/18, 4/15, 21/2, 121/3, 5/7, 2/11]` — size `d`, counter `e`
  - `Hydra 5 3 [1, 3, 4] [1, 3, -1] (1, 1)`
- **#159** `[14/15, 1/6, 121/3, 63/2, 5/7, 2/11]` — size `c`, counter `e`. (Register `c` is
  mod 6, but its low bit is deterministic, so the `Hydra` size is base 3.)
  - `Hydra 5 3 [1, 2, 4] [3, -1, 1] (1, 3)`
  - Implies **#48** `[1/18, 4/15, 21/2, 121/3, 5/7, 3/11]` (size `c`, counter `e`,
    `Hydra 5 3 [0, 2, 3] [1, 3, -1] (1, 1)`): `x₄₈ (n+1) = x₁₅₉ n + 1`.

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
  - **Equivalent** to **#155** `[14/15, 1/18, 11/3, 63/2, 5/7, 2/11]` (size `c`, counter
    `e`, `Hydra 7 4 [1, 3, 4, 6] [1, 2, -1, 0] (1, 1)`): `x₁₅₅ n = x₇₇ (n+1) − 1`, and here
    the counters line up with no gap.

`#11` and `#77` share the walk `[0,1,2,-1]` but differ in `geo_offset` by a constant; that
pair is genuinely unrelated. `#77`'s actual partner is `#155`, where the walk is a cyclic
rotation of `#77`'s rather than the same list.

### `×6/5`, base 5

- **#207** — same `Hydra` prop as #208 (provably equivalent):
  - `Hydra 6 5 [1, 3, 3, 5, 5] [1, 3, 0, 2, -1] (1, 1)`

### `×8/5`, base 5

- **#151** `[14/15, 1/12, 11/3, 63/2, 5/7, 2/11]` — size `d` (always odd), counter `e`
  - `Hydra 8 5 [1, 2, 4, 6, 7] [2, -1, 1, 3, 0] (0, 1)`
  - Implies **#152** `[14/15, 1/12, 11/3, 63/2, 5/7, 3/11]` (size `c` always even, counter
    `e`, `Hydra 8 5 [0, 2, 3, 5, 7] [0, 2, -1, 1, 3] (2, 4)`): `x₁₅₁ (n+1) = x₁₅₂ n − 1`.

## Halting-risk simulation

The 13 open groups are all unlikely to halt.

**The 12 `Hydra` props.** Each was iterated for `10⁶` odometer steps — the size reaches
`10^79183` to `10^544069` — and its digit stream `x % r_den` put through some fifty tests
per machine; nothing turned up worth pursuing, with no test
surviving at `p < 0.01` and the three borderline flags failing a pre-registered replication
on fresh steps. That is forced rather than lucky: since `gcd(r_num, r_den) = 1` the
first-`k`-digit map `Z/r_den^k → (Z/r_den)^k` is a bijection (the Terras/Everett
parity-vector property of the Collatz map), so digit `k`-tuples are exactly uniform over
seeds and the tests only ask whether each orbit is generic for that ensemble. Every
`walk_offset` has positive mean, so each walk has drift `+1/2` or `+1` per step and Lundberg
exponent `θ ∈ [0.48, 1.29]`, giving a residual halt risk `≈ Σ_{n≥N} e^{−θ·yₙ}` that is below
`10^-10` by step `100`, and `10^-104013` after the simulated `10⁶`
(worst case `#323`; the other eleven run from `10^-104633` down to `10^-559742`) — the whole
residual sitting in the opening ~20 steps, where `y` is still `0`–`3` and one `−1` digit is
fatal.

**`#601`.** Iterated from its proven macro table `M`, cross-checked against the raw machine
over the first 23 canonical states (`4.6·10⁶` raw steps): `3.1·10⁶` macro steps, `max(d,e)`
past `10^682974`, no halt. Growth `log₁₀ sizeₙ = 0.22031·n` (`λ ≈ 1.6608`), regimes
`S 56% / E 25% / O 19%`. The halt line is `2d = e+3` and the orbit's closest approach ever
is `|2d−e−3| = 1`, at macro step `0`. The near-miss counts calibrate the risk model:
`42 / 30 / 16 / 8` states lie within `10⁹ / 10⁶ / 10³ / 10` of the halt line, against
`41 / 27 / 14 / 5` predicted by "the distance is uniform on a window of width `~sizeₙ`" — so
the near misses are *only* the early steps where the size has not yet outgrown the
tolerance, with no excess clustering near the line. Per-step hit chance `≈ 1/sizeₙ`, tail
from step `n` `≈ 2.5/sizeₙ`, total expected hits over all time `O(1)` and concentrated in
the opening ~20 steps; residual after the simulated prefix `~10^-682974`.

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

## History: 21 → 14

This pass introduced no new non-halting result — it is a **reformulation**. Each of the 19
Hydra-expressible machines was given a machine-checked
`theorem nonhalt_iff_hydra : ¬halts fm c₀ ↔ Hydra r_num r_den geo_offset walk_offset init`
(clean axioms `[propext, Classical.choice, Quot.sound]`), turning the per-file macro table
into a single `def Hydra` prop. Three effects then reduced 21 groups to 14.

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
props.

**3. Shifted coordinates.** Comparing the *digit streams* `x % r_den` of the 16 props
against each other — over all `r_den!` digit relabelings and time shifts — turns up four
more exact matches. These are invisible to a literal comparison of `Hydra` props: the
change of coordinates `x ↦ α·x + β` relabels the digit, which cyclically **rotates**
`geo_offset` and `walk_offset` rather than shifting them by a constant. Each was then
verified symbolically, one case per residue class, as `f_B(α·x + β) = α·f_A(x) + β`:

| relation | odometer conjugacy | counter relation |
|---|---|---|
| `#218 ⟹ #304` | `x₃₀₄(n+1) = 2·x₂₁₈(n) + 1` | `y₃₀₄(n+1) = y₂₁₈(n) + 1` |
| `#159 ⟹ #48` | `x₄₈(n+1) = x₁₅₉(n) + 1` | `y₄₈(n+1) = y₁₅₉(n) + 1` |
| `#77 ⟺ #155` | `x₁₅₅(n−1) = x₇₇(n) − 1` | `y₁₅₅(n) = y₇₇(n+1)` |
| `#151 ⟹ #152` | `x₁₅₁(n+1) = x₁₅₂(n) − 1` | `y₁₅₁(n+1) = y₁₅₂(n) − 1` |

In every case the two walks take the *same* increments one step out of phase, so the
counters differ by a constant and the reduction is the gap argument of the `29 → 21` pass.
`#77 ⟺ #155` is a genuine equivalence because the gap is `0` and the one discarded value
`y₇₇ 0 = 0` is `≥ 0` outright. `#218`'s conjugacy is the doubling that made its
as-measured form `Hydra 8 6 …` have `gcd = 2`: `#304` tracks the *odd* shadow of that same
base-6 system.

The four proofs live entirely at the `Hydra` level — since both files already prove
`nonhalt_iff_hydra`, only the commuting square is needed, so no FM reasoning appears:

| theorem | file |
|---|---|
| `Sz23_694_unofficial_304.nonhalt_218_imp_nonhalt` | `¬halts fm218 c218₀ → ¬halts fm c₀` |
| `Sz23_694_unofficial_48.nonhalt_159_imp_nonhalt` | `¬halts fm159 c159₀ → ¬halts fm c₀` |
| `Sz23_694_unofficial_152.nonhalt_151_imp_nonhalt` | `¬halts fm151 c151₀ → ¬halts fm c₀` |
| `Sz23_694_unofficial_155.halts_iff_77` | `halts fm c₀ ↔ halts fm77 c77₀` |

all on `[propext, Classical.choice, Quot.sound]`, sharing one generic lemma
`Conj.semiconj_iterate` in `BBfLean/Size23/Conjugacy.lean` — a third reusable tool alongside
`Conj.halts_conj` and `Conj.halts_iff_of_driver`. `Size23Summary.lean` now derives `hydra304`,
`hydra48`, `hydra155` and `hydra152` from `hydra218`, `hydra159`, `hydra77` and `hydra151`,
taking the file from 18 `sorry`s to **14**.

That leaves **12** distinct `Hydra` props; with `#163` and `#601` (not `Hydra`-expressible)
that is **14** groups.

Unlike the `92 → 29` and `29 → 21` passes (which used `Conj.halts_conj`,
`Conj.halts_iff_of_driver`, and `progress_nonhalt` to *remove* open questions), effects 1
and 2 do not reduce the number of open problems: they only record that three pairs are the
same Cryptid. Effect 3 does reduce it — four machines now need no separate argument — but
nothing has been *solved*: all 21 machines, and the eight they imply, remain open. The
surviving obstruction for each of the 12 props is exactly "the walk of a fixed `def Hydra`
odometer never goes negative."

## History: 14 → 13

The first pass to actually **prove** a survivor non-halting. `#163` — the mixed-base `×5/3`
hybrid, one of the two non-`Hydra` holdouts — is now closed:

```lean
theorem Sz23_694_unofficial_163.nonhalt : ¬halts fm c₀   -- [propext, Classical.choice, Quot.sound]
```

wired into `Size23Summary.nonhalt163`, taking the file from 14 `sorry`s to **13**.

The argument is the **attracting-ratio wedge** that settled the `R1…R6` race groups (History:
113 → 92), adapted to the mixed-base setting. Two structural facts make it go:

- The two regimes **strictly alternate** `R, L, R, L, …` from the start, and the reset step
  `R` is a *single uniform affine map* `(d, e) ↦ (2d − e + 1, d − 3e + 4)` (all four
  `macro_r2_*` subcases collapse to it); only the large-carry `L` (the six `macro_r1_*`) is
  digit-dependent.
- The counter/size ratio `ρ = e/d` is repelled from the halt ratio: the halt line `d = 3e−4`
  has `ρ → 1/3`, while the orbit converges to `ρ* = (9 − 2√19)/5 ≈ 0.056` within ~100 steps.

The subtlety (and why this took a false start): a **two-sided** ratio cone is *not*
forward-invariant here — because `L` is digit-dependent, the next `ρ` is not monotone in `ρ`,
and reachable-shaped grid points escape any interval `[ρ_lo, ρ_hi]` (witness
`(200,17) → (640,25)`). But the halt line is at *high* `ρ`, so only an **upper** bound is
needed, and the one-sided `d ≥ 8e − 6` (`ρ ≲ 1/8`) *is* forward-invariant above a small floor
(verified clean over `3.8·10⁷` states). Formalised as a two-phase invariant over the strict
alternation:

- reset states satisfy `Qr(d,e) := 8e ≤ d+6 ∧ 100 ≤ d ∧ 1 ≤ e`;
- large-carry states satisfy `Ql(D,E) := D+5 ≤ 3E ∧ 2E ≤ D+2 ∧ 100 ≤ D`.

`stepA` (a reset step, 4 parity subcases) carries `Qr → Ql`; `stepB` (a large-carry step, 6
subcases on `D mod 6`) carries `Ql → Qr`; both discharge by `omega` after applying the file's
existing macros, and `Qr` excludes every halt state (`d = 3e−4` fails `8e ≤ d+6` for `e ≥ 1`).
The orbit enters the wedge at `(0,0,0,103,5)` after a six-macro bootstrap, and
`progress_nonhalt` finishes it.

This leaves **`#601`** — the race machine, whose `S`-heavy non-alternating regime sequence has
*no* attracting ratio (the ratio density is positive at the halt value, so no one-sided bound
is forward-invariant) — as the **sole genuinely-open Size-23 holdout** among these thirteen.
