# Taxonomy of the 21 Size-23 Potential Cryptids Needing a Proof

These **21** are the Size-23 Fractran machines for which a non-halting proof must still be
found *independently*. For every one, we proved a complete set of canonical→canonical
**high-level macro-transitions** covering every reachable residue class; the only thing
left unproven is a single global positivity invariant — precisely the Collatz-like
statement that makes it a potential Cryptid.

The list has been narrowed twice, and neither pass proved anything non-halting:

* **92 → 29.** Sixty-three machines were shown *equivalent* to another on the list
  (`halts_iff_<rep> : halts fm c₀ ↔ halts fm<rep> c<rep>₀`), so they carry no independent
  question.
* **29 → 21.** Eight more are *implied*: `nonhalt_<lo>_imp_nonhalt` shows that if the
  machine named in the group below never halts, then a second machine never halts either.
  Those eight remain open problems, but settling the 21 here settles them too.

Both history sections below record the details.

Group labels are the machine's own number — every group here has exactly one member, so
no two of the 21 share a high-level macro table.

Everything in the Layer-2 and Layer-3 tables below was **measured** by simulating each
machine and reading off its canonical→canonical map, not copied from the per-file
docstrings.

## The universal shape (20 of 21)

Every one except `#601` is a **base-`q` odometer coupled to a walking counter**:

- a **size register** `S` that grows multiplicatively each macro-step (`S ↦ ~p/q·S`,
  realized as a base-`q` odometer), and
- a **counter / carry register** `C` whose value is nudged each macro-step by an amount
  selected by the current digit of `S`.

The machine reaches its dead state — and halts — **iff `C` hits its floor** (`0`, or a
gap/collision line). Non-halting is therefore equivalent to a single global positivity
invariant "`C` never hits the floor", a Collatz-hard claim with no elementary proof.

Concretely the macro map has the form

```
(S, C)  ↦  (f(S),  C + δ(S))
```

with `δ` a function of the *size alone*. This was verified by simulation over `C = 4…16`
for the 18 machines other than `#26`, `#163` and `#601`, and down to `C = 1` for the eight
that carry an implication; `#26` satisfies it once the gap coordinate is used, `#163` needs
two regimes instead of one residue table, and `#601` is the Class II exception. It is the
reason the counter can be analysed as a walk driven by the digit sequence of `S`, and it is
also what makes the eight implications go through (see History: 29 → 21).

## Layer 1 — Dynamical class (2 classes)

| Class | Description | Count |
|-------|-------------|------:|
| **I. Finite-residue odometer + bounded counter** | `S` is a clean base-`q` odometer (finite residue table); `C` does a *bounded* `±k` walk selected by the current digit. Halts iff `C` (or a gap) hits 0. | **20** |
| **II. Race / two-regime** | `S` and `C` *race*: `C` is set by subtraction (no finite residue table) and the branch depends on which quantity is ahead. Halts iff the two collide on an exact affine line. | **1** |

Two members of Class I need a coordinate change before the shape above is visible:

- **`#26`** is the **gap variant**: both `a` and `c` grow, and the bounded counter is the
  *gap* `g = a − c`. In `(c, g)` coordinates it is a clean `×7/2` odometer with
  `δ = +3` (even `c`) / `−1` (odd `c`).
- **`#163`** is the **mixed-base hybrid**: one `~5/3` macro is a base-2 size drain composed
  with a base-3 carry drain, so there is no single finite residue table. It is covered
  instead by a large-carry regime (`d mod 6`) plus a small-carry reset regime.

## Layer 2 — Growth engine (ratio `p/q` and base)

Ratios are measured from the size sequence over 16 canonical steps.

### Class I — odometer + bounded counter (20)

| Engine (size map) | Base | Count | Groups (Layer 3) |
|-------------------|:----:|------:|------------------|
| `×3/2` | 2 | 1 | X323 |
| `×5/2` | 2 | 1 | X17 |
| `×7/2` | 2 | 2 | X26, X30 |
| `×4/3` | 3 | 3 | X218, X220, X304 |
| `×5/3` | 3 | 3 | X47, X48, X159 |
| `×5/4` | 4 | 2 | X317, X319 |
| `×7/4` | 4 | 3 | X11, X77, X155 |
| `×6/5` | 5 | 2 | X207, X208 |
| `×8/5` | 5 | 2 | X151, X152 |
| `×5/3` mixed-base hybrid | 2+3 | 1 | X163 |

Subtotal: **20**.

### Class II — race / two-regime (1)

| Engine | Base | Count | Group |
|--------|:----:|------:|-------|
| `×3/2` race (counter set by subtraction) | 2 | 1 | X601 |

Subtotal: **1**.

## Layer 3 — High-level macro tables (21 groups)

Each group holds the machines whose measured canonical→canonical map
`(S, C) ↦ (f(S), C + δ(S))` is the *same function*. After the 29 → 21 pass every group is a
singleton: **all 21 have pairwise different high-level maps**, so none can be reduced to
another by the methods used so far.

`Δ` is the counter-increment vector indexed by `S mod k`; the entry `−1` marks the digit
that *decreases* the counter (the one that can trigger the halt). `f` is given as
`r ↦ aq + b`, meaning `S = kq + r ↦ aq + b`. An `⟹` line records the machine outside this
list whose non-halting follows from this one's.

### `×3/2`, base 2

- **X323** — `k=2`, `f = [0↦3q+1, 1↦3q+2]` (i.e. `S ↦ ⌊3S/2⌋+1`), `Δ = [+2, −1]`.
  - `#323` `[4/15, 1/6, 21/2, 1331/3, 5/7, 2/11]` — size `d`, counter `e`
  - ⟹ `#602` (`Sz23_694_unofficial_602.nonhalt_323_imp_nonhalt`)

### `×5/2`, base 2

- **X17** — `k=2`, `S ↦ (5S+14)/2` (even, `Δ −1`) / `(5S−31)/2` (odd, `Δ +2`).
  - `#17` `[1/15, 27/77, 49/3, 10/49, 33/2]` — size `d`, counter `a`

### `×7/2`, base 2

- **X26** — the **gap variant**, in `(c, g = a−c)` coordinates: `c ↦ (7c−2)/2` (even,
  `Δg +3`) / `(7c+9)/2` (odd, `Δg −1`); halts iff the gap hits 0.
  - `#26` `[1/15, 49/3, 81/77, 10/49, 33/2]`
- **X30** — `k=2`, `S ↦ (7S+18)/2` (even, `Δ −1`) / `(7S−59)/2` (odd, `Δ +3`).
  - `#30` `[1/15, 81/77, 49/3, 10/49, 33/2]` — size `d`, counter `a`

`#26` and `#30` differ only in the order of two fractions, but the decrement lands on the
opposite parity and the affine constants differ, so they are genuinely different
high-level machines.

### `×4/3`, base 3

- **X218** — `k=3`, `f = [0↦4q+2, 1↦4q+2, 2↦4q+4]`, `Δ = [+3, −1, +1]`.
  - `#218` `[2/15, 1/6, 441/2, 121/3, 5/7, 2/11]` — size `d`, counter `e`
  - ⟹ `#359` (`Sz23_694_unofficial_359.nonhalt_218_imp_nonhalt`)
- **X220** — `k=3`, `f = [0↦4q+1, 1↦4q+2, 2↦4q+3]`, `Δ = [+3, +1, −1]`.
  - `#220` `[2/15, 1/6, 49/3, 99/2, 25/11, 2/7]` — size `e`, counter `d`
  - ⟹ `#360` (`Sz23_694_unofficial_360.nonhalt_220_imp_nonhalt`)
- **X304** — `k=3`, `f = [0↦4q+1, 1↦4q+3, 2↦4q+3]`, `Δ = [+1, +3, −1]`.
  - `#304` `[4/15, 1/12, 21/2, 121/3, 5/7, 2/11]` — size `d`, counter `e`
  - ⟹ `#592` (`Sz23_694_unofficial_592.nonhalt_304_imp_nonhalt`)

### `×5/3`, base 3

- **X47** — `k=3`, `f = [0↦5q+1, 1↦5q+3, 2↦5q+4]`, `Δ = [+1, +3, −1]`.
  - `#47` `[1/18, 4/15, 21/2, 121/3, 5/7, 2/11]` — size `d`, counter `e`
  - ⟹ `#10` (`Sz23_694_unofficial_10.nonhalt_47_imp_nonhalt`)
- **X48** — `k=3`, `f = [0↦5q, 1↦5q+2, 2↦5q+3]`, `Δ = [+1, +3, −1]`.
  - `#48` `[1/18, 4/15, 21/2, 121/3, 5/7, 3/11]` — size `c`, counter `e`
  - ⟹ `#160` (`Sz23_694_unofficial_160.nonhalt_48_imp_nonhalt`)
- **X159** — `k=3`, `f = [0↦5q+1, 1↦5q+2, 2↦5q+4]`, `Δ = [+3, −1, +1]`.
  - `#159` `[14/15, 1/6, 121/3, 63/2, 5/7, 2/11]` — size `c`, counter `e`
  - ⟹ `#273` (`Sz23_694_unofficial_273.nonhalt_159_imp_nonhalt`)

X47 and X48 share the increment vector `[+1, +3, −1]` but differ in `f` by a constant, so
they are different abstract machines.

### `×5/4`, base 4

- **X317** — `k=4`, `f = [0↦5q+1, 1↦5q+2, 2↦5q+3, 3↦5q+5]`, `Δ = [+1, 0, −1, +2]`.
  - `#317` `[4/15, 1/18, 63/2, 11/3, 5/7, 2/11]` — size `d`, counter `e`
- **X319** — `k=4`, `f = [0↦5q, 1↦5q+2, 2↦5q+4, 3↦5q+3]`, `Δ = [0, +1, +2, −1]`.
  - `#319` `[4/15, 1/24, 21/2, 11/3, 5/7, 3/11]` — size `c`, counter `e`

### `×7/4`, base 4

- **X11** — `k=4`, `f = [0↦7q+1, 1↦7q+3, 2↦7q+5, 3↦7q+6]`, `Δ = [0, +1, +2, −1]`.
  - `#11` `[1/135, 25/21, 33/5, 2/3, 7/11, 5/2]` — size `e`, counter `a`
- **X77** — `k=4`, `f = [0↦7q, 1↦7q+2, 2↦7q+4, 3↦7q+5]`, `Δ = [0, +1, +2, −1]`.
  - `#77` `[1/54, 4/15, 21/2, 11/3, 5/7, 3/11]` — size `c`, counter `e`
  - ⟹ `#156` (`Sz23_694_unofficial_156.nonhalt_77_imp_nonhalt`)
- **X155** — `k=4`, `f = [0↦7q+1, 1↦7q+3, 2↦7q+4, 3↦7q+6]`, `Δ = [+1, +2, −1, 0]`.
  - `#155` `[14/15, 1/18, 11/3, 63/2, 5/7, 2/11]` — size `c`, counter `e`

X11 and X77 again share `Δ` but differ in `f` by a constant.

### `×6/5`, base 5

- **X207** — `k=5`, `f = [0↦6q+2, 1↦6q+4, 2↦6q+6, 3↦6q+4, 4↦6q+6]`,
  `Δ = [+1, +2, +3, −1, 0]`. The size stays even, so the file states this as a `mod 10`
  table; `mod 5` subsumes it.
  - `#207` `[2/15, 1/12, 441/2, 11/3, 5/7, 2/11]` — size `c`, counter `e`
- **X208** — `k=5`, `f = [0↦6q+1, 1↦6q+3, 2↦6q+3, 3↦6q+5, 4↦6q+5]`,
  `Δ = [+1, +3, 0, +2, −1]`.
  - `#208` `[2/15, 1/12, 63/2, 11/3, 25/7, 2/11]` — size `d`, counter `e`

### `×8/5`, base 5

- **X151** — `k=5`, `f = [0↦8q+1, 1↦8q+3, 2↦8q+5, 3↦8q+5, 4↦8q+7]`,
  `Δ = [+1, +2, +3, −1, 0]`.
  - `#151` `[14/15, 1/12, 11/3, 63/2, 5/7, 2/11]` — size `d`, counter `e`
- **X152** — `k=5`, `f = [0↦8q, 1↦8q+2, 2↦8q+4, 3↦8q+6, 4↦8q+6]`,
  `Δ = [0, +1, +2, +3, −1]`.
  - `#152` `[14/15, 1/12, 11/3, 63/2, 5/7, 3/11]` — size `c`, counter `e`

### mixed-base `×5/3` hybrid

- **X163** — no single finite residue table: a base-2 size drain composed with a base-3
  carry drain. Covered by a large-carry regime (`d mod 6`) plus a small-carry reset
  regime (parities of `d`, `e`). Halts iff `e → 0`.
  - `#163` `[14/15, 1/66, 63/2, 11/3, 5/7, 3/11]`

### `×3/2` race

- **X601** — widened to a clean 3-piece affine odometer (`macroEven`/`macroOdd`/
  `macroSmall`); the counter is set by subtraction and can only reach 0 on the odd rule's
  `t = 0` line.
  - `#601` `[9/10, 1/42, 22/3, 49/2, 5/11, 3/7]`
  This is the only group whose remaining gap is stated as a machine-checked
  **equivalence**: `nonhalt_iff : ¬halts fm c₀ ↔ ∀ n, ¬Fatal (orbit n)`, reducing the whole
  question to a two-integer recurrence never hitting `2d = e+3`. See file 601 for the
  partial invariant `small_not_fatal_two_later` (≈56% of indices discharged), the
  kernel-checked prefix `fatal_free_1000`, and evidence that **both crack-methods used on
  the machines removed in the 113 → 92 pass provably fail here** — no modular obstruction,
  and no attracting-ratio wedge, since the invariant density is positive at the halt ratio.

## Summary of counts

| Layer | Partition size | Total |
|-------|----------------|------:|
| Layer 0 — all holdouts needing a proof | 1 | 21 |
| Layer 1 — dynamical class | 2 (I:20, II:1) | 21 |
| Layer 2 — growth engine | 11 ratio-families | 21 |
| Layer 3 — macro tables | **21 groups** (all singletons) | 21 |

Eight of the 21 additionally imply a machine outside this list, so proving all 21 settles
29 machines in total.

## Halting-risk simulation

Carried over from the 92-list, where one representative of each of the old groups was
iterated with its high-level macro rules until the size register passed `10^3000`–`10^5000`,
tracking the counter: **all are unlikely to halt** — every Class I odometer and the race
machine reach `>10^1000` with the counter running away, giving a residual halt probability
from ~`10^-750` down to ~`10^-44000`. (Those runs predate the regrouping, so they cover
these machines but are indexed by the old group labels.)

`X601` was pushed much further: `3.1·10⁶` macro steps, `e` past `10^684330`. Its growth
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
