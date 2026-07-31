# Taxonomy of the 92 Size-23 Potential Cryptids

The 92 **potential Cryptids** are the Size-23 Fractran machines that almost certainly never
halt but for which no tractable rigorous proof exists. For every one, we proved a complete set of
canonical→canonical **high-level macro-transitions** covering every reachable
residue class; the *only* thing left unproven is a single global positivity
invariant — precisely the Collatz-like statement that makes it a potential Cryptid.

This document organizes all 92 into a taxonomy of **three nested layers**, from
least specific (dynamical class) to most specific (machines whose high-level
macro tables coincide). Counts are given at every layer and sum to 92 throughout.

> **How "high-level rules match up" is defined (most-specific layer).**
> Two potential Cryptids are placed in the same most-specific group iff their proven
> canonical→canonical macro table is *the same abstract machine* — i.e. the same
> `(growth ratio, odometer base, counter-increment vector indexed by digit, halt
> mechanism)` — up to which physical register plays the "size" vs "counter" role
> and up to fraction reordering. This includes both (a) pairs the proofs
> established rigorously as register relabelings / conjugations
> (`fm∘σ = σ∘fm`), identical maps, or matrix-similar mirrors, and (b) machines
> discovered independently that turn out to have the identical macro table. It
> deliberately does **not** merge mere "fraction siblings": e.g. #155 and #156
> differ only in one fraction yet put the decrement on a different residue
> (`c≡2` vs `D≡3`), so they are genuinely different high-level machines and land
> in different groups.

---

## The universal shape (all 92)

Every potential Cryptid is a **base-`q` odometer coupled to a walking counter**:

- a **size register** `S` that grows multiplicatively each macro-step (`S ↦ ~p/q·S`,
  realized as a base-`q` odometer), and
- a **counter / carry register** `C` whose value is nudged each macro-step by an
  amount selected by the current digit of `S`.

The machine reaches its dead state — and halts — **iff `C` hits its floor** (`0`,
or a gap/collision line). Non-halting is therefore equivalent to a single
global positivity invariant "`C` never hits the floor", a Collatz-hard claim with
no elementary proof. All 92 share this shape; the layers below refine *how* `S`
grows, *how* `C` is driven, and *which machines are literally the same map*.

---

## Layer 1 — Dynamical class (2 classes)

| Class | Description | Count |
|-------|-------------|------:|
| **I. Finite-residue odometer + bounded counter** | `S` is a clean base-`q` odometer (finite residue table); `C` does a *bounded* `±k` walk by the current digit. Halts iff `C` (or a gap) hits 0. | **91** |
| **II. Race / two-regime machines** | `S` and `C` *race*: `C` is set by subtraction / exponential coupling (no finite residue table), and the branch depends on which quantity is ahead. Halts iff the two collide on an exact affine line. | **1** |

Total: **92**.

---

## Layer 2 — Growth engine (ratio `p/q` and base)

### Class I — odometer + bounded counter (91)

| Engine (size map) | Base | Count | Most-specific groups (Layer 3) |
|-------------------|:----:|------:|--------------------------------|
| `×3/2` | 2 | 6  | X1 |
| `×5/2` ("5/2-Collatz") | 2 | 3  | X2 |
| `×7/2` ("7/2-Collatz") | 2 | 3  | X3 |
| `×4/3` | 3 | 19 | X4, X5, X6 |
| `×5/3` | 3 | 15 | X7, X8 |
| `×5/4` | 4 | 8  | X9, X10 |
| `×7/4` | 4 | 16 | X11, X12 |
| `×6/5` | 5 | 12 | X13, X14 |
| `×8/5` | 5 | 8  | X15, X16 |
| `×5/3` mixed-base hybrid | 2+3 | 1 | X17 |

Subtotal: **91**.

### Class II — race / two-regime (1)

| Engine | Base | Count | Most-specific groups |
|--------|:----:|------:|----------------------|
| `×3/2` race (counter set by subtraction) | 2 | 1 | R |

Subtotal: **1**.

---

## Layer 3 — Matching high-level macro tables (18 groups)

Each group below is a set of potential Cryptids whose proven canonical→canonical macro
table is the *same abstract machine*. `[…]` after a size map is the
counter-increment vector indexed by the size digit (`r0, r1, …`); the entry `−1`
marks the single digit that *decreases* the counter (the one that can trigger the
halt). "size / counter roles" notes which register carries each role.

### Class I groups (91)

#### `×3/2`, base 2 (6)

- **X1 — `S ↦ ⌊3S/2⌋+1`, counter walk `+2` (even digit) / `−1` (odd), halts iff counter → 0.**  (6)
  `#323, #324, #602, #603, #642, #643`
  All exact register relabelings of one another (`fm∘σ = σ∘fm` verified);
  `#324/#603` are the `d↔e` mirrors, `#642/#643` move the counter to register `a`.

#### `×5/2`, base 2 (3)

- **X2 — `S ↦ ~5/2·S`, carry `a` walk `+2` (odd `S`) / `−1` (even `S`), halts iff `a = 0` on an even step.**  (3)
  `#17, #25, #247`
  `#247` = matrix-similar mirror of `#17`; `#25` is the same walk with the size in
  register `e` (independently proven).

#### `×7/2`, base 2 (3)

- **X3 — `S ↦ ~7/2·S`, counter walk `−1` (even) / `+3` (odd).**  (3)
  `#26, #30, #586`
  `#30` and `#586` halt iff the carry `a → 0` (`#586` re-derived from scratch, not
  a relabel of `#17` — its `R2` magnitude genuinely differs, giving `7/2` not
  `5/2`). `#26` is the **gap variant**: it tracks `g = a − c` and halts iff the gap
  hits 0.

#### `×4/3`, base 3 (19)

- **X4 — `S = 3m+r ↦ ~4m`, counter `[+1, +3, −1]` (dec at `r2`), halts iff counter → 0.**  (7)
  `#304, #305, #592, #593, #650, #651, #658`
  `#305`=`d↔e` of `#304`; `#592`=exact relabel of `#304`; `#593`=`d↔e` of `#592`;
  `#650/#651` and `#658` relabel onto `#592`/`#587` with re-derived phase lemmas.
- **X5 — `S = 3m+r ↦ ~4m`, counter `[+3, +1, −1]` (dec at `r2`).**  (6)
  `#220, #221, #360, #361, #467, #469`
  `#221` = `d↔e` twin of `#220`; `#360/#361` mirrors; `#467/#469` register-permuted.
- **X6 — same `[+3, +1, −1]` vector but the size is always **even** (dispatch `S mod 6`).**  (6)
  `#218, #219, #359, #362, #465, #466`
  `#219`=`d↔e` twin; `#359`=relabel `(a,b,c)↦(b,c,a)`; `#362`=`d↔e` of `#359`;
  `#465/#466`=register-perm conjugates of `#218`.

#### `×5/3`, base 3 (15)

- **X7 — `S = 3m+r ↦ ~5m`, counter `[+1, +3, −1]` (dec at `r2`), halts iff counter → 0.**  (9)
  `#10, #47, #48, #72, #160, #162, #315, #316, #587`
  Strongly-linked core `{#10, #48, #315, #316, #587}` ("structurally identical");
  `#162`=matrix-similar to `#160`; `#47`, `#160` place the size in register `d`;
  `#72` places the *counter* in register `a` (carry `2r−1` walk) — same abstract map.
- **X8 — `S = 3m+r ↦ ~5m`, counter `[+3, −1, +1]` (dec at `r1`).**  (6)
  `#159, #161, #273, #274, #554, #555`
  `#161`=same function as `#159`; `#273/#274` = register-relabelled twins;
  `#554/#555` = exact relabelings (`fm∘σ = σ∘fm`).

#### `×5/4`, base 4 (8)

- **X9 — `S = 4m+r ↦ 5m+{1,2,3,5}`, counter `[+1, 0, −1, +2]` (dec at `r2`), halts iff counter → 0.**  (6)
  `#317, #318, #588, #589, #656, #657`
  `#318`=`d↔e` dual of `#317`; `#588`=exact relabel of `#317`; `#589`=`d↔e` of `#588`;
  `#656/#657`=relabel onto `#588`.
- **X10 — `S = 4k+r ↦ 5k+{…}`, counter `[0, +1, +2, −1]` (dec at `r3`).**  (2)
  `#319, #320`
  `#320` = `d↔e` register relabel of `#319`.

#### `×7/4`, base 4 (16)

- **X11 — `S = 4k+r ↦ ~7k`, counter multiset `{0,+1,+2,−1}` with the decrement on `r3`.**  (10)
  `#11, #52, #76, #77, #156, #158, #321, #322, #600, #648`
  Strong clusters `{#11, #321, #600, #648}` and `{#76, #77, #322}`; `#52, #156, #158`
  are independent discoveries with the identical `[0, +1, +2, −1]` table.
- **X12 — same `~7/4` engine, decrement on `r2`, vector `[+1, +2, −1, 0]`.**  (6)
  `#155, #157, #276, #277, #556, #557`
  `#276/#277` and `#556/#557` = exact relabelings of `#155`; `#157` = independent
  same-table discovery (size in register `D`).

#### `×6/5`, base 5 (12)

- **X13 — `~6/5` odometer with the size always **even** (dispatch `mod 10`/`mod 20`), halts iff counter → 0.**  (6)
  `#207, #209, #363, #366, #460, #461`
  `#209`=`d↔e` twin of `#207`; `#363/#366` mirrors; `#460/#461`=register-perm conjugates.
- **X14 — `~6/5` odometer, any parity, counter `[+1, +3, 0, +2, −1]` (dec at `r4`).**  (6)
  `#208, #210, #364, #365, #462, #463`
  `#210`=`d↔e` twin; `#364/#365` relabels; `#462/#463`=register perms of `#208`.

#### `×8/5`, base 5 (8)

- **X15 — `S = 5m+r ↦ ~8m` (usually `S` odd), counter `[+1, +2, +3, −1, 0]` by `S mod 5`.**  (6)
  `#151, #153, #278, #279, #552, #553`
  `#153` = both-parity extension of `#151` (identical `S mod 5` table); `#278/#279`
  same table; `#552/#553` = exact relabelings of `#151`.
- **X16 — same `~8/5` engine with the size always **even** (dispatch `mod 10`).**  (2)
  `#152, #154`
  `#154` = last-fraction sibling of `#152`, identical even-size table.

#### mixed-base `×5/3` hybrid (1)

- **X17 — `#163`: `~5/3` per macro from a base-2 size drain composed with a base-3 carry drain.**  (1)
  `#163`
  Two incompatible bases make it Collatz-like; covered by a large-carry regime
  (`d mod 6`) plus a small-carry reset regime (parities of `d`,`e`). Halts iff `e → 0`.

### Class II groups (1)

#### `×3/2` race (1)

- **R — `#601`: widened to a clean 3-piece affine odometer (`macroEven/macroOdd/macroSmall`); the counter is set by subtraction and can only reach 0 on the odd rule's `t = 0` line.**  (1)
  `#601`

---

## Summary of counts

| Layer | Partition size | Total |
|-------|----------------|------:|
| Layer 0 — all potential Cryptids | 1 | 92 |
| Layer 1 — dynamical class | 2 (I:91, II:1) | 92 |
| Layer 2 — growth engine | 11 ratio-families | 92 |
| Layer 3 — matching macro tables | **18 groups** | 92 |

The 18 most-specific groups, by size:
10 (X11); 9 (X7); 7 (X4); 6 (X1, X5, X6, X8, X9, X12, X13, X14, X15);
3 (X2, X3); 2 (X10, X16); 1 (X17, R).

---

## Halting-risk simulation (one representative per group)

Each representative was iterated with its high-level macro rules until the size
register passed `10^3000`–`10^5000` (raw steps ≳ size, so well beyond 10^1000),
tracking the counter. **All groups are unlikely to halt** — every Class I odometer
(X1–X17) and the surviving race group `R` reach >10^1000 with the counter
running away, giving a residual halt probability from ~`10^-750` down to
~`10^-44000`. **No group is left needing further analysis.**

---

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
the dynamics warrants. The one race machine with no attracting ratio, `R` (#601), is
genuinely chaotic (1807 distinct ratios in 2000 macro steps) and survives.

All 21 proofs are `theorem nonhalt : ¬halts fm c₀`, each depending only on
`[propext, Classical.choice, Quot.sound]`.

