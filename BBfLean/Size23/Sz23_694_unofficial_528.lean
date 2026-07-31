import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #528: [7/30, 33/2, 8/77, 25/11, 22/5]

Vector representation:
```
-1 -1 -1  1  0
-1  1  0  0  1
 3  0  0 -1 -1
 0  0  2  0 -1
 1  0 -1  0  1
```

This Fractran program does NOT halt (formerly listed as a Cryptid; now proven).
It is the cyclic relabel `(a,b,c,d,e) ↦ (b,c,d,e,a)` of #131; the non-halting proof is the port of #131's — see that
file's docstring for the argument (the drain counter `a1` is explicit, and `a1 = 0`
happens only on the line `8a = 5c`, which the invariant `5c + 1 ≤ 8a` excludes).
Note `σ` does not fix `c₀`, so the bootstrap differs and is re-derived.

## Orbit structure

This machine is the register-permuted twin of #131 (the two machines are
identical under the cyclic relabelling `(a,b,c,d,e) ↦ (b,c,d,e,a)`, with the
five rules in the same priority order). Its orbit runs through a canonical
family `(0, c, 0, 0, a)` with a growing "size" register `c` (position `b`) and a
"counter" register `a` (position `e`). Each canonical state maps to the next one
through three phases:

* **phase A** (`R4`, repeated `a` times): unfold the counter into `c`, reaching
  `(0, c, 2a, 0, 0)`.
* **the drain** (`R5,R1,R3,R1,…` super-rounds): convert `(c, d)` into a fresh
  counter and an exponent, reaching the tail-start
  `(0, (2a+c) % 3, 0, (2a+c) / 3, a1)`. Writing `S = 2a + c`, the drain leaves the
  exponent `S / 3` and residue `S % 3` — both exact — while the new counter `a1`
  is a Collatz-like residual.
* **the tail** (`R3,R2,R2,R2` super-rounds): if `a1 ≥ 1`, run the counter down,
  reaching the next canonical state `(0, S, 0, 0, a1 + 2⌊S/3⌋)`.

Composing the three phases, the size register is transformed by the exact clean
map `c ↦ 2a + c`, while the counter becomes `a ↦ a1 + 2·⌊(2a+c)/3⌋`.

## Why it is a Cryptid

The machine HALTS iff the drain ever produces `a1 = 0`: then the tail-start
`(0, c1, 0, e1, 0)` is a dead state (no rule fires). The counter `a1` has no
elementary closed form — it is governed by the base-`3`/base-`4` digit
interleaving of an exponentially growing orbit, Collatz-like with no invariant.
Empirically the size grows by a ratio `≈ 2.366` per macro-step and, simulating
past `10⁵` steps, the counter never once reaches `0`. The program therefore most
likely does NOT halt, but a rigorous proof would require controlling the digit
distribution of the orbit, which is intractable, so it is treated as a Cryptid.

## What is proven (essentially complete high-level rules)

The lemmas below cover EVERY reachable canonical state (all residues of the size,
via the regime `1 ≤ c ∧ 5c ≤ 8a`, which the orbit never leaves — verified
numerically past `10⁵` steps), so they simulate the machine canonical-to-canonical
for arbitrarily long; the only thing left unproven is that the counter `a1` stays
`≥ 1` forever.

* `bootstrap` : `c₀ ⊢* (0, 1, 0, 0, 1)`, the first canonical state.
* `masterDrain` : the complete drain, covering all residue classes.
* `tailLoop` : the tail super-round loop.
* `cycle` : the canonical → next-canonical macro; it reaches the tail-start for
  ALL residues, and — the moment the counter `a1 = m + 1 ≥ 1` — reaches the next
  canonical state. The single unproven fact is `a1 ≥ 1`.

The reusable phase lemmas are `blockRound`, `roundA`/`roundB`, `finishGen0`, and
`tailRound`.

Author: Claude
Tokens used: 81352
-/

namespace Sz23_694_unofficial_528

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c+1, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d, e+1⟩
  | ⟨a, b, c, d+1, e+1⟩ => some ⟨a+3, b, c, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+2, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+1, b, c, d, e+1⟩
  | _ => none

/-- Phase A: `R4` drains register `a` into `d` (two units of `d` per unit of `a`). -/
theorem phaseA (c : ℕ) : ∀ a d, ((0, c, d, 0, a) : Q) [fm]⊢* (0, c, 2 * a + d, 0, 0) := by
  intro a
  induction a with
  | zero => intro d; rw [show 2 * 0 + d = d from by ring]; finish
  | succ a ih =>
    intro d
    step fm
    apply stepStar_trans (ih (d + 2))
    rw [show 2 * a + (d + 2) = 2 * (a + 1) + d from by ring]; finish

/-- Size super-round (`R5,R1,R3,R1,R1,R1`): remove `4` from `c` and `5` from `d`,
    adding `3` to `e`. Valid for all `c, d ≥ 0` thanks to the `+4/+5` offsets. -/
theorem blockRound (c d e : ℕ) :
    ((0, c + 4, d + 5, e, 0) : Q) [fm]⊢⁺ (0, c, d, e + 3, 0) := by
  execute fm 6

/-- `d`-drain super-round from the counter-zero form (`a = 0`): reduce `d` by `3`,
    add `1` to `e`, and seed the counter to `2`. -/
theorem roundA (d e : ℕ) :
    ((0, 0, d + 3, e + 1, 0) : Q) [fm]⊢⁺ (0, 0, d, e + 2, 2) := by
  execute fm 6

/-- `d`-drain super-round from a positive counter: reduce `d` by `3`, add `1` to
    `e`, and add `1` to the counter. -/
theorem roundB (a d e : ℕ) :
    ((0, 0, d + 3, e + 1, a + 1) : Q) [fm]⊢⁺ (0, 0, d, e + 2, a + 2) := by
  execute fm 8

/-- Exponent-emitting finish: from the counter-carrying form `(0, 0, D, E+1, a)`,
    drain `D` completely, emitting `⌊D/3⌋` into the exponent. The residual counter is
    `a + ⌊D/3⌋ + D % 3`; in particular it is **positive** unless `a = D = 0`, which is
    itself the dead state. -/
theorem finishGen0 : ∀ D a E, 1 ≤ a + D →
    ∃ a1, 1 ≤ a1 ∧ ((0, 0, D, E + 1, a) : Q) [fm]⊢* (0, D % 3, 0, (E + 1) + D / 3, a1) := by
  intro D
  induction' D using Nat.strongRecOn with D IH
  intro a E hpos
  rcases a with _ | a'
  · -- a = 0 : the counter is re-seeded to `2` by the first round
    rcases D with _ | _ | _ | D'
    · exact absurd hpos (by omega)
    · refine ⟨2, by omega, ?_⟩; execute fm 2
    · refine ⟨3, by omega, ?_⟩; execute fm 6
    · obtain ⟨a1, ha1, h⟩ := IH D' (by omega) 2 (E + 1) (by omega)
      refine ⟨a1, ha1, ?_⟩
      have hmod : (D' + 3) % 3 = D' % 3 := by omega
      have hdiv : (E + 1) + (D' + 3) / 3 = (E + 1 + 1) + D' / 3 := by omega
      rw [hmod, hdiv]
      exact stepStar_trans (stepPlus_stepStar (roundA D' E)) h
  · -- a = a' + 1 : every round adds one to the counter
    rcases D with _ | _ | _ | D'
    · exact ⟨a' + 1, by omega, by finish⟩
    · refine ⟨a' + 2, by omega, ?_⟩; execute fm 4
    · refine ⟨a' + 3, by omega, ?_⟩; execute fm 8
    · obtain ⟨a1, ha1, h⟩ := IH D' (by omega) (a' + 2) (E + 1) (by omega)
      refine ⟨a1, ha1, ?_⟩
      have hmod : (D' + 3) % 3 = D' % 3 := by omega
      have hdiv : (E + 1) + (D' + 3) / 3 = (E + 1 + 1) + D' / 3 := by omega
      rw [hmod, hdiv]
      exact stepStar_trans (stepPlus_stepStar (roundB a' D' E)) h

/-- The complete drain. From `(0, c, d, e, 0)` with `1 ≤ c` and `5c < 4d` the machine
    reaches the tail-start `(0, (c+d)%3, 0, e+(c+d)/3, a1)` with `a1 ≥ 1`, for every
    residue class of the size. Strictness of `5c < 4d` is exactly what is needed:
    `4d = 5c` is the one configuration that drains to `(0, 0, 0, e, 0)` — the dead state. -/
theorem masterDrain : ∀ c, 1 ≤ c → ∀ d e, 5 * c < 4 * d →
    ∃ a1, 1 ≤ a1 ∧ ((0, c, d, e, 0) : Q) [fm]⊢⁺ (0, (c + d) % 3, 0, e + (c + d) / 3, a1) := by
  intro c
  induction' c using Nat.strongRecOn with c IH
  intro hc d e hd
  rcases c with _ | _ | _ | _ | c'
  · omega
  · -- c = 1 : lead-in `R5,R1` reaches `(0, 0, d-2, e+1, 1)`, then finish.
    obtain ⟨dd, rfl⟩ : ∃ dd, d = dd + 2 := ⟨d - 2, by omega⟩
    obtain ⟨a1, ha1, h⟩ := finishGen0 dd 1 e (by omega)
    refine ⟨a1, ha1, ?_⟩
    have hmod : (1 + (dd + 2)) % 3 = dd % 3 := by omega
    have hdiv : e + (1 + (dd + 2)) / 3 = (e + 1) + dd / 3 := by omega
    rw [hmod, hdiv]
    refine stepPlus_stepStar_stepPlus ?_ h
    execute fm 2
  · -- c = 2
    rcases Nat.lt_or_ge d 4 with hlt | hge
    · -- d = 3 base
      have : d = 3 := by omega
      subst this
      refine ⟨2, by omega, ?_⟩
      show ((0, 2, 3, e, 0) : Q) [fm]⊢⁺ (0, (2 + 3) % 3, 0, e + (2 + 3) / 3, 2)
      rw [show (2 + 3) % 3 = 2 from by omega, show e + (2 + 3) / 3 = e + 1 from by omega]
      execute fm 6
    · -- d ≥ 4 : lead-in reaches `(0, 0, d-4, e+2, 1)`
      obtain ⟨dd, rfl⟩ : ∃ dd, d = dd + 4 := ⟨d - 4, by omega⟩
      obtain ⟨a1, ha1, h⟩ := finishGen0 dd 1 (e + 1) (by omega)
      refine ⟨a1, ha1, ?_⟩
      have hmod : (2 + (dd + 4)) % 3 = dd % 3 := by omega
      have hdiv : e + (2 + (dd + 4)) / 3 = (e + 1 + 1) + dd / 3 := by omega
      rw [hmod, hdiv]
      refine stepPlus_stepStar_stepPlus ?_ h
      execute fm 6
  · -- c = 3 : `d ≥ 4` from the regime; split off `d = 4, 5`, else lead-in.
    obtain ⟨dd, rfl⟩ : ∃ dd, d = dd + 4 := ⟨d - 4, by omega⟩
    rcases dd with _ | _ | dd
    · -- d = 4 base
      refine ⟨1, by omega, ?_⟩
      show ((0, 3, 4, e, 0) : Q) [fm]⊢⁺ (0, (3 + 4) % 3, 0, e + (3 + 4) / 3, 1)
      rw [show (3 + 4) % 3 = 1 from by omega, show e + (3 + 4) / 3 = e + 2 from by omega]
      execute fm 6
    · -- d = 5 base
      refine ⟨2, by omega, ?_⟩
      show ((0, 3, 5, e, 0) : Q) [fm]⊢⁺ (0, (3 + 5) % 3, 0, e + (3 + 5) / 3, 2)
      rw [show (3 + 5) % 3 = 2 from by omega, show e + (3 + 5) / 3 = e + 2 from by omega]
      execute fm 10
    · -- d = dd + 6 : lead-in reaches `(0, 0, dd, e+3, 1)`
      obtain ⟨a1, ha1, h⟩ := finishGen0 dd 1 (e + 2) (by omega)
      refine ⟨a1, ha1, ?_⟩
      have hmod : (3 + (dd + 6)) % 3 = dd % 3 := by omega
      have hdiv : e + (3 + (dd + 6)) / 3 = (e + 2 + 1) + dd / 3 := by omega
      rw [hmod, hdiv]
      refine stepPlus_stepStar_stepPlus ?_ h
      execute fm 10
  · -- c ≥ 4 : size super-round reduces `c` by `4`, then recurse or finish.
    obtain ⟨dd, rfl⟩ : ∃ dd, d = dd + 5 := ⟨d - 5, by omega⟩
    rcases c' with _ | c''
    · -- c = 4 : after the round `c = 0`, finish directly.
      obtain ⟨a1, ha1, h⟩ := finishGen0 dd 0 (e + 2) (by omega)
      refine ⟨a1, ha1, ?_⟩
      have hmod : (4 + (dd + 5)) % 3 = dd % 3 := by omega
      have hdiv : e + (4 + (dd + 5)) / 3 = (e + 2 + 1) + dd / 3 := by omega
      rw [hmod, hdiv]
      exact stepPlus_stepStar_stepPlus (blockRound 0 dd e) h
    · -- c ≥ 5 : recurse on `c - 4`.
      obtain ⟨a1, ha1, h⟩ := IH (c'' + 1) (by omega) (by omega) dd (e + 3) (by omega)
      refine ⟨a1, ha1, ?_⟩
      have hmod : ((c'' + 1 + 4) + (dd + 5)) % 3 = ((c'' + 1) + dd) % 3 := by omega
      have hdiv : e + ((c'' + 1 + 4) + (dd + 5)) / 3 = (e + 3) + ((c'' + 1) + dd) / 3 := by omega
      rw [hmod, hdiv]
      exact stepPlus_trans (blockRound (c'' + 1) dd e) h

/-- Tail super-round (`R3,R2,R2,R2`): with a positive counter, spend one unit of
    the exponent to add `2` to the counter and `3` to the size register. -/
theorem tailRound (a c e : ℕ) :
    ((0, c, 0, e + 1, a + 1) : Q) [fm]⊢⁺ (0, c + 3, 0, e, a + 3) := by
  execute fm 4

/-- Tail loop: run the exponent `e` down to zero, growing the size register. -/
theorem tailLoop (a c : ℕ) : ∀ e,
    ((0, c, 0, e, a + 1) : Q) [fm]⊢* (0, c + 3 * e, 0, 0, a + 1 + 2 * e) := by
  intro e
  induction e generalizing a c with
  | zero => rw [show a + 1 + 2 * 0 = a + 1 from by ring, show c + 3 * 0 = c from by ring]; finish
  | succ e ih =>
    apply stepStar_trans (stepPlus_stepStar (tailRound a c e))
    have := ih (a + 2) (c + 3)
    rw [show a + 2 + 1 + 2 * e = a + 1 + 2 * (e + 1) from by ring,
      show c + 3 + 3 * e = c + 3 * (e + 1) from by ring] at this
    exact this

/-- The canonical → next-canonical macro. From a canonical state `(0, c, 0, 0, a)` in the
    reachable regime (`1 ≤ c`, `5c < 8a`) the machine reaches the next canonical state
    `(0, S, 0, 0, a1 + 2⌊S/3⌋)` with `S = 2a+c` and `a1 ≥ 1`. -/
theorem cycle (a c : ℕ) (hc : 1 ≤ c) (hd : 5 * c < 8 * a) :
    ∃ a1, 1 ≤ a1 ∧ ((0, c, 0, 0, a) : Q) [fm]⊢⁺
      (0, 2 * a + c, 0, 0, a1 + 2 * ((2 * a + c) / 3)) := by
  obtain ⟨a1, ha1, hdr⟩ := masterDrain c hc (2 * a) 0 (by omega)
  have hmod : (c + 2 * a) % 3 = (2 * a + c) % 3 := by omega
  have hdiv : 0 + (c + 2 * a) / 3 = (2 * a + c) / 3 := by omega
  rw [hmod, hdiv] at hdr
  have hphase : ((0, c, 0, 0, a) : Q) [fm]⊢* (0, c, 2 * a, 0, 0) := by
    have := phaseA c a 0
    rwa [show 2 * a + 0 = 2 * a from by ring] at this
  have hcombined : ((0, c, 0, 0, a) : Q) [fm]⊢⁺ (0, (2 * a + c) % 3, 0, (2 * a + c) / 3, a1) :=
    stepStar_stepPlus_stepPlus hphase hdr
  obtain ⟨m, rfl⟩ : ∃ m, a1 = m + 1 := ⟨a1 - 1, by omega⟩
  refine ⟨m + 1, ha1, ?_⟩
  have htail := tailLoop m ((2 * a + c) % 3) ((2 * a + c) / 3)
  rw [show (2 * a + c) % 3 + 3 * ((2 * a + c) / 3) = 2 * a + c from by omega] at htail
  exact stepPlus_stepStar_stepPlus hcombined htail

/-- The regime `1 ≤ c ∧ 5c + 1 ≤ 8a ∧ 9 ≤ 2a+c` is preserved by the cycle. Writing
    `S = 2a+c = 3t+r`, the new bound `5S + 1 ≤ 8a1 + 16t` is `5r + 1 ≤ t + 8·a1`, which
    `r ≤ 2`, `t ≥ 3` and `a1 ≥ 1` give. -/
theorem stepInv : ∀ a c, 1 ≤ c → 5 * c + 1 ≤ 8 * a → 9 ≤ 2 * a + c →
    ∃ a' c', 1 ≤ c' ∧ 5 * c' + 1 ≤ 8 * a' ∧ 9 ≤ 2 * a' + c' ∧
      ((0, c, 0, 0, a) : Q) [fm]⊢⁺ (0, c', 0, 0, a') := by
  intro a c h1 h8 h9
  obtain ⟨a1, ha1, h⟩ := cycle a c (by omega) (by omega)
  exact ⟨a1 + 2 * ((2 * a + c) / 3), 2 * a + c, by omega, by omega, by omega, h⟩

/-- Opening: `c₀` reaches the canonical state `(0, 3, 0, 0, 3)`. -/
theorem bootstrap : c₀ [fm]⊢* ((0, 3, 0, 0, 3) : Q) := by
  execute fm 8

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts bootstrap
  refine progress_nonhalt (fm := fm)
    (fun q ↦ ∃ a c, 1 ≤ c ∧ 5 * c + 1 ≤ 8 * a ∧ 9 ≤ 2 * a + c ∧ q = ((0, c, 0, 0, a) : Q))
    ?_ ⟨3, 3, by omega, by omega, by omega, rfl⟩
  rintro q ⟨a, c, h1, h8, h9, rfl⟩
  obtain ⟨a', c', h1', h8', h9', h⟩ := stepInv a c h1 h8 h9
  exact ⟨_, ⟨a', c', h1', h8', h9', rfl⟩, h⟩

end Sz23_694_unofficial_528
