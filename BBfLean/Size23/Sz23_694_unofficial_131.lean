import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #131: [11/105, 10/3, 27/22, 49/2, 6/7]

Vector representation:
```
 0 -1 -1 -1  1
 1 -1  1  0  0
-1  3  0  0 -1
-1  0  0  2  0
 1  1  0 -1  0
```

This Fractran program does NOT halt (formerly listed as a Cryptid; now proven).

## Orbit structure

The orbit runs through a canonical family `(a, 0, c, 0, 0)` with two growing
registers. Each canonical state maps to the next through three phases:

* **phase A** (`R4`, repeated `a` times): drain `a` into `d`, reaching `(0,0,c,2a,0)`.
* **the drain** (`R5,R1,R3,R1,R1,R1` super-rounds): convert `(c,d)` into a counter
  `a1` and an exponent, reaching `(a1, 0, S % 3, 0, S / 3)` with `S = 2a + c`.
* **the tail** (`R3,R2,R2,R2` super-rounds): if `a1 ≥ 1`, run the exponent down,
  reaching the next canonical state `(a1 + 2⌊S/3⌋, 0, S, 0, 0)`.

So the size follows the exact clean map `c ↦ 2a + c`, and the counter follows
`a ↦ a1 + 2⌊S/3⌋`. A halt can only happen at a dead state (`a = b = d = 0`), which
the cycle reaches exactly when the drain returns `a1 = 0`.

## Why the counter is never zero

The counter `a1` was previously believed to have no closed form. It does. The drain
is a `(c,d) ↦ (c-4, d-5)` super-round loop (`blockRound`) followed by `finishGen0`,
and `finishGen0` is completely explicit: starting from `(a, 0, 0, D, E+1)` each round
consumes `3` of `D` and adds `1` to the counter (`roundB`), with `roundA` re-seeding
the counter to `2` when it is empty. Hence

  `a1 = a₀ + ⌊D/3⌋ + D % 3`,   and `a1 = 0` **iff** `a₀ = D = 0`.

Chasing `(a₀, D)` back through the super-round loop, `a₀ = D = 0` happens exactly when
`(c,d)` is driven to `(0,0)`, i.e. exactly when `4d = 5c`. With `d = 2a` that is
`8a = 5c` — precisely the boundary of the regime `5c ≤ 8a` that the orbit was already
known to live in. So the strict inequality `5c < 8a` is all that is needed, and it is
preserved: writing `S = 2a + c = 3t + r`, the next state satisfies
`5S + 1 ≤ 8·a1 + 16t`, which reduces to `5r + 1 ≤ t + 8·a1` — true from `r ≤ 2`,
`t ≥ 3` and `a1 ≥ 1`. The invariant carried in `stepInv` is therefore

  `1 ≤ c  ∧  5c + 1 ≤ 8a  ∧  9 ≤ 2a + c`,

which holds at the first canonical state `(6,0,6,0,0)` and reproduces itself forever.

## Proof layout

* `phaseA`, `blockRound`, `roundA`, `roundB`, `tailRound`, `tailLoop` — phase macros.
* `finishGen0` — the exponent-emitting finish, now returning `1 ≤ a1` from `1 ≤ a + D`.
* `masterDrain` — the complete drain under the **strict** regime `5c < 4d`, returning
  `1 ≤ a1`; strong induction on `c`.
* `cycle`, `stepInv` — one canonical→canonical macro and the regime invariant.
* `bootstrap` : `c₀ ⊢* (6,0,6,0,0)`, then `progress_nonhalt`.

Author: Claude Opus 4.8 (phase macros); Claude Opus 5 (positive-counter strengthening, non-halting proof)
Tokens used: 222952
-/

namespace Sz23_694_unofficial_131

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d+1, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+1, b, c+1, d, e⟩
  | ⟨a+1, b, c, d, e+1⟩ => some ⟨a, b+3, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+2, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a+1, b+1, c, d, e⟩
  | _ => none

/-- Phase A: `R4` drains register `a` into `d` (two units of `d` per unit of `a`). -/
theorem phaseA (c : ℕ) : ∀ a d, ((a, 0, c, d, 0) : Q) [fm]⊢* (0, 0, c, 2 * a + d, 0) := by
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
    ((0, 0, c + 4, d + 5, e) : Q) [fm]⊢⁺ (0, 0, c, d, e + 3) := by
  execute fm 6

/-- `d`-drain super-round from the counter-zero form (`a = 0`): reduce `d` by `3`,
    add `1` to `e`, and seed the counter to `2`. -/
theorem roundA (d e : ℕ) :
    ((0, 0, 0, d + 3, e + 1) : Q) [fm]⊢⁺ (2, 0, 0, d, e + 2) := by
  execute fm 6

/-- `d`-drain super-round from a positive counter: reduce `d` by `3`, add `1` to
    `e`, and add `1` to the counter. -/
theorem roundB (a d e : ℕ) :
    ((a + 1, 0, 0, d + 3, e + 1) : Q) [fm]⊢⁺ (a + 2, 0, 0, d, e + 2) := by
  execute fm 8

/-- Exponent-emitting finish: from the counter-carrying form `(a, 0, 0, D, E+1)`,
    drain `D` completely, emitting `⌊D/3⌋` into the exponent. The residual counter is
    `a + ⌊D/3⌋ + D % 3`; in particular it is **positive** unless `a = D = 0`, which is
    itself the dead state. -/
theorem finishGen0 : ∀ D a E, 1 ≤ a + D →
    ∃ a1, 1 ≤ a1 ∧ ((a, 0, 0, D, E + 1) : Q) [fm]⊢* (a1, 0, D % 3, 0, (E + 1) + D / 3) := by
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

/-- The complete drain. From `(0,0,c,d,e)` with `1 ≤ c` and `5c < 4d` the machine
    reaches the tail-start `(a1, 0, (c+d)%3, 0, e+(c+d)/3)` with `a1 ≥ 1`, for every
    residue class of the size. Strictness of `5c < 4d` is exactly what is needed:
    `4d = 5c` is the one configuration that drains to `(0,0,0,0,e)` — the dead state. -/
theorem masterDrain : ∀ c, 1 ≤ c → ∀ d e, 5 * c < 4 * d →
    ∃ a1, 1 ≤ a1 ∧ ((0, 0, c, d, e) : Q) [fm]⊢⁺ (a1, 0, (c + d) % 3, 0, e + (c + d) / 3) := by
  intro c
  induction' c using Nat.strongRecOn with c IH
  intro hc d e hd
  rcases c with _ | _ | _ | _ | c'
  · omega
  · -- c = 1 : lead-in `R5,R1` reaches `(1,0,0,d-2,e+1)`, then finish.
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
      show ((0, 0, 2, 3, e) : Q) [fm]⊢⁺ (2, 0, (2 + 3) % 3, 0, e + (2 + 3) / 3)
      rw [show (2 + 3) % 3 = 2 from by omega, show e + (2 + 3) / 3 = e + 1 from by omega]
      execute fm 6
    · -- d ≥ 4 : lead-in reaches `(1,0,0,d-4,e+2)`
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
      show ((0, 0, 3, 4, e) : Q) [fm]⊢⁺ (1, 0, (3 + 4) % 3, 0, e + (3 + 4) / 3)
      rw [show (3 + 4) % 3 = 1 from by omega, show e + (3 + 4) / 3 = e + 2 from by omega]
      execute fm 6
    · -- d = 5 base
      refine ⟨2, by omega, ?_⟩
      show ((0, 0, 3, 5, e) : Q) [fm]⊢⁺ (2, 0, (3 + 5) % 3, 0, e + (3 + 5) / 3)
      rw [show (3 + 5) % 3 = 2 from by omega, show e + (3 + 5) / 3 = e + 2 from by omega]
      execute fm 10
    · -- d = dd + 6 : lead-in reaches `(1,0,0,dd,e+3)`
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
    ((a + 1, 0, c, 0, e + 1) : Q) [fm]⊢⁺ (a + 3, 0, c + 3, 0, e) := by
  execute fm 4

/-- Tail loop: run the exponent `e` down to zero, growing the size register. -/
theorem tailLoop (a c : ℕ) : ∀ e,
    ((a + 1, 0, c, 0, e) : Q) [fm]⊢* (a + 1 + 2 * e, 0, c + 3 * e, 0, 0) := by
  intro e
  induction e generalizing a c with
  | zero => rw [show a + 1 + 2 * 0 = a + 1 from by ring, show c + 3 * 0 = c from by ring]; finish
  | succ e ih =>
    apply stepStar_trans (stepPlus_stepStar (tailRound a c e))
    have := ih (a + 2) (c + 3)
    rw [show a + 2 + 1 + 2 * e = a + 1 + 2 * (e + 1) from by ring,
      show c + 3 + 3 * e = c + 3 * (e + 1) from by ring] at this
    exact this

/-- The canonical → next-canonical macro. From a canonical state `(a,0,c,0,0)` in the
    reachable regime (`1 ≤ c`, `5c < 8a`) the machine reaches the next canonical state
    `(a1 + 2⌊S/3⌋, 0, S, 0, 0)` with `S = 2a+c` and `a1 ≥ 1`. -/
theorem cycle (a c : ℕ) (hc : 1 ≤ c) (hd : 5 * c < 8 * a) :
    ∃ a1, 1 ≤ a1 ∧ ((a, 0, c, 0, 0) : Q) [fm]⊢⁺
      (a1 + 2 * ((2 * a + c) / 3), 0, 2 * a + c, 0, 0) := by
  obtain ⟨a1, ha1, hdr⟩ := masterDrain c hc (2 * a) 0 (by omega)
  have hmod : (c + 2 * a) % 3 = (2 * a + c) % 3 := by omega
  have hdiv : 0 + (c + 2 * a) / 3 = (2 * a + c) / 3 := by omega
  rw [hmod, hdiv] at hdr
  have hphase : ((a, 0, c, 0, 0) : Q) [fm]⊢* (0, 0, c, 2 * a, 0) := by
    have := phaseA c a 0
    rwa [show 2 * a + 0 = 2 * a from by ring] at this
  have hcombined : ((a, 0, c, 0, 0) : Q) [fm]⊢⁺ (a1, 0, (2 * a + c) % 3, 0, (2 * a + c) / 3) :=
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
      ((a, 0, c, 0, 0) : Q) [fm]⊢⁺ (a', 0, c', 0, 0) := by
  intro a c h1 h8 h9
  obtain ⟨a1, ha1, h⟩ := cycle a c (by omega) (by omega)
  exact ⟨a1 + 2 * ((2 * a + c) / 3), 2 * a + c, by omega, by omega, by omega, h⟩

/-- Opening: `c₀` reaches the first canonical state `(6, 0, 6, 0, 0)`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨6, 0, 6, 0, 0⟩ : Q) := by
  execute fm 23

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts bootstrap
  refine progress_nonhalt (fm := fm)
    (fun q ↦ ∃ a c, 1 ≤ c ∧ 5 * c + 1 ≤ 8 * a ∧ 9 ≤ 2 * a + c ∧ q = ((a, 0, c, 0, 0) : Q))
    ?_ ⟨6, 6, by omega, by omega, by omega, rfl⟩
  rintro q ⟨a, c, h1, h8, h9, rfl⟩
  obtain ⟨a', c', h1', h8', h9', h⟩ := stepInv a c h1 h8 h9
  exact ⟨_, ⟨a', c', h1', h8', h9', rfl⟩, h⟩

end Sz23_694_unofficial_131
