import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #237: [25/63, 27/55, 14/5, 11/7, 35/2]

Vector representation:
```
 0 -2  2 -1  0
 0  3 -1  0 -1
 1  0 -1  1  0
 0  0  0 -1  1
-1  0  1  1  0
```

This Fractran program doesn't halt.

## Orbit structure

The reachable orbit lives in the "fine" canonical family `(a, b, 0, 0, e)` (registers
`c` and `d` empty). Every such state maps to the next fine state by a clean, total
transition table dispatched on `e`:

* `e ≥ 3` (drain): `(a, b, 0, 0, e) ⊢⁺ (a-1, b+7, 0, 0, e-3)` — one `R5`, then an
  `R2/R1/R2/R2` super-round moving `3` units of `e` into `7` units of `b`.
* `e ≤ 2` (conv): the accumulated `b` is drained back into `e` in pairs
  (`R1,R3` pair-chain, then an `R3` `c`-drain, then an `R4` `d`-drain), landing on a
  new fine state with `b' ∈ {0,1}` and `e' = ⌊b/2⌋ + O(1)`.

So `e` runs a base-3 "multiply-ish" odometer while `b` shuttles between the two
phases and `a` steadily accumulates. The machine halts only from a state
`(0, b, 0, 0, e)` (no rule fires), i.e. only if `a` ever reaches `0` at a fine state.

## Why it does not halt

The quantity `3·a - e` is bounded below along the orbit: the linear invariant
`3·a ≥ e + 1` holds at `c₀` and is preserved by BOTH the drain step and every
conv step (checked case-by-case with `omega`). Since `3·a ≥ e + 1 ≥ 1`, every
reachable fine state has `a ≥ 1`, so the halting states `(0, b, 0, 0, e)` are never
reached. As the transition table is total on all fine states with `3·a ≥ e + 1`,
`progress_nonhalt` gives an infinite run: the program never halts.

## What is proven

`nonhalt` is proven outright (no `sorry`). The phase lemmas `pairChain` / `cDrain` /
`dDrain` build the conv macro `convCore`; `drain`, `pre1`, `pre2`, `conv0` assemble
the per-residue macro-steps; the invariant `3·a ≥ e + 1` is discharged by `omega`.

Author: Claude Opus 4.8
Tokens used: 193643
-/

namespace Sz23_694_unofficial_237

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+2, c, d+1, e⟩ => some ⟨a, b, c+2, d, e⟩
  | ⟨a, b, c+1, d, e+1⟩ => some ⟨a, b+3, c, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+1, b, c, d+1, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+1, d+1, e⟩
  | _ => none

/-- Explicit `R3` step (fires when `c ≥ 1`, `d = 0`, `e = 0`); robust to a symbolic
`b` register (pitfall: `step fm`'s `rfl` stalls when the `R1` arm inspects a symbolic
`b`). -/
theorem stepR3 (a b c : ℕ) : (fm ⟨a, b, c+1, 0, 0⟩ : Option Q) = some ⟨a+1, b, c, 1, 0⟩ := by
  rcases b with _ | _ | b <;> rfl

/-- Explicit `R5` step (fires when `a ≥ 1`, `c = d = e = 0`); robust to a symbolic `b`. -/
theorem stepR5 (a b : ℕ) : (fm ⟨a+1, b, 0, 0, 0⟩ : Option Q) = some ⟨a, b, 1, 1, 0⟩ := by
  rcases b with _ | _ | b <;> rfl

/-- Pair-chain (`R1,R3` repeated): drains `b` in pairs, growing `a` and `c`. -/
theorem pairChain : ∀ m A C β, (⟨A, 2*m+β, C, 1, 0⟩ : Q) [fm]⊢* ⟨A+m, β, C+m, 1, 0⟩ := by
  intro m; induction m with
  | zero =>
    intro A C β
    rw [show 2*0+β = β from by ring, show A+0 = A from by ring, show C+0 = C from by ring]; finish
  | succ m ih =>
    intro A C β
    rw [show 2*(m+1)+β = (2*m+β)+2 from by ring]
    step fm
    apply stepStar_trans (step_stepStar (stepR3 A (2*m+β) (C+1)))
    apply stepStar_trans (ih (A+1) (C+1) β)
    rw [show A+1+m = A+(m+1) from by ring, show C+1+m = C+(m+1) from by ring]; finish

/-- `c`-drain (`R3` repeated) with `b = β < 2` so `R1` never fires. -/
theorem cDrain : ∀ C A β D, β < 2 → (⟨A, β, C, D, 0⟩ : Q) [fm]⊢* ⟨A+C, β, 0, D+C, 0⟩ := by
  intro C; induction C with
  | zero =>
    intro A β D _
    rw [show A+0 = A from by ring, show D+0 = D from by ring]; finish
  | succ C ih =>
    intro A β D hβ
    rcases β with _ | _ | β
    · step fm
      apply stepStar_trans (ih (A+1) 0 (D+1) (by omega))
      rw [show A+1+C = A+(C+1) from by ring, show (D+1)+C = D+(C+1) from by ring]; finish
    · step fm
      apply stepStar_trans (ih (A+1) 1 (D+1) (by omega))
      rw [show A+1+C = A+(C+1) from by ring, show (D+1)+C = D+(C+1) from by ring]; finish
    · omega

/-- `d`-drain (`R4` repeated) with `b = β < 2` and `c = 0` so only `R4` fires. -/
theorem dDrain : ∀ D A β E, β < 2 → (⟨A, β, 0, D, E⟩ : Q) [fm]⊢* ⟨A, β, 0, 0, D+E⟩ := by
  intro D; induction D with
  | zero =>
    intro A β E _
    rw [show (0:ℕ)+E = E from by ring]; finish
  | succ D ih =>
    intro A β E hβ
    rcases β with _ | _ | β
    · step fm
      apply stepStar_trans (ih A 0 (E+1) (by omega))
      rw [show D+(E+1) = (D+1)+E from by ring]; finish
    · step fm
      apply stepStar_trans (ih A 1 (E+1) (by omega))
      rw [show D+(E+1) = (D+1)+E from by ring]; finish
    · omega

/-- Conv core: from a post-`R5` state `(A, 2m+β, 1, 1, 0)` (with `β < 2`), the machine
drains `b` fully into `e`, landing on the fine state `(A+2m+1, β, 0, 0, m+2)`. -/
theorem convCore : ∀ m A β, β < 2 → (⟨A, 2*m+β, 1, 1, 0⟩ : Q) [fm]⊢* ⟨A+2*m+1, β, 0, 0, m+2⟩ := by
  intro m A β hβ
  apply stepStar_trans (pairChain m A 1 β)
  apply stepStar_trans (cDrain (1+m) (A+m) β 1 hβ)
  apply stepStar_trans (dDrain (1+(1+m)) ((A+m)+(1+m)) β 0 hβ)
  rw [show (A+m)+(1+m) = A+2*m+1 from by ring, show (1+(1+m))+0 = m+2 from by ring]; finish

/-- Drain macro-step for `e ≥ 3`: `(a, b, 0, 0, e) ⊢⁺ (a-1, b+7, 0, 0, e-3)`. -/
theorem drain : ∀ E A b, (⟨A+1, b, 0, 0, E+3⟩ : Q) [fm]⊢⁺ ⟨A, b+7, 0, 0, E⟩ := by
  intro E A b
  rcases b with _ | _ | b
  · execute fm 5
  · execute fm 5
  · execute fm 5

/-- Preamble for `e = 1`: `(a, b, 0, 0, 1) ⊢⁺ (a, b+1, 1, 1, 0)`. -/
theorem pre1 : ∀ A b, (⟨A+1, b, 0, 0, 1⟩ : Q) [fm]⊢⁺ ⟨A+1, b+1, 1, 1, 0⟩ := by
  intro A b
  rcases b with _ | _ | b
  · execute fm 4
  · execute fm 4
  · execute fm 4

/-- Preamble for `e = 2`: `(a, b, 0, 0, 2) ⊢⁺ (a+1, b+2, 1, 1, 0)`. -/
theorem pre2 : ∀ A b, (⟨A+1, b, 0, 0, 2⟩ : Q) [fm]⊢⁺ ⟨A+2, b+2, 1, 1, 0⟩ := by
  intro A b
  rcases b with _ | _ | b
  · execute fm 7
  · execute fm 7
  · execute fm 7

/-- Conv macro-step for `e = 0`: `(A+1, 2m+β, 0, 0, 0) ⊢⁺ (A+2m+1, β, 0, 0, m+2)`. -/
theorem conv0 : ∀ m A β, β < 2 → (⟨A+1, 2*m+β, 0, 0, 0⟩ : Q) [fm]⊢⁺ ⟨A+2*m+1, β, 0, 0, m+2⟩ := by
  intro m A β hβ
  apply step_stepStar_stepPlus (stepR5 A (2*m+β))
  exact convCore m A β hβ

theorem nonhalt : ¬halts fm c₀ := by
  apply progress_nonhalt (fun q => ∃ a b e, q = (⟨a, b, 0, 0, e⟩ : Q) ∧ 3*a ≥ e+1)
  · rintro q ⟨a, b, e, rfl, hP⟩
    rcases a with _ | A
    · exfalso; omega
    rcases e with _ | _ | _ | E
    · -- e = 0
      obtain ⟨m, hm | hm⟩ := Nat.even_or_odd' b
      · subst hm
        exact ⟨⟨A+2*m+1, 0, 0, 0, m+2⟩, ⟨_, _, _, rfl, by omega⟩, conv0 m A 0 (by omega)⟩
      · subst hm
        exact ⟨⟨A+2*m+1, 1, 0, 0, m+2⟩, ⟨_, _, _, rfl, by omega⟩, conv0 m A 1 (by omega)⟩
    · -- e = 1
      obtain ⟨m, hm | hm⟩ := Nat.even_or_odd' b
      · subst hm
        exact ⟨⟨(A+1)+2*m+1, 1, 0, 0, m+2⟩, ⟨_, _, _, rfl, by omega⟩,
               stepPlus_stepStar_stepPlus (pre1 A (2*m)) (convCore m (A+1) 1 (by omega))⟩
      · subst hm
        have p := pre1 A (2*m+1)
        rw [show (2*m+1)+1 = 2*(m+1)+0 from by ring] at p
        exact ⟨⟨(A+1)+2*(m+1)+1, 0, 0, 0, (m+1)+2⟩, ⟨_, _, _, rfl, by omega⟩,
               stepPlus_stepStar_stepPlus p (convCore (m+1) (A+1) 0 (by omega))⟩
    · -- e = 2
      obtain ⟨m, hm | hm⟩ := Nat.even_or_odd' b
      · subst hm
        have p := pre2 A (2*m)
        rw [show 2*m+2 = 2*(m+1)+0 from by ring] at p
        exact ⟨⟨(A+2)+2*(m+1)+1, 0, 0, 0, (m+1)+2⟩, ⟨_, _, _, rfl, by omega⟩,
               stepPlus_stepStar_stepPlus p (convCore (m+1) (A+2) 0 (by omega))⟩
      · subst hm
        have p := pre2 A (2*m+1)
        rw [show (2*m+1)+2 = 2*(m+1)+1 from by ring] at p
        exact ⟨⟨(A+2)+2*(m+1)+1, 1, 0, 0, (m+1)+2⟩, ⟨_, _, _, rfl, by omega⟩,
               stepPlus_stepStar_stepPlus p (convCore (m+1) (A+2) 1 (by omega))⟩
    · -- e = E+3
      exact ⟨⟨A, b+7, 0, 0, E⟩, ⟨_, _, _, rfl, by omega⟩, drain E A b⟩
  · exact ⟨1, 0, 0, rfl, by omega⟩

end Sz23_694_unofficial_237
