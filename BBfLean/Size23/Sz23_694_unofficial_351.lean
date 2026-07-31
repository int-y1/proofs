import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #351: [4/45, 27/14, 55/2, 7/5, 10/11]

Vector representation:
```
 2 -2 -1  0  0
-1  3  0 -1  0
-1  0  1  0  1
 0  0 -1  1  0
 1  0  1  0 -1
```

This Fractran program doesn't halt.

## Orbit structure

This machine is a register-permuted copy of #237 (conjugate under the coordinate
relabeling `(a,b,c,d,e) ↦ (c,b,d,e,a)`, which preserves rule order, so `fm₃₅₁ ∘ σ =
σ ∘ fm₂₃₇`). After a 2-step bootstrap `(1,0,0,0,0) ⊢* (0,0,0,1,1)`, the reachable
orbit lives in the canonical family `(0, b, 0, d, e)` (registers `a` and `c` empty).
Every such state maps to the next canonical state by a total transition table
dispatched on `d` (the image of #237's `e`-register):

* `d ≥ 3` (drain): `(0, b, 0, d, e) ⊢⁺ (0, b+7, 0, d-3, e-1)` — an `R5`, then an
  `R2/R1/R2/R2` super-round moving `3` units of `d` into `7` units of `b`.
* `d ≤ 2` (conv): the accumulated `b` is drained back into `d` in pairs
  (`R1,R3` pair-chain, then an `R4` `c`-drain, then an `R3` `d`-drain), landing on a
  new canonical state with `b' ∈ {0,1}` and a refreshed `d`.

So `d` runs a base-3 "multiply-ish" odometer while `b` shuttles between the two
phases and `e` steadily accumulates. The machine halts only from a state
`(0, b, 0, d, 0)` (no rule fires), i.e. only if `e` (the surviving invariant register)
ever reaches `0` at a canonical state.

## Why it does not halt

The quantity `3·e - d` is bounded below along the orbit: the linear invariant
`3·e ≥ d + 1` holds at the bootstrap state and is preserved by BOTH the drain step
and every conv step (checked case-by-case with `omega`). Since `3·e ≥ d + 1 ≥ 1`,
every reachable canonical state has `e ≥ 1`, so the halting states `(0, b, 0, d, 0)`
are never reached. As the transition table is total on all canonical states with
`3·e ≥ d + 1`, `progress_nonhalt` gives an infinite run: the program never halts.

## What is proven

`nonhalt` is proven outright (no `sorry`). The phase lemmas `pairChain` / `cDrain` /
`dDrain` build the conv macro `convCore`; `drain`, `pre1`, `pre2`, `conv0` assemble
the per-residue macro-steps; the invariant `3·e ≥ d + 1` is discharged by `omega`.

Author: Claude
Tokens used: 71899
-/

namespace Sz23_694_unofficial_351

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+2, c+1, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d+1, e⟩ => some ⟨a, b+3, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+1, d, e+1⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a+1, b, c+1, d, e⟩
  | _ => none

/-- Explicit `R3`-image step, robust to a symbolic `b` register (pitfall: `step fm`'s
`rfl` stalls when the leading arm inspects a symbolic `b`). -/
theorem stepR3 (a b c : ℕ) : (fm ⟨c+1, b, 0, 0, a⟩ : Option Q) = some ⟨c, b, 1, 0, a+1⟩ := by
  rcases b with _ | _ | b <;> rfl

/-- Explicit `R5`-image step, robust to a symbolic `b`. -/
theorem stepR5 (a b : ℕ) : (fm ⟨0, b, 0, 0, a+1⟩ : Option Q) = some ⟨1, b, 1, 0, a⟩ := by
  rcases b with _ | _ | b <;> rfl

/-- Pair-chain (`R1,R3` repeated): drains `b` in pairs. -/
theorem pairChain : ∀ m A C β, (⟨C, 2*m+β, 1, 0, A⟩ : Q) [fm]⊢* ⟨C+m, β, 1, 0, A+m⟩ := by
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

/-- `c`-drain (`R4`-image repeated) with `b = β < 2`. -/
theorem cDrain : ∀ C A β D, β < 2 → (⟨C, β, D, 0, A⟩ : Q) [fm]⊢* ⟨0, β, D+C, 0, A+C⟩ := by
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

/-- `d`-drain (`R3`-image repeated) with `b = β < 2` and `c = 0`. -/
theorem dDrain : ∀ D A β E, β < 2 → (⟨0, β, D, E, A⟩ : Q) [fm]⊢* ⟨0, β, 0, D+E, A⟩ := by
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

/-- Conv core: from a post-`R5` state, the machine drains `b` fully, landing on the
next canonical state. -/
theorem convCore : ∀ m A β, β < 2 → (⟨1, 2*m+β, 1, 0, A⟩ : Q) [fm]⊢* ⟨0, β, 0, m+2, A+2*m+1⟩ := by
  intro m A β hβ
  apply stepStar_trans (pairChain m A 1 β)
  apply stepStar_trans (cDrain (1+m) (A+m) β 1 hβ)
  apply stepStar_trans (dDrain (1+(1+m)) ((A+m)+(1+m)) β 0 hβ)
  rw [show (A+m)+(1+m) = A+2*m+1 from by ring, show (1+(1+m))+0 = m+2 from by ring]; finish

/-- Drain macro-step for `d ≥ 3`: `(0, b, 0, d, e) ⊢⁺ (0, b+7, 0, d-3, e-1)`. -/
theorem drain : ∀ E A b, (⟨0, b, 0, E+3, A+1⟩ : Q) [fm]⊢⁺ ⟨0, b+7, 0, E, A⟩ := by
  intro E A b
  rcases b with _ | _ | b
  · execute fm 5
  · execute fm 5
  · execute fm 5

/-- Preamble for `d = 1`. -/
theorem pre1 : ∀ A b, (⟨0, b, 0, 1, A+1⟩ : Q) [fm]⊢⁺ ⟨1, b+1, 1, 0, A+1⟩ := by
  intro A b
  rcases b with _ | _ | b
  · execute fm 4
  · execute fm 4
  · execute fm 4

/-- Preamble for `d = 2`. -/
theorem pre2 : ∀ A b, (⟨0, b, 0, 2, A+1⟩ : Q) [fm]⊢⁺ ⟨1, b+2, 1, 0, A+2⟩ := by
  intro A b
  rcases b with _ | _ | b
  · execute fm 7
  · execute fm 7
  · execute fm 7

/-- Conv macro-step for `d = 0`. -/
theorem conv0 : ∀ m A β, β < 2 → (⟨0, 2*m+β, 0, 0, A+1⟩ : Q) [fm]⊢⁺ ⟨0, β, 0, m+2, A+2*m+1⟩ := by
  intro m A β hβ
  apply step_stepStar_stepPlus (stepR5 A (2*m+β))
  exact convCore m A β hβ

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨0, 0, 0, 1, 1⟩) (by execute fm 2)
  apply progress_nonhalt (fun q => ∃ a b e, q = (⟨0, b, 0, e, a⟩ : Q) ∧ 3*a ≥ e+1)
  · rintro q ⟨a, b, e, rfl, hP⟩
    rcases a with _ | A
    · exfalso; omega
    rcases e with _ | _ | _ | E
    · -- d = 0
      obtain ⟨m, hm | hm⟩ := Nat.even_or_odd' b
      · subst hm
        exact ⟨⟨0, 0, 0, m+2, A+2*m+1⟩, ⟨_, _, _, rfl, by omega⟩, conv0 m A 0 (by omega)⟩
      · subst hm
        exact ⟨⟨0, 1, 0, m+2, A+2*m+1⟩, ⟨_, _, _, rfl, by omega⟩, conv0 m A 1 (by omega)⟩
    · -- d = 1
      obtain ⟨m, hm | hm⟩ := Nat.even_or_odd' b
      · subst hm
        exact ⟨⟨0, 1, 0, m+2, (A+1)+2*m+1⟩, ⟨_, _, _, rfl, by omega⟩,
               stepPlus_stepStar_stepPlus (pre1 A (2*m)) (convCore m (A+1) 1 (by omega))⟩
      · subst hm
        have p := pre1 A (2*m+1)
        rw [show (2*m+1)+1 = 2*(m+1)+0 from by ring] at p
        exact ⟨⟨0, 0, 0, (m+1)+2, (A+1)+2*(m+1)+1⟩, ⟨_, _, _, rfl, by omega⟩,
               stepPlus_stepStar_stepPlus p (convCore (m+1) (A+1) 0 (by omega))⟩
    · -- d = 2
      obtain ⟨m, hm | hm⟩ := Nat.even_or_odd' b
      · subst hm
        have p := pre2 A (2*m)
        rw [show 2*m+2 = 2*(m+1)+0 from by ring] at p
        exact ⟨⟨0, 0, 0, (m+1)+2, (A+2)+2*(m+1)+1⟩, ⟨_, _, _, rfl, by omega⟩,
               stepPlus_stepStar_stepPlus p (convCore (m+1) (A+2) 0 (by omega))⟩
      · subst hm
        have p := pre2 A (2*m+1)
        rw [show (2*m+1)+2 = 2*(m+1)+1 from by ring] at p
        exact ⟨⟨0, 1, 0, (m+1)+2, (A+2)+2*(m+1)+1⟩, ⟨_, _, _, rfl, by omega⟩,
               stepPlus_stepStar_stepPlus p (convCore (m+1) (A+2) 1 (by omega))⟩
    · -- d = E+3
      exact ⟨⟨0, b+7, 0, E, A⟩, ⟨_, _, _, rfl, by omega⟩, drain E A b⟩
  · exact ⟨1, 0, 1, rfl, by omega⟩

end Sz23_694_unofficial_351
