import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #573: [8/105, 1/66, 55/2, 3/5, 28/11]

Vector representation:
```
 3 -1 -1 -1  0
-1 -1  0  0 -1
-1  0  1  0  1
 0  1 -1  0  0
 2  0  0  1 -1
```

This Fractran program does NOT halt (formerly listed as a Cryptid; now proven).

## Orbit structure

The five rules are `R1..R5` in match order. A dead (halting) state needs no rule to
fire, which forces `a = c = e = 0`; the machine halts iff the orbit ever reaches
`(0, b, 0, d, 0)`. The orbit organises into a few clean affine phases:

* **Escalator** `(2,1,0,d,e+1) ⊢⁺ (2,1,0,d+1,e)` (`R2,R3,R4,R5`), conserving `d+e`.
  Iterated it drains the counter into the size register:
  `(2,1,0,d,e+1) ⊢⁺ (2,1,0,d+e+1,0)`.
* **Growth super-round** `(0,1,c+1,d+1,e) ⊢* (0,1,c+2,d,e+3)` (`R1,R3,R3,R3,R4`),
  converting one unit of `d` into three units of the counter `e`.
* **c-drain** `(0,b,c,0,e) ⊢* (0,b+c,0,0,e)` (`R4`) and **b-drain super-round**
  `(2,b+2,0,d,e+3) ⊢* (2,b,0,d+1,e)` (`R2,R2,R5`).

## The level decomposition (this is what cracks it)

Write `L B E := (0, B, 0, 0, E)` for a *level state*. Composing the phases above gives
an exact three-lemma description of the whole machine:

* `entry`     : `(2,1,0,D,0) ⊢⁺ L (D+3) (3D+2)`
* `levelEven` : `L (2n) E   ⊢⁺ L (n+3) (E+4)`      — `B ↦ B/2 + 3`, and the counter
  `E` gains **exactly 4** (the b-drain spends `3B/2` and the regrowth returns `3B/2+4`)
* `levelOdd`  : `L (2n+1) E ⊢⁺ (2,1,0, E-2n, 0)`   — back to a canonical state

So a cycle iterates `B ↦ B/2 + 3` from `B = D+3` until `B` is odd. Since
`B_k = 6 + (D-3)/2^k`, the number of level steps is `v = v₂(D-3)` and the induced
size map is `D ↦ 3D − 3 + 4v₂(D−3) − oddpart(D−3)` (`≈ 2.78×` per cycle) — genuinely
not a finite residue table, which is what made this look Collatz-hard.

**But the unbounded 2-adic recursion is only a halving measure, not an obstruction.**
`B ↦ B/2 + 3` strictly decreases whenever `B > 6`, so the level chain always
terminates (`levelLoop`, strong induction on `B`). The only thing that could halt the
machine is the counter `E` hitting `0` inside a b-drain or an escalator, and the pair
of bounds

* `7 ≤ B`  (equivalently `D ≥ 4`, since `B = D+3`), and
* `2B ≤ E + 2`

is preserved by both level rules and keeps every phase alive: `levelEven` needs
`E ≥ 3B/2 + 1` and `levelOdd` needs `E ≥ 3(B-1)/2 + 2`, both implied by `2B ≤ E+2`.
Entering a cycle at `(2,1,0,D,0)` with `D ≥ 4` gives `B = D+3 ≥ 7` and
`E = 3D+2 ≥ 2B-2`, and the exit value is `E − B + 1 ≥ B + 3 ≥ 4`, so `D ≥ 4` is
reproduced. Hence the machine never halts. (`B = 6`, i.e. `D = 3`, is the one fixed
point of `B ↦ B/2+3`; it never returns to a canonical state but also never halts. It
is unreachable from `D ≥ 4`, since the exit value is always `≥ 6`.)

## Proof layout

* `cycle`, `escalate`, `grow`, `cdrain`, `r5`, `bdrain` — the affine phase macros.
* `entry`, `levelEven`, `levelOdd` — the level decomposition.
* `levelLoop` — strong induction on `B`, carrying `7 ≤ B` and `2B ≤ E+2`.
* `mainStep` — one canonical→canonical cycle preserving `D ≥ 4`.
* `bootstrap` : `c₀ ⊢* (2,1,0,7,0)` (the state `(2,1,0,1,0)` is the single exception
  to `D ≥ 4`, so the bootstrap steps past it), then `progress_nonhalt`.

Author: Claude (phase macros); Claude Opus 5 (level decomposition, non-halting proof)
Tokens used: 124507
-/

namespace Sz23_694_unofficial_573

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d+1, e⟩ => some ⟨a+3, b, c, d, e⟩
  | ⟨a+1, b+1, c, d, e+1⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+1, d, e+1⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a+2, b, c, d+1, e⟩
  | _ => none

/-- One escalator cycle (`R2,R3,R4,R5`): moves one unit of the counter `e` into the
size register `d`. Conserves `d + e`. -/
theorem cycle : ∀ d e, (⟨2, 1, 0, d, e+1⟩ : Q) [fm]⊢⁺ ⟨2, 1, 0, d+1, e⟩ := by
  intro d e
  step fm; step fm; step fm; step fm; finish

/-- Full escalator run: drains the whole counter `e+1` into the size register. -/
theorem escalate : ∀ e d, (⟨2, 1, 0, d, e+1⟩ : Q) [fm]⊢⁺ ⟨2, 1, 0, d+e+1, 0⟩ := by
  intro e
  induction e with
  | zero =>
    intro d
    have h := cycle d 0
    rwa [show d+0+1 = d+1 from by ring]
  | succ e ih =>
    intro d
    apply stepPlus_trans (cycle d (e+1))
    rw [show d+(e+1)+1 = d+1+e+1 from by ring]
    exact ih (d+1)

/-- Growth super-round chain (`R1,R3,R3,R3,R4` repeated): converts every unit of the
size register `d` into three units of the counter `e`. -/
theorem grow : ∀ D C e, (⟨0, 1, C+1, D, e⟩ : Q) [fm]⊢* ⟨0, 1, C+1+D, 0, e+3*D⟩ := by
  intro D
  induction D with
  | zero =>
    intro C e
    rw [show C+1+0 = C+1 from by ring, show e+3*0 = e from by ring]; finish
  | succ D ih =>
    intro C e
    step fm; step fm; step fm; step fm; step fm
    apply stepStar_trans (ih (C+1) (e+3))
    rw [show C+1+1+D = C+1+(D+1) from by ring, show e+3+3*D = e+3*(D+1) from by ring]
    finish

/-- `c`-drain (`R4` repeated): with `a = d = 0`, register `c` moves entirely into `b`. -/
theorem cdrain : ∀ C b e, (⟨0, b, C, 0, e⟩ : Q) [fm]⊢* ⟨0, b+C, 0, 0, e⟩ := by
  intro C
  induction C with
  | zero => intro b e; rw [show b+0 = b from by ring]; finish
  | succ C ih =>
    intro b e
    step fm
    apply stepStar_trans (ih (b+1) e)
    rw [show b+1+C = b+(C+1) from by ring]; finish

/-- Generic `R5` step, stated over a symbolic `b` register (`step fm` stalls when the
match must split on `b`, so it is proven by casing on `b`). -/
theorem r5 : ∀ B d E, (⟨0, B, 0, d, E+1⟩ : Q) [fm]⊢ ⟨2, B, 0, d+1, E⟩ := by
  intro B d E
  rcases B with _ | B <;> rfl

/-- `b`-drain super-round chain (`R2,R2,R5` repeated): every two units of `b` are
consumed, adding one to the size register `d` and removing three from the counter `e`. -/
theorem bdrain : ∀ q b d e, (⟨2, b+2*q, 0, d, e+3*q⟩ : Q) [fm]⊢* ⟨2, b, 0, d+q, e⟩ := by
  intro q
  induction q with
  | zero =>
    intro b d e
    rw [show b+2*0 = b from by ring, show d+0 = d from by ring, show e+3*0 = e from by ring]
    finish
  | succ q ih =>
    intro b d e
    rw [show b+2*(q+1) = (b+2*q+1)+1 from by ring,
        show e+3*(q+1) = (e+3*q+2)+1 from by ring]
    step fm; step fm
    apply stepStar_trans (step_stepStar (r5 (b+2*q) d (e+3*q)))
    apply stepStar_trans (ih b (d+1) e)
    rw [show d+1+q = d+(q+1) from by ring]; finish

/-!
### The level decomposition

Write `L B E := (0, B, 0, 0, E)` for a *level state*. Every canonical state feeds into
one, and levels chain into each other until `B` turns odd:

* `entry`     : `(2,1,0,D,0) ⊢⁺ L (D+3) (3D+2)`
* `levelEven` : `L (2n) E ⊢⁺ L (n+3) (E+4)`     — the counter `E` gains *exactly* `4`
* `levelOdd`  : `L (2n+1) E ⊢⁺ (2,1,0, E-2n, 0)` — back to a canonical state

Since `B ↦ B/2 + 3` strictly decreases while `B > 6`, the level chain terminates
(`levelLoop`, by strong induction on `B`), so the full cycle map is
`D ↦ 3D − 3 + 4·v₂(D−3) − oddpart(D−3)`. The 2-adic valuation is unbounded, but it
only controls *how many* level steps happen — a halving measure, not an obstruction.
-/

/-- Cycle entry: `(2,1,0,D+1,0) ⊢⁺ L (D+4) (3D+5)`. -/
theorem entry : ∀ D, (⟨2, 1, 0, D+1, 0⟩ : Q) [fm]⊢⁺ ⟨0, D+4, 0, 0, 3*D+5⟩ := by
  intro D
  step fm; step fm; step fm; step fm; step fm; step fm; step fm
  have hg := grow D 2 5
  rw [show 2+1+D = D+3 from by ring, show 5+3*D = 3*D+5 from by ring,
      show 2+1 = 3 from by ring] at hg
  apply stepStar_trans hg
  have hc := cdrain (D+3) 1 (3*D+5)
  rw [show 1+(D+3) = D+4 from by ring] at hc
  exact hc

/-- Even level: the `b`-register halves (plus `3`) and the counter gains exactly `4`. -/
theorem levelEven : ∀ n E, (⟨0, 2*n, 0, 0, E+3*n+1⟩ : Q) [fm]⊢⁺ ⟨0, n+3, 0, 0, E+3*n+5⟩ := by
  intro n E
  apply step_stepStar_stepPlus (r5 (2*n) 0 (E+3*n))
  rw [show (0:ℕ)+1 = 1 from by ring]
  have hb := bdrain n 0 1 E
  rw [show 0+2*n = 2*n from by ring] at hb
  apply stepStar_trans hb
  step fm; step fm; step fm
  have hg := grow (1+n) 0 (E+2)
  rw [show 0+1+(1+n) = n+2 from by ring, show E+2+3*(1+n) = E+3*n+5 from by ring,
      show (0:ℕ)+1 = 1 from by ring] at hg
  apply stepStar_trans hg
  have hc := cdrain (n+2) 1 (E+3*n+5)
  rw [show 1+(n+2) = n+3 from by ring] at hc
  exact hc

/-- Odd level: the `b`-register drains to `1`, and the escalator returns to a canonical
state. -/
theorem levelOdd : ∀ n E, (⟨0, 2*n+1, 0, 0, E+3*n+2⟩ : Q) [fm]⊢⁺ ⟨2, 1, 0, E+n+2, 0⟩ := by
  intro n E
  apply step_stepPlus_stepPlus (r5 (2*n+1) 0 (E+3*n+1))
  rw [show (0:ℕ)+1 = 1 from by ring]
  have hb := bdrain n 1 1 (E+1)
  rw [show 1+2*n = 2*n+1 from by ring, show E+1+3*n = E+3*n+1 from by ring] at hb
  apply stepStar_stepPlus_stepPlus hb
  have he := escalate E (1+n)
  rw [show 1+n+E+1 = E+n+2 from by ring] at he
  exact he

/-- The level chain always terminates in a canonical state with `D ≥ 4`. Strong
induction on `B`: the even branch replaces `B` by `B/2 + 3 < B` (valid since `B ≥ 8`),
the odd branch exits. The counter bound `2B ≤ E+2` is what keeps every phase alive. -/
theorem levelLoop : ∀ B E, 7 ≤ B → 2*B ≤ E+2 →
    ∃ D, 4 ≤ D ∧ (⟨0, B, 0, 0, E⟩ : Q) [fm]⊢⁺ ⟨2, 1, 0, D, 0⟩ := by
  intro B
  induction B using Nat.strongRecOn with
  | _ B ih =>
    intro E h7 hE
    rcases Nat.even_or_odd B with ⟨n, hn⟩ | ⟨n, hn⟩
    · subst hn
      obtain ⟨e, rfl⟩ : ∃ e, E = e+3*n+1 := ⟨E-3*n-1, by omega⟩
      obtain ⟨D, hD4, hD⟩ := ih (n+3) (by omega) (e+3*n+5) (by omega) (by omega)
      refine ⟨D, hD4, ?_⟩
      rw [show n+n = 2*n from by ring]
      exact stepPlus_trans (levelEven n e) hD
    · subst hn
      obtain ⟨e, rfl⟩ : ∃ e, E = e+3*n+2 := ⟨E-3*n-2, by omega⟩
      exact ⟨e+n+2, by omega, levelOdd n e⟩

/-- One full cycle between canonical states, preserving `D ≥ 4`. -/
theorem mainStep : ∀ D, 4 ≤ D → ∃ D', 4 ≤ D' ∧ (⟨2, 1, 0, D, 0⟩ : Q) [fm]⊢⁺ ⟨2, 1, 0, D', 0⟩ := by
  intro D hD
  obtain ⟨d, rfl⟩ : ∃ d, D = d+1 := ⟨D-1, by omega⟩
  obtain ⟨D', hD4, h⟩ := levelLoop (d+4) (3*d+5) (by omega) (by omega)
  exact ⟨D', hD4, stepPlus_trans (entry d) h⟩

/-- Opening: `c₀` reaches the canonical state `(2,1,0,7,0)` (the small state
`(2,1,0,1,0)` is the one exception to `D ≥ 4`, so we step past it). -/
theorem bootstrap : c₀ [fm]⊢* (⟨2, 1, 0, 7, 0⟩ : Q) := by
  execute fm 84

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts bootstrap
  refine progress_nonhalt (fm := fm) (fun q ↦ ∃ D, 4 ≤ D ∧ q = (⟨2, 1, 0, D, 0⟩ : Q))
    ?_ ⟨7, by omega, rfl⟩
  rintro q ⟨D, hD, rfl⟩
  obtain ⟨D', hD', h⟩ := mainStep D hD
  exact ⟨_, ⟨D', hD', rfl⟩, h⟩

end Sz23_694_unofficial_573
