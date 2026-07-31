import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #306: [4/15, 1/126, 33/2, 7/3, 5/11, 2/7]

Vector representation:
```
 2 -1 -1  0  0
-1 -2  0 -1  0
-1  1  0  0  1
 0 -1  0  1  0
 0  0  1  0 -1
 1  0  0 -1  0
```

This Fractran program does NOT halt (formerly listed as a Cryptid; now proven).

## Orbit structure

The orbit runs through a single canonical family `(0, 0, 0, d, e)` carrying an
exponentially growing "size" register `e` (register `5`) and an irregular "carry"
counter `d` (register `4`). Each canonical state maps to the next by a clean macro
that first drains `e` into `c` (`R5`), kicks off with one `R6`, rebuilds `a`/`e` from
`c` via the `R3,R1` interleave, then runs a base-`3` super-round `R3,R3,R2` that eats
one unit of the carry `d` and adds two to `e` per round until either `d` or the size
runs out. The induced map on `(d, e)` is a piecewise-affine odometer dispatched on `e`
versus `3(d-1)`:

* `e ≥ 3(d-1)`          : `(d,e) ↦ (e-3d+4, 2e-d+2)`   (`d` exhausted first — case A)
* `e = 3k,   e < 3(d-1)` : `(d,e) ↦ (d-k,   5k+1)`
* `e = 3k+1, e < 3(d-1)` : `(d,e) ↦ (d-k+1, 5k+3)`
* `e = 3k+2, e < 3(d-1)` : `(d,e) ↦ (d-k-2, 5k+4)`

So `e` grows by a factor of about `2` (case A) or `5/3` (case B) at every step,
while the carry `d` does a `±` walk selected by the base-`3` digits of the orbit.
The machine HALTS iff it ever reaches a canonical state with `d = 0`, because then no
rule can fire once `e` has drained and the orbit gets stuck at `(0,0,c,0,0)`.

This machine is the matrix-similar mirror of #122: although the two `fm` definitions
are not related by any register permutation as total functions, the induced map on
`(carry, size)` is *identical*, so the whole non-halting argument transfers. (The
orbits even coincide numerically: #306 starts at `(d,e) = (1,1)`, which is #122's
canonical state after one macro-step.)

## Why it never halts: an attracting ratio

The carry looks like a Collatz-style `±` walk, but the *ratio* `ρ = d/e` is not. On
`ρ` the two cases act as

* case A (`ρ ≲ 1/3`): `ρ ↦ (1-3ρ)/(2-ρ)`
* case B (`ρ ≳ 1/3`): `ρ ↦ (3ρ-1)/5`

Case A maps `[0,1/3]` into `[0,1/2]` and case B maps `(1/3,1/2]` into `(0,1/10]`, so
the two cases **strictly alternate**, and the composite `ρ ↦ (8-9ρ)/(11-3ρ)` has the
*attracting* fixed point `ρ* = (10-2√19)/3 ≈ 0.4274007` (derivative
`-75/(11-3ρ*)² ≈ -0.794`). The orbit is therefore pinned into a wedge around the
2-cycle `{ρ*, (3ρ*-1)/5} ≈ {0.4274, 0.05644}`, which is bounded away from the halt
line `ρ → 1/3`; the safety margin `d - e/3` stays at `≈ 0.094·e` forever rather than
random-walking to `0`.

Made exact, the region

* **case-B window** `9e ≤ 25d ∧ 2d ≤ e`      (`0.36 ≤ d/e ≤ 0.5`)
* **case-A window** `3e ≤ 200d ∧ 500d ≤ 51e` (`0.015 ≤ d/e ≤ 0.102`)

together with the size floor `801 ≤ e` is closed under the macro table (`invStep`).
Each window forces its own case, so the alternation is a *consequence* of the
invariant rather than an assumption, and the `B`-window bound `9e ≤ 25d` yields
`d ≥ k+3`, i.e. `cr ≥ 0`, in the dangerous `e ≡ 2 (mod 3)` branch — exactly the case
the macro table would otherwise fail to cover. Hence the halt case never arises.
(The size floor is not restrictive: the orbit clears it after ten macro-steps, and
`entry` chains those ten directly from the macro lemmas.)

## Proof layout

* `drainE`, `pairR3R1`, `block332`, `aDrain`, `bDrain` — the reusable phase lemmas
  (`drainE` is the `R5` drain moving `e` into `c`, `pairR3R1` the `R3,R1` interleave
  rebuilding `a` and `e` from `c`, `block332` the `R3,R3,R2` super-round eating the
  carry `d`, `aDrain` the `R3` drain moving `a` into `b`, `bDrain` the `R4` drain
  moving `b` into `d`).
* `macroA` / `macroB0` / `macroB1` / `macroB2` — the complete canonical → canonical
  transition table (case A, and case B for `e ≡ 0, 1, 2 (mod 3)`).
* `Inv`, `invStep` — the wedge invariant and its preservation; every branch closes
  by `omega`.
* `bootstrap` : `c₀ ⊢* (0,0,0,1,1)`; `entry` : ten macro-steps on to
  `(0,0,0,37,803)`, the first canonical state inside the wedge; then
  `progress_nonhalt`.

Author: Claude (phase macros + transition table); Claude Opus 5 (wedge invariant,
non-halting proof)
Tokens used: 108217
-/

namespace Sz23_694_unofficial_306

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b+2, c, d+1, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d, e+1⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a+1, b, c, d, e⟩
  | _ => none

/-- Register-transfer drain (`R5` repeated): with `a = b = 0`, every unit of `e` is
moved into `c`. -/
theorem drainE : ∀ e C D, (⟨0, 0, C, D, e⟩ : Q) [fm]⊢* ⟨0, 0, C+e, D, 0⟩ := by
  intro e; induction e with
  | zero => intro C D; rw [show C+0 = C from by ring]; finish
  | succ e ih =>
    intro C D; step fm
    apply stepStar_trans (ih (C+1) D)
    rw [show (C+1)+e = C+(e+1) from by ring]; finish

/-- Growth interleave (`R3,R1` repeated): with `b = 0` and `a ≥ 1`, every unit of `c`
adds one to `a` and one to `e`. -/
theorem pairR3R1 : ∀ m A D E, (⟨A+1, 0, m, D, E⟩ : Q) [fm]⊢* ⟨A+1+m, 0, 0, D, E+m⟩ := by
  intro m; induction m with
  | zero => intro A D E; rw [show A+1+0 = A+1 from by ring, show E+0 = E from by ring]; finish
  | succ m ih =>
    intro A D E; step fm; step fm
    apply stepStar_trans (ih (A+1) D (E+1))
    rw [show (A+1)+1+m = A+1+(m+1) from by ring, show (E+1)+m = E+(m+1) from by ring]; finish

/-- Carry drain super-round (`R3,R3,R2` repeated): with `b = c = 0`, every three units
of `a` together with one of `d` add two to `e`. -/
theorem block332 : ∀ g A D E, (⟨A+3*g, 0, 0, g+D, E⟩ : Q) [fm]⊢* ⟨A, 0, 0, D, E+2*g⟩ := by
  intro g; induction g with
  | zero =>
    intro A D E
    rw [show A+3*0 = A from by ring, show 0+D = D from by ring, show E+2*0 = E from by ring]; finish
  | succ g ih =>
    intro A D E
    rw [show A+3*(g+1) = ((A+3*g)+2)+1 from by ring, show (g+1)+D = (g+D)+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih A D (E+2))
    rw [show (E+2)+2*g = E+2*(g+1) from by ring]; finish

/-- Register-transfer drain (`R3` repeated): with `c = d = 0`, every unit of `a` is
moved into `b`, adding one to `e`. -/
theorem aDrain : ∀ A B E, (⟨A, B, 0, 0, E⟩ : Q) [fm]⊢* ⟨0, B+A, 0, 0, E+A⟩ := by
  intro A; induction A with
  | zero => intro B E; rw [show B+0 = B from by ring, show E+0 = E from by ring]; finish
  | succ A ih =>
    intro B E; step fm
    apply stepStar_trans (ih (B+1) (E+1))
    rw [show (B+1)+A = B+(A+1) from by ring, show (E+1)+A = E+(A+1) from by ring]; finish

/-- Register-transfer drain (`R4` repeated): with `a = c = 0`, every unit of `b` is
moved into `d`. -/
theorem bDrain : ∀ B D E, (⟨0, B, 0, D, E⟩ : Q) [fm]⊢* ⟨0, 0, 0, D+B, E⟩ := by
  intro B; induction B with
  | zero => intro D E; rw [show D+0 = D from by ring]; finish
  | succ B ih =>
    intro D E; step fm
    apply stepStar_trans (ih (D+1) E)
    rw [show (D+1)+B = D+(B+1) from by ring]; finish

/-- Macro-step for case A (`e ≥ 3(d-1)`, `d = dv+1`, `e = 3*dv+r`): the carry `d` is
exhausted first — `(0,0,0,dv+1,3dv+r) ⊢⁺ (0,0,0,r+1,5dv+2r+1)`. -/
theorem macroA : ∀ dv r, (⟨0, 0, 0, dv+1, 3*dv+r⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, r+1, 5*dv+2*r+1⟩ := by
  intro dv r
  apply stepStar_stepPlus_stepPlus (drainE (3*dv+r) 0 (dv+1))
  rw [show 0+(3*dv+r) = 3*dv+r from by ring]
  step fm
  apply stepStar_trans (pairR3R1 (3*dv+r) 0 dv 0)
  rw [show (0:ℕ)+1+(3*dv+r) = (r+1)+3*dv from by ring, show (0:ℕ)+(3*dv+r) = 3*dv+r from by ring]
  apply stepStar_trans (block332 dv (r+1) 0 (3*dv+r))
  rw [show (3*dv+r)+2*dv = 5*dv+r from by ring]
  apply stepStar_trans (aDrain (r+1) 0 (5*dv+r))
  rw [show (0:ℕ)+(r+1) = r+1 from by ring, show (5*dv+r)+(r+1) = 5*dv+2*r+1 from by ring]
  apply stepStar_trans (bDrain (r+1) 0 (5*dv+2*r+1))
  rw [show (0:ℕ)+(r+1) = r+1 from by ring]; finish

/-- Macro-step for case B, `e ≡ 0 (mod 3)` (`e = 3k`, `d = k+cr+2`): the size runs out
first — `(0,0,0,k+cr+2,3k) ⊢⁺ (0,0,0,cr+2,5k+1)`. -/
theorem macroB0 : ∀ k cr, (⟨0, 0, 0, k+cr+2, 3*k⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, cr+2, 5*k+1⟩ := by
  intro k cr
  apply stepStar_stepPlus_stepPlus (drainE (3*k) 0 (k+cr+2))
  rw [show 0+3*k = 3*k from by ring]
  step fm
  apply stepStar_trans (pairR3R1 (3*k) 0 (k+cr+1) 0)
  rw [show (0:ℕ)+1+3*k = 1+3*k from by ring, show (0:ℕ)+3*k = 3*k from by ring]
  apply stepStar_trans (block332 k 1 (cr+1) (3*k))
  rw [show 3*k+2*k = 5*k from by ring]
  step fm; step fm; finish

/-- Macro-step for case B, `e ≡ 1 (mod 3)` (`e = 3k+1`, `d = k+cr+2`):
`(0,0,0,k+cr+2,3k+1) ⊢⁺ (0,0,0,cr+3,5k+3)`. -/
theorem macroB1 : ∀ k cr, (⟨0, 0, 0, k+cr+2, 3*k+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, cr+3, 5*k+3⟩ := by
  intro k cr
  apply stepStar_stepPlus_stepPlus (drainE (3*k+1) 0 (k+cr+2))
  rw [show 0+(3*k+1) = 3*k+1 from by ring]
  step fm
  apply stepStar_trans (pairR3R1 (3*k+1) 0 (k+cr+1) 0)
  rw [show (0:ℕ)+1+(3*k+1) = 2+3*k from by ring, show (0:ℕ)+(3*k+1) = 3*k+1 from by ring]
  apply stepStar_trans (block332 k 2 (cr+1) (3*k+1))
  rw [show (3*k+1)+2*k = 5*k+1 from by ring]
  step fm; step fm; step fm; step fm; finish

/-- Macro-step for case B, `e ≡ 2 (mod 3)` (`e = 3k+2`, `d = k+cr+3`):
`(0,0,0,k+cr+3,3k+2) ⊢⁺ (0,0,0,cr+1,5k+4)`. -/
theorem macroB2 : ∀ k cr, (⟨0, 0, 0, k+cr+3, 3*k+2⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, cr+1, 5*k+4⟩ := by
  intro k cr
  apply stepStar_stepPlus_stepPlus (drainE (3*k+2) 0 (k+cr+3))
  rw [show 0+(3*k+2) = 3*k+2 from by ring]
  step fm
  apply stepStar_trans (pairR3R1 (3*k+2) 0 (k+cr+2) 0)
  rw [show (0:ℕ)+1+(3*k+2) = 0+3*(k+1) from by ring, show k+cr+2 = (k+1)+(cr+1) from by ring,
      show (0:ℕ)+(3*k+2) = 3*k+2 from by ring]
  apply stepStar_trans (block332 (k+1) 0 (cr+1) (3*k+2))
  rw [show (3*k+2)+2*(k+1) = 5*k+4 from by ring]; finish

/-- Opening: `c₀` reaches the first canonical state `(0,0,0,1,1)` (covered by `macroA`
with `dv = 0`, `r = 1`). -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 0, 1, 1⟩ : Q) := by
  execute fm 2

/-!
### A non-halting invariant

Write a canonical state as `(0,0,0,d,e)`.  The macro map on the ratio `ρ = d/e` is
`ρ ↦ (1−3ρ)/(2−ρ)` in case A (`e ≥ 3(d−1)`) and `ρ ↦ (3ρ−1)/5` in case B, so the
composite `ρ ↦ (8−9ρ)/(11−3ρ)` has the **attracting** fixed point
`ρ* = (10−2√19)/3 ≈ 0.4274` (derivative `−75/(11−3ρ*)² ≈ −0.794`). The orbit therefore
alternates strictly between the two cases and is pinned into a wedge around the
2-cycle `{ρ*, (3ρ*−1)/5}`, which is bounded away from the halt line `ρ = 1/3`.

Concretely, the region

* **case-B window** `9e ≤ 25d ∧ 2d ≤ e`   (`0.36 ≤ d/e ≤ 0.5`)
* **case-A window** `3e ≤ 200d ∧ 500d ≤ 51e` (`0.015 ≤ d/e ≤ 0.102`)

together with `801 ≤ e` is closed under the macro table, and each window forces its own
case, so the alternation is a consequence rather than an assumption. The `B`-window
lower bound `9e ≤ 25d` gives `d ≥ k+3` in the `e ≡ 2 (mod 3)` branch, i.e. `cr ≥ 0`,
which is exactly the condition the halt violates (`cr = −1`, the line `e = 3d−4`).
Hence the machine never halts.
-/

/-- The invariant wedge. -/
def Inv : Q → Prop := fun q ↦ ∃ c e : ℕ, 801 ≤ e ∧
  ((9*e ≤ 25*c ∧ 2*c ≤ e) ∨ (3*e ≤ 200*c ∧ 500*c ≤ 51*e)) ∧ q = (⟨0, 0, 0, c, e⟩ : Q)

/-- The wedge is closed under the macro table. -/
theorem invStep : ∀ q, Inv q → ∃ q', Inv q' ∧ q [fm]⊢⁺ q' := by
  rintro q ⟨c, e, he, (⟨h1, h2⟩ | ⟨h1, h2⟩), rfl⟩
  · -- case B: `9e ≤ 25d` puts the state past `e = 3(d−1)`; dispatch on `e mod 3`
    obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 3 ∧ e = 3*k + r := ⟨e/3, e%3, by omega, by omega⟩
    rcases r with _ | _ | _ | r
    · obtain ⟨cr, rfl⟩ : ∃ cr, c = k+cr+2 := ⟨c-k-2, by omega⟩
      refine ⟨_, ⟨cr+2, 5*k+1, by omega, Or.inr ⟨by omega, by omega⟩, rfl⟩, ?_⟩
      have h := macroB0 k cr; rwa [show 3*k+0 = 3*k from by ring]
    · obtain ⟨cr, rfl⟩ : ∃ cr, c = k+cr+2 := ⟨c-k-2, by omega⟩
      exact ⟨_, ⟨cr+3, 5*k+3, by omega, Or.inr ⟨by omega, by omega⟩, rfl⟩, macroB1 k cr⟩
    · obtain ⟨cr, rfl⟩ : ∃ cr, c = k+cr+3 := ⟨c-k-3, by omega⟩
      exact ⟨_, ⟨cr+1, 5*k+4, by omega, Or.inr ⟨by omega, by omega⟩, rfl⟩, macroB2 k cr⟩
    · omega
  · -- case A: `500d ≤ 51e` puts the state below `e = 3(d−1)`
    obtain ⟨cv, rfl⟩ : ∃ cv, c = cv+1 := ⟨c-1, by omega⟩
    obtain ⟨rr, hrr⟩ : ∃ rr, e = 3*cv + rr := ⟨e-3*cv, by omega⟩
    subst hrr
    exact ⟨_, ⟨rr+1, 5*cv+2*rr+1, by omega, Or.inl ⟨by omega, by omega⟩, rfl⟩, macroA cv rr⟩

/-- The orbit reaches the wedge after ten macro-steps. -/
theorem entry : c₀ [fm]⊢* (⟨0, 0, 0, 37, 803⟩ : Q) := by
  apply stepStar_trans bootstrap
  have h1 : (⟨0, 0, 0, 1, 1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 2, 3⟩ := by
    have h := macroA 0 1; norm_num at h; exact h
  have h2 : (⟨0, 0, 0, 2, 3⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 1, 6⟩ := by
    have h := macroA 1 0; norm_num at h; exact h
  have h3 : (⟨0, 0, 0, 1, 6⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 7, 13⟩ := by
    have h := macroA 0 6; norm_num at h; exact h
  have h4 : (⟨0, 0, 0, 7, 13⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 4, 23⟩ := by
    have h := macroB1 4 1; norm_num at h; exact h
  have h5 : (⟨0, 0, 0, 4, 23⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 15, 44⟩ := by
    have h := macroA 3 14; norm_num at h; exact h
  have h6 : (⟨0, 0, 0, 15, 44⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 3, 75⟩ := by
    have h := macroA 14 2; norm_num at h; exact h
  have h7 : (⟨0, 0, 0, 3, 75⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 70, 149⟩ := by
    have h := macroA 2 69; norm_num at h; exact h
  have h8 : (⟨0, 0, 0, 70, 149⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 19, 249⟩ := by
    have h := macroB2 49 18; norm_num at h; exact h
  have h9 : (⟨0, 0, 0, 19, 249⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 196, 481⟩ := by
    have h := macroA 18 195; norm_num at h; exact h
  have h10 : (⟨0, 0, 0, 196, 481⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 37, 803⟩ := by
    have h := macroB1 160 34; norm_num at h; exact h
  exact stepPlus_stepStar (stepPlus_trans h1 (stepPlus_trans h2 (stepPlus_trans h3 (stepPlus_trans h4 (stepPlus_trans h5 (stepPlus_trans h6 (stepPlus_trans h7 (stepPlus_trans h8 (stepPlus_trans h9 (h10))))))))))

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts entry
  exact progress_nonhalt (fm := fm) Inv invStep ⟨37, 803, by omega, Or.inr ⟨by omega, by omega⟩, rfl⟩

end Sz23_694_unofficial_306
