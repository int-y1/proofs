import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #644: [9/35, 1/150, 55/3, 2/5, 7/11, 3/2]

Vector representation:
```
 0  2 -1 -1  0
-1 -1 -2  0  0
 0 -1  1  0  1
 1  0 -1  0  0
 0  0  0  1 -1
-1  1  0  0  0
```

This Fractran program does NOT halt (formerly listed as a Cryptid; now proven).

## Orbit structure

The orbit runs through a single canonical family `(a, 0, 0, 0, e)` carrying an
exponentially growing "size" register `e` (register `5`) and an irregular "carry"
counter `a` (register `1`). Each canonical state maps to the next by a clean macro
that first drains `e` into `d` (`R5`), kicks off with `R6`, rebuilds `b`/`e` from
`d` (`R3,R2`), then runs a base-`3` super-round `R3,R3,R1` that eats one unit of `a`
and adds two to `e` per round until either `a` or `b` is exhausted. The induced map
on `(a, e)` is a piecewise-affine odometer dispatched on `e` versus `3(a-1)`:

* `e ≥ 3(a-1)`      : `(a,e) ↦ (e-3a+4, 2e-a+2)`   (`a` exhausted first — case A)
* `e = 3k,   e < 3(a-1)` : `(a,e) ↦ (a-k, 5k+1)`
* `e = 3k+1, e < 3(a-1)` : `(a,e) ↦ (a-k+1, 5k+3)`
* `e = 3k+2, e < 3(a-1)` : `(a,e) ↦ (a-k-1, 5k+4)`

So `e` grows by a factor of about `2` (case A) or `5/3` (case B) at every step,
while the carry `a` does a `±` walk selected by the base-`3` digits of the orbit.
The machine HALTS iff it ever reaches a canonical state with `a = 0`, because then,
after `R5` drains `e` into `d`, no rule can fire (register `4` alone is dead) and the
orbit gets stuck at `(0,0,0,c,0)`. A state with `a = 0` is produced exactly on the
uncovered line `e = 3(a-1)-1`.

This machine is the register-relabel of #604 by the `3`-cycle `(1 4 3)` on registers
(`a↦d`, `d↦c`, `c↦a`, with `b`,`e` fixed); the relabel is delta-vector and priority
preserving, so `fm ∘ σ = σ ∘ fm` as total functions and the induced `(a, e)` map —
and hence the whole non-halting argument — is literally the same.

## Why it never halts: an attracting ratio

The carry looks like a Collatz-style `±` walk, but the *ratio* `ρ = a/e` is not. On
`ρ` the two cases act as

* case A (`ρ ≲ 1/3`): `ρ ↦ (1-3ρ)/(2-ρ)`
* case B (`ρ ≳ 1/3`): `ρ ↦ (3ρ-1)/5`

Case A maps `[0,1/3]` into `[0,1/2]` and case B maps `(1/3,1/2]` into `(0,1/10]`, so
the two cases **strictly alternate**, and the composite `ρ ↦ (8-9ρ)/(11-3ρ)` has the
*attracting* fixed point `ρ* = (10-2√19)/3 ≈ 0.4274007` (derivative
`-75/(11-3ρ*)² ≈ -0.794`). The orbit is therefore pinned into a wedge around the
2-cycle `{ρ*, (3ρ*-1)/5} ≈ {0.4274, 0.05644}`, which is bounded away from the halt
line `ρ → 1/3`; the safety margin `a - e/3` stays at `≈ 0.094·e` forever rather than
random-walking to `0`.

Made exact, the region

* **case-B window** `9e ≤ 25a ∧ 2a ≤ e`      (`0.36 ≤ a/e ≤ 0.5`)
* **case-A window** `3e ≤ 200a ∧ 500a ≤ 51e` (`0.015 ≤ a/e ≤ 0.102`)

together with the size floor `801 ≤ e` is closed under the macro table (`invStep`).
Each window forces its own case, so the alternation is a *consequence* of the
invariant rather than an assumption, and the `B`-window bound `9e ≤ 25a` yields
`a ≥ k+3`, i.e. `cr ≥ 0`, in the dangerous `e ≡ 2 (mod 3)` branch. Hence the halt
case never arises. (The size floor is not restrictive: the orbit clears it after
eleven macro-steps, and `entry` chains those eleven directly from the macro lemmas.)

## Proof layout

* `drainE`, `pairR3R2`, `block331`, `R3drain`, `R4drain` — the reusable phase lemmas.
* `macroA` / `macroB0` / `macroB1` / `macroB2` — the complete canonical → canonical
  transition table (case A, and case B for `e ≡ 0, 1, 2 (mod 3)`).
* `Inv`, `invStep` — the wedge invariant and its preservation; every branch closes
  by `omega`.
* `bootstrap` : `c₀ = (1,0,0,0,0)` is already the first canonical state; `entry` :
  eleven macro-steps on to `(37,0,0,0,803)`, the first canonical state inside the
  wedge; then `progress_nonhalt`.

Author: Claude (phase macros + transition table); Claude Opus 5 (wedge invariant,
non-halting proof)
Tokens used: 66340
-/

namespace Sz23_694_unofficial_644

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a+1, b+1, c+2, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e+1⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+1, b, c, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d, e⟩
  | _ => none

/-- Register-transfer drain (`R5` repeated): with `b = c = 0`, every unit of `e` is
moved into `d`. -/
theorem drainE : ∀ e d c, (⟨d, 0, 0, c, e⟩ : Q) [fm]⊢* ⟨d, 0, 0, c+e, 0⟩ := by
  intro e; induction e with
  | zero => intro d c; rw [show c+0 = c from by ring]; finish
  | succ e ih =>
    intro d c; step fm
    apply stepStar_trans (ih d (c+1))
    rw [show (c+1)+e = c+(e+1) from by ring]; finish

/-- Growth interleave (`R3,R2` repeated): with `c = 0` and `b ≥ 1`, every unit of `d`
adds one to `b` and one to `e`. -/
theorem pairR3R2 : ∀ c B C E, (⟨C, B+1, 0, c, E⟩ : Q) [fm]⊢* ⟨C, B+1+c, 0, 0, E+c⟩ := by
  intro c; induction c with
  | zero => intro B C E; rw [show B+1+0 = B+1 from by ring, show E+0 = E from by ring]; finish
  | succ c ih =>
    intro B C E; step fm; step fm
    apply stepStar_trans (ih (B+1) C (E+1))
    rw [show (B+1)+1+c = B+1+(c+1) from by ring, show (E+1)+c = E+(c+1) from by ring]; finish

/-- Carry drain super-round (`R3,R3,R1` repeated): with `d = 0`, every three units of
`b` together with one of `a` add two to `e`. -/
theorem block331 : ∀ g B C E, (⟨g+C, B+3*g, 0, 0, E⟩ : Q) [fm]⊢* ⟨C, B, 0, 0, E+2*g⟩ := by
  intro g; induction g with
  | zero =>
    intro B C E
    rw [show B+3*0 = B from by ring, show 0+C = C from by ring, show E+2*0 = E from by ring]; finish
  | succ g ih =>
    intro B C E
    rw [show B+3*(g+1) = ((B+3*g)+2)+1 from by ring, show (g+1)+C = (g+C)+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih B C (E+2))
    rw [show (E+2)+2*g = E+2*(g+1) from by ring]; finish

/-- Register-transfer drain (`R3` repeated): with `a = d = 0`, every unit of `b` is
moved into `c`, adding one to `e`. -/
theorem R3drain : ∀ b a E, (⟨0, b, a, 0, E⟩ : Q) [fm]⊢* ⟨0, 0, a+b, 0, E+b⟩ := by
  intro b; induction b with
  | zero => intro a E; rw [show a+0 = a from by ring, show E+0 = E from by ring]; finish
  | succ b ih =>
    intro a E; step fm
    apply stepStar_trans (ih (a+1) (E+1))
    rw [show (a+1)+b = a+(b+1) from by ring, show (E+1)+b = E+(b+1) from by ring]; finish

/-- Register-transfer drain (`R4` repeated): with `b = d = 0`, every unit of `c` is
moved into `a`. -/
theorem R4drain : ∀ a d E, (⟨d, 0, a, 0, E⟩ : Q) [fm]⊢* ⟨d+a, 0, 0, 0, E⟩ := by
  intro a; induction a with
  | zero => intro d E; rw [show d+0 = d from by ring]; finish
  | succ a ih =>
    intro d E; step fm
    apply stepStar_trans (ih (d+1) E)
    rw [show (d+1)+a = d+(a+1) from by ring]; finish

/-- Macro-step for case A (`e ≥ 3(a-1)`, `a = cv+1`, `e = 3*cv+r`): the carry `a` is
exhausted first — `(cv+1,0,0,0,3cv+r) ⊢⁺ (r+1,0,0,0,5cv+2r+1)`. -/
theorem macroA : ∀ cv r, (⟨cv+1, 0, 0, 0, 3*cv+r⟩ : Q) [fm]⊢⁺ ⟨r+1, 0, 0, 0, 5*cv+2*r+1⟩ := by
  intro cv r
  apply stepStar_stepPlus_stepPlus (drainE (3*cv+r) (cv+1) 0)
  rw [show 0+(3*cv+r) = 3*cv+r from by ring]
  step fm
  apply stepStar_trans (pairR3R2 (3*cv+r) 0 cv 0)
  rw [show (0:ℕ)+1+(3*cv+r) = (r+1)+3*cv from by ring, show (0:ℕ)+(3*cv+r) = 3*cv+r from by ring]
  apply stepStar_trans (block331 cv (r+1) 0 (3*cv+r))
  rw [show (3*cv+r)+2*cv = 5*cv+r from by ring]
  apply stepStar_trans (R3drain (r+1) 0 (5*cv+r))
  rw [show (0:ℕ)+(r+1) = r+1 from by ring, show (5*cv+r)+(r+1) = 5*cv+2*r+1 from by ring]
  apply stepStar_trans (R4drain (r+1) 0 (5*cv+2*r+1))
  rw [show (0:ℕ)+(r+1) = r+1 from by ring]; finish

/-- Macro-step for case B, `e ≡ 0 (mod 3)` (`e = 3k`, `a = k+cr+2`): the register `b`
is exhausted first — `(k+cr+2,0,0,0,3k) ⊢⁺ (cr+2,0,0,0,5k+1)`. -/
theorem macroB0 : ∀ k cr, (⟨k+cr+2, 0, 0, 0, 3*k⟩ : Q) [fm]⊢⁺ ⟨cr+2, 0, 0, 0, 5*k+1⟩ := by
  intro k cr
  apply stepStar_stepPlus_stepPlus (drainE (3*k) (k+cr+2) 0)
  rw [show 0+3*k = 3*k from by ring]
  step fm
  apply stepStar_trans (pairR3R2 (3*k) 0 (k+cr+1) 0)
  rw [show (0:ℕ)+1+3*k = 1+3*k from by ring, show (0:ℕ)+3*k = 3*k from by ring]
  apply stepStar_trans (block331 k 1 (cr+1) (3*k))
  rw [show 3*k+2*k = 5*k from by ring]
  step fm; step fm; finish

/-- Macro-step for case B, `e ≡ 1 (mod 3)` (`e = 3k+1`, `a = k+cr+2`):
`(k+cr+2,0,0,0,3k+1) ⊢⁺ (cr+3,0,0,0,5k+3)`. -/
theorem macroB1 : ∀ k cr, (⟨k+cr+2, 0, 0, 0, 3*k+1⟩ : Q) [fm]⊢⁺ ⟨cr+3, 0, 0, 0, 5*k+3⟩ := by
  intro k cr
  apply stepStar_stepPlus_stepPlus (drainE (3*k+1) (k+cr+2) 0)
  rw [show 0+(3*k+1) = 3*k+1 from by ring]
  step fm
  apply stepStar_trans (pairR3R2 (3*k+1) 0 (k+cr+1) 0)
  rw [show (0:ℕ)+1+(3*k+1) = 2+3*k from by ring, show (0:ℕ)+(3*k+1) = 3*k+1 from by ring]
  apply stepStar_trans (block331 k 2 (cr+1) (3*k+1))
  rw [show (3*k+1)+2*k = 5*k+1 from by ring]
  step fm; step fm; step fm; step fm; finish

/-- Macro-step for case B, `e ≡ 2 (mod 3)` (`e = 3k+2`, `a = k+cr+3`):
`(k+cr+3,0,0,0,3k+2) ⊢⁺ (cr+1,0,0,0,5k+4)`. -/
theorem macroB2 : ∀ k cr, (⟨k+cr+3, 0, 0, 0, 3*k+2⟩ : Q) [fm]⊢⁺ ⟨cr+1, 0, 0, 0, 5*k+4⟩ := by
  intro k cr
  apply stepStar_stepPlus_stepPlus (drainE (3*k+2) (k+cr+3) 0)
  rw [show 0+(3*k+2) = 3*k+2 from by ring]
  step fm
  apply stepStar_trans (pairR3R2 (3*k+2) 0 (k+cr+2) 0)
  rw [show (0:ℕ)+1+(3*k+2) = 0+3*(k+1) from by ring, show k+cr+2 = (k+1)+(cr+1) from by ring,
      show (0:ℕ)+(3*k+2) = 3*k+2 from by ring]
  apply stepStar_trans (block331 (k+1) 0 (cr+1) (3*k+2))
  rw [show (3*k+2)+2*(k+1) = 5*k+4 from by ring]; finish

/-- Opening: `c₀ = (1,0,0,0,0)` is already the first canonical state (covered by
`macroA` with `cv = r = 0`). -/
theorem bootstrap : c₀ [fm]⊢* (⟨1, 0, 0, 0, 0⟩ : Q) := by
  finish

/-!
### A non-halting invariant

Write a canonical state as `(a,0,0,0,e)`.  The macro map on the ratio `ρ = a/e` is
`ρ ↦ (1−3ρ)/(2−ρ)` in case A (`e ≥ 3(a−1)`) and `ρ ↦ (3ρ−1)/5` in case B, so the
composite `ρ ↦ (8−9ρ)/(11−3ρ)` has the **attracting** fixed point
`ρ* = (10−2√19)/3 ≈ 0.4274` (derivative `−75/(11−3ρ*)² ≈ −0.794`). The orbit therefore
alternates strictly between the two cases and is pinned into a wedge around the
2-cycle `{ρ*, (3ρ*−1)/5}`, which is bounded away from the halt line `ρ = 1/3`.

Concretely, the region

* **case-B window** `9e ≤ 25a ∧ 2a ≤ e`   (`0.36 ≤ a/e ≤ 0.5`)
* **case-A window** `3e ≤ 200a ∧ 500a ≤ 51e` (`0.015 ≤ a/e ≤ 0.102`)

together with `801 ≤ e` is closed under the macro table, and each window forces its own
case, so the alternation is a consequence rather than an assumption. The `B`-window
lower bound `9e ≤ 25a` gives `a ≥ k+3` in the `e ≡ 2 (mod 3)` branch, i.e. `cr ≥ 0`,
which is exactly the condition the halt violates (`cr = −1`, the line `e = 3a−4`).
Hence the machine never halts.
-/

/-- The invariant wedge. -/
def Inv : Q → Prop := fun q ↦ ∃ c e : ℕ, 801 ≤ e ∧
  ((9*e ≤ 25*c ∧ 2*c ≤ e) ∨ (3*e ≤ 200*c ∧ 500*c ≤ 51*e)) ∧ q = (⟨c, 0, 0, 0, e⟩ : Q)

/-- The wedge is closed under the macro table. -/
theorem invStep : ∀ q, Inv q → ∃ q', Inv q' ∧ q [fm]⊢⁺ q' := by
  rintro q ⟨c, e, he, (⟨h1, h2⟩ | ⟨h1, h2⟩), rfl⟩
  · -- case B: `9e ≤ 25a` puts the state past `e = 3(a−1)`; dispatch on `e mod 3`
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
  · -- case A: `500a ≤ 51e` puts the state below `e = 3(a−1)`
    obtain ⟨cv, rfl⟩ : ∃ cv, c = cv+1 := ⟨c-1, by omega⟩
    obtain ⟨rr, hrr⟩ : ∃ rr, e = 3*cv + rr := ⟨e-3*cv, by omega⟩
    subst hrr
    exact ⟨_, ⟨rr+1, 5*cv+2*rr+1, by omega, Or.inl ⟨by omega, by omega⟩, rfl⟩, macroA cv rr⟩

/-- The orbit reaches the wedge after eleven macro-steps. -/
theorem entry : c₀ [fm]⊢* (⟨37, 0, 0, 0, 803⟩ : Q) := by
  apply stepStar_trans bootstrap
  have h0 : (⟨1, 0, 0, 0, 0⟩ : Q) [fm]⊢⁺ ⟨1, 0, 0, 0, 1⟩ := by
    have h := macroA 0 0; norm_num at h; exact h
  have h1 : (⟨1, 0, 0, 0, 1⟩ : Q) [fm]⊢⁺ ⟨2, 0, 0, 0, 3⟩ := by
    have h := macroA 0 1; norm_num at h; exact h
  have h2 : (⟨2, 0, 0, 0, 3⟩ : Q) [fm]⊢⁺ ⟨1, 0, 0, 0, 6⟩ := by
    have h := macroA 1 0; norm_num at h; exact h
  have h3 : (⟨1, 0, 0, 0, 6⟩ : Q) [fm]⊢⁺ ⟨7, 0, 0, 0, 13⟩ := by
    have h := macroA 0 6; norm_num at h; exact h
  have h4 : (⟨7, 0, 0, 0, 13⟩ : Q) [fm]⊢⁺ ⟨4, 0, 0, 0, 23⟩ := by
    have h := macroB1 4 1; norm_num at h; exact h
  have h5 : (⟨4, 0, 0, 0, 23⟩ : Q) [fm]⊢⁺ ⟨15, 0, 0, 0, 44⟩ := by
    have h := macroA 3 14; norm_num at h; exact h
  have h6 : (⟨15, 0, 0, 0, 44⟩ : Q) [fm]⊢⁺ ⟨3, 0, 0, 0, 75⟩ := by
    have h := macroA 14 2; norm_num at h; exact h
  have h7 : (⟨3, 0, 0, 0, 75⟩ : Q) [fm]⊢⁺ ⟨70, 0, 0, 0, 149⟩ := by
    have h := macroA 2 69; norm_num at h; exact h
  have h8 : (⟨70, 0, 0, 0, 149⟩ : Q) [fm]⊢⁺ ⟨19, 0, 0, 0, 249⟩ := by
    have h := macroB2 49 18; norm_num at h; exact h
  have h9 : (⟨19, 0, 0, 0, 249⟩ : Q) [fm]⊢⁺ ⟨196, 0, 0, 0, 481⟩ := by
    have h := macroA 18 195; norm_num at h; exact h
  have h10 : (⟨196, 0, 0, 0, 481⟩ : Q) [fm]⊢⁺ ⟨37, 0, 0, 0, 803⟩ := by
    have h := macroB1 160 34; norm_num at h; exact h
  exact stepPlus_stepStar (stepPlus_trans h0 (stepPlus_trans h1 (stepPlus_trans h2 (stepPlus_trans h3 (stepPlus_trans h4 (stepPlus_trans h5 (stepPlus_trans h6 (stepPlus_trans h7 (stepPlus_trans h8 (stepPlus_trans h9 (h10)))))))))))

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts entry
  exact progress_nonhalt (fm := fm) Inv invStep ⟨37, 803, by omega, Or.inr ⟨by omega, by omega⟩, rfl⟩

end Sz23_694_unofficial_644
