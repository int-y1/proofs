import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #125: [1/90, 25/21, 33/5, 2/3, 7/11, 5/2]

Vector representation:
```
-1 -2 -1  0  0
 0 -1  2 -1  0
 0  1 -1  0  1
 1 -1  0  0  0
 0  0  0  1 -1
-1  0  1  0  0
```

This Fractran program does NOT halt (formerly listed as a Cryptid; now proven).

## Orbit structure

The orbit runs through a single canonical family `(A, 0, 0, 0, E)` carrying an
exponentially growing "size" register `E` (register `5`) and a small counter `A`
(register `1`). Each canonical state maps to the next by a macro-step: first `R5`
drains `E` into `d`, then `R6` kicks off an `R3,R2` interleave that rebuilds
register `c` to `E+1` while draining `d`, and finally an `R3,R3,R1` super-round
drains the counter `A` (removing `3` from `c` and `1` from `A`, adding `2` to `E`
per round). The super-round is a race: it stops when either the counter `A` runs
out ("a-first") or `c` runs out ("c-first", dispatched on `E mod 3`). The induced
map on `(A, E)` is

* a-first (`E ≥ 3A-3`) : `(a+1, 3a+g) ↦ (g+1, 5a+2g+1)`
* c-first `E ≡ 0`      : `(m+2+h, 3m)   ↦ (h+2, 5m+1)`
* c-first `E ≡ 1`      : `(m+2+h, 3m+1) ↦ (h+3, 5m+3)`
* c-first `E ≡ 2`      : `(m+3+h, 3m+2) ↦ (h+1, 5m+4)`

`E` grows by a factor of at least `5/3` at every macro-step, so `E → ∞`.

## The halting condition

The machine HALTS iff it ever reaches a canonical state with `3A = E+4` (only
possible on a `c-first`, `E ≡ 2 (mod 3)` step, the sole step that can send the
counter to `0`): the super-round then drains `A` to `0` at the exact moment `c`
also empties, landing on `(0,0,0,D,0)`, from which no rule fires. In terms of the
macro table this is exactly the `E ≡ 2` line with its parameter `h = A-m-3` equal
to `-1` — the single case the table does not cover. Equivalently, the halt line is
the ray `A/E → 1/3`.

## Why it never halts: an attracting ratio

The counter `A` looks like a Collatz-style `±` walk, but the *ratio* `ρ = A/E` is
not. On `ρ` the two regimes act as

* a-first (`ρ ≲ 1/3`) : `ρ ↦ (1-3ρ)/(2-ρ)`
* c-first (`ρ ≳ 1/3`) : `ρ ↦ (3ρ-1)/5`

The a-first branch maps `[0,1/3]` into `[0,1/2]` and the c-first branch maps
`(1/3,1/2]` into `(0,1/10]`, so the two regimes **strictly alternate**, and the
composite `ρ ↦ (8-9ρ)/(11-3ρ)` has the *attracting* fixed point
`ρ* = (10-2√19)/3 ≈ 0.4274007` (derivative `-75/(11-3ρ*)² ≈ -0.794`). The orbit is
therefore pinned into a wedge around the 2-cycle
`{ρ*, (3ρ*-1)/5} ≈ {0.4274007, 0.0564440}`, which is bounded away from the halt
line `ρ = 1/3`; the safety margin `A - E/3` stays at `≈ 0.094·E` forever rather
than random-walking to `0`.

Made exact, the region

* **c-first window** `9E ≤ 25A ∧ 2A ≤ E`      (`0.36 ≤ A/E ≤ 0.5`)
* **a-first window** `3E ≤ 200A ∧ 500A ≤ 51E` (`0.015 ≤ A/E ≤ 0.102`)

together with the size floor `801 ≤ E` is closed under the macro table (`invStep`).
Each window forces its own regime, so the alternation is a *consequence* of the
invariant rather than an assumption, and the c-first bound `9E ≤ 25A` yields
`A ≥ m+3`, i.e. `h ≥ 0`, in the dangerous `E ≡ 2 (mod 3)` branch. Hence the halt
case never arises. (The size floor is not restrictive: the orbit clears it after
ten macro-steps, and `entry` chains those ten directly from the macro lemmas.)

## Proof layout

* `drainE`, `interleave`, `block`, `cToB`, `bToA`, `kick` — the reusable phase lemmas.
* `macroA` / `macroC0` / `macroC1` / `macroC2` : the canonical → next-canonical
  macro-steps — the complete transition table.
* `Inv`, `invStep` — the wedge invariant and its preservation; every branch closes
  by `omega`.
* `bootstrap` : `c₀ ⊢* (1,0,0,0,1)`; `entry` : ten macro-steps on to
  `(37,0,0,0,803)`, the first canonical state inside the wedge; then
  `progress_nonhalt`.

Author: Claude Opus 4.8 (phase macros + transition table); Claude Opus 5 (wedge invariant, non-halting proof)
Tokens used: 136510
-/

namespace Sz23_694_unofficial_125

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+2, c+1, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d+1, e⟩ => some ⟨a, b, c+2, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b+1, c, d, e+1⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+1, b, c, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | _ => none

/-- `R5` kickoff drain: with `b = c = 0`, every unit of `e` moves into `d`. -/
theorem drainE : ∀ e a d, (⟨a, 0, 0, d, e⟩ : Q) [fm]⊢* ⟨a, 0, 0, d+e, 0⟩ := by
  intro e; induction e with
  | zero => intro a d; rw [show d+0 = d from by ring]; finish
  | succ e ih =>
    intro a d
    have s : (⟨a, 0, 0, d, e+1⟩ : Q) [fm]⊢ ⟨a, 0, 0, d+1, e⟩ := by
      rcases a with _ | a <;> rcases d with _ | d <;> rfl
    apply stepStar_trans (step_stepStar s)
    apply stepStar_trans (ih a (d+1))
    rw [show (d+1)+e = d+(e+1) from by ring]; finish

/-- `R3,R2` interleave: with `b = 0`, every unit of `d` adds one to `c` and one to
`e` (rebuilding `c`, draining `d`). -/
theorem interleave : ∀ d a c e, (⟨a, 0, c+1, d, e⟩ : Q) [fm]⊢* ⟨a, 0, c+1+d, 0, e+d⟩ := by
  intro d; induction d with
  | zero => intro a c e; rw [show c+1+0 = c+1 from by ring, show e+0 = e from by ring]; finish
  | succ d ih =>
    intro a c e
    have s1 : (⟨a, 0, c+1, d+1, e⟩ : Q) [fm]⊢ ⟨a, 1, c, d+1, e+1⟩ := by
      rcases a with _ | a <;> rcases c with _ | c <;> rcases e with _ | e <;> rfl
    have s2 : (⟨a, 1, c, d+1, e+1⟩ : Q) [fm]⊢ ⟨a, 0, c+2, d, e+1⟩ := by
      rcases a with _ | a <;> rcases c with _ | c <;> rcases e with _ | e <;> rfl
    apply stepStar_trans (step_stepStar s1)
    apply stepStar_trans (step_stepStar s2)
    apply stepStar_trans (ih a (c+1) (e+1))
    rw [show (c+1)+1+d = c+1+(d+1) from by ring, show (e+1)+d = e+(d+1) from by ring]; finish

/-- `R3,R3,R1` super-round: with `b = d = 0`, every three units of `c` (and one of
`a`) add two to `e`. -/
theorem block : ∀ G a c e, (⟨a+G, 0, 3*G+c, 0, e⟩ : Q) [fm]⊢* ⟨a, 0, c, 0, e+2*G⟩ := by
  intro G; induction G with
  | zero => intro a c e; rw [show a+0 = a from by ring, show 3*0+c = c from by ring,
      show e+2*0 = e from by ring]; finish
  | succ G ih =>
    intro a c e
    rw [show a+(G+1) = (a+G)+1 from by ring, show 3*(G+1)+c = ((3*G+c)+2)+1 from by ring]
    have s1 : (⟨(a+G)+1, 0, ((3*G+c)+2)+1, 0, e⟩ : Q) [fm]⊢ ⟨(a+G)+1, 1, (3*G+c)+2, 0, e+1⟩ := by
      rcases e with _ | e <;> rfl
    have s2 : (⟨(a+G)+1, 1, (3*G+c)+2, 0, e+1⟩ : Q) [fm]⊢ ⟨(a+G)+1, 2, (3*G+c)+1, 0, e+2⟩ := by
      rcases e with _ | e <;> rfl
    have s3 : (⟨(a+G)+1, 2, (3*G+c)+1, 0, e+2⟩ : Q) [fm]⊢ ⟨a+G, 0, 3*G+c, 0, e+2⟩ := by
      rcases e with _ | e <;> rfl
    apply stepStar_trans (step_stepStar s1)
    apply stepStar_trans (step_stepStar s2)
    apply stepStar_trans (step_stepStar s3)
    apply stepStar_trans (ih a c (e+2))
    rw [show (e+2)+2*G = e+2*(G+1) from by ring]; finish

/-- Tail transfer (`R3` repeated): with `a = d = 0`, every unit of `c` moves into
`b` and adds one to `e`. -/
theorem cToB : ∀ c b e, (⟨0, b, c, 0, e⟩ : Q) [fm]⊢* ⟨0, b+c, 0, 0, e+c⟩ := by
  intro c; induction c with
  | zero => intro b e; rw [show b+0 = b from by ring, show e+0 = e from by ring]; finish
  | succ c ih =>
    intro b e
    have s : (⟨0, b, c+1, 0, e⟩ : Q) [fm]⊢ ⟨0, b+1, c, 0, e+1⟩ := by
      rcases b with _ | b <;> rcases e with _ | e <;> rfl
    apply stepStar_trans (step_stepStar s)
    apply stepStar_trans (ih (b+1) (e+1))
    rw [show (b+1)+c = b+(c+1) from by ring, show (e+1)+c = e+(c+1) from by ring]; finish

/-- Tail transfer (`R4` repeated): with `c = d = 0`, every unit of `b` moves into `a`. -/
theorem bToA : ∀ b a e, (⟨a, b, 0, 0, e⟩ : Q) [fm]⊢* ⟨a+b, 0, 0, 0, e⟩ := by
  intro b; induction b with
  | zero => intro a e; rw [show a+0 = a from by ring]; finish
  | succ b ih =>
    intro a e
    have s : (⟨a, b+1, 0, 0, e⟩ : Q) [fm]⊢ ⟨a+1, b, 0, 0, e⟩ := by
      rcases a with _ | a <;> rcases b with _ | b <;> rcases e with _ | e <;> rfl
    apply stepStar_trans (step_stepStar s)
    apply stepStar_trans (ih (a+1) e)
    rw [show (a+1)+b = a+(b+1) from by ring]; finish

/-- Kickoff step `R6`: with `b = c = e = 0` and `a ≥ 1`, one unit of `a` moves into `c`. -/
theorem kick : ∀ a d, (⟨a+1, 0, 0, d, 0⟩ : Q) [fm]⊢ ⟨a, 0, 1, d, 0⟩ := by
  intro a d; rcases d with _ | d <;> rfl

/-- a-first macro (`E = 3a+g ≥ 3A-3`): `(a+1,0,0,0,3a+g) ⊢⁺ (g+1,0,0,0,5a+2g+1)`. -/
theorem macroA : ∀ a g, (⟨a+1, 0, 0, 0, 3*a+g⟩ : Q) [fm]⊢⁺ ⟨g+1, 0, 0, 0, 5*a+2*g+1⟩ := by
  intro a g
  apply stepStar_stepPlus_stepPlus (drainE (3*a+g) (a+1) 0)
  rw [show 0+(3*a+g) = 3*a+g from by ring]
  apply step_stepStar_stepPlus (kick a (3*a+g))
  apply stepStar_trans (interleave (3*a+g) a 0 0)
  rw [show 0+1+(3*a+g) = 3*a+(g+1) from by ring, show 0+(3*a+g) = 3*a+g from by ring]
  have hb := block a 0 (g+1) (3*a+g)
  rw [Nat.zero_add] at hb
  apply stepStar_trans hb
  rw [show (3*a+g)+2*a = 5*a+g from by ring]
  apply stepStar_trans (cToB (g+1) 0 (5*a+g))
  rw [show 0+(g+1) = g+1 from by ring, show (5*a+g)+(g+1) = 5*a+2*g+1 from by ring]
  apply stepStar_trans (bToA (g+1) 0 (5*a+2*g+1))
  rw [show 0+(g+1) = g+1 from by ring]; finish

/-- c-first macro, `E ≡ 0 (mod 3)` (`E = 3m`): `(m+2+h,0,0,0,3m) ⊢⁺ (h+2,0,0,0,5m+1)`. -/
theorem macroC0 : ∀ m h, (⟨m+2+h, 0, 0, 0, 3*m⟩ : Q) [fm]⊢⁺ ⟨h+2, 0, 0, 0, 5*m+1⟩ := by
  intro m h
  apply stepStar_stepPlus_stepPlus (drainE (3*m) (m+2+h) 0)
  rw [show 0+3*m = 3*m from by ring, show m+2+h = (m+1+h)+1 from by ring]
  apply step_stepStar_stepPlus (kick (m+1+h) (3*m))
  apply stepStar_trans (interleave (3*m) (m+1+h) 0 0)
  rw [show 0+1+3*m = 3*m+1 from by ring, show 0+3*m = 3*m from by ring,
      show m+1+h = (h+1)+m from by ring]
  apply stepStar_trans (block m (h+1) 1 (3*m))
  rw [show (3*m)+2*m = 5*m from by ring]
  have s : (⟨h+1, 0, 1, 0, 5*m⟩ : Q) [fm]⊢ ⟨h+1, 1, 0, 0, 5*m+1⟩ := by
    rcases h with _ | h <;> rcases m with _ | m <;> rfl
  apply stepStar_trans (step_stepStar s)
  apply stepStar_trans (bToA 1 (h+1) (5*m+1))
  rw [show (h+1)+1 = h+2 from by ring]; finish

/-- c-first macro, `E ≡ 1 (mod 3)` (`E = 3m+1`): `(m+2+h,0,0,0,3m+1) ⊢⁺ (h+3,0,0,0,5m+3)`. -/
theorem macroC1 : ∀ m h, (⟨m+2+h, 0, 0, 0, 3*m+1⟩ : Q) [fm]⊢⁺ ⟨h+3, 0, 0, 0, 5*m+3⟩ := by
  intro m h
  apply stepStar_stepPlus_stepPlus (drainE (3*m+1) (m+2+h) 0)
  rw [show 0+(3*m+1) = 3*m+1 from by ring, show m+2+h = (m+1+h)+1 from by ring]
  apply step_stepStar_stepPlus (kick (m+1+h) (3*m+1))
  apply stepStar_trans (interleave (3*m+1) (m+1+h) 0 0)
  rw [show 0+1+(3*m+1) = 3*m+2 from by ring, show 0+(3*m+1) = 3*m+1 from by ring,
      show m+1+h = (h+1)+m from by ring]
  apply stepStar_trans (block m (h+1) 2 (3*m+1))
  rw [show (3*m+1)+2*m = 5*m+1 from by ring]
  have s1 : (⟨h+1, 0, 2, 0, 5*m+1⟩ : Q) [fm]⊢ ⟨h+1, 1, 1, 0, 5*m+2⟩ := by
    rcases h with _ | h <;> rcases m with _ | m <;> rfl
  have s2 : (⟨h+1, 1, 1, 0, 5*m+2⟩ : Q) [fm]⊢ ⟨h+1, 2, 0, 0, 5*m+3⟩ := by
    rcases h with _ | h <;> rcases m with _ | m <;> rfl
  apply stepStar_trans (step_stepStar s1)
  apply stepStar_trans (step_stepStar s2)
  apply stepStar_trans (bToA 2 (h+1) (5*m+3))
  rw [show (h+1)+2 = h+3 from by ring]; finish

/-- c-first macro, `E ≡ 2 (mod 3)` (`E = 3m+2`): `(m+3+h,0,0,0,3m+2) ⊢⁺ (h+1,0,0,0,5m+4)`. -/
theorem macroC2 : ∀ m h, (⟨m+3+h, 0, 0, 0, 3*m+2⟩ : Q) [fm]⊢⁺ ⟨h+1, 0, 0, 0, 5*m+4⟩ := by
  intro m h
  apply stepStar_stepPlus_stepPlus (drainE (3*m+2) (m+3+h) 0)
  rw [show 0+(3*m+2) = 3*m+2 from by ring, show m+3+h = (m+2+h)+1 from by ring]
  apply step_stepStar_stepPlus (kick (m+2+h) (3*m+2))
  apply stepStar_trans (interleave (3*m+2) (m+2+h) 0 0)
  rw [show 0+1+(3*m+2) = 3*(m+1)+0 from by ring, show 0+(3*m+2) = 3*m+2 from by ring,
      show m+2+h = (h+1)+(m+1) from by ring]
  apply stepStar_trans (block (m+1) (h+1) 0 (3*m+2))
  rw [show (3*m+2)+2*(m+1) = 5*m+4 from by ring]; finish

/-- Opening: `c₀` reaches the first canonical state `(1,0,0,0,1)`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨1, 0, 0, 0, 1⟩ : Q) := by
  execute fm 3

/-!
### A non-halting invariant

Write a canonical state as `(A,0,0,0,E)`.  The macro map on the ratio `ρ = A/E` is
`ρ ↦ (1−3ρ)/(2−ρ)` in the a-first regime (`E ≥ 3A−3`) and `ρ ↦ (3ρ−1)/5` in the
c-first regime, so the composite `ρ ↦ (8−9ρ)/(11−3ρ)` has the **attracting** fixed
point `ρ* = (10−2√19)/3 ≈ 0.4274007` (derivative `−75/(11−3ρ*)² ≈ −0.794`). The
orbit therefore alternates strictly between the two regimes and is pinned into a
wedge around the 2-cycle `{ρ*, (3ρ*−1)/5}`, which is bounded away from the halt
line `ρ = 1/3`.

Concretely, the region

* **c-first window** `9E ≤ 25A ∧ 2A ≤ E`      (`0.36 ≤ A/E ≤ 0.5`)
* **a-first window** `3E ≤ 200A ∧ 500A ≤ 51E` (`0.015 ≤ A/E ≤ 0.102`)

together with `801 ≤ E` is closed under the macro table, and each window forces its
own regime, so the alternation is a consequence rather than an assumption. The
c-first lower bound `9E ≤ 25A` gives `A ≥ m+3` in the `E ≡ 2 (mod 3)` branch, i.e.
`h ≥ 0`, which is exactly the condition the halt violates (`h = −1`, the line
`3A = E+4`). Hence the machine never halts.
-/

/-- The invariant wedge. -/
def Inv : Q → Prop := fun q ↦ ∃ A E : ℕ, 801 ≤ E ∧
  ((9*E ≤ 25*A ∧ 2*A ≤ E) ∨ (3*E ≤ 200*A ∧ 500*A ≤ 51*E)) ∧ q = (⟨A, 0, 0, 0, E⟩ : Q)

/-- The wedge is closed under the macro table. -/
theorem invStep : ∀ q, Inv q → ∃ q', Inv q' ∧ q [fm]⊢⁺ q' := by
  rintro q ⟨A, E, hE, (⟨h1, h2⟩ | ⟨h1, h2⟩), rfl⟩
  · -- c-first: `9E ≤ 25A` puts the state past `E = 3A−3`; dispatch on `E mod 3`
    obtain ⟨m, r, hr, rfl⟩ : ∃ m r, r < 3 ∧ E = 3*m + r := ⟨E/3, E%3, by omega, by omega⟩
    rcases r with _ | _ | _ | r
    · obtain ⟨h, rfl⟩ : ∃ h, A = m+2+h := ⟨A-m-2, by omega⟩
      refine ⟨_, ⟨h+2, 5*m+1, by omega, Or.inr ⟨by omega, by omega⟩, rfl⟩, ?_⟩
      have hm := macroC0 m h; rwa [show 3*m+0 = 3*m from by ring]
    · obtain ⟨h, rfl⟩ : ∃ h, A = m+2+h := ⟨A-m-2, by omega⟩
      exact ⟨_, ⟨h+3, 5*m+3, by omega, Or.inr ⟨by omega, by omega⟩, rfl⟩, macroC1 m h⟩
    · obtain ⟨h, rfl⟩ : ∃ h, A = m+3+h := ⟨A-m-3, by omega⟩
      exact ⟨_, ⟨h+1, 5*m+4, by omega, Or.inr ⟨by omega, by omega⟩, rfl⟩, macroC2 m h⟩
    · omega
  · -- a-first: `500A ≤ 51E` puts the state below `E = 3A−3`
    obtain ⟨a, rfl⟩ : ∃ a, A = a+1 := ⟨A-1, by omega⟩
    obtain ⟨g, hg⟩ : ∃ g, E = 3*a + g := ⟨E-3*a, by omega⟩
    subst hg
    exact ⟨_, ⟨g+1, 5*a+2*g+1, by omega, Or.inl ⟨by omega, by omega⟩, rfl⟩, macroA a g⟩

/-- The orbit reaches the wedge after ten macro-steps. -/
theorem entry : c₀ [fm]⊢* (⟨37, 0, 0, 0, 803⟩ : Q) := by
  apply stepStar_trans bootstrap
  have h0 : (⟨1, 0, 0, 0, 1⟩ : Q) [fm]⊢⁺ ⟨2, 0, 0, 0, 3⟩ := by
    have h := macroA 0 1; norm_num at h; exact h
  have h1 : (⟨2, 0, 0, 0, 3⟩ : Q) [fm]⊢⁺ ⟨1, 0, 0, 0, 6⟩ := by
    have h := macroA 1 0; norm_num at h; exact h
  have h2 : (⟨1, 0, 0, 0, 6⟩ : Q) [fm]⊢⁺ ⟨7, 0, 0, 0, 13⟩ := by
    have h := macroA 0 6; norm_num at h; exact h
  have h3 : (⟨7, 0, 0, 0, 13⟩ : Q) [fm]⊢⁺ ⟨4, 0, 0, 0, 23⟩ := by
    have h := macroC1 4 1; norm_num at h; exact h
  have h4 : (⟨4, 0, 0, 0, 23⟩ : Q) [fm]⊢⁺ ⟨15, 0, 0, 0, 44⟩ := by
    have h := macroA 3 14; norm_num at h; exact h
  have h5 : (⟨15, 0, 0, 0, 44⟩ : Q) [fm]⊢⁺ ⟨3, 0, 0, 0, 75⟩ := by
    have h := macroA 14 2; norm_num at h; exact h
  have h6 : (⟨3, 0, 0, 0, 75⟩ : Q) [fm]⊢⁺ ⟨70, 0, 0, 0, 149⟩ := by
    have h := macroA 2 69; norm_num at h; exact h
  have h7 : (⟨70, 0, 0, 0, 149⟩ : Q) [fm]⊢⁺ ⟨19, 0, 0, 0, 249⟩ := by
    have h := macroC2 49 18; norm_num at h; exact h
  have h8 : (⟨19, 0, 0, 0, 249⟩ : Q) [fm]⊢⁺ ⟨196, 0, 0, 0, 481⟩ := by
    have h := macroA 18 195; norm_num at h; exact h
  have h9 : (⟨196, 0, 0, 0, 481⟩ : Q) [fm]⊢⁺ ⟨37, 0, 0, 0, 803⟩ := by
    have h := macroC1 160 34; norm_num at h; exact h
  exact stepPlus_stepStar (stepPlus_trans h0 (stepPlus_trans h1 (stepPlus_trans h2
    (stepPlus_trans h3 (stepPlus_trans h4 (stepPlus_trans h5 (stepPlus_trans h6
    (stepPlus_trans h7 (stepPlus_trans h8 h9)))))))))

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts entry
  exact progress_nonhalt (fm := fm) Inv invStep
    ⟨37, 803, by omega, Or.inr ⟨by omega, by omega⟩, rfl⟩

end Sz23_694_unofficial_125
