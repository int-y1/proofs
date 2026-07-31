import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #126: [1/90, 4/21, 33/2, 5/3, 7/11, 2/5]

Vector representation:
```
-1 -2 -1  0  0
 2 -1  0 -1  0
-1  1  0  0  1
 0 -1  1  0  0
 0  0  0  1 -1
 1  0 -1  0  0
```

This Fractran program does NOT halt (formerly listed as a Cryptid; now proven).

## Orbit structure

The orbit runs through a single canonical family `(0, 0, C, 0, E)` carrying a
counter `C` (register `3`) and an exponentially growing "size" register `E`
(register `5`). Every canonical state with `C ≥ 1` maps to the next canonical
state by a clean macro-step. Writing `c₀ = C - 1`, the size drains into `d` and is
re-pumped into `a` (giving `a = E + 1`), then a `R3,R3,R1` super-round grinds `a`
down by `3` and `C` down by `1` per round. The branch depends on which register
runs out first — a *race* between `a ≈ E` and `c₀ = C - 1`:

* **`E ≥ 3(C-1)`** (`E = 3c₀ + r`, `r ≥ 0`): the counter `C` drains fully, and
  `(0,0,c₀+1,0,3c₀+r) ⊢⁺ (0,0,r+1,0,5c₀+2r+1)`  (`C ↦ E-3C+4`, `E ↦ 2E-C+2`).
* **`E < 3(C-1)`**: `a` runs out first, leaving `C ≥ 1`; the residue `(E+1) mod 3`
  selects the finish (`K = ⌊(E+1)/3⌋`, `cc = C-1-K ≥ 1`):
  - `(E+1) ≡ 0` : `(0,0,cc+k+2,0,3k+2) ⊢⁺ (0,0,cc,0,5k+4)`   (`K = k+1`)
  - `(E+1) ≡ 1` : `(0,0,cc+K+1,0,3K)   ⊢⁺ (0,0,cc+1,0,5K+1)`
  - `(E+1) ≡ 2` : `(0,0,cc+K+1,0,3K+1) ⊢⁺ (0,0,cc+2,0,5K+3)`

So `E` grows by a factor of about `5/3`–`2` at every macro-step, while `C`
performs a Collatz-like walk. The machine HALTS iff it ever reaches `(0,0,0,d,0)`,
i.e. iff the counter `C` ever hits `0` (the single uncovered case `E = 3(C-1)-1`).

## Why it never halts: an attracting ratio

The counter looks like a Collatz-style `±` walk, but the *ratio* `ρ = C/E` is not.
On `ρ` the two branches act as

* branch I (`ρ ≲ 1/3`): `ρ ↦ (1-3ρ)/(2-ρ)`
* branch II (`ρ ≳ 1/3`): `ρ ↦ (3ρ-1)/5`

Branch I maps `[0,1/3]` into `[0,1/2]` and branch II maps `(1/3,1/2]` into
`(0,1/10]`, so the two branches **strictly alternate**, and the composite
`ρ ↦ (8-9ρ)/(11-3ρ)` has the *attracting* fixed point `ρ* = (10-2√19)/3 ≈ 0.4274007`
(derivative `-75/(11-3ρ*)² ≈ -0.794`). The orbit is therefore pinned into a wedge
around the 2-cycle `{ρ*, (3ρ*-1)/5} ≈ {0.4274007, 0.0564440}`, which is bounded away
from the halt line `ρ → 1/3`; the safety margin `C - E/3` stays at `≈ 0.09407·E`
forever rather than random-walking to `0`.

Made exact, the region

* **branch-II window** `9E ≤ 25C ∧ 2C ≤ E`      (`0.36 ≤ C/E ≤ 0.5`)
* **branch-I window** `3E ≤ 200C ∧ 500C ≤ 51E`  (`0.015 ≤ C/E ≤ 0.102`)

together with the size floor `801 ≤ E` is closed under the macro table (`invStep`).
Each window forces its own branch, so the alternation is a *consequence* of the
invariant rather than an assumption, and the II-window bound `9E ≤ 25C` yields
`C ≥ k+3`, i.e. `cc ≥ 1`, in the dangerous `(E+1) ≡ 0 (mod 3)` branch — exactly the
condition the halt violates (`cc = 0`, the line `E = 3(C-1)-1`). Hence the halt case
never arises. (The size floor is not restrictive: the orbit clears it after ten
macro-steps, and `entry` chains those ten directly from the macro lemmas.)

## Proof layout

* `drainE`, `dance`, `grind`/`grindZero`, `atob`, `btoc` — the reusable phase lemmas
  (the `R5` drain of `E` into `d`; the `R3,R2` interleave pumping `d` back into `a`;
  the `R3,R3,R1` super-round grinding `a` and `C` down together; the `R3`/`R4` drains
  recycling the residual carry into the counter).
* `macroI` / `macroII0` / `macroII1` / `macroII2` — the complete canonical → canonical
  transition table, covering EVERY canonical state with `C ≥ 1`.
* `Inv`, `invStep` — the wedge invariant and its preservation; every branch closes
  by `omega`.
* `bootstrap` : `c₀ ⊢* (0,0,1,0,1)`; `entry` : ten macro-steps on to `(0,0,37,0,803)`,
  the first canonical state inside the wedge; then `progress_nonhalt`.

Author: Claude Opus 4.8 (phase macros + transition table); Claude Opus 5 (wedge invariant, non-halting proof)
Tokens used: 116888
-/

namespace Sz23_694_unofficial_126

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+2, c+1, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d+1, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d, e+1⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+1, b, c, d, e⟩
  | _ => none

/-- Register-transfer drain (`R5` repeated): with `a = b = 0`, every unit of `e`
is moved into `d`. -/
theorem drainE : ∀ e d c, (⟨0, 0, c, d, e⟩ : Q) [fm]⊢* ⟨0, 0, c, d+e, 0⟩ := by
  intro e; induction e with
  | zero => intro d c; rw [show d+0 = d from by ring]; finish
  | succ e ih =>
    intro d c
    step fm
    apply stepStar_trans (ih (d+1) c)
    rw [show (d+1)+e = d+(e+1) from by ring]; finish

/-- Growth interleave (`R3,R2` repeated): with `b = 0`, every unit of `d` adds one
to `a` and one to `e`. -/
theorem dance : ∀ D a c e, (⟨a+1, 0, c, D, e⟩ : Q) [fm]⊢* ⟨a+1+D, 0, c, 0, e+D⟩ := by
  intro D; induction D with
  | zero => intro a c e; rw [show a+1+0 = a+1 from by ring, show e+0 = e from by ring]; finish
  | succ D ih =>
    intro a c e
    step fm; step fm
    apply stepStar_trans (ih (a+1) c (e+1))
    rw [show a+1+1+D = a+1+(D+1) from by ring, show (e+1)+D = e+(D+1) from by ring]; finish

/-- Grind super-round (`R3,R3,R1` repeated): with `b = d = 0`, every three units of
`a` consume one unit of `c` and add two to `e`. Drains `c` fully. -/
theorem grindZero : ∀ g a e, (⟨a+3*g, 0, g, 0, e⟩ : Q) [fm]⊢* ⟨a, 0, 0, 0, e+2*g⟩ := by
  intro g; induction g with
  | zero => intro a e; rw [show a+3*0 = a from by ring, show e+2*0 = e from by ring]; finish
  | succ g ih =>
    intro a e
    rw [show a+3*(g+1) = a+3*g+2+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih a (e+2))
    rw [show (e+2)+2*g = e+2*(g+1) from by ring]; finish

/-- Grind super-round leaving a residual `cc` units of `c`. -/
theorem grind : ∀ g a cc e, (⟨a+3*g, 0, cc+g, 0, e⟩ : Q) [fm]⊢* ⟨a, 0, cc, 0, e+2*g⟩ := by
  intro g; induction g with
  | zero => intro a cc e; rw [show a+3*0 = a from by ring, show cc+0 = cc from by ring,
      show e+2*0 = e from by ring]; finish
  | succ g ih =>
    intro a cc e
    rw [show a+3*(g+1) = a+3*g+2+1 from by ring, show cc+(g+1) = (cc+g)+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih a cc (e+2))
    rw [show (e+2)+2*g = e+2*(g+1) from by ring]; finish

/-- Register-transfer drain (`R3` repeated): with `c = d = 0`, every unit of `a` is
moved into `b`, adding one to `e`. -/
theorem atob : ∀ n b e, (⟨n, b, 0, 0, e⟩ : Q) [fm]⊢* ⟨0, b+n, 0, 0, e+n⟩ := by
  intro n; induction n with
  | zero => intro b e; rw [show b+0 = b from by ring, show e+0 = e from by ring]; finish
  | succ n ih =>
    intro b e
    step fm
    apply stepStar_trans (ih (b+1) (e+1))
    rw [show (b+1)+n = b+(n+1) from by ring, show (e+1)+n = e+(n+1) from by ring]; finish

/-- Register-transfer drain (`R4` repeated): with `a = d = 0`, every unit of `b` is
moved into `c`. -/
theorem btoc : ∀ n c e, (⟨0, n, c, 0, e⟩ : Q) [fm]⊢* ⟨0, 0, c+n, 0, e⟩ := by
  intro n; induction n with
  | zero => intro c e; rw [show c+0 = c from by ring]; finish
  | succ n ih =>
    intro c e
    step fm
    apply stepStar_trans (ih (c+1) e)
    rw [show (c+1)+n = c+(n+1) from by ring]; finish

/-- Macro-step, branch `E ≥ 3(C-1)` (counter drains fully):
`(0,0,c₀+1,0,3c₀+r) ⊢⁺ (0,0,r+1,0,5c₀+2r+1)`. -/
theorem macroI : ∀ c0 r,
    (⟨0, 0, c0+1, 0, 3*c0+r⟩ : Q) [fm]⊢⁺ ⟨0, 0, r+1, 0, 5*c0+2*r+1⟩ := by
  intro c0 r
  apply stepStar_stepPlus_stepPlus (drainE (3*c0+r) 0 (c0+1))
  rw [show (0:ℕ)+(3*c0+r) = 3*c0+r from by ring]
  step fm
  apply stepStar_trans (dance (3*c0+r) 0 c0 0)
  rw [show 0+1+(3*c0+r) = (r+1)+3*c0 from by ring, show (0:ℕ)+(3*c0+r) = 3*c0+r from by ring]
  apply stepStar_trans (grindZero c0 (r+1) (3*c0+r))
  rw [show (3*c0+r)+2*c0 = 5*c0+r from by ring]
  apply stepStar_trans (atob (r+1) 0 (5*c0+r))
  rw [show (0:ℕ)+(r+1) = r+1 from by ring, show (5*c0+r)+(r+1) = 5*c0+2*r+1 from by ring]
  apply stepStar_trans (btoc (r+1) 0 (5*c0+2*r+1))
  rw [show (0:ℕ)+(r+1) = r+1 from by ring]; finish

/-- Macro-step, branch `E < 3(C-1)`, `(E+1) ≡ 0 (mod 3)`:
`(0,0,cc+k+2,0,3k+2) ⊢⁺ (0,0,cc,0,5k+4)`. -/
theorem macroII0 : ∀ cc k,
    (⟨0, 0, cc+k+2, 0, 3*k+2⟩ : Q) [fm]⊢⁺ ⟨0, 0, cc, 0, 5*k+4⟩ := by
  intro cc k
  apply stepStar_stepPlus_stepPlus (drainE (3*k+2) 0 (cc+k+2))
  rw [show (0:ℕ)+(3*k+2) = 3*k+2 from by ring, show cc+k+2 = (cc+k+1)+1 from by ring]
  step fm
  apply stepStar_trans (dance (3*k+2) 0 (cc+k+1) 0)
  rw [show 0+1+(3*k+2) = 0+3*(k+1) from by ring, show (0:ℕ)+(3*k+2) = 3*k+2 from by ring,
    show cc+k+1 = cc+(k+1) from by ring]
  apply stepStar_trans (grind (k+1) 0 cc (3*k+2))
  rw [show (3*k+2)+2*(k+1) = 5*k+4 from by ring]; finish

/-- Macro-step, branch `E < 3(C-1)`, `(E+1) ≡ 1 (mod 3)`:
`(0,0,cc+K+1,0,3K) ⊢⁺ (0,0,cc+1,0,5K+1)`. -/
theorem macroII1 : ∀ cc K,
    (⟨0, 0, cc+K+1, 0, 3*K⟩ : Q) [fm]⊢⁺ ⟨0, 0, cc+1, 0, 5*K+1⟩ := by
  intro cc K
  apply stepStar_stepPlus_stepPlus (drainE (3*K) 0 (cc+K+1))
  rw [show (0:ℕ)+(3*K) = 3*K from by ring, show cc+K+1 = (cc+K)+1 from by ring]
  step fm
  apply stepStar_trans (dance (3*K) 0 (cc+K) 0)
  rw [show 0+1+(3*K) = 1+3*K from by ring, show (0:ℕ)+(3*K) = 3*K from by ring]
  apply stepStar_trans (grind K 1 cc (3*K))
  rw [show (3*K)+2*K = 5*K from by ring]
  step fm; step fm
  finish

/-- Macro-step, branch `E < 3(C-1)`, `(E+1) ≡ 2 (mod 3)`:
`(0,0,cc+K+1,0,3K+1) ⊢⁺ (0,0,cc+2,0,5K+3)`. -/
theorem macroII2 : ∀ cc K,
    (⟨0, 0, cc+K+1, 0, 3*K+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, cc+2, 0, 5*K+3⟩ := by
  intro cc K
  apply stepStar_stepPlus_stepPlus (drainE (3*K+1) 0 (cc+K+1))
  rw [show (0:ℕ)+(3*K+1) = 3*K+1 from by ring, show cc+K+1 = (cc+K)+1 from by ring]
  step fm
  apply stepStar_trans (dance (3*K+1) 0 (cc+K) 0)
  rw [show 0+1+(3*K+1) = 2+3*K from by ring, show (0:ℕ)+(3*K+1) = 3*K+1 from by ring]
  apply stepStar_trans (grind K 2 cc (3*K+1))
  rw [show (3*K+1)+2*K = 5*K+1 from by ring]
  step fm; step fm; step fm; step fm
  finish

/-- Opening: `c₀` reaches the first canonical state `(0,0,1,0,1)`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 1, 0, 1⟩ : Q) := by
  execute fm 2

/-!
### A non-halting invariant

Write a canonical state as `(0,0,C,0,E)`. The macro map on the ratio `ρ = C/E` is
`ρ ↦ (1−3ρ)/(2−ρ)` in branch I (`E ≥ 3(C−1)`) and `ρ ↦ (3ρ−1)/5` in branch II, so the
composite `ρ ↦ (8−9ρ)/(11−3ρ)` has the **attracting** fixed point
`ρ* = (10−2√19)/3 ≈ 0.4274007` (derivative `−75/(11−3ρ*)² ≈ −0.794`). The orbit
therefore alternates strictly between the two branches and is pinned into a wedge
around the 2-cycle `{ρ*, (3ρ*−1)/5} ≈ {0.4274007, 0.0564440}`, bounded away from the
halt line `ρ = 1/3`.

Concretely, the region

* **branch-II window** `9E ≤ 25C ∧ 2C ≤ E`      (`0.36 ≤ C/E ≤ 0.5`)
* **branch-I window** `3E ≤ 200C ∧ 500C ≤ 51E`  (`0.015 ≤ C/E ≤ 0.102`)

together with `801 ≤ E` is closed under the macro table, and each window forces its
own branch, so the alternation is a consequence rather than an assumption. The
II-window lower bound `9E ≤ 25C` gives `C ≥ k+3` in the `(E+1) ≡ 0 (mod 3)` branch,
i.e. `cc ≥ 1`, which is exactly the condition the halt violates (`cc = 0`, the line
`E = 3(C−1)−1`). Hence the machine never halts.
-/

/-- The invariant wedge. -/
def Inv : Q → Prop := fun q ↦ ∃ c e : ℕ, 801 ≤ e ∧
  ((9*e ≤ 25*c ∧ 2*c ≤ e) ∨ (3*e ≤ 200*c ∧ 500*c ≤ 51*e)) ∧ q = (⟨0, 0, c, 0, e⟩ : Q)

/-- The wedge is closed under the macro table. -/
theorem invStep : ∀ q, Inv q → ∃ q', Inv q' ∧ q [fm]⊢⁺ q' := by
  rintro q ⟨c, e, he, (⟨h1, h2⟩ | ⟨h1, h2⟩), rfl⟩
  · -- branch II: `9e ≤ 25c` puts the state below `e = 3(c−1)`; dispatch on `e mod 3`
    obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 3 ∧ e = 3*k + r := ⟨e/3, e%3, by omega, by omega⟩
    rcases r with _ | _ | _ | r
    · obtain ⟨cc, rfl⟩ : ∃ cc, c = cc+k+1 := ⟨c-k-1, by omega⟩
      refine ⟨_, ⟨cc+1, 5*k+1, by omega, Or.inr ⟨by omega, by omega⟩, rfl⟩, ?_⟩
      have h := macroII1 cc k
      rwa [show 3*k+0 = 3*k from by ring]
    · obtain ⟨cc, rfl⟩ : ∃ cc, c = cc+k+1 := ⟨c-k-1, by omega⟩
      exact ⟨_, ⟨cc+2, 5*k+3, by omega, Or.inr ⟨by omega, by omega⟩, rfl⟩, macroII2 cc k⟩
    · obtain ⟨cc, rfl⟩ : ∃ cc, c = cc+k+2 := ⟨c-k-2, by omega⟩
      exact ⟨_, ⟨cc, 5*k+4, by omega, Or.inr ⟨by omega, by omega⟩, rfl⟩, macroII0 cc k⟩
    · omega
  · -- branch I: `500c ≤ 51e` puts the state at or above `e = 3(c−1)`
    obtain ⟨c0, rfl⟩ : ∃ c0, c = c0+1 := ⟨c-1, by omega⟩
    obtain ⟨rr, hrr⟩ : ∃ rr, e = 3*c0 + rr := ⟨e-3*c0, by omega⟩
    subst hrr
    exact ⟨_, ⟨rr+1, 5*c0+2*rr+1, by omega, Or.inl ⟨by omega, by omega⟩, rfl⟩, macroI c0 rr⟩

/-- The orbit reaches the wedge after ten macro-steps. -/
theorem entry : c₀ [fm]⊢* (⟨0, 0, 37, 0, 803⟩ : Q) := by
  apply stepStar_trans bootstrap
  have h0 : (⟨0, 0, 1, 0, 1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 2, 0, 3⟩ := by
    have h := macroI 0 1; norm_num at h; exact h
  have h1 : (⟨0, 0, 2, 0, 3⟩ : Q) [fm]⊢⁺ ⟨0, 0, 1, 0, 6⟩ := by
    have h := macroI 1 0; norm_num at h; exact h
  have h2 : (⟨0, 0, 1, 0, 6⟩ : Q) [fm]⊢⁺ ⟨0, 0, 7, 0, 13⟩ := by
    have h := macroI 0 6; norm_num at h; exact h
  have h3 : (⟨0, 0, 7, 0, 13⟩ : Q) [fm]⊢⁺ ⟨0, 0, 4, 0, 23⟩ := by
    have h := macroII2 2 4; norm_num at h; exact h
  have h4 : (⟨0, 0, 4, 0, 23⟩ : Q) [fm]⊢⁺ ⟨0, 0, 15, 0, 44⟩ := by
    have h := macroI 3 14; norm_num at h; exact h
  have h5 : (⟨0, 0, 15, 0, 44⟩ : Q) [fm]⊢⁺ ⟨0, 0, 3, 0, 75⟩ := by
    have h := macroI 14 2; norm_num at h; exact h
  have h6 : (⟨0, 0, 3, 0, 75⟩ : Q) [fm]⊢⁺ ⟨0, 0, 70, 0, 149⟩ := by
    have h := macroI 2 69; norm_num at h; exact h
  have h7 : (⟨0, 0, 70, 0, 149⟩ : Q) [fm]⊢⁺ ⟨0, 0, 19, 0, 249⟩ := by
    have h := macroII0 19 49; norm_num at h; exact h
  have h8 : (⟨0, 0, 19, 0, 249⟩ : Q) [fm]⊢⁺ ⟨0, 0, 196, 0, 481⟩ := by
    have h := macroI 18 195; norm_num at h; exact h
  have h9 : (⟨0, 0, 196, 0, 481⟩ : Q) [fm]⊢⁺ ⟨0, 0, 37, 0, 803⟩ := by
    have h := macroII2 35 160; norm_num at h; exact h
  exact stepPlus_stepStar (stepPlus_trans h0 (stepPlus_trans h1 (stepPlus_trans h2
    (stepPlus_trans h3 (stepPlus_trans h4 (stepPlus_trans h5 (stepPlus_trans h6
      (stepPlus_trans h7 (stepPlus_trans h8 h9)))))))))

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts entry
  exact progress_nonhalt (fm := fm) Inv invStep ⟨37, 803, by omega, Or.inr ⟨by omega, by omega⟩, rfl⟩

end Sz23_694_unofficial_126
