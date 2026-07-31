import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #216: [2/15, 1/42, 99/2, 77/3, 5/11, 2/7]

Vector representation:
```
 1 -1 -1  0  0
-1 -1  0 -1  0
-1  2  0  0  1
 0 -1  0  1  1
 0  0  1  0 -1
 1  0  0 -1  0
```

This Fractran program does NOT halt (formerly listed as a Cryptid; now proven).

## Orbit structure

The orbit runs through a single canonical family `(0, 0, 0, d, e)` in which register
`d` is always even (`d ≥ 2`) and register `e` is always odd. Writing `d = 2h`,
`e = 2f+1` and the counter `M = e - 3d + 5 = 2·(f - 3h + 3)`, every canonical state
maps to the next one by a macro-step whose branch depends on the sign of `M` and,
when `M < 0`, on `f mod 3`:

* `M ≥ 2` (write `d = 2H+2`, `e = 2m+6H+3`, `m ≥ 0`):
  `(0,0,0,2H+2, 2m+6H+3) ⊢⁺ (0,0,0, 2m+2, 4m+4H+5)`  (`d ↦ M`, i.e. `d' = 2m+2`)
* `M < 0`, `f ≡ 0 (mod 3)` (write `f = 3s`, `d = 2s+2n+4`):
  `(0,0,0,2s+2n+4, 6s+1) ⊢⁺ (0,0,0, 2n+2, 4s+1)`
* `M < 0`, `f ≡ 1 (mod 3)` (write `f = 3s+1`, `d = 2s+2n+4`):
  `(0,0,0,2s+2n+4, 6s+3) ⊢⁺ (0,0,0, 2n+4, 4s+5)`
* `M < 0`, `f ≡ 2 (mod 3)` (write `f = 3s+2`, `d = 2s+2n+4`):
  `(0,0,0,2s+2n+4, 6s+5) ⊢⁺ (0,0,0, 2n+2, 4s+5)`

The machine HALTS iff it ever reaches a canonical state with `d = 0`: then the
kick-off rule `R6` (which needs `d ≥ 1`) cannot fire and the drain phase gets stuck
at the dead state `(0,0,c,0,0)`. Exactly this happens iff the counter `M` hits `0`
(equivalently `e = 3d-5`): the drain `(R3,R2,R2)` super-round preserves `2a-3δ = M`,
and it terminates at `d' = 0` precisely when `M = 0`, and at `d' ≥ 2` otherwise.

## Why the counter never reaches `0`

The key observation is an exact linear conservation law hiding in the macro table:
the quantity `t := (e-d-1)/2` increases by *exactly* `1` at every macro-step (so
`e - d` grows by exactly `2`, and `e = 2h+2t+1` with `h = d/2`). Halting is the
condition `2h = t+3`. Splitting the orbit on the parity of `t` gives two canonical
families

* `A j k = (0,0,0, 4j+2, 4j+4k+5)`   (`t = 2k+1` odd),
* `B j k = (0,0,0, 4j,   4j+4k+1)`   (`t = 2k` even),

and the pair of inequalities

* on `A`: `3j ≤ k`      (equivalently `M ≥ 2`, with room to spare);
* on `B`: `k+2 ≤ 3j ≤ 3k`,

is preserved by the macro table (`invStep`). Each `A`-state is forced into the
`M ≥ 2` macro and lands in `B`; each `B`-state takes either the `M ≥ 2` macro or one
of the three `M < 0` macros and lands back in `A`. On `A` the halt condition reads
`4j+2 = 2k+4`, which `3j ≤ k` excludes; on `B` it reads `4j = 2k+3`, impossible by
parity. Hence `M ≠ 0` forever and the machine never halts.

Dynamically, `x = h/t` follows the chaotic expanding map `x ↦ 1-2x` (`x < 1/2`),
`x ↦ (2x-1)/3` (`x > 1/2`), whose invariant density is `3/2` on `[0,1/3]` and `3/4`
on `[1/3,1]`; the invariant above says the orbit sits in `[0,1/3]` at odd `t` and in
`[1/3,1]` at even `t`, so it straddles the halt line `x = 1/2` without ever landing
on it. (Naive equidistribution predicts `≈ (3/8)·log T` halt-line collisions, which
is why this machine long looked Collatz-hard; the parity split is what rules them
out. Consistency check: `2·10^11` macro-steps of the reduced map never hit `M = 0`,
and never hit any negative `M ≡ 0 mod 4` either — as the invariant now proves.)

## Proof layout

* `macroI` / `macroII0` / `macroII1` / `macroII2` — the complete transition table,
  assembled from the reusable phase lemmas `r5drainP` (the `R5` register-transfer
  that empties `e` into `c`), `climb` (the `R3,R1,R1` super-round that removes two
  units of `c` while building `a`), `oddTail` (the odd-`c` finish), `drainRounds`
  (the `R3,R2,R2` super-round draining `(3,2)` from `(a,d)`), `termDump` (the
  `R3…R4…` dump when `d` is empty) and `term1`/`term2` (the short odometer tails).
* `tII0`/`tII1`/`tII2`, `stepA`, `stepBI`, `stepBII0`/`stepBII1`/`stepBII2` — the
  same macros re-coordinatised in the `(j,k)` parameters of the two families.
* `Inv`, `invStep` — the invariant and its preservation.
* `bootstrap` : `c₀ ⊢* (0,0,0,2,5) = A 0 0`, then `progress_nonhalt`.

Author: Claude Opus 4.8 (macro table); Claude Opus 5 (invariant, non-halting proof)
Tokens used: 177408
-/

namespace Sz23_694_unofficial_216

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+1, b, c, d, e⟩
  | ⟨a+1, b+1, c, d+1, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+2, c, d, e+1⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d+1, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a+1, b, c, d, e⟩
  | _ => none

/-- Register-transfer (`R5` repeated): with `a = b = 0`, every unit of `e` is moved
into `c`. -/
theorem r5drain : ∀ e c d, (⟨0, 0, c, d, e⟩ : Q) [fm]⊢* ⟨0, 0, c+e, d, 0⟩ := by
  intro e; induction e with
  | zero => intro c d; rw [show c+0 = c from by ring]; finish
  | succ e ih =>
    intro c d
    step fm
    apply stepStar_trans (ih (c+1) d)
    rw [show (c+1)+e = c+(e+1) from by ring]; finish

/-- The `R5` drain as `⊢⁺` (it always takes at least one step when `e ≥ 1`). -/
theorem r5drainP : ∀ e c d, (⟨0, 0, c, d, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, c+e+1, d, 0⟩ := by
  intro e c d
  step fm
  apply stepStar_trans (r5drain e (c+1) d)
  rw [show (c+1)+e = c+e+1 from by ring]; finish

/-- Size-climb super-round (`R3,R1,R1` repeated): with `b = 0` and `a ≥ 1`, every
round removes two units of `c` and adds one to `a`, incrementing `e`. -/
theorem climb : ∀ p a c d E, (⟨a+1, 0, c+2*p, d, E⟩ : Q) [fm]⊢* ⟨a+1+p, 0, c, d, E+p⟩ := by
  intro p; induction p with
  | zero =>
    intro a c d E
    rw [show c+2*0 = c from by ring, show a+1+0 = a+1 from by ring, show E+0 = E from by ring]
    finish
  | succ p ih =>
    intro a c d E
    rw [show c+2*(p+1) = (c+2*p)+1+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (a+1) c d (E+1))
    rw [show a+1+1+p = a+1+(p+1) from by ring, show (E+1)+p = E+(p+1) from by ring]; finish

/-- Odd tail of the climb (`R3,R1,R2`): the last unit of `c` is consumed, moving one
unit of `d` back and finishing at `(a,0,0,D,E+1)`. -/
theorem oddTail : ∀ a D E, (⟨a+1, 0, 1, D+1, E⟩ : Q) [fm]⊢* ⟨a, 0, 0, D, E+1⟩ := by
  intro a D E; step fm; step fm; step fm; finish

/-- Phase B: from `(1,0,2f+1,D+1,0)` the climb reaches `(f,0,0,D,f+1)`. -/
theorem phaseB : ∀ f D, (⟨1, 0, 2*f+1, D+1, 0⟩ : Q) [fm]⊢* ⟨f, 0, 0, D, f+1⟩ := by
  intro f D
  rw [show (2*f+1:ℕ) = 1+2*f from by ring]
  apply stepStar_trans (climb f 0 1 (D+1) 0)
  rw [show 0+1+f = f+1 from by ring, show 0+f = f from by ring]
  exact oddTail f D f

/-- Phases A+B: from a canonical state `(0,0,0,2H+2,2f+1)` reach `(f,0,0,2H,f+1)`. -/
theorem fullCycle : ∀ f H, (⟨0, 0, 0, 2*H+2, 2*f+1⟩ : Q) [fm]⊢⁺ ⟨f, 0, 0, 2*H, f+1⟩ := by
  intro f H
  apply stepPlus_stepStar_stepPlus (r5drainP (2*f) 0 (2*H+2))
  rw [show (0:ℕ)+2*f+1 = 2*f+1 from by ring, show 2*H+2 = (2*H+1)+1 from by ring]
  step fm
  exact phaseB f (2*H)

/-- Carry-drain super-round (`R3,R2,R2` repeated): with `b = c = 0`, every round
drains `(3,2)` from `(a,d)`, incrementing `e`. -/
theorem drainRounds : ∀ t a δ E, (⟨a+3*t, 0, 0, δ+2*t, E⟩ : Q) [fm]⊢* ⟨a, 0, 0, δ, E+t⟩ := by
  intro t; induction t with
  | zero =>
    intro a δ E
    rw [show a+3*0 = a from by ring, show δ+2*0 = δ from by ring, show E+0 = E from by ring]
    finish
  | succ t ih =>
    intro a δ E
    rw [show a+3*(t+1) = (a+3*t)+2+1 from by ring, show δ+2*(t+1) = (δ+2*t)+1+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih a δ (E+1))
    rw [show (E+1)+t = E+(t+1) from by ring]; finish

/-- Same drain, specialized to `a = 0` (avoids a `0 + …` in the leading register). -/
theorem drainRoundsZ : ∀ t δ E, (⟨3*t, 0, 0, δ+2*t, E⟩ : Q) [fm]⊢* ⟨0, 0, 0, δ, E+t⟩ := by
  intro t δ E
  have h := drainRounds t 0 δ E
  rw [show 0+3*t = 3*t from by ring] at h
  exact h

/-- Dump helper (`R3` repeated): with `c = d = 0`, all of `a` is poured into `b`. -/
theorem dumpR3 : ∀ a b E, (⟨a, b, 0, 0, E⟩ : Q) [fm]⊢* ⟨0, b+2*a, 0, 0, E+a⟩ := by
  intro a; induction a with
  | zero =>
    intro b E
    rw [show b+2*0 = b from by ring, show E+0 = E from by ring]; finish
  | succ a ih =>
    intro b E
    step fm
    apply stepStar_trans (ih (b+2) (E+1))
    rw [show (b+2)+2*a = b+2*(a+1) from by ring, show (E+1)+a = E+(a+1) from by ring]; finish

/-- Dump helper (`R4` repeated): with `a = c = 0`, all of `b` is poured into `d`. -/
theorem dumpR4 : ∀ b D E, (⟨0, b, 0, D, E⟩ : Q) [fm]⊢* ⟨0, 0, 0, D+b, E+b⟩ := by
  intro b; induction b with
  | zero =>
    intro D E
    rw [show D+0 = D from by ring, show E+0 = E from by ring]; finish
  | succ b ih =>
    intro D E
    step fm
    apply stepStar_trans (ih (D+1) (E+1))
    rw [show (D+1)+b = D+(b+1) from by ring, show (E+1)+b = E+(b+1) from by ring]; finish

/-- Drain terminal with `d` empty: `(a,0,0,0,E) ⊢* (0,0,0,2a,E+3a)`. -/
theorem termDump : ∀ a E, (⟨a, 0, 0, 0, E⟩ : Q) [fm]⊢* ⟨0, 0, 0, 2*a, E+3*a⟩ := by
  intro a E
  apply stepStar_trans (dumpR3 a 0 E)
  rw [show (0:ℕ)+2*a = 2*a from by ring]
  apply stepStar_trans (dumpR4 (2*a) 0 (E+a))
  rw [show (0:ℕ)+2*a = 2*a from by ring, show (E+a)+2*a = E+3*a from by ring]; finish

/-- Combined scenario-I drain: `(a+3H,0,0,2H,E) ⊢* (0,0,0,2a,E+H+3a)`. -/
theorem drainI : ∀ H a E, (⟨a+3*H, 0, 0, 2*H, E⟩ : Q) [fm]⊢* ⟨0, 0, 0, 2*a, E+H+3*a⟩ := by
  intro H a E
  rw [show (2*H:ℕ) = 0+2*H from by ring]
  apply stepStar_trans (drainRounds H a 0 E)
  exact termDump a (E+H)

/-- Odometer tail for `f ≡ 1 (mod 3)`: `(1,0,0,δ,E) ⊢* (0,0,0,δ+2,E+3)`. -/
theorem term1 : ∀ δ E, (⟨1, 0, 0, δ, E⟩ : Q) [fm]⊢* ⟨0, 0, 0, δ+2, E+3⟩ := by
  intro δ E
  step fm
  apply stepStar_trans (dumpR4 2 δ (E+1))
  rw [show (E+1)+2 = E+3 from by ring]; finish

/-- Odometer tail for `f ≡ 2 (mod 3)`: `(2,0,0,δ+1,E) ⊢* (0,0,0,δ+1,E+2)`. -/
theorem term2 : ∀ δ E, (⟨2, 0, 0, δ+1, E⟩ : Q) [fm]⊢* ⟨0, 0, 0, δ+1, E+2⟩ := by
  intro δ E; step fm; step fm; step fm; finish

/-- Macro-step for `M ≥ 2` (scenario I): `(0,0,0,2H+2,2m+6H+3) ⊢⁺ (0,0,0,2m+2,4m+4H+5)`. -/
theorem macroI : ∀ H m,
    (⟨0, 0, 0, 2*H+2, 2*m+6*H+3⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 2*m+2, 4*m+4*H+5⟩ := by
  intro H m
  rw [show (2*m+6*H+3:ℕ) = 2*(m+1+3*H)+1 from by ring]
  apply stepPlus_stepStar_stepPlus (fullCycle (m+1+3*H) H)
  apply stepStar_trans (drainI H (m+1) ((m+1+3*H)+1))
  rw [show 2*(m+1) = 2*m+2 from by ring,
      show ((m+1+3*H)+1)+H+3*(m+1) = 4*m+4*H+5 from by ring]; finish

/-- Macro-step for `M < 0`, `f ≡ 0 (mod 3)`: `(0,0,0,2s+2n+4,6s+1) ⊢⁺ (0,0,0,2n+2,4s+1)`. -/
theorem macroII0 : ∀ s n,
    (⟨0, 0, 0, 2*s+2*n+4, 6*s+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 2*n+2, 4*s+1⟩ := by
  intro s n
  rw [show (6*s+1:ℕ) = 2*(3*s)+1 from by ring, show (2*s+2*n+4:ℕ) = 2*(s+1+n)+2 from by ring]
  apply stepPlus_stepStar_stepPlus (fullCycle (3*s) (s+1+n))
  rw [show 2*(s+1+n) = 2*(n+1)+2*s from by ring]
  apply stepStar_trans (drainRoundsZ s (2*(n+1)) (3*s+1))
  rw [show 2*(n+1) = 2*n+2 from by ring, show (3*s+1)+s = 4*s+1 from by ring]; finish

/-- Macro-step for `M < 0`, `f ≡ 1 (mod 3)`: `(0,0,0,2s+2n+4,6s+3) ⊢⁺ (0,0,0,2n+4,4s+5)`. -/
theorem macroII1 : ∀ s n,
    (⟨0, 0, 0, 2*s+2*n+4, 6*s+3⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 2*n+4, 4*s+5⟩ := by
  intro s n
  rw [show (6*s+3:ℕ) = 2*(1+3*s)+1 from by ring, show (2*s+2*n+4:ℕ) = 2*(s+1+n)+2 from by ring]
  apply stepPlus_stepStar_stepPlus (fullCycle (1+3*s) (s+1+n))
  rw [show 2*(s+1+n) = 2*(n+1)+2*s from by ring]
  apply stepStar_trans (drainRounds s 1 (2*(n+1)) ((1+3*s)+1))
  apply stepStar_trans (term1 (2*(n+1)) (((1+3*s)+1)+s))
  rw [show 2*(n+1)+2 = 2*n+4 from by ring, show (((1+3*s)+1)+s)+3 = 4*s+5 from by ring]; finish

/-- Macro-step for `M < 0`, `f ≡ 2 (mod 3)`: `(0,0,0,2s+2n+4,6s+5) ⊢⁺ (0,0,0,2n+2,4s+5)`. -/
theorem macroII2 : ∀ s n,
    (⟨0, 0, 0, 2*s+2*n+4, 6*s+5⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 2*n+2, 4*s+5⟩ := by
  intro s n
  rw [show (6*s+5:ℕ) = 2*(2+3*s)+1 from by ring, show (2*s+2*n+4:ℕ) = 2*(s+1+n)+2 from by ring]
  apply stepPlus_stepStar_stepPlus (fullCycle (2+3*s) (s+1+n))
  rw [show 2*(s+1+n) = 2*(n+1)+2*s from by ring]
  apply stepStar_trans (drainRounds s 2 (2*(n+1)) ((2+3*s)+1))
  rw [show 2*(n+1) = (2*n+1)+1 from by ring]
  apply stepStar_trans (term2 (2*n+1) (((2+3*s)+1)+s))
  rw [show (2*n+1)+1 = 2*n+2 from by ring, show (((2+3*s)+1)+s)+2 = 4*s+5 from by ring]; finish

/-- Regime-II macro for `(j+k) ≡ 0 (mod 3)`, in the `(v, z)` coordinates. -/
theorem tII0 : ∀ v z, (⟨0, 0, 0, 4*(v+1+z), 12*v+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 4*z+2, 8*v+1⟩ := by
  intro v z
  have h := macroII0 (2*v) (2*z)
  rw [show 2*(2*v)+2*(2*z)+4 = 4*(v+1+z) from by ring, show 6*(2*v)+1 = 12*v+1 from by ring,
      show 2*(2*z)+2 = 4*z+2 from by ring, show 4*(2*v)+1 = 8*v+1 from by ring] at h
  exact h

/-- Regime-II macro for `(j+k) ≡ 1 (mod 3)`, in the `(v, z)` coordinates. -/
theorem tII1 : ∀ v z, (⟨0, 0, 0, 4*(v+1+z), 12*v+5⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 4*z+2, 8*v+5⟩ := by
  intro v z
  have h := macroII2 (2*v) (2*z)
  rw [show 2*(2*v)+2*(2*z)+4 = 4*(v+1+z) from by ring, show 6*(2*v)+5 = 12*v+5 from by ring,
      show 2*(2*z)+2 = 4*z+2 from by ring, show 4*(2*v)+5 = 8*v+5 from by ring] at h
  exact h

/-- Regime-II macro for `(j+k) ≡ 2 (mod 3)`, in the `(v, z)` coordinates. -/
theorem tII2 : ∀ v z, (⟨0, 0, 0, 4*(v+2+z), 12*v+9⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 4*(z+1)+2, 8*v+9⟩ := by
  intro v z
  have h := macroII1 (2*v+1) (2*z+1)
  rw [show 2*(2*v+1)+2*(2*z+1)+4 = 4*(v+2+z) from by ring,
      show 6*(2*v+1)+3 = 12*v+9 from by ring, show 2*(2*z+1)+4 = 4*(z+1)+2 from by ring,
      show 4*(2*v+1)+5 = 8*v+9 from by ring] at h
  exact h

/-!
### The two-family invariant

Write a canonical state as `(0,0,0,2h,2h+2t+1)`; the quantity `t` (i.e. `(e-d-1)/2`)
increases by exactly `1` at every macro-step, and the machine halts iff `2h = t+3`.
Splitting on the parity of `t` gives the two families

* `A j k = (0,0,0,4j+2, 4j+4k+5)`  (`t = 2k+1` odd), with invariant `3j ≤ k`;
* `B j k = (0,0,0,4j,   4j+4k+1)`  (`t = 2k` even),  with invariant `k+2 ≤ 3j ≤ 3k`,

and these two invariants are preserved by the macros. On family `A` the halting
condition `2h = t+3` reads `4j+2 = 2k+4`, which `3j ≤ k` excludes; on family `B` it
reads `4j = 2k+3`, impossible by parity. Hence the machine never halts.
-/

/-- Family `A` step: `3j ≤ k` (written `k = 3j+p`) forces the `M ≥ 2` macro, and the
image lies in family `B`. -/
theorem stepA : ∀ j p, (⟨0, 0, 0, 4*j+2, 4*j+4*(3*j+p)+5⟩ : Q) [fm]⊢⁺
    ⟨0, 0, 0, 4*(j+p+1), 4*(j+p+1)+4*(3*j+p+1)+1⟩ := by
  intro j p
  have h := macroI (2*j) (2*j+2*p+1)
  rw [show 2*(2*j)+2 = 4*j+2 from by ring,
      show 2*(2*j+2*p+1)+6*(2*j)+3 = 4*j+4*(3*j+p)+5 from by ring,
      show 2*(2*j+2*p+1)+2 = 4*(j+p+1) from by ring,
      show 4*(2*j+2*p+1)+4*(2*j)+5 = 4*(j+p+1)+4*(3*j+p+1)+1 from by ring] at h
  exact h

/-- Family `B` step, `M ≥ 2` branch (`2j ≤ k+1`, written `j = p+1+i`, `k = 3p+2i+1`). -/
theorem stepBI : ∀ p i, (⟨0, 0, 0, 4*(p+1+i), 4*(p+1+i)+4*(3*p+2*i+1)+1⟩ : Q) [fm]⊢⁺
    ⟨0, 0, 0, 4*p+2, 4*p+4*(3*p+2*i+1)+5⟩ := by
  intro p i
  have h := macroI (2*p+2*i+1) (2*p)
  rw [show 2*(2*p+2*i+1)+2 = 4*(p+1+i) from by ring,
      show 2*(2*p)+6*(2*p+2*i+1)+3 = 4*(p+1+i)+4*(3*p+2*i+1)+1 from by ring,
      show 2*(2*p)+2 = 4*p+2 from by ring,
      show 4*(2*p)+4*(2*p+2*i+1)+5 = 4*p+4*(3*p+2*i+1)+5 from by ring] at h
  exact h

/-- Family `B` step, `M < 0` branch with `j+k ≡ 0 (mod 3)`. -/
theorem stepBII0 : ∀ v z k, k+z+1 = 2*v →
    (⟨0, 0, 0, 4*(v+1+z), 4*(v+1+z)+4*k+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 4*z+2, 4*z+4*k+5⟩ := by
  intro v z k h
  rw [show 4*(v+1+z)+4*k+1 = 12*v+1 from by omega, show 4*z+4*k+5 = 8*v+1 from by omega]
  exact tII0 v z

/-- Family `B` step, `M < 0` branch with `j+k ≡ 1 (mod 3)`. -/
theorem stepBII1 : ∀ v z k, k+z+1 = 2*v+1 →
    (⟨0, 0, 0, 4*(v+1+z), 4*(v+1+z)+4*k+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 4*z+2, 4*z+4*k+5⟩ := by
  intro v z k h
  rw [show 4*(v+1+z)+4*k+1 = 12*v+5 from by omega, show 4*z+4*k+5 = 8*v+5 from by omega]
  exact tII1 v z

/-- Family `B` step, `M < 0` branch with `j+k ≡ 2 (mod 3)`. -/
theorem stepBII2 : ∀ v z k, k+z = 2*v →
    (⟨0, 0, 0, 4*(v+2+z), 4*(v+2+z)+4*k+1⟩ : Q) [fm]⊢⁺
      ⟨0, 0, 0, 4*(z+1)+2, 4*(z+1)+4*k+5⟩ := by
  intro v z k h
  rw [show 4*(v+2+z)+4*k+1 = 12*v+9 from by omega,
      show 4*(z+1)+4*k+5 = 8*v+9 from by omega]
  exact tII2 v z

/-- The invariant: the orbit stays in family `A` (with `3j ≤ k`) or family `B`
(with `k+2 ≤ 3j` and `j ≤ k`). -/
def Inv : Q → Prop := fun q ↦
  (∃ j k, 3*j ≤ k ∧ q = (⟨0, 0, 0, 4*j+2, 4*j+4*k+5⟩ : Q)) ∨
  (∃ j k, k+2 ≤ 3*j ∧ j ≤ k ∧ q = (⟨0, 0, 0, 4*j, 4*j+4*k+1⟩ : Q))

/-- `Inv` is preserved: every state satisfying it makes a `⊢⁺` move to another one. -/
theorem invStep : ∀ q, Inv q → ∃ q', Inv q' ∧ q [fm]⊢⁺ q' := by
  rintro q (⟨j, k, hjk, rfl⟩ | ⟨j, k, h1, h2, rfl⟩)
  · obtain ⟨p, rfl⟩ : ∃ p, k = 3*j+p := ⟨k-3*j, by omega⟩
    exact ⟨_, Or.inr ⟨j+p+1, 3*j+p+1, by omega, by omega, rfl⟩, stepA j p⟩
  · by_cases hI : 2*j ≤ k+1
    · obtain ⟨p, i, rfl, rfl⟩ : ∃ p i, j = p+1+i ∧ k = 3*p+2*i+1 :=
        ⟨k+1-2*j, 3*j-k-2, by omega, by omega⟩
      exact ⟨_, Or.inl ⟨p, 3*p+2*i+1, by omega, rfl⟩, stepBI p i⟩
    · obtain ⟨v, w, hw, hvw⟩ : ∃ v w, w < 3 ∧ j+k = 3*v+w :=
        ⟨(j+k)/3, (j+k)%3, Nat.mod_lt _ (by omega), by omega⟩
      rcases w with _ | _ | _ | w
      · obtain ⟨z, rfl⟩ : ∃ z, j = v+1+z := ⟨j-v-1, by omega⟩
        exact ⟨_, Or.inl ⟨z, k, by omega, rfl⟩, stepBII0 v z k (by omega)⟩
      · obtain ⟨z, rfl⟩ : ∃ z, j = v+1+z := ⟨j-v-1, by omega⟩
        exact ⟨_, Or.inl ⟨z, k, by omega, rfl⟩, stepBII1 v z k (by omega)⟩
      · obtain ⟨z, rfl⟩ : ∃ z, j = v+2+z := ⟨j-v-2, by omega⟩
        exact ⟨_, Or.inl ⟨z+1, k, by omega, rfl⟩, stepBII2 v z k (by omega)⟩
      · omega

/-- Opening: `c₀` reaches the first canonical state of family `A`, `A 0 0 = (0,0,0,2,5)`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 0, 2, 5⟩ : Q) := by
  execute fm 16

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts bootstrap
  exact progress_nonhalt (fm := fm) Inv invStep (Or.inl ⟨0, 0, by omega, rfl⟩)

end Sz23_694_unofficial_216
