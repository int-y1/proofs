import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #472: [7/15, 1/42, 99/7, 22/3, 5/11, 7/2]

Vector representation:
```
 0 -1 -1  1  0
-1 -1  0 -1  0
 0  2  0 -1  1
 1 -1  0  0  1
 0  0  1  0 -1
-1  0  0  1  0
```

This Fractran program does NOT halt (formerly listed as a Cryptid; now proven).
It is the `a↔d` register relabel of #216; the non-halting proof is the port of #216's
(see that file's docstring for the full argument).

## Orbit structure

This machine is the register-relabelling `a ↔ d` of the Cryptid #216 (its transition
function satisfies `fm₄₇₂ = σ ∘ fm₂₁₆ ∘ σ` with `σ` the swap of registers `a` and
`d`, keeping the same rule priority order). Consequently the orbit runs through a
single canonical family `(a, 0, 0, 0, e)` in which register `a` is always even
(`a ≥ 2`) and register `e` is always odd, with `e - a` growing. Register `e` is the
exponentially growing "size" and `a` performs a Collatz-like odometer walk. Writing
`a = 2h`, `e = 2f+1` and the counter `M = e - 3a + 5`, every canonical state maps to
the next by a clean macro-step whose branch depends on the sign of `M` and, when
`M < 0`, on `f mod 3`:

* `M ≥ 2` (write `a = 2H+2`, `e = 2m+6H+3`, `m ≥ 0`):
  `(2H+2,0,0,0, 2m+6H+3) ⊢⁺ (2m+2,0,0,0, 4m+4H+5)`
* `M < 0`, `f ≡ 0 (mod 3)`: `(2s+2n+4,0,0,0, 6s+1) ⊢⁺ (2n+2,0,0,0, 4s+1)`
* `M < 0`, `f ≡ 1 (mod 3)`: `(2s+2n+4,0,0,0, 6s+3) ⊢⁺ (2n+4,0,0,0, 4s+5)`
* `M < 0`, `f ≡ 2 (mod 3)`: `(2s+2n+4,0,0,0, 6s+5) ⊢⁺ (2n+2,0,0,0, 4s+5)`

The machine HALTS iff it ever reaches a canonical state with `a = 0`: then the
kick-off rule `R6` (which needs `a ≥ 1`) cannot fire and the drain phase gets stuck
at the dead state `(0,0,c,0,0)`. Exactly this happens iff the counter `M` hits `0`.

## Why it is a Cryptid

The machine has no nontrivial linear invariant, so a pure-invariant argument is
impossible. Whether the counter `M` ever equals `0` is governed by the base-`≈2`
digit sequence of an exponentially growing orbit — a Collatz-like statement with no
elementary invariant and no modular obstruction (`M` is even but visits every even
residue class). Empirically the orbit drifts away from `M = 0`: simulating `2·10⁶`
canonical macro-steps (register `e` past `2⁴⁰`), `M` never hits `0` (its minimum
absolute value stays at `2`), `a` never drops below `2`, and every canonical state
falls into one of the four covered branches. The program therefore most likely does
NOT halt, but a rigorous non-halting proof would require controlling the digit
distribution of the orbit, which is intractable, so it is treated as a Cryptid.

## What is proven (essentially complete high-level rules)

The four macro-steps `macroI, macroII0, macroII1, macroII2` below cover EVERY
reachable canonical state (all values of the counter `M ≠ 0`, split by sign and by
`f mod 3`), so they simulate the machine canonical-to-canonical for arbitrarily
long; the only thing left unproven is that the counter `M` never hits `0` (equiv.
`a` stays positive). Each macro lands on the next canonical state with `a' ≥ 2`
manifest in its parameterization.

* `bootstrap` : `c₀ ⊢* (2,0,0,0,3)`, the first canonical state (covered by `macroI`).
* `macroI` / `macroII0` / `macroII1` / `macroII2` : the complete transition table.

The macros are assembled from the reusable phase lemmas `r5drainP` (the `R5`
register-transfer that empties `e` into `c`), `climb` (the `R3,R1,R1` super-round),
`oddTail` (the odd-`c` finish), `drainRounds` (the `R3,R2,R2` super-round), `termDump`
(the dump when the counter register is empty) and `term1`/`term2` (the odometer
tails).

Author: Claude
Tokens used: 110111
-/

namespace Sz23_694_unofficial_472

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a+1, b+1, c, d+1, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+2, c, d, e+1⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+1, b, c, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | _ => none

/-- Register-transfer (`R5` repeated): with `b = d = 0`, every unit of `e` is moved
into `c`. -/
theorem r5drain : ∀ e c d, (⟨ d, 0, c,0, e⟩ : Q) [fm]⊢* ⟨ d, 0, c+e,0, 0⟩ := by
  intro e; induction e with
  | zero => intro c d; rw [show c+0 = c from by ring]; finish
  | succ e ih =>
    intro c d
    step fm
    apply stepStar_trans (ih (c+1) d)
    rw [show (c+1)+e = c+(e+1) from by ring]; finish

/-- The `R5` drain as `⊢⁺` (it always takes at least one step when `e ≥ 1`). -/
theorem r5drainP : ∀ e c d, (⟨ d, 0, c,0, e+1⟩ : Q) [fm]⊢⁺ ⟨ d, 0, c+e+1,0, 0⟩ := by
  intro e c d
  step fm
  apply stepStar_trans (r5drain e (c+1) d)
  rw [show (c+1)+e = c+e+1 from by ring]; finish

/-- Size-climb super-round (`R3,R1,R1` repeated): with `b = 0` and `d ≥ 1`, every
round removes two units of `c` and adds one to `d`, incrementing `e`. -/
theorem climb : ∀ p a c d E, (⟨ d, 0, c+2*p,a+1, E⟩ : Q) [fm]⊢* ⟨ d, 0, c,a+1+p, E+p⟩ := by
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
unit of `a` back and finishing at `(D,0,0,a,E+1)`. -/
theorem oddTail : ∀ a D E, (⟨ D+1, 0, 1,a+1, E⟩ : Q) [fm]⊢* ⟨ D, 0, 0,a, E+1⟩ := by
  intro a D E; step fm; step fm; step fm; finish

/-- Phase B: from `(D+1,0,2f+1,1,0)` the climb reaches `(D,0,0,f,f+1)`. -/
theorem phaseB : ∀ f D, (⟨ D+1, 0, 2*f+1,1, 0⟩ : Q) [fm]⊢* ⟨ D, 0, 0,f, f+1⟩ := by
  intro f D
  rw [show (2*f+1:ℕ) = 1+2*f from by ring]
  apply stepStar_trans (climb f 0 1 (D+1) 0)
  rw [show 0+1+f = f+1 from by ring, show 0+f = f from by ring]
  exact oddTail f D f

/-- Phases A+B: from a canonical state `(2H+2,0,0,0,2f+1)` reach `(2H,0,0,f,f+1)`. -/
theorem fullCycle : ∀ f H, (⟨ 2*H+2, 0, 0,0, 2*f+1⟩ : Q) [fm]⊢⁺ ⟨ 2*H, 0, 0,f, f+1⟩ := by
  intro f H
  apply stepPlus_stepStar_stepPlus (r5drainP (2*f) 0 (2*H+2))
  rw [show (0:ℕ)+2*f+1 = 2*f+1 from by ring, show 2*H+2 = (2*H+1)+1 from by ring]
  step fm
  exact phaseB f (2*H)

/-- Carry-drain super-round (`R3,R2,R2` repeated): with `b = c = 0`, every round
drains `(3,2)` from `(d,a)`, incrementing `e`. -/
theorem drainRounds : ∀ t a δ E, (⟨ δ+2*t, 0, 0,a+3*t, E⟩ : Q) [fm]⊢* ⟨ δ, 0, 0,a, E+t⟩ := by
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

/-- Same drain, specialized to `d = 0` (avoids a `0 + …` in the drained register). -/
theorem drainRoundsZ : ∀ t δ E, (⟨ δ+2*t, 0, 0,3*t, E⟩ : Q) [fm]⊢* ⟨ δ, 0, 0,0, E+t⟩ := by
  intro t δ E
  have h := drainRounds t 0 δ E
  rw [show 0+3*t = 3*t from by ring] at h
  exact h

/-- Dump helper (`R3` repeated): with `a = c = 0`, all of `d` is poured into `b`. -/
theorem dumpR3 : ∀ a b E, (⟨ 0, b, 0,a, E⟩ : Q) [fm]⊢* ⟨ 0, b+2*a, 0,0, E+a⟩ := by
  intro a; induction a with
  | zero =>
    intro b E
    rw [show b+2*0 = b from by ring, show E+0 = E from by ring]; finish
  | succ a ih =>
    intro b E
    step fm
    apply stepStar_trans (ih (b+2) (E+1))
    rw [show (b+2)+2*a = b+2*(a+1) from by ring, show (E+1)+a = E+(a+1) from by ring]; finish

/-- Dump helper (`R4` repeated): with `c = d = 0`, all of `b` is poured into `a`. -/
theorem dumpR4 : ∀ b D E, (⟨ D, b, 0,0, E⟩ : Q) [fm]⊢* ⟨ D+b, 0, 0,0, E+b⟩ := by
  intro b; induction b with
  | zero =>
    intro D E
    rw [show D+0 = D from by ring, show E+0 = E from by ring]; finish
  | succ b ih =>
    intro D E
    step fm
    apply stepStar_trans (ih (D+1) (E+1))
    rw [show (D+1)+b = D+(b+1) from by ring, show (E+1)+b = E+(b+1) from by ring]; finish

/-- Drain terminal with `a` empty: `(0,0,0,a,E) ⊢* (2a,0,0,0,E+3a)`. -/
theorem termDump : ∀ a E, (⟨ 0, 0, 0,a, E⟩ : Q) [fm]⊢* ⟨ 2*a, 0, 0,0, E+3*a⟩ := by
  intro a E
  apply stepStar_trans (dumpR3 a 0 E)
  rw [show (0:ℕ)+2*a = 2*a from by ring]
  apply stepStar_trans (dumpR4 (2*a) 0 (E+a))
  rw [show (0:ℕ)+2*a = 2*a from by ring, show (E+a)+2*a = E+3*a from by ring]; finish

/-- Combined scenario-I drain: `(2H,0,0,a+3H,E) ⊢* (2a,0,0,0,E+H+3a)`. -/
theorem drainI : ∀ H a E, (⟨ 2*H, 0, 0,a+3*H, E⟩ : Q) [fm]⊢* ⟨ 2*a, 0, 0,0, E+H+3*a⟩ := by
  intro H a E
  rw [show (2*H:ℕ) = 0+2*H from by ring]
  apply stepStar_trans (drainRounds H a 0 E)
  exact termDump a (E+H)

/-- Odometer tail for `f ≡ 1 (mod 3)`: `(δ,0,0,1,E) ⊢* (δ+2,0,0,0,E+3)`. -/
theorem term1 : ∀ δ E, (⟨ δ, 0, 0,1, E⟩ : Q) [fm]⊢* ⟨ δ+2, 0, 0,0, E+3⟩ := by
  intro δ E
  step fm
  apply stepStar_trans (dumpR4 2 δ (E+1))
  rw [show (E+1)+2 = E+3 from by ring]; finish

/-- Odometer tail for `f ≡ 2 (mod 3)`: `(δ+1,0,0,2,E) ⊢* (δ+1,0,0,0,E+2)`. -/
theorem term2 : ∀ δ E, (⟨ δ+1, 0, 0,2, E⟩ : Q) [fm]⊢* ⟨ δ+1, 0, 0,0, E+2⟩ := by
  intro δ E; step fm; step fm; step fm; finish

/-- Macro-step for `M ≥ 2` (scenario I): `(2H+2,0,0,0,2m+6H+3) ⊢⁺ (2m+2,0,0,0,4m+4H+5)`. -/
theorem macroI : ∀ H m,
    (⟨ 2*H+2, 0, 0,0, 2*m+6*H+3⟩ : Q) [fm]⊢⁺ ⟨ 2*m+2, 0, 0,0, 4*m+4*H+5⟩ := by
  intro H m
  rw [show (2*m+6*H+3:ℕ) = 2*(m+1+3*H)+1 from by ring]
  apply stepPlus_stepStar_stepPlus (fullCycle (m+1+3*H) H)
  apply stepStar_trans (drainI H (m+1) ((m+1+3*H)+1))
  rw [show 2*(m+1) = 2*m+2 from by ring,
      show ((m+1+3*H)+1)+H+3*(m+1) = 4*m+4*H+5 from by ring]; finish

/-- Macro-step for `M < 0`, `f ≡ 0 (mod 3)`: `(2s+2n+4,0,0,0,6s+1) ⊢⁺ (2n+2,0,0,0,4s+1)`. -/
theorem macroII0 : ∀ s n,
    (⟨ 2*s+2*n+4, 0, 0,0, 6*s+1⟩ : Q) [fm]⊢⁺ ⟨ 2*n+2, 0, 0,0, 4*s+1⟩ := by
  intro s n
  rw [show (6*s+1:ℕ) = 2*(3*s)+1 from by ring, show (2*s+2*n+4:ℕ) = 2*(s+1+n)+2 from by ring]
  apply stepPlus_stepStar_stepPlus (fullCycle (3*s) (s+1+n))
  rw [show 2*(s+1+n) = 2*(n+1)+2*s from by ring]
  apply stepStar_trans (drainRoundsZ s (2*(n+1)) (3*s+1))
  rw [show 2*(n+1) = 2*n+2 from by ring, show (3*s+1)+s = 4*s+1 from by ring]; finish

/-- Macro-step for `M < 0`, `f ≡ 1 (mod 3)`: `(2s+2n+4,0,0,0,6s+3) ⊢⁺ (2n+4,0,0,0,4s+5)`. -/
theorem macroII1 : ∀ s n,
    (⟨ 2*s+2*n+4, 0, 0,0, 6*s+3⟩ : Q) [fm]⊢⁺ ⟨ 2*n+4, 0, 0,0, 4*s+5⟩ := by
  intro s n
  rw [show (6*s+3:ℕ) = 2*(1+3*s)+1 from by ring, show (2*s+2*n+4:ℕ) = 2*(s+1+n)+2 from by ring]
  apply stepPlus_stepStar_stepPlus (fullCycle (1+3*s) (s+1+n))
  rw [show 2*(s+1+n) = 2*(n+1)+2*s from by ring]
  apply stepStar_trans (drainRounds s 1 (2*(n+1)) ((1+3*s)+1))
  apply stepStar_trans (term1 (2*(n+1)) (((1+3*s)+1)+s))
  rw [show 2*(n+1)+2 = 2*n+4 from by ring, show (((1+3*s)+1)+s)+3 = 4*s+5 from by ring]; finish

/-- Macro-step for `M < 0`, `f ≡ 2 (mod 3)`: `(2s+2n+4,0,0,0,6s+5) ⊢⁺ (2n+2,0,0,0,4s+5)`. -/
theorem macroII2 : ∀ s n,
    (⟨ 2*s+2*n+4, 0, 0,0, 6*s+5⟩ : Q) [fm]⊢⁺ ⟨ 2*n+2, 0, 0,0, 4*s+5⟩ := by
  intro s n
  rw [show (6*s+5:ℕ) = 2*(2+3*s)+1 from by ring, show (2*s+2*n+4:ℕ) = 2*(s+1+n)+2 from by ring]
  apply stepPlus_stepStar_stepPlus (fullCycle (2+3*s) (s+1+n))
  rw [show 2*(s+1+n) = 2*(n+1)+2*s from by ring]
  apply stepStar_trans (drainRounds s 2 (2*(n+1)) ((2+3*s)+1))
  rw [show 2*(n+1) = (2*n+1)+1 from by ring]
  apply stepStar_trans (term2 (2*n+1) (((2+3*s)+1)+s))
  rw [show (2*n+1)+1 = 2*n+2 from by ring, show (((2+3*s)+1)+s)+2 = 4*s+5 from by ring]; finish

/-- Regime-II macro for `(j+k) ≡ 0 (mod 3)`, in the `(v, z)` coordinates. -/
theorem tII0 : ∀ v z, (⟨4*(v+1+z), 0, 0, 0, 12*v+1⟩ : Q) [fm]⊢⁺ ⟨4*z+2, 0, 0, 0, 8*v+1⟩ := by
  intro v z
  have h := macroII0 (2*v) (2*z)
  rw [show 2*(2*v)+2*(2*z)+4 = 4*(v+1+z) from by ring, show 6*(2*v)+1 = 12*v+1 from by ring,
      show 2*(2*z)+2 = 4*z+2 from by ring, show 4*(2*v)+1 = 8*v+1 from by ring] at h
  exact h

/-- Regime-II macro for `(j+k) ≡ 1 (mod 3)`, in the `(v, z)` coordinates. -/
theorem tII1 : ∀ v z, (⟨4*(v+1+z), 0, 0, 0, 12*v+5⟩ : Q) [fm]⊢⁺ ⟨4*z+2, 0, 0, 0, 8*v+5⟩ := by
  intro v z
  have h := macroII2 (2*v) (2*z)
  rw [show 2*(2*v)+2*(2*z)+4 = 4*(v+1+z) from by ring, show 6*(2*v)+5 = 12*v+5 from by ring,
      show 2*(2*z)+2 = 4*z+2 from by ring, show 4*(2*v)+5 = 8*v+5 from by ring] at h
  exact h

/-- Regime-II macro for `(j+k) ≡ 2 (mod 3)`, in the `(v, z)` coordinates. -/
theorem tII2 : ∀ v z, (⟨4*(v+2+z), 0, 0, 0, 12*v+9⟩ : Q) [fm]⊢⁺ ⟨4*(z+1)+2, 0, 0, 0, 8*v+9⟩ := by
  intro v z
  have h := macroII1 (2*v+1) (2*z+1)
  rw [show 2*(2*v+1)+2*(2*z+1)+4 = 4*(v+2+z) from by ring,
      show 6*(2*v+1)+3 = 12*v+9 from by ring, show 2*(2*z+1)+4 = 4*(z+1)+2 from by ring,
      show 4*(2*v+1)+5 = 8*v+9 from by ring] at h
  exact h

/-!
### The two-family invariant

Write a canonical state as `(2h,0,0,0,2h+2t+1)`; the quantity `t` (i.e. `(e-d-1)/2`)
increases by exactly `1` at every macro-step, and the machine halts iff `2h = t+3`.
Splitting on the parity of `t` gives the two families

* `A j k = (4j+2,0,0,0, 4j+4k+5)`  (`t = 2k+1` odd), with invariant `3j ≤ k`;
* `B j k = (4j,  0,0,0, 4j+4k+1)`  (`t = 2k` even),  with invariant `k+2 ≤ 3j ≤ 3k`,

and these two invariants are preserved by the macros. On family `A` the halting
condition `2h = t+3` reads `4j+2 = 2k+4`, which `3j ≤ k` excludes; on family `B` it
reads `4j = 2k+3`, impossible by parity. Hence the machine never halts.
-/

/-- Family `A` step: `3j ≤ k` (written `k = 3j+p`) forces the `M ≥ 2` macro, and the
image lies in family `B`. -/
theorem stepA : ∀ j p, (⟨4*j+2, 0, 0, 0, 4*j+4*(3*j+p)+5⟩ : Q) [fm]⊢⁺
    ⟨4*(j+p+1), 0, 0, 0, 4*(j+p+1)+4*(3*j+p+1)+1⟩ := by
  intro j p
  have h := macroI (2*j) (2*j+2*p+1)
  rw [show 2*(2*j)+2 = 4*j+2 from by ring,
      show 2*(2*j+2*p+1)+6*(2*j)+3 = 4*j+4*(3*j+p)+5 from by ring,
      show 2*(2*j+2*p+1)+2 = 4*(j+p+1) from by ring,
      show 4*(2*j+2*p+1)+4*(2*j)+5 = 4*(j+p+1)+4*(3*j+p+1)+1 from by ring] at h
  exact h

/-- Family `B` step, `M ≥ 2` branch (`2j ≤ k+1`, written `j = p+1+i`, `k = 3p+2i+1`). -/
theorem stepBI : ∀ p i, (⟨4*(p+1+i), 0, 0, 0, 4*(p+1+i)+4*(3*p+2*i+1)+1⟩ : Q) [fm]⊢⁺
    ⟨4*p+2, 0, 0, 0, 4*p+4*(3*p+2*i+1)+5⟩ := by
  intro p i
  have h := macroI (2*p+2*i+1) (2*p)
  rw [show 2*(2*p+2*i+1)+2 = 4*(p+1+i) from by ring,
      show 2*(2*p)+6*(2*p+2*i+1)+3 = 4*(p+1+i)+4*(3*p+2*i+1)+1 from by ring,
      show 2*(2*p)+2 = 4*p+2 from by ring,
      show 4*(2*p)+4*(2*p+2*i+1)+5 = 4*p+4*(3*p+2*i+1)+5 from by ring] at h
  exact h

/-- Family `B` step, `M < 0` branch with `j+k ≡ 0 (mod 3)`. -/
theorem stepBII0 : ∀ v z k, k+z+1 = 2*v →
    (⟨4*(v+1+z), 0, 0, 0, 4*(v+1+z)+4*k+1⟩ : Q) [fm]⊢⁺ ⟨4*z+2, 0, 0, 0, 4*z+4*k+5⟩ := by
  intro v z k h
  rw [show 4*(v+1+z)+4*k+1 = 12*v+1 from by omega, show 4*z+4*k+5 = 8*v+1 from by omega]
  exact tII0 v z

/-- Family `B` step, `M < 0` branch with `j+k ≡ 1 (mod 3)`. -/
theorem stepBII1 : ∀ v z k, k+z+1 = 2*v+1 →
    (⟨4*(v+1+z), 0, 0, 0, 4*(v+1+z)+4*k+1⟩ : Q) [fm]⊢⁺ ⟨4*z+2, 0, 0, 0, 4*z+4*k+5⟩ := by
  intro v z k h
  rw [show 4*(v+1+z)+4*k+1 = 12*v+5 from by omega, show 4*z+4*k+5 = 8*v+5 from by omega]
  exact tII1 v z

/-- Family `B` step, `M < 0` branch with `j+k ≡ 2 (mod 3)`. -/
theorem stepBII2 : ∀ v z k, k+z = 2*v →
    (⟨4*(v+2+z), 0, 0, 0, 4*(v+2+z)+4*k+1⟩ : Q) [fm]⊢⁺
      ⟨4*(z+1)+2, 0, 0, 0, 4*(z+1)+4*k+5⟩ := by
  intro v z k h
  rw [show 4*(v+2+z)+4*k+1 = 12*v+9 from by omega,
      show 4*(z+1)+4*k+5 = 8*v+9 from by omega]
  exact tII2 v z

/-- The invariant: the orbit stays in family `A` (with `3j ≤ k`) or family `B`
(with `k+2 ≤ 3j` and `j ≤ k`). -/
def Inv : Q → Prop := fun q ↦
  (∃ j k, 3*j ≤ k ∧ q = (⟨4*j+2, 0, 0, 0, 4*j+4*k+5⟩ : Q)) ∨
  (∃ j k, k+2 ≤ 3*j ∧ j ≤ k ∧ q = (⟨4*j, 0, 0, 0, 4*j+4*k+1⟩ : Q))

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
theorem bootstrap : c₀ [fm]⊢* (⟨2, 0, 0, 0, 5⟩ : Q) := by
  execute fm 17

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts bootstrap
  exact progress_nonhalt (fm := fm) Inv invStep (Or.inl ⟨0, 0, by omega, rfl⟩)

end Sz23_694_unofficial_472
