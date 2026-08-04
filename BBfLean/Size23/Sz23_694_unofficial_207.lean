import BBfLean.FM
import BBfLean.Cryptid
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #207: [2/15, 1/12, 441/2, 11/3, 5/7, 2/11]

Vector representation:
```
 1 -1 -1  0  0
-2 -1  0  0  0
-1  2  0  2  0
 0 -1  0  0  1
 0  0  1 -1  0
 1  0  0  0 -1
```

This Fractran program may be a Cryptid. It most likely does NOT halt.

## Orbit structure

The orbit runs through a single canonical family `(0, 0, c, 0, e)` carrying an
exponentially growing "size" register `c` (register `3`) and a slowly-growing
"carry"/counter register `e` (register `5`). Every reachable canonical state has
`c` even and `c ≥ 2`, and maps to the next canonical state by a clean macro-step
whose branch depends only on `c mod 10` (equivalently on `(c/2+1) mod 5`). Writing
`c = 10j+s`:

* `c = 10j+2`  : `(0,0,10j+2, 0,e) ⊢⁺ (0,0,12j+6, 0,e+3)`  (`e += 3`)
* `c = 10j+4`  : `(0,0,10j+4, 0,e) ⊢⁺ (0,0,12j+6, 0,e+0)`  (`e += 0`)
* `c = 10j+6`  : `(0,0,10j+6, 0,e) ⊢⁺ (0,0,12j+10,0,e+2)`  (`e += 2`)
* `c = 10j+8`  : `(0,0,10j+8, 0,e) ⊢⁺ (0,0,12j+10,0,e-1)`  (`e -= 1`)
* `c = 10j+10` : `(0,0,10j+10,0,e) ⊢⁺ (0,0,12j+14,0,e+1)`  (`e += 1`)

So `c` is transformed by a "multiply-by-6/5" odometer and grows by a factor of
about `6/5` at every macro-step, while the carry `e` accumulates the increments
`+3 / 0 / +2 / -1 / +1` selected by `c mod 10`. The machine HALTS iff it ever
reaches a canonical state with `e = 0`, because then the kick-off rule `R6` (which
needs `e ≥ 1`) cannot fire and the orbit gets stuck at `(0,0,c,0,0)`.

## Why it is a Cryptid

The machine has NO nontrivial linear invariant (the only vector orthogonal to all
six step-vectors is zero), so a pure-invariant argument is impossible. Because `c`
grows by a factor `6/5` at every step, `c → ∞` and the orbit almost certainly never
halts; the only halting route is for the carry `e` to hit `0` on a `c ≡ 8 (mod 10)`
step (the sole step that decreases `e`). Which residue class the current `c` falls
into is governed by the base-`10` digits produced by a `6/5`-map orbit —
number-theoretically as unpredictable as a Collatz orbit, with no elementary
invariant. Empirically the increments (`+3, 0, +2, -1, +1`) give `e` a positive average
drift; simulating `2·10^7` steps (during which `c` grows past `1.2·10^6`) the carry
`e` climbs steadily from `2` to about `58` and never returns to `0`. The program
therefore most likely does NOT halt, but a rigorous non-halting proof would require
controlling the residue distribution of a `6/5`-map orbit, which is intractable, so
it is treated as a Cryptid.

## What is proven (essentially complete high-level rules)

The macro-steps below are dispatched by `c mod 10` (the reachable `c` are always
even, so these five even residues cover EVERY reachable canonical state). Together
they simulate the machine canonical-to-canonical for arbitrarily long; the only
thing left unproven is that the carry `e` stays positive on `c ≡ 8 (mod 10)` steps
forever.

* `bootstrap` : `c₀ ⊢* (0,0,2,0,2)`, the first canonical state (covered by `macro_s2`).
* `macro_s2 … macro_s0` : the canonical → next-canonical macro-steps for
  `c ≡ 2,4,6,8,0 (mod 10)` respectively — the complete transition table, each
  written so the input carry is `e = f + 1 ≥ 1`.

The macro-steps are assembled from the reusable phase lemmas `grind` (the `R3,R1,R1`
super-round removing two units of `c` per round while building `a` and `d`),
`bdrain` (the `R3,R2,R2` super-round draining five units of the carry `a` per round),
and `drain5` (the `R5` register-transfer draining `d` back into `c`).

Author: Claude Opus 4.8
Tokens used: 119308
-/

namespace Sz23_694_unofficial_207

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+1, b, c, d, e⟩
  | ⟨a+2, b+1, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+2, c, d+2, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a+1, b, c, d, e⟩
  | _ => none

/-- Register-transfer drain (`R5` repeated): with `a = b = 0`, every unit of `d` is
moved into `c`. -/
theorem drain5 : ∀ d c f, (⟨0, 0, c, d, f⟩ : Q) [fm]⊢* ⟨0, 0, c+d, 0, f⟩ := by
  intro d; induction d with
  | zero => intro c f; rw [show c+0 = c from by ring]; finish
  | succ d ih =>
    intro c f
    step fm
    apply stepStar_trans (ih (c+1) f)
    rw [show (c+1)+d = c+(d+1) from by ring]; finish

/-- Size-drain super-round (`R3,R1,R1` repeated): with `b = 0`, every round removes
two units of `c`, adds one to `a` and two to `d`. -/
theorem grind : ∀ p a c d f, (⟨a+1, 0, c+2*p, d, f⟩ : Q) [fm]⊢* ⟨a+1+p, 0, c, d+2*p, f⟩ := by
  intro p; induction p with
  | zero =>
    intro a c d f
    rw [show c+2*0 = c from by ring, show a+1+0 = a+1 from by ring, show d+2*0 = d from by ring]
    finish
  | succ p ih =>
    intro a c d f
    rw [show c+2*(p+1) = (c+2*p)+1+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (a+1) c (d+2) f)
    rw [show a+1+1+p = a+1+(p+1) from by ring, show (d+2)+2*p = d+2*(p+1) from by ring]
    finish

/-- Carry-drain super-round (`R3,R2,R2` repeated): with `b = c = 0`, every five
units of `a` add two to `d`. -/
theorem bdrain : ∀ k a d f, (⟨a+5*k, 0, 0, d, f⟩ : Q) [fm]⊢* ⟨a, 0, 0, d+2*k, f⟩ := by
  intro k; induction k with
  | zero => intro a d f; rw [show a+5*0 = a from by ring, show d+2*0 = d from by ring]; finish
  | succ k ih =>
    intro a d f
    rw [show a+5*(k+1) = (a+5*k)+2+2+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih a (d+2) f)
    rw [show (d+2)+2*k = d+2*(k+1) from by ring]; finish

/-- Macro-step for `c ≡ 2 (mod 10)` (`c = 10j+2`): `e += 3`. -/
theorem macro_s2 : ∀ j f, (⟨0, 0, 10*j+2, 0, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 12*j+6, 0, f+4⟩ := by
  intro j f
  step fm; step fm; step fm; step fm
  rw [show (10*j:ℕ) = 0+2*(5*j) from by ring]
  apply stepStar_trans (grind (5*j) 1 0 2 f)
  rw [show 1+1+5*j = 2+5*j from by ring, show 2+2*(5*j) = 10*j+2 from by ring]
  apply stepStar_trans (bdrain j 2 (10*j+2) f)
  rw [show (10*j+2)+2*j = 12*j+2 from by ring]
  step fm; step fm; step fm; step fm; step fm; step fm
  apply stepStar_trans (drain5 (12*j+6) 0 (f+4))
  rw [show 0+(12*j+6) = 12*j+6 from by ring]; finish

/-- Macro-step for `c ≡ 4 (mod 10)` (`c = 10j+4`): `e += 0`. -/
theorem macro_s4 : ∀ j f, (⟨0, 0, 10*j+4, 0, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 12*j+6, 0, f+1⟩ := by
  intro j f
  step fm; step fm; step fm; step fm
  rw [show (10*j+2:ℕ) = 0+2*(5*j+1) from by ring]
  apply stepStar_trans (grind (5*j+1) 1 0 2 f)
  rw [show 1+1+(5*j+1) = 3+5*j from by ring, show 2+2*(5*j+1) = 10*j+4 from by ring]
  apply stepStar_trans (bdrain j 3 (10*j+4) f)
  rw [show (10*j+4)+2*j = 12*j+4 from by ring]
  step fm; step fm; step fm
  apply stepStar_trans (drain5 (12*j+6) 0 (f+1))
  rw [show 0+(12*j+6) = 12*j+6 from by ring]; finish

/-- Macro-step for `c ≡ 6 (mod 10)` (`c = 10j+6`): `e += 2`. -/
theorem macro_s6 : ∀ j f, (⟨0, 0, 10*j+6, 0, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 12*j+10, 0, f+3⟩ := by
  intro j f
  step fm; step fm; step fm; step fm
  rw [show (10*j+4:ℕ) = 0+2*(5*j+2) from by ring]
  apply stepStar_trans (grind (5*j+2) 1 0 2 f)
  rw [show 1+1+(5*j+2) = 4+5*j from by ring, show 2+2*(5*j+2) = 10*j+6 from by ring]
  apply stepStar_trans (bdrain j 4 (10*j+6) f)
  rw [show (10*j+6)+2*j = 12*j+6 from by ring]
  step fm; step fm; step fm; step fm; step fm; step fm
  apply stepStar_trans (drain5 (12*j+10) 0 (f+3))
  rw [show 0+(12*j+10) = 12*j+10 from by ring]; finish

/-- Macro-step for `c ≡ 8 (mod 10)` (`c = 10j+8`): `e -= 1` (the sole decreasing
branch — the only route to halting). -/
theorem macro_s8 : ∀ j f, (⟨0, 0, 10*j+8, 0, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 12*j+10, 0, f⟩ := by
  intro j f
  step fm; step fm; step fm; step fm
  rw [show (10*j+6:ℕ) = 0+2*(5*j+3) from by ring]
  apply stepStar_trans (grind (5*j+3) 1 0 2 f)
  rw [show 1+1+(5*j+3) = 0+5*(j+1) from by ring, show 2+2*(5*j+3) = 10*j+8 from by ring]
  apply stepStar_trans (bdrain (j+1) 0 (10*j+8) f)
  rw [show (10*j+8)+2*(j+1) = 12*j+10 from by ring]
  apply stepStar_trans (drain5 (12*j+10) 0 f)
  rw [show 0+(12*j+10) = 12*j+10 from by ring]; finish

/-- Macro-step for `c ≡ 0 (mod 10)` (`c = 10j+10`): `e += 1`. -/
theorem macro_s0 : ∀ j f, (⟨0, 0, 10*j+10, 0, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 12*j+14, 0, f+2⟩ := by
  intro j f
  step fm; step fm; step fm; step fm
  rw [show (10*j+8:ℕ) = 0+2*(5*j+4) from by ring]
  apply stepStar_trans (grind (5*j+4) 1 0 2 f)
  rw [show 1+1+(5*j+4) = 1+5*(j+1) from by ring, show 2+2*(5*j+4) = 10*j+10 from by ring]
  apply stepStar_trans (bdrain (j+1) 1 (10*j+10) f)
  rw [show (10*j+10)+2*(j+1) = 12*j+12 from by ring]
  step fm; step fm; step fm
  apply stepStar_trans (drain5 (12*j+14) 0 (f+2))
  rw [show 0+(12*j+14) = 12*j+14 from by ring]; finish

/-- Opening: `c₀` reaches the first canonical state `(0,0,2,0,2)`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 2, 0, 2⟩ : Q) := by
  execute fm 5

-- ============================================================
-- Connecting the FM to the `Hydra` Cryptid formulation
-- ============================================================

/-- Canonical size sequence `c` (kept as `ℤ` so it matches `hydra_iterate` on the nose):
`c ↦ 12·(c/10) + [2,0,6,0,6,0,10,0,10,0][c%10]`, starting at `c = 2`. The size is always even,
so only the residues `0, 2, 4, 6, 8 (mod 10)` occur. -/
def dseq : ℕ → ℤ
  | 0 => 2
  | n + 1 =>
      12 * (dseq n / 10) + ([2, 0, 6, 0, 6, 0, 10, 0, 10, 0] : List ℤ).getD (dseq n % 10).toNat 0

/-- Canonical random walk `y = e - 1` (`e` the counter), starting at `y = 1` (`e = 2`). -/
def wseq : ℕ → ℤ
  | 0 => 1
  | n + 1 =>
      wseq n + ([1, 0, 3, 0, 0, 0, 2, 0, -1, 0] : List ℤ).getD (dseq n % 10).toNat 0

theorem dseq_step (n : ℕ) :
    dseq (n + 1)
      = 12 * (dseq n / 10) + ([2, 0, 6, 0, 6, 0, 10, 0, 10, 0] : List ℤ).getD (dseq n % 10).toNat 0 :=
  rfl

theorem wseq_step (n : ℕ) :
    wseq (n + 1)
      = wseq n + ([1, 0, 3, 0, 0, 0, 2, 0, -1, 0] : List ℤ).getD (dseq n % 10).toNat 0 :=
  rfl

/-- The size stays even, so only residues `0, 2, 4, 6, 8 (mod 10)` occur (no odd macro needed). -/
theorem dseq_even : ∀ n, dseq n % 2 = 0 := by
  intro n
  induction n with
  | zero => decide
  | succ n ih =>
    have hr : dseq n % 10 = 0 ∨ dseq n % 10 = 2 ∨ dseq n % 10 = 4 ∨ dseq n % 10 = 6
        ∨ dseq n % 10 = 8 := by omega
    rcases hr with h | h | h | h | h
    · rw [dseq_step, show (dseq n % 10).toNat = 0 from by simp [h],
          show ([2, 0, 6, 0, 6, 0, 10, 0, 10, 0] : List ℤ).getD 0 0 = 2 from rfl]; omega
    · rw [dseq_step, show (dseq n % 10).toNat = 2 from by simp [h],
          show ([2, 0, 6, 0, 6, 0, 10, 0, 10, 0] : List ℤ).getD 2 0 = 6 from rfl]; omega
    · rw [dseq_step, show (dseq n % 10).toNat = 4 from by simp [h],
          show ([2, 0, 6, 0, 6, 0, 10, 0, 10, 0] : List ℤ).getD 4 0 = 6 from rfl]; omega
    · rw [dseq_step, show (dseq n % 10).toNat = 6 from by simp [h],
          show ([2, 0, 6, 0, 6, 0, 10, 0, 10, 0] : List ℤ).getD 6 0 = 10 from rfl]; omega
    · rw [dseq_step, show (dseq n % 10).toNat = 8 from by simp [h],
          show ([2, 0, 6, 0, 6, 0, 10, 0, 10, 0] : List ℤ).getD 8 0 = 10 from rfl]; omega

/-- The size stays `≥ 1`. -/
theorem dseq_pos : ∀ n, dseq n ≥ 1 := by
  intro n
  induction n with
  | zero => decide
  | succ n ih =>
    have hr : dseq n % 10 = 0 ∨ dseq n % 10 = 2 ∨ dseq n % 10 = 4 ∨ dseq n % 10 = 6
        ∨ dseq n % 10 = 8 := by have := dseq_even n; omega
    rcases hr with h | h | h | h | h
    · rw [dseq_step, show (dseq n % 10).toNat = 0 from by simp [h],
          show ([2, 0, 6, 0, 6, 0, 10, 0, 10, 0] : List ℤ).getD 0 0 = 2 from rfl]; omega
    · rw [dseq_step, show (dseq n % 10).toNat = 2 from by simp [h],
          show ([2, 0, 6, 0, 6, 0, 10, 0, 10, 0] : List ℤ).getD 2 0 = 6 from rfl]; omega
    · rw [dseq_step, show (dseq n % 10).toNat = 4 from by simp [h],
          show ([2, 0, 6, 0, 6, 0, 10, 0, 10, 0] : List ℤ).getD 4 0 = 6 from rfl]; omega
    · rw [dseq_step, show (dseq n % 10).toNat = 6 from by simp [h],
          show ([2, 0, 6, 0, 6, 0, 10, 0, 10, 0] : List ℤ).getD 6 0 = 10 from rfl]; omega
    · rw [dseq_step, show (dseq n % 10).toNat = 8 from by simp [h],
          show ([2, 0, 6, 0, 6, 0, 10, 0, 10, 0] : List ℤ).getD 8 0 = 10 from rfl]; omega

/-- Iterating `hydra_iterate 12 10 [2,0,6,0,6,0,10,0,10,0] [1,0,3,0,0,0,2,0,-1,0]` from `(2, 1)`
produces `(dseq n, wseq n)`. Because `dseq`/`wseq` are defined by exactly the same recurrence,
this is definitional. -/
theorem iterate_eq : ∀ n,
    (hydra_iterate 12 10 [2, 0, 6, 0, 6, 0, 10, 0, 10, 0] [1, 0, 3, 0, 0, 0, 2, 0, -1, 0])^[n]
      (2, 1) = (dseq n, wseq n) := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih]; rfl

/-- Iterating the **gcd-reduced** base-`5` map `hydra_iterate 6 5 [1,3,3,5,5] [1,3,0,2,-1]`
from `(1, 1)` produces `(dseq n / 2, wseq n)`. Since `dseq n` is always even, writing
`u = dseq n / 2` the base-`10` recurrence divides evenly by `2` into this base-`5` recurrence. -/
theorem iterate_eq_s : ∀ n,
    (hydra_iterate 6 5 [1, 3, 3, 5, 5] [1, 3, 0, 2, -1])^[n] (1, 1)
      = (dseq n / 2, wseq n) := by
  intro n
  induction n with
  | zero => simp [dseq, wseq]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    have hev := dseq_even n
    simp only [hydra_iterate]
    rw [dseq_step, wseq_step]
    rcases (show (dseq n / 2) % 5 = 0 ∨ (dseq n / 2) % 5 = 1 ∨ (dseq n / 2) % 5 = 2
        ∨ (dseq n / 2) % 5 = 3 ∨ (dseq n / 2) % 5 = 4 from by omega) with h | h | h | h | h
    · rw [show ((dseq n / 2) % 5).toNat = 0 from by omega,
          show (dseq n % 10).toNat = 0 from by omega,
          show ([1, 3, 3, 5, 5] : List ℤ).getD 0 0 = 1 from rfl,
          show ([1, 3, 0, 2, -1] : List ℤ).getD 0 0 = 1 from rfl,
          show ([2, 0, 6, 0, 6, 0, 10, 0, 10, 0] : List ℤ).getD 0 0 = 2 from rfl,
          show ([1, 0, 3, 0, 0, 0, 2, 0, -1, 0] : List ℤ).getD 0 0 = 1 from rfl]
      rw [Prod.mk.injEq]; exact ⟨by omega, by omega⟩
    · rw [show ((dseq n / 2) % 5).toNat = 1 from by omega,
          show (dseq n % 10).toNat = 2 from by omega,
          show ([1, 3, 3, 5, 5] : List ℤ).getD 1 0 = 3 from rfl,
          show ([1, 3, 0, 2, -1] : List ℤ).getD 1 0 = 3 from rfl,
          show ([2, 0, 6, 0, 6, 0, 10, 0, 10, 0] : List ℤ).getD 2 0 = 6 from rfl,
          show ([1, 0, 3, 0, 0, 0, 2, 0, -1, 0] : List ℤ).getD 2 0 = 3 from rfl]
      rw [Prod.mk.injEq]; exact ⟨by omega, by omega⟩
    · rw [show ((dseq n / 2) % 5).toNat = 2 from by omega,
          show (dseq n % 10).toNat = 4 from by omega,
          show ([1, 3, 3, 5, 5] : List ℤ).getD 2 0 = 3 from rfl,
          show ([1, 3, 0, 2, -1] : List ℤ).getD 2 0 = 0 from rfl,
          show ([2, 0, 6, 0, 6, 0, 10, 0, 10, 0] : List ℤ).getD 4 0 = 6 from rfl,
          show ([1, 0, 3, 0, 0, 0, 2, 0, -1, 0] : List ℤ).getD 4 0 = 0 from rfl]
      rw [Prod.mk.injEq]; exact ⟨by omega, by omega⟩
    · rw [show ((dseq n / 2) % 5).toNat = 3 from by omega,
          show (dseq n % 10).toNat = 6 from by omega,
          show ([1, 3, 3, 5, 5] : List ℤ).getD 3 0 = 5 from rfl,
          show ([1, 3, 0, 2, -1] : List ℤ).getD 3 0 = 2 from rfl,
          show ([2, 0, 6, 0, 6, 0, 10, 0, 10, 0] : List ℤ).getD 6 0 = 10 from rfl,
          show ([1, 0, 3, 0, 0, 0, 2, 0, -1, 0] : List ℤ).getD 6 0 = 2 from rfl]
      rw [Prod.mk.injEq]; exact ⟨by omega, by omega⟩
    · rw [show ((dseq n / 2) % 5).toNat = 4 from by omega,
          show (dseq n % 10).toNat = 8 from by omega,
          show ([1, 3, 3, 5, 5] : List ℤ).getD 4 0 = 5 from rfl,
          show ([1, 3, 0, 2, -1] : List ℤ).getD 4 0 = -1 from rfl,
          show ([2, 0, 6, 0, 6, 0, 10, 0, 10, 0] : List ℤ).getD 8 0 = 10 from rfl,
          show ([1, 0, 3, 0, 0, 0, 2, 0, -1, 0] : List ℤ).getD 8 0 = -1 from rfl]
      rw [Prod.mk.injEq]; exact ⟨by omega, by omega⟩

/-- Canonical → next-canonical FM transition, keyed on `c mod 10` (only `0, 2, 4, 6, 8` occur).
The canonical state is `(0, 0, dseq n, 0, e)` with counter `e = (wseq n).toNat + 1`. -/
theorem canon_round (n : ℕ) (h0 : wseq n ≥ 0) (h1 : wseq (n + 1) ≥ 0) :
    (⟨0, 0, (dseq n).toNat, 0, (wseq n).toNat + 1⟩ : Q) [fm]⊢⁺
    ⟨0, 0, (dseq (n + 1)).toNat, 0, (wseq (n + 1)).toNat + 1⟩ := by
  have hdp := dseq_pos n
  have hr : dseq n % 10 = 0 ∨ dseq n % 10 = 2 ∨ dseq n % 10 = 4 ∨ dseq n % 10 = 6
      ∨ dseq n % 10 = 8 := by have := dseq_even n; omega
  rcases hr with h | h | h | h | h
  · -- residue 0: `macro_s0` is stated for size `10j+10`, so `j = C/10 - 1`
    have e0 : (⟨0, 0, (dseq n).toNat, 0, (wseq n).toNat + 1⟩ : Q)
        = ⟨0, 0, 10 * ((dseq n).toNat / 10 - 1) + 10, 0, (wseq n).toNat + 1⟩ := by
      simp only [Prod.mk.injEq, true_and, and_true]; omega
    have hd1 : (dseq (n + 1)).toNat = 12 * ((dseq n).toNat / 10 - 1) + 14 := by
      rw [dseq_step, show (dseq n % 10).toNat = 0 from by simp [h],
          show ([2, 0, 6, 0, 6, 0, 10, 0, 10, 0] : List ℤ).getD 0 0 = 2 from rfl]; omega
    have hw1 : (wseq (n + 1)).toNat + 1 = (wseq n).toNat + 2 := by
      rw [wseq_step, show (dseq n % 10).toNat = 0 from by simp [h],
          show ([1, 0, 3, 0, 0, 0, 2, 0, -1, 0] : List ℤ).getD 0 0 = 1 from rfl]; omega
    rw [e0, hd1, hw1]
    exact macro_s0 ((dseq n).toNat / 10 - 1) ((wseq n).toNat)
  · have e0 : (⟨0, 0, (dseq n).toNat, 0, (wseq n).toNat + 1⟩ : Q)
        = ⟨0, 0, 10 * ((dseq n).toNat / 10) + 2, 0, (wseq n).toNat + 1⟩ := by
      simp only [Prod.mk.injEq, true_and, and_true]; omega
    have hd1 : (dseq (n + 1)).toNat = 12 * ((dseq n).toNat / 10) + 6 := by
      rw [dseq_step, show (dseq n % 10).toNat = 2 from by simp [h],
          show ([2, 0, 6, 0, 6, 0, 10, 0, 10, 0] : List ℤ).getD 2 0 = 6 from rfl]; omega
    have hw1 : (wseq (n + 1)).toNat + 1 = (wseq n).toNat + 4 := by
      rw [wseq_step, show (dseq n % 10).toNat = 2 from by simp [h],
          show ([1, 0, 3, 0, 0, 0, 2, 0, -1, 0] : List ℤ).getD 2 0 = 3 from rfl]; omega
    rw [e0, hd1, hw1]
    exact macro_s2 ((dseq n).toNat / 10) ((wseq n).toNat)
  · have e0 : (⟨0, 0, (dseq n).toNat, 0, (wseq n).toNat + 1⟩ : Q)
        = ⟨0, 0, 10 * ((dseq n).toNat / 10) + 4, 0, (wseq n).toNat + 1⟩ := by
      simp only [Prod.mk.injEq, true_and, and_true]; omega
    have hd1 : (dseq (n + 1)).toNat = 12 * ((dseq n).toNat / 10) + 6 := by
      rw [dseq_step, show (dseq n % 10).toNat = 4 from by simp [h],
          show ([2, 0, 6, 0, 6, 0, 10, 0, 10, 0] : List ℤ).getD 4 0 = 6 from rfl]; omega
    have hw1 : (wseq (n + 1)).toNat + 1 = (wseq n).toNat + 1 := by
      rw [wseq_step, show (dseq n % 10).toNat = 4 from by simp [h],
          show ([1, 0, 3, 0, 0, 0, 2, 0, -1, 0] : List ℤ).getD 4 0 = 0 from rfl]; omega
    rw [e0, hd1, hw1]
    exact macro_s4 ((dseq n).toNat / 10) ((wseq n).toNat)
  · have e0 : (⟨0, 0, (dseq n).toNat, 0, (wseq n).toNat + 1⟩ : Q)
        = ⟨0, 0, 10 * ((dseq n).toNat / 10) + 6, 0, (wseq n).toNat + 1⟩ := by
      simp only [Prod.mk.injEq, true_and, and_true]; omega
    have hd1 : (dseq (n + 1)).toNat = 12 * ((dseq n).toNat / 10) + 10 := by
      rw [dseq_step, show (dseq n % 10).toNat = 6 from by simp [h],
          show ([2, 0, 6, 0, 6, 0, 10, 0, 10, 0] : List ℤ).getD 6 0 = 10 from rfl]; omega
    have hw1 : (wseq (n + 1)).toNat + 1 = (wseq n).toNat + 3 := by
      rw [wseq_step, show (dseq n % 10).toNat = 6 from by simp [h],
          show ([1, 0, 3, 0, 0, 0, 2, 0, -1, 0] : List ℤ).getD 6 0 = 2 from rfl]; omega
    rw [e0, hd1, hw1]
    exact macro_s6 ((dseq n).toNat / 10) ((wseq n).toNat)
  · have e0 : (⟨0, 0, (dseq n).toNat, 0, (wseq n).toNat + 1⟩ : Q)
        = ⟨0, 0, 10 * ((dseq n).toNat / 10) + 8, 0, (wseq n).toNat + 1⟩ := by
      simp only [Prod.mk.injEq, true_and, and_true]; omega
    have hd1 : (dseq (n + 1)).toNat = 12 * ((dseq n).toNat / 10) + 10 := by
      rw [dseq_step, show (dseq n % 10).toNat = 8 from by simp [h],
          show ([2, 0, 6, 0, 6, 0, 10, 0, 10, 0] : List ℤ).getD 8 0 = 10 from rfl]; omega
    have hwv : wseq (n + 1) = wseq n - 1 := by
      rw [wseq_step, show (dseq n % 10).toNat = 8 from by simp [h],
          show ([1, 0, 3, 0, 0, 0, 2, 0, -1, 0] : List ℤ).getD 8 0 = -1 from rfl]; omega
    have hw1 : (wseq (n + 1)).toNat + 1 = (wseq n).toNat := by rw [hwv]; omega
    rw [e0, hd1, hw1]
    exact macro_s8 ((dseq n).toNat / 10) ((wseq n).toNat)

/-- Reach the `n`-th canonical state, provided the walk stays `≥ 0`. -/
theorem reach_canon (n : ℕ) (hw : ∀ k, k ≤ n → wseq k ≥ 0) :
    (⟨0, 0, 2, 0, 2⟩ : Q) [fm]⊢* ⟨0, 0, (dseq n).toNat, 0, (wseq n).toNat + 1⟩ := by
  induction n with
  | zero => finish
  | succ n ih =>
    apply stepStar_trans (ih (fun k hk => hw k (by omega)))
    exact stepPlus_stepStar (canon_round n (hw n (by omega)) (hw (n + 1) (by omega)))

/-- **Main theorem.** `#207` is non-halting iff the exact `Hydra` Cryptid
`Hydra 12 10 [2,0,6,0,6,0,10,0,10,0] [1,0,3,0,0,0,2,0,-1,0] (2,1)` holds. -/
theorem nonhalt_iff_hydra :
    ¬halts fm c₀ ↔
      Hydra 6 5 [1, 3, 3, 5, 5] [1, 3, 0, 2, -1] (1, 1) := by
  have hydra_iff :
      Hydra 6 5 [1, 3, 3, 5, 5] [1, 3, 0, 2, -1] (1, 1)
        ↔ ∀ n, wseq n ≥ 0 := by
    unfold Hydra
    simp only [show ((6 : ℕ) : ℤ) = 6 from Nat.cast_ofNat,
      show ((5 : ℕ) : ℤ) = 5 from Nat.cast_ofNat]
    constructor
    · intro h n; have hn := h n; rw [iterate_eq_s n] at hn; exact hn
    · intro h n; rw [iterate_eq_s n]; exact h n
  rw [hydra_iff]
  constructor
  · -- Forward: if the machine never halts, the walk never goes negative (contrapositive).
    intro hnh n
    by_contra hlt
    have hexists : ∃ m, wseq m < 0 := ⟨n, by omega⟩
    set m := Nat.find hexists
    have hmneg : wseq m < 0 := Nat.find_spec hexists
    have hball : ∀ k, k < m → wseq k ≥ 0 := by
      intro k hk; have := Nat.find_min hexists hk; omega
    have hm1 : m ≥ 1 := by
      by_contra hm0
      have hm00 : m = 0 := by omega
      rw [hm00, show wseq 0 = (1 : ℤ) from rfl] at hmneg
      omega
    have hbm1 : wseq (m - 1) ≥ 0 := hball (m - 1) (by omega)
    have hmeq : (m - 1) + 1 = m := by omega
    have hwm : wseq m
        = wseq (m - 1) + ([1, 0, 3, 0, 0, 0, 2, 0, -1, 0] : List ℤ).getD (dseq (m - 1) % 10).toNat 0 := by
      have hs := wseq_step (m - 1); rwa [hmeq] at hs
    have hdp := dseq_pos (m - 1)
    have hev := dseq_even (m - 1)
    -- the first violation is the `c ≡ 8` step from a state with `wseq = 0` (counter `1 → 0`)
    have hr2 : dseq (m - 1) % 10 = 8 ∧ wseq (m - 1) = 0 := by
      have hr : dseq (m-1) % 10 = 0 ∨ dseq (m-1) % 10 = 2 ∨ dseq (m-1) % 10 = 4
          ∨ dseq (m-1) % 10 = 6 ∨ dseq (m-1) % 10 = 8 := by omega
      rcases hr with h | h | h | h | h
      · exfalso; rw [show (dseq (m-1) % 10).toNat = 0 from by simp [h],
          show ([1, 0, 3, 0, 0, 0, 2, 0, -1, 0] : List ℤ).getD 0 0 = 1 from rfl] at hwm; omega
      · exfalso; rw [show (dseq (m-1) % 10).toNat = 2 from by simp [h],
          show ([1, 0, 3, 0, 0, 0, 2, 0, -1, 0] : List ℤ).getD 2 0 = 3 from rfl] at hwm; omega
      · exfalso; rw [show (dseq (m-1) % 10).toNat = 4 from by simp [h],
          show ([1, 0, 3, 0, 0, 0, 2, 0, -1, 0] : List ℤ).getD 4 0 = 0 from rfl] at hwm; omega
      · exfalso; rw [show (dseq (m-1) % 10).toNat = 6 from by simp [h],
          show ([1, 0, 3, 0, 0, 0, 2, 0, -1, 0] : List ℤ).getD 6 0 = 2 from rfl] at hwm; omega
      · rw [show (dseq (m-1) % 10).toNat = 8 from by simp [h],
          show ([1, 0, 3, 0, 0, 0, 2, 0, -1, 0] : List ℤ).getD 8 0 = -1 from rfl] at hwm
        exact ⟨h, by omega⟩
    obtain ⟨hpar, hwm1z⟩ := hr2
    -- reach the canonical state at `m-1`, which is `(0,0, (dseq (m-1)).toNat, 0, 1)`
    have hreach := reach_canon (m - 1) (fun k hk => hball k (by omega))
    rw [show (wseq (m - 1)).toNat + 1 = 1 from by rw [hwm1z]; rfl] at hreach
    -- one more `c ≡ 8` macro reaches counter 0, giving the dead state `(0,0, (dseq m).toNat, 0, 0)`
    have hDeq : (dseq (m - 1)).toNat = 10 * ((dseq (m - 1)).toNat / 10) + 8 := by omega
    have hDm : (dseq m).toNat = 12 * ((dseq (m - 1)).toNat / 10) + 10 := by
      have hs := dseq_step (m - 1); rw [hmeq] at hs
      rw [hs, show (dseq (m-1) % 10).toNat = 8 from by simp [hpar],
          show ([2, 0, 6, 0, 6, 0, 10, 0, 10, 0] : List ℤ).getD 8 0 = 10 from rfl]; omega
    have hmac := macro_s8 ((dseq (m - 1)).toNat / 10) 0
    rw [Nat.zero_add, ← hDeq, ← hDm] at hmac
    have hchain : c₀ [fm]⊢* (⟨0, 0, (dseq m).toNat, 0, 0⟩ : Q) :=
      stepStar_trans bootstrap
        (stepStar_trans hreach (stepPlus_stepStar hmac))
    exact hnh (stepStar_halts hchain
      (halted_halts (show halted fm (⟨0, 0, (dseq m).toNat, 0, 0⟩ : Q) from rfl)))
  · -- Backward: if the walk never goes negative, the machine never halts.
    intro hw
    apply stepStar_not_halts_not_halts bootstrap
    apply progress_nonhalt_simple (fm := fm) (A := ℕ)
      (fun n => (⟨0, 0, (dseq n).toNat, 0, (wseq n).toNat + 1⟩ : Q)) 0
    intro n
    exact ⟨n + 1, canon_round n (hw n) (hw (n + 1))⟩

end Sz23_694_unofficial_207
