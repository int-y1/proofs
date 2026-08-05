import BBfLean.FM
import BBfLean.Cryptid
import BBfLean.Size23.Conjugacy
import BBfLean.Size23.Sz23_694_unofficial_151
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #152: [14/15, 1/12, 11/3, 63/2, 5/7, 3/11]

Vector representation:
```
 1 -1 -1  1  0
-2 -1  0  0  0
 0 -1  0  0  1
-1  2  0  1  0
 0  0  1 -1  0
 0  1  0  0 -1
```

This Fractran program may be a Cryptid. It most likely does NOT halt.

## Orbit structure

After a short opening the orbit runs through a single canonical family
`(0, 0, c, 0, e)` carrying an exponentially growing "size" register `c` (register
`5`) and a slowly-growing "carry" counter `e` (register `11`). Writing `c = 5k + r`,
every canonical state maps to the next by a clean macro-step whose branch depends
only on `c mod 5`:

* `r = 0` : `(0,0,5k,  0,e) ⊢⁺ (0,0,8k,  0,e)`    (`c ↦ 8c/5`,      `e += 0`)
* `r = 1` : `(0,0,5k+1,0,e) ⊢⁺ (0,0,8k+2,0,e+1)`  (`c ↦ (8c+2)/5`,  `e += 1`)
* `r = 2` : `(0,0,5k+2,0,e) ⊢⁺ (0,0,8k+4,0,e+2)`  (`c ↦ (8c+4)/5`,  `e += 2`)
* `r = 3` : `(0,0,5k+3,0,e) ⊢⁺ (0,0,8k+6,0,e+3)`  (`c ↦ (8c+6)/5`,  `e += 3`)
* `r = 4` : `(0,0,5k+4,0,e) ⊢⁺ (0,0,8k+6,0,e-1)`  (`c ↦ (8c-2)/5`,  `e -= 1`)

So `c` is transformed by a "multiply-by-8/5" base-5 odometer and grows by a factor
of about `8/5` at every macro-step, while the carry `e` accumulates the increments
`+0, +1, +2, +3, -1` selected by `c mod 5`. The machine HALTS iff it ever reaches a
canonical state with `e = 0`, because then the kick-off rule `R6` (which needs
`e ≥ 1`) cannot fire and, after `R5` drains `c` back down, the orbit gets stuck at
`(0,0,c,0,0)`.

## Why it is a Cryptid

Because `c` grows by a factor `8/5` at every step, `c → ∞` and the orbit almost
certainly never halts; the only halting route is for the carry `e` to hit `0` on a
`c ≡ 4 (mod 5)` step, the sole step that decreases `e`. Which residue class the
current `c` falls into is governed by the base-`5` digits produced by an `8/5`-map
orbit — number-theoretically as unpredictable as a Collatz orbit, with no
elementary invariant. After the first two steps the reachable `c` is always even,
so only the five residues `c mod 10 ∈ {0,2,4,6,8}` occur; empirically these
equidistribute, giving `e` a positive average drift of about `+1` per macro-step.
Simulating `2·10⁵` macro-steps (during which `c` grows past `40000` decimal digits)
`e` climbs steadily to about `2·10⁵` and never drops below its initial value `4`.
The program therefore most likely does NOT halt, but a rigorous non-halting proof
would require controlling the residue distribution of an `8/5`-map orbit, which is
intractable, so it is treated as a Cryptid.

## What is proven (essentially complete high-level rules)

The lemmas below cover EVERY reachable canonical state (all five even residue
classes of `c`), so they simulate the machine canonical-to-canonical for
arbitrarily long; the only thing left unproven is that the carry `e` stays positive
on `c ≡ 4 (mod 5)` steps forever.

* `bootstrap` : `c₀ ⊢* (0,0,4,0,5)`, the first canonical state covered by the macros.
* `macro0 / macro2 / macro4 / macro6 / macro8` : the canonical → next-canonical
  macro-steps for `c ≡ 0,2,4,6,8 (mod 10)` respectively — the complete transition
  table for the reachable (always even) `c`.

The macro-steps are assembled from the reusable phase lemmas `SRchain` (the
`R4,R1,R1` super-round of phase 2, moving `c` into `d`), `tail` (the `R4,R1,R2`
finish of phase 2), `drainSRchain` (the `R4,R2,R2` super-round draining the carry
`a`), the base drains `dbase1..dbase4` and `drain5` (the `R5` register-transfer
draining `d` back into `c`).

Author: Claude Opus 4.8
Tokens used: 163869
-/

namespace Sz23_694_unofficial_152

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+1, b, c, d+1, e⟩
  | ⟨a+2, b+1, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+2, c, d+1, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b+1, c, d, e⟩
  | _ => none

/-- Phase-2 super-round (`R4,R1,R1` repeated): with `b = 0`, every two units of `c`
add one to `a` and three to `d`. -/
theorem SRchain : ∀ q a c d e, (⟨a+1, 0, c+2*q, d, e⟩ : Q) [fm]⊢* ⟨a+1+q, 0, c, d+3*q, e⟩ := by
  intro q; induction q with
  | zero => intro a c d e; finish
  | succ q ih =>
    intro a c d e
    rw [show c+2*(q+1) = c+2*q+1+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (a+1) c (d+3) e)
    rw [show a+1+1+q = a+1+(q+1) from by ring, show d+3+3*q = d+3*(q+1) from by ring]
    finish

/-- Phase-2 finish (`R4,R1,R2`): with a single `c` left, close the round. -/
theorem tail : ∀ a d e, (⟨a+2, 0, 1, d, e⟩ : Q) [fm]⊢* ⟨a, 0, 0, d+2, e⟩ := by
  intro a d e; step fm; step fm; step fm; finish

/-- Carry-drain super-round (`R4,R2,R2` repeated): with `b = c = 0`, every five
units of `a` add one to `d`. -/
theorem drainSRchain : ∀ jA a d e, (⟨a+5*jA, 0, 0, d, e⟩ : Q) [fm]⊢* ⟨a, 0, 0, d+jA, e⟩ := by
  intro jA; induction jA with
  | zero => intro a d e; finish
  | succ jA ih =>
    intro a d e
    rw [show a+5*(jA+1) = a+5*jA+4+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih a (d+1) e)
    rw [show d+1+jA = d+(jA+1) from by ring]
    finish

/-- Base carry-drain for a residual `a = 1`. -/
theorem dbase1 : ∀ d e, (⟨1, 0, 0, d, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, d+1, e+2⟩ := by
  intro d e; step fm; step fm; step fm; finish

/-- Base carry-drain for a residual `a = 2`. -/
theorem dbase2 : ∀ d e, (⟨2, 0, 0, d, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, d+2, e+4⟩ := by
  intro d e; step fm; step fm; step fm; step fm; step fm; step fm; finish

/-- Base carry-drain for a residual `a = 3`. -/
theorem dbase3 : ∀ d e, (⟨3, 0, 0, d, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, d+1, e+1⟩ := by
  intro d e; step fm; step fm; step fm; finish

/-- Base carry-drain for a residual `a = 4`. -/
theorem dbase4 : ∀ d e, (⟨4, 0, 0, d, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, d+2, e+3⟩ := by
  intro d e; step fm; step fm; step fm; step fm; step fm; step fm; finish

/-- Register-transfer drain (`R5` repeated): with `a = b = 0`, every unit of `d` is
moved into `c`. -/
theorem drain5 : ∀ D c e, (⟨0, 0, c, D, e⟩ : Q) [fm]⊢* ⟨0, 0, c+D, 0, e⟩ := by
  intro D; induction D with
  | zero => intro c e; finish
  | succ D ih =>
    intro c e
    step fm
    apply stepStar_trans (ih (c+1) e)
    rw [show (c+1)+D = c+(D+1) from by ring]
    finish

/-- Macro-step for `c ≡ 4 (mod 10)` (`c = 10j+4`): `e` drops by one (`c ≡ 4 mod 5`). -/
theorem macro4 : ∀ j e, (⟨0, 0, 10*j+4, 0, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 16*j+6, 0, e⟩ := by
  intro j e
  step fm; step fm
  have h1 := SRchain (5*j+1) 0 1 1 e
  rw [show (0+1 : ℕ) = 1 from by ring, show (1+2*(5*j+1) : ℕ) = 10*j+3 from by ring,
      show (0+1+(5*j+1) : ℕ) = (0+5*j)+2 from by ring,
      show (1+3*(5*j+1) : ℕ) = 15*j+4 from by ring] at h1
  apply stepStar_trans h1
  apply stepStar_trans (tail (0+5*j) (15*j+4) e)
  have h2 := drainSRchain j 0 (15*j+6) e
  rw [show ((15*j+6)+j : ℕ) = 16*j+6 from by ring] at h2
  apply stepStar_trans h2
  apply stepStar_trans (drain5 (16*j+6) 0 e)
  rw [show (0+(16*j+6) : ℕ) = 16*j+6 from by ring]
  finish

/-- Macro-step for `c ≡ 6 (mod 10)` (`c = 10j+6`): `e` grows by one (`c ≡ 1 mod 5`). -/
theorem macro6 : ∀ j e, (⟨0, 0, 10*j+6, 0, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 16*j+10, 0, e+2⟩ := by
  intro j e
  step fm; step fm
  have h1 := SRchain (5*j+2) 0 1 1 e
  rw [show (0+1 : ℕ) = 1 from by ring, show (1+2*(5*j+2) : ℕ) = 10*j+5 from by ring,
      show (0+1+(5*j+2) : ℕ) = (1+5*j)+2 from by ring,
      show (1+3*(5*j+2) : ℕ) = 15*j+7 from by ring] at h1
  apply stepStar_trans h1
  apply stepStar_trans (tail (1+5*j) (15*j+7) e)
  have h2 := drainSRchain j 1 (15*j+9) e
  rw [show ((15*j+9)+j : ℕ) = 16*j+9 from by ring] at h2
  apply stepStar_trans h2
  apply stepStar_trans (dbase1 (16*j+9) e)
  apply stepStar_trans (drain5 (16*j+10) 0 (e+2))
  rw [show (0+(16*j+10) : ℕ) = 16*j+10 from by ring]
  finish

/-- Macro-step for `c ≡ 8 (mod 10)` (`c = 10j+8`): `e` grows by three (`c ≡ 2 mod 5`). -/
theorem macro8 : ∀ j e, (⟨0, 0, 10*j+8, 0, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 16*j+14, 0, e+4⟩ := by
  intro j e
  step fm; step fm
  have h1 := SRchain (5*j+3) 0 1 1 e
  rw [show (0+1 : ℕ) = 1 from by ring, show (1+2*(5*j+3) : ℕ) = 10*j+7 from by ring,
      show (0+1+(5*j+3) : ℕ) = (2+5*j)+2 from by ring,
      show (1+3*(5*j+3) : ℕ) = 15*j+10 from by ring] at h1
  apply stepStar_trans h1
  apply stepStar_trans (tail (2+5*j) (15*j+10) e)
  have h2 := drainSRchain j 2 (15*j+12) e
  rw [show ((15*j+12)+j : ℕ) = 16*j+12 from by ring] at h2
  apply stepStar_trans h2
  apply stepStar_trans (dbase2 (16*j+12) e)
  apply stepStar_trans (drain5 (16*j+14) 0 (e+4))
  rw [show (0+(16*j+14) : ℕ) = 16*j+14 from by ring]
  finish

/-- Macro-step for `c ≡ 0 (mod 10)` (`c = 10j+10`): `e` grows by one (`c ≡ 0 mod 5`
gives `+0`, the extra `+1` here comes from the base drain and the opening `-1`). -/
theorem macro0 : ∀ j e, (⟨0, 0, 10*j+10, 0, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 16*j+16, 0, e+1⟩ := by
  intro j e
  step fm; step fm
  have h1 := SRchain (5*j+4) 0 1 1 e
  rw [show (0+1 : ℕ) = 1 from by ring, show (1+2*(5*j+4) : ℕ) = 10*j+9 from by ring,
      show (0+1+(5*j+4) : ℕ) = (3+5*j)+2 from by ring,
      show (1+3*(5*j+4) : ℕ) = 15*j+13 from by ring] at h1
  apply stepStar_trans h1
  apply stepStar_trans (tail (3+5*j) (15*j+13) e)
  have h2 := drainSRchain j 3 (15*j+15) e
  rw [show ((15*j+15)+j : ℕ) = 16*j+15 from by ring] at h2
  apply stepStar_trans h2
  apply stepStar_trans (dbase3 (16*j+15) e)
  apply stepStar_trans (drain5 (16*j+16) 0 (e+1))
  rw [show (0+(16*j+16) : ℕ) = 16*j+16 from by ring]
  finish

/-- Macro-step for `c ≡ 2 (mod 10)` (`c = 10j+12`): `e` grows by three (`c ≡ 2 mod 5`). -/
theorem macro2 : ∀ j e, (⟨0, 0, 10*j+12, 0, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 16*j+20, 0, e+3⟩ := by
  intro j e
  step fm; step fm
  have h1 := SRchain (5*j+5) 0 1 1 e
  rw [show (0+1 : ℕ) = 1 from by ring, show (1+2*(5*j+5) : ℕ) = 10*j+11 from by ring,
      show (0+1+(5*j+5) : ℕ) = (4+5*j)+2 from by ring,
      show (1+3*(5*j+5) : ℕ) = 15*j+16 from by ring] at h1
  apply stepStar_trans h1
  apply stepStar_trans (tail (4+5*j) (15*j+16) e)
  have h2 := drainSRchain j 4 (15*j+18) e
  rw [show ((15*j+18)+j : ℕ) = 16*j+18 from by ring] at h2
  apply stepStar_trans h2
  apply stepStar_trans (dbase4 (16*j+18) e)
  apply stepStar_trans (drain5 (16*j+20) 0 (e+3))
  rw [show (0+(16*j+20) : ℕ) = 16*j+20 from by ring]
  finish

/-- Opening: `c₀` reaches the first canonical state `(0,0,4,0,5)`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 4, 0, 5⟩ : Q) := by
  execute fm 23

-- ============================================================
-- Connecting the FM to the `Hydra` Cryptid formulation
-- ============================================================

/-- Canonical size sequence `c` (kept as `ℤ` so it matches `hydra_iterate` on the nose):
`c ↦ 16·(c/10) + [0,0,4,0,6,0,10,0,14,0][c%10]`, starting at `c = 4`. `c` is always even,
so only the residues `0, 2, 4, 6, 8 (mod 10)` occur. -/
def dseq : ℕ → ℤ
  | 0 => 4
  | n + 1 => 16 * (dseq n / 10) + ([0, 0, 4, 0, 6, 0, 10, 0, 14, 0] : List ℤ).getD (dseq n % 10).toNat 0

/-- Canonical random walk `y = e - 1` (`e` the counter), starting at `y = 4` (`e = 5`). -/
def wseq : ℕ → ℤ
  | 0 => 4
  | n + 1 => wseq n + ([0, 0, 2, 0, -1, 0, 1, 0, 3, 0] : List ℤ).getD (dseq n % 10).toNat 0

theorem dseq_step (n : ℕ) :
    dseq (n + 1) = 16 * (dseq n / 10) + ([0, 0, 4, 0, 6, 0, 10, 0, 14, 0] : List ℤ).getD (dseq n % 10).toNat 0 := rfl

theorem wseq_step (n : ℕ) :
    wseq (n + 1) = wseq n + ([0, 0, 2, 0, -1, 0, 1, 0, 3, 0] : List ℤ).getD (dseq n % 10).toNat 0 := rfl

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
          show ([0, 0, 4, 0, 6, 0, 10, 0, 14, 0] : List ℤ).getD 0 0 = 0 from rfl]; omega
    · rw [dseq_step, show (dseq n % 10).toNat = 2 from by simp [h],
          show ([0, 0, 4, 0, 6, 0, 10, 0, 14, 0] : List ℤ).getD 2 0 = 4 from rfl]; omega
    · rw [dseq_step, show (dseq n % 10).toNat = 4 from by simp [h],
          show ([0, 0, 4, 0, 6, 0, 10, 0, 14, 0] : List ℤ).getD 4 0 = 6 from rfl]; omega
    · rw [dseq_step, show (dseq n % 10).toNat = 6 from by simp [h],
          show ([0, 0, 4, 0, 6, 0, 10, 0, 14, 0] : List ℤ).getD 6 0 = 10 from rfl]; omega
    · rw [dseq_step, show (dseq n % 10).toNat = 8 from by simp [h],
          show ([0, 0, 4, 0, 6, 0, 10, 0, 14, 0] : List ℤ).getD 8 0 = 14 from rfl]; omega

/-- The size stays `≥ 4`. -/
theorem dseq_ge4 : ∀ n, dseq n ≥ 4 := by
  intro n
  induction n with
  | zero => decide
  | succ n ih =>
    have hr : dseq n % 10 = 0 ∨ dseq n % 10 = 2 ∨ dseq n % 10 = 4 ∨ dseq n % 10 = 6
        ∨ dseq n % 10 = 8 := by have := dseq_even n; omega
    rcases hr with h | h | h | h | h
    · rw [dseq_step, show (dseq n % 10).toNat = 0 from by simp [h],
          show ([0, 0, 4, 0, 6, 0, 10, 0, 14, 0] : List ℤ).getD 0 0 = 0 from rfl]; omega
    · rw [dseq_step, show (dseq n % 10).toNat = 2 from by simp [h],
          show ([0, 0, 4, 0, 6, 0, 10, 0, 14, 0] : List ℤ).getD 2 0 = 4 from rfl]; omega
    · rw [dseq_step, show (dseq n % 10).toNat = 4 from by simp [h],
          show ([0, 0, 4, 0, 6, 0, 10, 0, 14, 0] : List ℤ).getD 4 0 = 6 from rfl]; omega
    · rw [dseq_step, show (dseq n % 10).toNat = 6 from by simp [h],
          show ([0, 0, 4, 0, 6, 0, 10, 0, 14, 0] : List ℤ).getD 6 0 = 10 from rfl]; omega
    · rw [dseq_step, show (dseq n % 10).toNat = 8 from by simp [h],
          show ([0, 0, 4, 0, 6, 0, 10, 0, 14, 0] : List ℤ).getD 8 0 = 14 from rfl]; omega

/-- Iterating `hydra_iterate 16 10 [0,0,4,0,6,0,10,0,14,0] [0,0,2,0,-1,0,1,0,3,0]` from `(4, 4)`
produces `(dseq n, wseq n)`. Because `dseq`/`wseq` are defined by exactly the same recurrence,
this is definitional. -/
theorem iterate_eq : ∀ n,
    (hydra_iterate 16 10 [0, 0, 4, 0, 6, 0, 10, 0, 14, 0] [0, 0, 2, 0, -1, 0, 1, 0, 3, 0])^[n] (4, 4)
      = (dseq n, wseq n) := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih]; rfl

/-- Iterating the gcd-reduced `hydra_iterate 8 5 [0,2,3,5,7] [0,2,-1,1,3]` from `(2, 4)` produces
`(dseq n / 2, wseq n)`. Writing the size as `dseq n = 2·u`, the base-10 odometer on `dseq`
becomes the base-5 odometer on `u = dseq n / 2`. -/
theorem iterate_eq_s : ∀ n,
    (hydra_iterate 8 5 [0, 2, 3, 5, 7] [0, 2, -1, 1, 3])^[n] (2, 4) = (dseq n / 2, wseq n) := by
  intro n
  induction n with
  | zero => simp [dseq, wseq]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    have hev := dseq_even n
    have hge := dseq_ge4 n
    simp only [hydra_iterate]
    rw [dseq_step, wseq_step]
    have hr : (dseq n / 2) % 5 = 0 ∨ (dseq n / 2) % 5 = 1 ∨ (dseq n / 2) % 5 = 2
        ∨ (dseq n / 2) % 5 = 3 ∨ (dseq n / 2) % 5 = 4 := by omega
    rcases hr with h | h | h | h | h
    · rw [show ((dseq n / 2) % 5).toNat = 0 from by omega,
          show (dseq n % 10).toNat = 0 from by omega,
          show ([0, 2, 3, 5, 7] : List ℤ).getD 0 0 = 0 from rfl,
          show ([0, 2, -1, 1, 3] : List ℤ).getD 0 0 = 0 from rfl,
          show ([0, 0, 4, 0, 6, 0, 10, 0, 14, 0] : List ℤ).getD 0 0 = 0 from rfl,
          show ([0, 0, 2, 0, -1, 0, 1, 0, 3, 0] : List ℤ).getD 0 0 = 0 from rfl]
      rw [Prod.mk.injEq]; exact ⟨by omega, by omega⟩
    · rw [show ((dseq n / 2) % 5).toNat = 1 from by omega,
          show (dseq n % 10).toNat = 2 from by omega,
          show ([0, 2, 3, 5, 7] : List ℤ).getD 1 0 = 2 from rfl,
          show ([0, 2, -1, 1, 3] : List ℤ).getD 1 0 = 2 from rfl,
          show ([0, 0, 4, 0, 6, 0, 10, 0, 14, 0] : List ℤ).getD 2 0 = 4 from rfl,
          show ([0, 0, 2, 0, -1, 0, 1, 0, 3, 0] : List ℤ).getD 2 0 = 2 from rfl]
      rw [Prod.mk.injEq]; exact ⟨by omega, by omega⟩
    · rw [show ((dseq n / 2) % 5).toNat = 2 from by omega,
          show (dseq n % 10).toNat = 4 from by omega,
          show ([0, 2, 3, 5, 7] : List ℤ).getD 2 0 = 3 from rfl,
          show ([0, 2, -1, 1, 3] : List ℤ).getD 2 0 = -1 from rfl,
          show ([0, 0, 4, 0, 6, 0, 10, 0, 14, 0] : List ℤ).getD 4 0 = 6 from rfl,
          show ([0, 0, 2, 0, -1, 0, 1, 0, 3, 0] : List ℤ).getD 4 0 = -1 from rfl]
      rw [Prod.mk.injEq]; exact ⟨by omega, by omega⟩
    · rw [show ((dseq n / 2) % 5).toNat = 3 from by omega,
          show (dseq n % 10).toNat = 6 from by omega,
          show ([0, 2, 3, 5, 7] : List ℤ).getD 3 0 = 5 from rfl,
          show ([0, 2, -1, 1, 3] : List ℤ).getD 3 0 = 1 from rfl,
          show ([0, 0, 4, 0, 6, 0, 10, 0, 14, 0] : List ℤ).getD 6 0 = 10 from rfl,
          show ([0, 0, 2, 0, -1, 0, 1, 0, 3, 0] : List ℤ).getD 6 0 = 1 from rfl]
      rw [Prod.mk.injEq]; exact ⟨by omega, by omega⟩
    · rw [show ((dseq n / 2) % 5).toNat = 4 from by omega,
          show (dseq n % 10).toNat = 8 from by omega,
          show ([0, 2, 3, 5, 7] : List ℤ).getD 4 0 = 7 from rfl,
          show ([0, 2, -1, 1, 3] : List ℤ).getD 4 0 = 3 from rfl,
          show ([0, 0, 4, 0, 6, 0, 10, 0, 14, 0] : List ℤ).getD 8 0 = 14 from rfl,
          show ([0, 0, 2, 0, -1, 0, 1, 0, 3, 0] : List ℤ).getD 8 0 = 3 from rfl]
      rw [Prod.mk.injEq]; exact ⟨by omega, by omega⟩

/-- Canonical → next-canonical FM transition, keyed on `c mod 10` (only `0, 2, 4, 6, 8` occur).
The canonical state is `(0, 0, dseq n, 0, e)` with counter `e = (wseq n).toNat + 1`. -/
theorem canon_round (n : ℕ) (h0 : wseq n ≥ 0) (h1 : wseq (n + 1) ≥ 0) :
    (⟨0, 0, (dseq n).toNat, 0, (wseq n).toNat + 1⟩ : Q) [fm]⊢⁺
    ⟨0, 0, (dseq (n + 1)).toNat, 0, (wseq (n + 1)).toNat + 1⟩ := by
  have hge := dseq_ge4 n
  have hr : dseq n % 10 = 0 ∨ dseq n % 10 = 2 ∨ dseq n % 10 = 4 ∨ dseq n % 10 = 6
      ∨ dseq n % 10 = 8 := by have := dseq_even n; omega
  rcases hr with h | h | h | h | h
  · -- residue 0: `macro0` is stated for size `10j+10`, so `j = C/10 - 1`
    have e0 : (⟨0, 0, (dseq n).toNat, 0, (wseq n).toNat + 1⟩ : Q)
        = ⟨0, 0, 10 * ((dseq n).toNat / 10 - 1) + 10, 0, (wseq n).toNat + 1⟩ := by
      simp only [Prod.mk.injEq, true_and, and_true]; omega
    have hd1 : (dseq (n + 1)).toNat = 16 * ((dseq n).toNat / 10 - 1) + 16 := by
      rw [dseq_step, show (dseq n % 10).toNat = 0 from by simp [h],
          show ([0, 0, 4, 0, 6, 0, 10, 0, 14, 0] : List ℤ).getD 0 0 = 0 from rfl]; omega
    have hw1 : (wseq (n + 1)).toNat + 1 = (wseq n).toNat + 1 := by
      rw [wseq_step, show (dseq n % 10).toNat = 0 from by simp [h],
          show ([0, 0, 2, 0, -1, 0, 1, 0, 3, 0] : List ℤ).getD 0 0 = 0 from rfl]; omega
    rw [e0, hd1, hw1]
    exact macro0 ((dseq n).toNat / 10 - 1) ((wseq n).toNat)
  · -- residue 2: `macro2` is stated for size `10j+12`, so `j = C/10 - 1` (needs `C ≥ 12`)
    have e0 : (⟨0, 0, (dseq n).toNat, 0, (wseq n).toNat + 1⟩ : Q)
        = ⟨0, 0, 10 * ((dseq n).toNat / 10 - 1) + 12, 0, (wseq n).toNat + 1⟩ := by
      simp only [Prod.mk.injEq, true_and, and_true]; omega
    have hd1 : (dseq (n + 1)).toNat = 16 * ((dseq n).toNat / 10 - 1) + 20 := by
      rw [dseq_step, show (dseq n % 10).toNat = 2 from by simp [h],
          show ([0, 0, 4, 0, 6, 0, 10, 0, 14, 0] : List ℤ).getD 2 0 = 4 from rfl]; omega
    have hw1 : (wseq (n + 1)).toNat + 1 = (wseq n).toNat + 3 := by
      rw [wseq_step, show (dseq n % 10).toNat = 2 from by simp [h],
          show ([0, 0, 2, 0, -1, 0, 1, 0, 3, 0] : List ℤ).getD 2 0 = 2 from rfl]; omega
    rw [e0, hd1, hw1]
    exact macro2 ((dseq n).toNat / 10 - 1) ((wseq n).toNat)
  · -- residue 4: clean `10j+4`, decrement (`e -= 1`)
    have e0 : (⟨0, 0, (dseq n).toNat, 0, (wseq n).toNat + 1⟩ : Q)
        = ⟨0, 0, 10 * ((dseq n).toNat / 10) + 4, 0, (wseq n).toNat + 1⟩ := by
      simp only [Prod.mk.injEq, true_and, and_true]; omega
    have hd1 : (dseq (n + 1)).toNat = 16 * ((dseq n).toNat / 10) + 6 := by
      rw [dseq_step, show (dseq n % 10).toNat = 4 from by simp [h],
          show ([0, 0, 4, 0, 6, 0, 10, 0, 14, 0] : List ℤ).getD 4 0 = 6 from rfl]; omega
    have hwv : wseq (n + 1) = wseq n - 1 := by
      rw [wseq_step, show (dseq n % 10).toNat = 4 from by simp [h],
          show ([0, 0, 2, 0, -1, 0, 1, 0, 3, 0] : List ℤ).getD 4 0 = -1 from rfl]; omega
    have hw1 : (wseq (n + 1)).toNat + 1 = (wseq n).toNat := by rw [hwv]; omega
    rw [e0, hd1, hw1]
    exact macro4 ((dseq n).toNat / 10) ((wseq n).toNat)
  · -- residue 6: clean `10j+6` (`e += 1`)
    have e0 : (⟨0, 0, (dseq n).toNat, 0, (wseq n).toNat + 1⟩ : Q)
        = ⟨0, 0, 10 * ((dseq n).toNat / 10) + 6, 0, (wseq n).toNat + 1⟩ := by
      simp only [Prod.mk.injEq, true_and, and_true]; omega
    have hd1 : (dseq (n + 1)).toNat = 16 * ((dseq n).toNat / 10) + 10 := by
      rw [dseq_step, show (dseq n % 10).toNat = 6 from by simp [h],
          show ([0, 0, 4, 0, 6, 0, 10, 0, 14, 0] : List ℤ).getD 6 0 = 10 from rfl]; omega
    have hw1 : (wseq (n + 1)).toNat + 1 = (wseq n).toNat + 2 := by
      rw [wseq_step, show (dseq n % 10).toNat = 6 from by simp [h],
          show ([0, 0, 2, 0, -1, 0, 1, 0, 3, 0] : List ℤ).getD 6 0 = 1 from rfl]; omega
    rw [e0, hd1, hw1]
    exact macro6 ((dseq n).toNat / 10) ((wseq n).toNat)
  · -- residue 8: clean `10j+8` (`e += 3`)
    have e0 : (⟨0, 0, (dseq n).toNat, 0, (wseq n).toNat + 1⟩ : Q)
        = ⟨0, 0, 10 * ((dseq n).toNat / 10) + 8, 0, (wseq n).toNat + 1⟩ := by
      simp only [Prod.mk.injEq, true_and, and_true]; omega
    have hd1 : (dseq (n + 1)).toNat = 16 * ((dseq n).toNat / 10) + 14 := by
      rw [dseq_step, show (dseq n % 10).toNat = 8 from by simp [h],
          show ([0, 0, 4, 0, 6, 0, 10, 0, 14, 0] : List ℤ).getD 8 0 = 14 from rfl]; omega
    have hw1 : (wseq (n + 1)).toNat + 1 = (wseq n).toNat + 4 := by
      rw [wseq_step, show (dseq n % 10).toNat = 8 from by simp [h],
          show ([0, 0, 2, 0, -1, 0, 1, 0, 3, 0] : List ℤ).getD 8 0 = 3 from rfl]; omega
    rw [e0, hd1, hw1]
    exact macro8 ((dseq n).toNat / 10) ((wseq n).toNat)

/-- Reach the `n`-th canonical state, provided the walk stays `≥ 0`. -/
theorem reach_canon (n : ℕ) (hw : ∀ k, k ≤ n → wseq k ≥ 0) :
    (⟨0, 0, 4, 0, 5⟩ : Q) [fm]⊢* ⟨0, 0, (dseq n).toNat, 0, (wseq n).toNat + 1⟩ := by
  induction n with
  | zero => finish
  | succ n ih =>
    apply stepStar_trans (ih (fun k hk => hw k (by omega)))
    exact stepPlus_stepStar (canon_round n (hw n (by omega)) (hw (n + 1) (by omega)))

/-- **Main theorem.** `#152` is non-halting iff the exact `Hydra` Cryptid
`Hydra 16 10 [0,0,4,0,6,0,10,0,14,0] [0,0,2,0,-1,0,1,0,3,0] (4,4)` holds. -/
theorem nonhalt_iff_hydra :
    ¬halts fm c₀ ↔ Hydra 8 5 [0, 2, 3, 5, 7] [0, 2, -1, 1, 3] (2, 4) := by
  have hydra_iff :
      Hydra 8 5 [0, 2, 3, 5, 7] [0, 2, -1, 1, 3] (2, 4)
        ↔ ∀ n, wseq n ≥ 0 := by
    unfold Hydra
    simp only [show ((8 : ℕ) : ℤ) = 8 from Nat.cast_ofNat,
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
      rw [hm00, show wseq 0 = (4 : ℤ) from rfl] at hmneg
      omega
    have hbm1 : wseq (m - 1) ≥ 0 := hball (m - 1) (by omega)
    have hmeq : (m - 1) + 1 = m := by omega
    have hwm : wseq m
        = wseq (m - 1) + ([0, 0, 2, 0, -1, 0, 1, 0, 3, 0] : List ℤ).getD (dseq (m - 1) % 10).toNat 0 := by
      have hs := wseq_step (m - 1); rwa [hmeq] at hs
    have hdp := dseq_ge4 (m - 1)
    -- the first violation is the `c ≡ 4` step from a state with `wseq = 0` (counter `1 → 0`)
    have hr2 : dseq (m - 1) % 10 = 4 ∧ wseq (m - 1) = 0 := by
      have hr : dseq (m-1) % 10 = 0 ∨ dseq (m-1) % 10 = 2 ∨ dseq (m-1) % 10 = 4
          ∨ dseq (m-1) % 10 = 6 ∨ dseq (m-1) % 10 = 8 := by
        have := dseq_even (m-1); omega
      rcases hr with h | h | h | h | h
      · exfalso; rw [show (dseq (m-1) % 10).toNat = 0 from by simp [h],
          show ([0, 0, 2, 0, -1, 0, 1, 0, 3, 0] : List ℤ).getD 0 0 = 0 from rfl] at hwm; omega
      · exfalso; rw [show (dseq (m-1) % 10).toNat = 2 from by simp [h],
          show ([0, 0, 2, 0, -1, 0, 1, 0, 3, 0] : List ℤ).getD 2 0 = 2 from rfl] at hwm; omega
      · rw [show (dseq (m-1) % 10).toNat = 4 from by simp [h],
          show ([0, 0, 2, 0, -1, 0, 1, 0, 3, 0] : List ℤ).getD 4 0 = -1 from rfl] at hwm
        exact ⟨h, by omega⟩
      · exfalso; rw [show (dseq (m-1) % 10).toNat = 6 from by simp [h],
          show ([0, 0, 2, 0, -1, 0, 1, 0, 3, 0] : List ℤ).getD 6 0 = 1 from rfl] at hwm; omega
      · exfalso; rw [show (dseq (m-1) % 10).toNat = 8 from by simp [h],
          show ([0, 0, 2, 0, -1, 0, 1, 0, 3, 0] : List ℤ).getD 8 0 = 3 from rfl] at hwm; omega
    obtain ⟨hpar, hwm1z⟩ := hr2
    -- reach the canonical state at `m-1`, which is `(0,0, (dseq (m-1)).toNat, 0, 1)`
    have hreach := reach_canon (m - 1) (fun k hk => hball k (by omega))
    rw [show (wseq (m - 1)).toNat + 1 = 1 from by rw [hwm1z]; rfl] at hreach
    -- one more `c ≡ 4` macro reaches counter 0, giving the dead state `(0,0, (dseq m).toNat, 0, 0)`
    have hDeq : (dseq (m - 1)).toNat = 10 * ((dseq (m - 1)).toNat / 10) + 4 := by omega
    have hDm : (dseq m).toNat = 16 * ((dseq (m - 1)).toNat / 10) + 6 := by
      have hs := dseq_step (m - 1); rw [hmeq] at hs
      rw [hs, show (dseq (m-1) % 10).toNat = 4 from by simp [hpar],
          show ([0, 0, 4, 0, 6, 0, 10, 0, 14, 0] : List ℤ).getD 4 0 = 6 from rfl]; omega
    have hmac := macro4 ((dseq (m - 1)).toNat / 10) 0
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

/-!
## Relation to #151

#151's odometer is this machine's translated by one: `x₁₅₁ (n+1) = x₁₅₂ n - 1`.  That shift
relabels the digit by `d ↦ d - 1 mod 5`, which is why the two `Hydra` props differ by a
cyclic rotation of both `geo` and `walk` (`[0,2,-1,1,3]` here against `[2,-1,1,3,0]` there)
rather than by a constant — the two are the same base-5 odometer in shifted coordinates.
The walks then take the same increments one step out of phase, with #151's counter `1`
*below* this machine's, so #151's is the one that would reach `0` first and its
non-halting forces this machine's.  The converse does not follow.
-/

/-- Machine #151. -/
abbrev fm151 := Sz23_694_unofficial_151.fm

/-- The start configuration of #151. -/
abbrev c151₀ := Sz23_694_unofficial_151.c₀

/-- The change of coordinates carrying this machine's odometer onto #151's. -/
def T151 : ℤ × ℤ → ℤ × ℤ := fun q ↦ (q.1 - 1, q.2 - 1)

/-- `T151` intertwines the two `hydra_iterate` maps: one case per residue of the digit. -/
theorem key151 (p : ℤ × ℤ) :
    hydra_iterate 8 5 [1, 2, 4, 6, 7] [2, -1, 1, 3, 0] (T151 p)
      = T151 (hydra_iterate 8 5 [0, 2, 3, 5, 7] [0, 2, -1, 1, 3] p) := by
  obtain ⟨x, y⟩ := p
  simp only [T151, hydra_iterate, Prod.mk.injEq]
  rcases (show x % 5 = 0 ∨ x % 5 = 1 ∨ x % 5 = 2 ∨ x % 5 = 3 ∨ x % 5 = 4 by omega)
    with h | h | h | h | h
  · rw [show (x % 5).toNat = 0 from by omega,
        show ((x - 1) % 5).toNat = 4 from by omega,
        show (x - 1) / 5 = x / 5 - 1 from by omega,
        show ([1, 2, 4, 6, 7] : List ℤ).getD 4 0 = 7 from rfl,
        show ([2, -1, 1, 3, 0] : List ℤ).getD 4 0 = 0 from rfl,
        show ([0, 2, 3, 5, 7] : List ℤ).getD 0 0 = 0 from rfl,
        show ([0, 2, -1, 1, 3] : List ℤ).getD 0 0 = 0 from rfl]
    omega
  · rw [show (x % 5).toNat = 1 from by omega,
        show ((x - 1) % 5).toNat = 0 from by omega,
        show (x - 1) / 5 = x / 5 from by omega,
        show ([1, 2, 4, 6, 7] : List ℤ).getD 0 0 = 1 from rfl,
        show ([2, -1, 1, 3, 0] : List ℤ).getD 0 0 = 2 from rfl,
        show ([0, 2, 3, 5, 7] : List ℤ).getD 1 0 = 2 from rfl,
        show ([0, 2, -1, 1, 3] : List ℤ).getD 1 0 = 2 from rfl]
    omega
  · rw [show (x % 5).toNat = 2 from by omega,
        show ((x - 1) % 5).toNat = 1 from by omega,
        show (x - 1) / 5 = x / 5 from by omega,
        show ([1, 2, 4, 6, 7] : List ℤ).getD 1 0 = 2 from rfl,
        show ([2, -1, 1, 3, 0] : List ℤ).getD 1 0 = -1 from rfl,
        show ([0, 2, 3, 5, 7] : List ℤ).getD 2 0 = 3 from rfl,
        show ([0, 2, -1, 1, 3] : List ℤ).getD 2 0 = -1 from rfl]
    omega
  · rw [show (x % 5).toNat = 3 from by omega,
        show ((x - 1) % 5).toNat = 2 from by omega,
        show (x - 1) / 5 = x / 5 from by omega,
        show ([1, 2, 4, 6, 7] : List ℤ).getD 2 0 = 4 from rfl,
        show ([2, -1, 1, 3, 0] : List ℤ).getD 2 0 = 1 from rfl,
        show ([0, 2, 3, 5, 7] : List ℤ).getD 3 0 = 5 from rfl,
        show ([0, 2, -1, 1, 3] : List ℤ).getD 3 0 = 1 from rfl]
    omega
  · rw [show (x % 5).toNat = 4 from by omega,
        show ((x - 1) % 5).toNat = 3 from by omega,
        show (x - 1) / 5 = x / 5 from by omega,
        show ([1, 2, 4, 6, 7] : List ℤ).getD 3 0 = 6 from rfl,
        show ([2, -1, 1, 3, 0] : List ℤ).getD 3 0 = 3 from rfl,
        show ([0, 2, 3, 5, 7] : List ℤ).getD 4 0 = 7 from rfl,
        show ([0, 2, -1, 1, 3] : List ℤ).getD 4 0 = 3 from rfl]
    omega

/-- #151's walk staying `≥ 0` forces this machine's to: the former is the latter shifted
one step and lowered by `1`, so this machine's walk in fact stays `≥ 1`. -/
theorem hydra_151_imp_hydra :
    Hydra 8 5 [1, 2, 4, 6, 7] [2, -1, 1, 3, 0] (0, 1)
      → Hydra 8 5 [0, 2, 3, 5, 7] [0, 2, -1, 1, 3] (2, 4) := by
  intro h n
  have hk : ((hydra_iterate 8 5 [1, 2, 4, 6, 7] [2, -1, 1, 3, 0])^[n + 1]
      ((0 : ℤ), (1 : ℤ))).2 ≥ 0 := h (n + 1)
  rw [Function.iterate_succ_apply,
    show hydra_iterate 8 5 [1, 2, 4, 6, 7] [2, -1, 1, 3, 0] ((0 : ℤ), (1 : ℤ))
      = T151 ((2 : ℤ), (4 : ℤ)) from rfl,
    Conj.semiconj_iterate _ key151 n] at hk
  have hk' : ((hydra_iterate 8 5 [0, 2, 3, 5, 7] [0, 2, -1, 1, 3])^[n]
      ((2 : ℤ), (4 : ℤ))).2 - 1 ≥ 0 := hk
  show ((hydra_iterate 8 5 [0, 2, 3, 5, 7] [0, 2, -1, 1, 3])^[n] ((2 : ℤ), (4 : ℤ))).2 ≥ 0
  omega

/-- **If #151 never halts then neither does this machine.** -/
theorem nonhalt_151_imp_nonhalt : ¬halts fm151 c151₀ → ¬halts fm c₀ := fun h ↦
  nonhalt_iff_hydra.mpr (hydra_151_imp_hydra (Sz23_694_unofficial_151.nonhalt_iff_hydra.mp h))

end Sz23_694_unofficial_152
