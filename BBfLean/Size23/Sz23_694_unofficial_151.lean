import BBfLean.FM
import BBfLean.Cryptid
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #151: [14/15, 1/12, 11/3, 63/2, 5/7, 2/11]

Vector representation:
```
 1 -1 -1  1  0
-2 -1  0  0  0
 0 -1  0  0  1
-1  2  0  1  0
 0  0  1 -1  0
 1  0  0  0 -1
```

This Fractran program may be a Cryptid. It most likely does NOT halt.

## Orbit structure

The orbit runs through a single canonical family `(0, 0, 0, d, e)` carrying an
exponentially growing "size" counter `d` (register `4`, always odd) and a slowly
growing "carry" counter `e` (register `5`). Every canonical state maps to the next
by a clean macro-step whose branch depends only on `d mod 10`:

* `d = 10m+1` : `(0,0,0,10m+1,e) ⊢⁺ (0,0,0,16m+3, e+2)`  (`e += 2`)
* `d = 10m+3` : `(0,0,0,10m+3,e) ⊢⁺ (0,0,0,16m+5, e-1)`  (`e -= 1`)
* `d = 10m+5` : `(0,0,0,10m+5,e) ⊢⁺ (0,0,0,16m+9, e+1)`  (`e += 1`)
* `d = 10m+7` : `(0,0,0,10m+7,e) ⊢⁺ (0,0,0,16m+13,e+3)`  (`e += 3`)
* `d = 10m+9` : `(0,0,0,10m+9,e) ⊢⁺ (0,0,0,16m+15,e)`    (`e += 0`)

So `d` is transformed by a piecewise "multiply-by-8/5" map (`d ↦ ≈ 1.6 d`) and grows
without bound, while the carry `e` accumulates the increments `+2 / -1 / +1 / +3 / 0`
selected by the base-`5` digit `d mod 10`. The machine HALTS iff it ever reaches a
canonical state with `e = 0`, because then, after `R5` drains `d` into `c`, the
kick-off rule `R6` (which needs `e ≥ 1`) cannot fire and the orbit gets stuck at the
dead state `(0,0,d,0,0)`.

## Why it is a Cryptid

Because `d` grows by a factor `≈ 8/5` at every step, `d → ∞` and the orbit almost
certainly never halts; the only halting route is for the carry `e` to hit `0` on a
`d ≡ 3 (mod 10)` step, the sole step that decreases `e`. Which residue class the
current `d` falls into is governed by the base-`5` digits produced by an `8/5`-map
orbit — number-theoretically as unpredictable as a Collatz orbit, with no elementary
invariant. Empirically the odd residues `d mod 10` equidistribute (`≈ 0.20` each over
`200000` macro-steps), so `e` has a positive average drift of about `+1` per
macro-step; simulating `200000` macro-steps (during which `d` grows past `40000`
decimal digits) `e` climbs steadily to about `199030` and never drops below its
initial value `2`. The program therefore most likely does NOT halt, but a rigorous
non-halting proof would require controlling the residue distribution of an `8/5`-map
orbit, which is intractable, so it is treated as a Cryptid.

## What is proven (essentially complete high-level rules)

The lemmas below cover EVERY canonical state (all five odd residue classes of `d`
mod `10`), so they simulate the machine canonical-to-canonical for arbitrarily long;
the only thing left unproven is that the carry `e` stays positive on `d ≡ 3` steps
forever.

* `bootstrap` : `c₀ ⊢* (0,0,0,1,2)`, the first canonical state covered by the macros.
* `macro1` / `macro3` / `macro5` / `macro7` / `macro9` : the canonical → next-canonical
  macro-steps for `d ≡ 1, 3, 5, 7, 9 (mod 10)` respectively — the complete table.

The macro-steps are assembled from the reusable phase lemmas `drain5` (the `R5`
register-transfer draining `d` into `c`), `superround` (the `R1,R1,R4` interleave that
rebuilds `a` and `d` from `c` two units of `c` at a time) and `block5` (the `R2,R4,R2`
super-round draining the carry `a` five units at a time), followed by a short
residue-specific tail.

Author: Claude Opus 4.8
Tokens used: 124356
-/

namespace Sz23_694_unofficial_151

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+1, b, c, d+1, e⟩
  | ⟨a+2, b+1, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+2, c, d+1, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a+1, b, c, d, e⟩
  | _ => none

/-- Register-transfer drain (`R5` repeated): with `a = b = 0`, every unit of `d` is
moved into `c`. -/
theorem drain5 : ∀ d c e, (⟨0, 0, c, d, e⟩ : Q) [fm]⊢* ⟨0, 0, c+d, 0, e⟩ := by
  intro d; induction d with
  | zero => intro c e; rw [show c+0 = c from by ring]; finish
  | succ d ih =>
    intro c e
    step fm
    apply stepStar_trans (ih (c+1) e)
    rw [show (c+1)+d = c+(d+1) from by ring]; finish

/-- Growth interleave (`R1,R1,R4` repeated): with `b = 2`, every two units of `c` add
one to `a` and three to `d`. -/
theorem superround : ∀ k a c d e, (⟨a, 2, c+2*k, d, e⟩ : Q) [fm]⊢* ⟨a+k, 2, c, d+3*k, e⟩ := by
  intro k; induction k with
  | zero =>
    intro a c d e
    rw [show c+2*0 = c from by ring, show a+0 = a from by ring, show d+3*0 = d from by ring]
    finish
  | succ k ih =>
    intro a c d e
    rw [show c+2*(k+1) = ((c+2*k)+1)+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (a+1) c (d+3) e)
    rw [show a+1+k = a+(k+1) from by ring, show (d+3)+3*k = d+3*(k+1) from by ring]
    finish

/-- Carry drain super-round (`R2,R4,R2` repeated): with `b = 1`, `c = 0`, every five
units of `a` add one to `d`. -/
theorem block5 : ∀ k a d e, (⟨a+5*k, 1, 0, d, e⟩ : Q) [fm]⊢* ⟨a, 1, 0, d+k, e⟩ := by
  intro k; induction k with
  | zero => intro a d e; rw [show a+5*0 = a from by ring, show d+0 = d from by ring]; finish
  | succ k ih =>
    intro a d e
    rw [show a+5*(k+1) = (((a+5*k)+3)+1)+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih a (d+1) e)
    rw [show (d+1)+k = d+(k+1) from by ring]; finish

/-- Macro-step for `d ≡ 1 (mod 10)`: `(0,0,0,10m+1,f+1) ⊢⁺ (0,0,0,16m+3,f+3)`. -/
theorem macro1 : ∀ m f, (⟨0, 0, 0, 10*m+1, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 16*m+3, f+3⟩ := by
  intro m f
  apply stepStar_stepPlus_stepPlus (drain5 (10*m+1) 0 (f+1))
  simp only [Nat.zero_add]
  step fm; step fm
  rw [show (10*m+1 : ℕ) = 1+2*(5*m) from by ring]
  apply stepStar_trans (superround (5*m) 0 1 1 f)
  simp only [Nat.zero_add]
  step fm
  rw [show (5*m+1 : ℕ) = 1+5*m from by ring, show (1+3*(5*m))+1 = 2+3*(5*m) from by ring]
  apply stepStar_trans (block5 m 1 (2+3*(5*m)) f)
  rw [show (2+3*(5*m))+m = 16*m+2 from by ring]
  step fm; step fm; step fm; step fm
  rw [show (16*m+2)+1 = 16*m+3 from by ring]; finish

/-- Macro-step for `d ≡ 3 (mod 10)`: `(0,0,0,10m+3,f+1) ⊢⁺ (0,0,0,16m+5,f)`. -/
theorem macro3 : ∀ m f, (⟨0, 0, 0, 10*m+3, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 16*m+5, f⟩ := by
  intro m f
  apply stepStar_stepPlus_stepPlus (drain5 (10*m+3) 0 (f+1))
  simp only [Nat.zero_add]
  step fm; step fm
  rw [show (10*m+3 : ℕ) = 1+2*(5*m+1) from by ring]
  apply stepStar_trans (superround (5*m+1) 0 1 1 f)
  simp only [Nat.zero_add]
  step fm
  rw [show (5*m+1+1 : ℕ) = 2+5*m from by ring, show (1+3*(5*m+1))+1 = 2+3*(5*m+1) from by ring]
  apply stepStar_trans (block5 m 2 (2+3*(5*m+1)) f)
  rw [show (2+3*(5*m+1))+m = 16*m+5 from by ring]
  step fm
  finish

/-- Macro-step for `d ≡ 5 (mod 10)`: `(0,0,0,10m+5,f+1) ⊢⁺ (0,0,0,16m+9,f+2)`. -/
theorem macro5 : ∀ m f, (⟨0, 0, 0, 10*m+5, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 16*m+9, f+2⟩ := by
  intro m f
  apply stepStar_stepPlus_stepPlus (drain5 (10*m+5) 0 (f+1))
  simp only [Nat.zero_add]
  step fm; step fm
  rw [show (10*m+5 : ℕ) = 1+2*(5*m+2) from by ring]
  apply stepStar_trans (superround (5*m+2) 0 1 1 f)
  simp only [Nat.zero_add]
  step fm
  rw [show (5*m+2+1 : ℕ) = 3+5*m from by ring, show (1+3*(5*m+2))+1 = 2+3*(5*m+2) from by ring]
  apply stepStar_trans (block5 m 3 (2+3*(5*m+2)) f)
  rw [show (2+3*(5*m+2))+m = 16*m+8 from by ring]
  step fm; step fm; step fm; step fm
  rw [show (16*m+8)+1 = 16*m+9 from by ring]; finish

/-- Macro-step for `d ≡ 7 (mod 10)`: `(0,0,0,10m+7,f+1) ⊢⁺ (0,0,0,16m+13,f+4)`. -/
theorem macro7 : ∀ m f, (⟨0, 0, 0, 10*m+7, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 16*m+13, f+4⟩ := by
  intro m f
  apply stepStar_stepPlus_stepPlus (drain5 (10*m+7) 0 (f+1))
  simp only [Nat.zero_add]
  step fm; step fm
  rw [show (10*m+7 : ℕ) = 1+2*(5*m+3) from by ring]
  apply stepStar_trans (superround (5*m+3) 0 1 1 f)
  simp only [Nat.zero_add]
  step fm
  rw [show (5*m+3+1 : ℕ) = 4+5*m from by ring, show (1+3*(5*m+3))+1 = 2+3*(5*m+3) from by ring]
  apply stepStar_trans (block5 m 4 (2+3*(5*m+3)) f)
  rw [show (2+3*(5*m+3))+m = 16*m+11 from by ring]
  step fm; step fm; step fm; step fm; step fm; step fm; step fm
  rw [show (16*m+11)+1+1 = 16*m+13 from by ring]; finish

/-- Macro-step for `d ≡ 9 (mod 10)`: `(0,0,0,10m+9,f+1) ⊢⁺ (0,0,0,16m+15,f+1)`. -/
theorem macro9 : ∀ m f, (⟨0, 0, 0, 10*m+9, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 16*m+15, f+1⟩ := by
  intro m f
  apply stepStar_stepPlus_stepPlus (drain5 (10*m+9) 0 (f+1))
  simp only [Nat.zero_add]
  step fm; step fm
  rw [show (10*m+9 : ℕ) = 1+2*(5*m+4) from by ring]
  apply stepStar_trans (superround (5*m+4) 0 1 1 f)
  simp only [Nat.zero_add]
  step fm
  rw [show (5*m+4+1 : ℕ) = 0+5*(m+1) from by ring, show (1+3*(5*m+4))+1 = 2+3*(5*m+4) from by ring]
  apply stepStar_trans (block5 (m+1) 0 (2+3*(5*m+4)) f)
  rw [show (2+3*(5*m+4))+(m+1) = 16*m+15 from by ring]
  step fm
  finish

/-- Opening: `c₀` reaches the first canonical state `(0,0,0,1,2)`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 0, 1, 2⟩ : Q) := by
  execute fm 3

-- ============================================================
-- Connecting the FM to the `Hydra` Cryptid formulation
-- ============================================================

/-- Canonical size sequence `d` (kept as `ℤ` so it matches `hydra_iterate` on the nose):
`d ↦ 16·(d/10) + [_,3,_,5,_,9,_,13,_,15][d%10]`, starting at `d = 1`. `d` is always odd, so only
the residues `1, 3, 5, 7, 9 (mod 10)` occur. -/
def dseq : ℕ → ℤ
  | 0 => 1
  | n + 1 => 16 * (dseq n / 10) + ([0, 3, 0, 5, 0, 9, 0, 13, 0, 15] : List ℤ).getD (dseq n % 10).toNat 0

/-- Canonical random walk `y = e - 1` (`e` the carry counter), starting at `y = 1` (`e = 2`). -/
def wseq : ℕ → ℤ
  | 0 => 1
  | n + 1 => wseq n + ([0, 2, 0, -1, 0, 1, 0, 3, 0, 0] : List ℤ).getD (dseq n % 10).toNat 0

theorem dseq_step (n : ℕ) :
    dseq (n + 1) = 16 * (dseq n / 10) + ([0, 3, 0, 5, 0, 9, 0, 13, 0, 15] : List ℤ).getD (dseq n % 10).toNat 0 := rfl

theorem wseq_step (n : ℕ) :
    wseq (n + 1) = wseq n + ([0, 2, 0, -1, 0, 1, 0, 3, 0, 0] : List ℤ).getD (dseq n % 10).toNat 0 := rfl

/-- The size stays odd, so only residues `1, 3, 5, 7, 9 (mod 10)` occur (no even macro needed). -/
theorem dseq_odd : ∀ n, dseq n % 2 = 1 := by
  intro n
  induction n with
  | zero => decide
  | succ n ih =>
    have hr : dseq n % 10 = 1 ∨ dseq n % 10 = 3 ∨ dseq n % 10 = 5 ∨ dseq n % 10 = 7 ∨ dseq n % 10 = 9 := by omega
    rcases hr with h | h | h | h | h
    · rw [dseq_step, show (dseq n % 10).toNat = 1 from by simp [h],
          show ([0, 3, 0, 5, 0, 9, 0, 13, 0, 15] : List ℤ).getD 1 0 = 3 from rfl]; omega
    · rw [dseq_step, show (dseq n % 10).toNat = 3 from by simp [h],
          show ([0, 3, 0, 5, 0, 9, 0, 13, 0, 15] : List ℤ).getD 3 0 = 5 from rfl]; omega
    · rw [dseq_step, show (dseq n % 10).toNat = 5 from by simp [h],
          show ([0, 3, 0, 5, 0, 9, 0, 13, 0, 15] : List ℤ).getD 5 0 = 9 from rfl]; omega
    · rw [dseq_step, show (dseq n % 10).toNat = 7 from by simp [h],
          show ([0, 3, 0, 5, 0, 9, 0, 13, 0, 15] : List ℤ).getD 7 0 = 13 from rfl]; omega
    · rw [dseq_step, show (dseq n % 10).toNat = 9 from by simp [h],
          show ([0, 3, 0, 5, 0, 9, 0, 13, 0, 15] : List ℤ).getD 9 0 = 15 from rfl]; omega

/-- The size stays `≥ 1`. -/
theorem dseq_pos : ∀ n, dseq n ≥ 1 := by
  intro n
  induction n with
  | zero => decide
  | succ n ih =>
    have hr : dseq n % 10 = 1 ∨ dseq n % 10 = 3 ∨ dseq n % 10 = 5 ∨ dseq n % 10 = 7 ∨ dseq n % 10 = 9 := by
      have := dseq_odd n; omega
    rcases hr with h | h | h | h | h
    · rw [dseq_step, show (dseq n % 10).toNat = 1 from by simp [h],
          show ([0, 3, 0, 5, 0, 9, 0, 13, 0, 15] : List ℤ).getD 1 0 = 3 from rfl]; omega
    · rw [dseq_step, show (dseq n % 10).toNat = 3 from by simp [h],
          show ([0, 3, 0, 5, 0, 9, 0, 13, 0, 15] : List ℤ).getD 3 0 = 5 from rfl]; omega
    · rw [dseq_step, show (dseq n % 10).toNat = 5 from by simp [h],
          show ([0, 3, 0, 5, 0, 9, 0, 13, 0, 15] : List ℤ).getD 5 0 = 9 from rfl]; omega
    · rw [dseq_step, show (dseq n % 10).toNat = 7 from by simp [h],
          show ([0, 3, 0, 5, 0, 9, 0, 13, 0, 15] : List ℤ).getD 7 0 = 13 from rfl]; omega
    · rw [dseq_step, show (dseq n % 10).toNat = 9 from by simp [h],
          show ([0, 3, 0, 5, 0, 9, 0, 13, 0, 15] : List ℤ).getD 9 0 = 15 from rfl]; omega

/-- Iterating `hydra_iterate 16 10 [0,3,0,5,0,9,0,13,0,15] [0,2,0,-1,0,1,0,3,0,0]` from `(1, 1)`
produces `(dseq n, wseq n)`. Because `dseq`/`wseq` are defined by the same recurrence, this is
definitional. -/
theorem iterate_eq : ∀ n,
    (hydra_iterate 16 10 [0, 3, 0, 5, 0, 9, 0, 13, 0, 15] [0, 2, 0, -1, 0, 1, 0, 3, 0, 0])^[n] (1, 1)
      = (dseq n, wseq n) := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih]; rfl

/-- Iterating the gcd-reduced `hydra_iterate 8 5 [1,2,4,6,7] [2,-1,1,3,0]` from `(0, 1)` produces
`((dseq n - 1)/2, wseq n)`. Writing the (always odd) size as `dseq n = 2·u+1`, the base-10 odometer
on `dseq` becomes the base-5 odometer on `u = (dseq n - 1)/2`. -/
theorem iterate_eq_s : ∀ n,
    (hydra_iterate 8 5 [1, 2, 4, 6, 7] [2, -1, 1, 3, 0])^[n] (0, 1) = ((dseq n - 1) / 2, wseq n) := by
  intro n
  induction n with
  | zero => simp [dseq, wseq]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    have hod := dseq_odd n
    have hdp := dseq_pos n
    simp only [hydra_iterate]
    rw [dseq_step, wseq_step]
    have hr : (dseq n - 1) / 2 % 5 = 0 ∨ (dseq n - 1) / 2 % 5 = 1 ∨ (dseq n - 1) / 2 % 5 = 2
        ∨ (dseq n - 1) / 2 % 5 = 3 ∨ (dseq n - 1) / 2 % 5 = 4 := by omega
    rcases hr with h | h | h | h | h
    · rw [show ((dseq n - 1) / 2 % 5).toNat = 0 from by omega,
          show (dseq n % 10).toNat = 1 from by omega,
          show ([1, 2, 4, 6, 7] : List ℤ).getD 0 0 = 1 from rfl,
          show ([2, -1, 1, 3, 0] : List ℤ).getD 0 0 = 2 from rfl,
          show ([0, 3, 0, 5, 0, 9, 0, 13, 0, 15] : List ℤ).getD 1 0 = 3 from rfl,
          show ([0, 2, 0, -1, 0, 1, 0, 3, 0, 0] : List ℤ).getD 1 0 = 2 from rfl]
      rw [Prod.mk.injEq]; exact ⟨by omega, by omega⟩
    · rw [show ((dseq n - 1) / 2 % 5).toNat = 1 from by omega,
          show (dseq n % 10).toNat = 3 from by omega,
          show ([1, 2, 4, 6, 7] : List ℤ).getD 1 0 = 2 from rfl,
          show ([2, -1, 1, 3, 0] : List ℤ).getD 1 0 = -1 from rfl,
          show ([0, 3, 0, 5, 0, 9, 0, 13, 0, 15] : List ℤ).getD 3 0 = 5 from rfl,
          show ([0, 2, 0, -1, 0, 1, 0, 3, 0, 0] : List ℤ).getD 3 0 = -1 from rfl]
      rw [Prod.mk.injEq]; exact ⟨by omega, by omega⟩
    · rw [show ((dseq n - 1) / 2 % 5).toNat = 2 from by omega,
          show (dseq n % 10).toNat = 5 from by omega,
          show ([1, 2, 4, 6, 7] : List ℤ).getD 2 0 = 4 from rfl,
          show ([2, -1, 1, 3, 0] : List ℤ).getD 2 0 = 1 from rfl,
          show ([0, 3, 0, 5, 0, 9, 0, 13, 0, 15] : List ℤ).getD 5 0 = 9 from rfl,
          show ([0, 2, 0, -1, 0, 1, 0, 3, 0, 0] : List ℤ).getD 5 0 = 1 from rfl]
      rw [Prod.mk.injEq]; exact ⟨by omega, by omega⟩
    · rw [show ((dseq n - 1) / 2 % 5).toNat = 3 from by omega,
          show (dseq n % 10).toNat = 7 from by omega,
          show ([1, 2, 4, 6, 7] : List ℤ).getD 3 0 = 6 from rfl,
          show ([2, -1, 1, 3, 0] : List ℤ).getD 3 0 = 3 from rfl,
          show ([0, 3, 0, 5, 0, 9, 0, 13, 0, 15] : List ℤ).getD 7 0 = 13 from rfl,
          show ([0, 2, 0, -1, 0, 1, 0, 3, 0, 0] : List ℤ).getD 7 0 = 3 from rfl]
      rw [Prod.mk.injEq]; exact ⟨by omega, by omega⟩
    · rw [show ((dseq n - 1) / 2 % 5).toNat = 4 from by omega,
          show (dseq n % 10).toNat = 9 from by omega,
          show ([1, 2, 4, 6, 7] : List ℤ).getD 4 0 = 7 from rfl,
          show ([2, -1, 1, 3, 0] : List ℤ).getD 4 0 = 0 from rfl,
          show ([0, 3, 0, 5, 0, 9, 0, 13, 0, 15] : List ℤ).getD 9 0 = 15 from rfl,
          show ([0, 2, 0, -1, 0, 1, 0, 3, 0, 0] : List ℤ).getD 9 0 = 0 from rfl]
      rw [Prod.mk.injEq]; exact ⟨by omega, by omega⟩

/-- Canonical → next-canonical FM transition, keyed on `d mod 10` (only `1, 3, 5, 7, 9` occur). -/
theorem canon_round (n : ℕ) (h0 : wseq n ≥ 0) (h1 : wseq (n + 1) ≥ 0) :
    (⟨0, 0, 0, (dseq n).toNat, (wseq n).toNat + 1⟩ : Q) [fm]⊢⁺
    ⟨0, 0, 0, (dseq (n + 1)).toNat, (wseq (n + 1)).toNat + 1⟩ := by
  have hdp := dseq_pos n
  have hr : dseq n % 10 = 1 ∨ dseq n % 10 = 3 ∨ dseq n % 10 = 5 ∨ dseq n % 10 = 7 ∨ dseq n % 10 = 9 := by
    have := dseq_odd n; omega
  rcases hr with h | h | h | h | h
  · have e0 : (⟨0, 0, 0, (dseq n).toNat, (wseq n).toNat + 1⟩ : Q)
        = ⟨0, 0, 0, 10 * ((dseq n).toNat / 10) + 1, (wseq n).toNat + 1⟩ := by
      simp only [Prod.mk.injEq, true_and, and_true]; omega
    have hd1 : (dseq (n + 1)).toNat = 16 * ((dseq n).toNat / 10) + 3 := by
      rw [dseq_step, show (dseq n % 10).toNat = 1 from by simp [h],
          show ([0, 3, 0, 5, 0, 9, 0, 13, 0, 15] : List ℤ).getD 1 0 = 3 from rfl]; omega
    have hw1 : (wseq (n + 1)).toNat + 1 = (wseq n).toNat + 3 := by
      rw [wseq_step, show (dseq n % 10).toNat = 1 from by simp [h],
          show ([0, 2, 0, -1, 0, 1, 0, 3, 0, 0] : List ℤ).getD 1 0 = 2 from rfl]; omega
    rw [e0, hd1, hw1]
    exact macro1 ((dseq n).toNat / 10) ((wseq n).toNat)
  · have e0 : (⟨0, 0, 0, (dseq n).toNat, (wseq n).toNat + 1⟩ : Q)
        = ⟨0, 0, 0, 10 * ((dseq n).toNat / 10) + 3, (wseq n).toNat + 1⟩ := by
      simp only [Prod.mk.injEq, true_and, and_true]; omega
    have hd1 : (dseq (n + 1)).toNat = 16 * ((dseq n).toNat / 10) + 5 := by
      rw [dseq_step, show (dseq n % 10).toNat = 3 from by simp [h],
          show ([0, 3, 0, 5, 0, 9, 0, 13, 0, 15] : List ℤ).getD 3 0 = 5 from rfl]; omega
    have hwv : wseq (n + 1) = wseq n - 1 := by
      rw [wseq_step, show (dseq n % 10).toNat = 3 from by simp [h],
          show ([0, 2, 0, -1, 0, 1, 0, 3, 0, 0] : List ℤ).getD 3 0 = -1 from rfl]; omega
    have hw1 : (wseq (n + 1)).toNat + 1 = (wseq n).toNat := by rw [hwv]; omega
    rw [e0, hd1, hw1]
    exact macro3 ((dseq n).toNat / 10) ((wseq n).toNat)
  · have e0 : (⟨0, 0, 0, (dseq n).toNat, (wseq n).toNat + 1⟩ : Q)
        = ⟨0, 0, 0, 10 * ((dseq n).toNat / 10) + 5, (wseq n).toNat + 1⟩ := by
      simp only [Prod.mk.injEq, true_and, and_true]; omega
    have hd1 : (dseq (n + 1)).toNat = 16 * ((dseq n).toNat / 10) + 9 := by
      rw [dseq_step, show (dseq n % 10).toNat = 5 from by simp [h],
          show ([0, 3, 0, 5, 0, 9, 0, 13, 0, 15] : List ℤ).getD 5 0 = 9 from rfl]; omega
    have hw1 : (wseq (n + 1)).toNat + 1 = (wseq n).toNat + 2 := by
      rw [wseq_step, show (dseq n % 10).toNat = 5 from by simp [h],
          show ([0, 2, 0, -1, 0, 1, 0, 3, 0, 0] : List ℤ).getD 5 0 = 1 from rfl]; omega
    rw [e0, hd1, hw1]
    exact macro5 ((dseq n).toNat / 10) ((wseq n).toNat)
  · have e0 : (⟨0, 0, 0, (dseq n).toNat, (wseq n).toNat + 1⟩ : Q)
        = ⟨0, 0, 0, 10 * ((dseq n).toNat / 10) + 7, (wseq n).toNat + 1⟩ := by
      simp only [Prod.mk.injEq, true_and, and_true]; omega
    have hd1 : (dseq (n + 1)).toNat = 16 * ((dseq n).toNat / 10) + 13 := by
      rw [dseq_step, show (dseq n % 10).toNat = 7 from by simp [h],
          show ([0, 3, 0, 5, 0, 9, 0, 13, 0, 15] : List ℤ).getD 7 0 = 13 from rfl]; omega
    have hw1 : (wseq (n + 1)).toNat + 1 = (wseq n).toNat + 4 := by
      rw [wseq_step, show (dseq n % 10).toNat = 7 from by simp [h],
          show ([0, 2, 0, -1, 0, 1, 0, 3, 0, 0] : List ℤ).getD 7 0 = 3 from rfl]; omega
    rw [e0, hd1, hw1]
    exact macro7 ((dseq n).toNat / 10) ((wseq n).toNat)
  · have e0 : (⟨0, 0, 0, (dseq n).toNat, (wseq n).toNat + 1⟩ : Q)
        = ⟨0, 0, 0, 10 * ((dseq n).toNat / 10) + 9, (wseq n).toNat + 1⟩ := by
      simp only [Prod.mk.injEq, true_and, and_true]; omega
    have hd1 : (dseq (n + 1)).toNat = 16 * ((dseq n).toNat / 10) + 15 := by
      rw [dseq_step, show (dseq n % 10).toNat = 9 from by simp [h],
          show ([0, 3, 0, 5, 0, 9, 0, 13, 0, 15] : List ℤ).getD 9 0 = 15 from rfl]; omega
    have hw1 : (wseq (n + 1)).toNat + 1 = (wseq n).toNat + 1 := by
      rw [wseq_step, show (dseq n % 10).toNat = 9 from by simp [h],
          show ([0, 2, 0, -1, 0, 1, 0, 3, 0, 0] : List ℤ).getD 9 0 = 0 from rfl]; omega
    rw [e0, hd1, hw1]
    exact macro9 ((dseq n).toNat / 10) ((wseq n).toNat)

/-- Reach the `n`-th canonical state, provided the walk stays `≥ 0`. -/
theorem reach_canon (n : ℕ) (hw : ∀ k, k ≤ n → wseq k ≥ 0) :
    (⟨0, 0, 0, 1, 2⟩ : Q) [fm]⊢* ⟨0, 0, 0, (dseq n).toNat, (wseq n).toNat + 1⟩ := by
  induction n with
  | zero => finish
  | succ n ih =>
    apply stepStar_trans (ih (fun k hk => hw k (by omega)))
    exact stepPlus_stepStar (canon_round n (hw n (by omega)) (hw (n + 1) (by omega)))

/-- **Main theorem.** `#151` is non-halting iff the exact `Hydra` Cryptid
`Hydra 16 10 [0,3,0,5,0,9,0,13,0,15] [0,2,0,-1,0,1,0,3,0,0] (1,1)` holds. -/
theorem nonhalt_iff_hydra :
    ¬halts fm c₀ ↔ Hydra 8 5 [1, 2, 4, 6, 7] [2, -1, 1, 3, 0] (0, 1) := by
  have hydra_iff :
      Hydra 8 5 [1, 2, 4, 6, 7] [2, -1, 1, 3, 0] (0, 1)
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
      rw [hm00, show wseq 0 = (1 : ℤ) from rfl] at hmneg
      omega
    have hbm1 : wseq (m - 1) ≥ 0 := hball (m - 1) (by omega)
    have hmeq : (m - 1) + 1 = m := by omega
    have hwm : wseq m
        = wseq (m - 1) + ([0, 2, 0, -1, 0, 1, 0, 3, 0, 0] : List ℤ).getD (dseq (m - 1) % 10).toNat 0 := by
      have hs := wseq_step (m - 1); rwa [hmeq] at hs
    have hdp := dseq_pos (m - 1)
    -- the first violation is the `d ≡ 3` step from a state with `wseq = 0` (counter `1 → 0`)
    have hr2 : dseq (m - 1) % 10 = 3 ∧ wseq (m - 1) = 0 := by
      have hr : dseq (m-1) % 10 = 1 ∨ dseq (m-1) % 10 = 3 ∨ dseq (m-1) % 10 = 5
          ∨ dseq (m-1) % 10 = 7 ∨ dseq (m-1) % 10 = 9 := by
        have := dseq_odd (m-1); omega
      rcases hr with h | h | h | h | h
      · exfalso; rw [show (dseq (m-1) % 10).toNat = 1 from by simp [h],
          show ([0, 2, 0, -1, 0, 1, 0, 3, 0, 0] : List ℤ).getD 1 0 = 2 from rfl] at hwm; omega
      · rw [show (dseq (m-1) % 10).toNat = 3 from by simp [h],
          show ([0, 2, 0, -1, 0, 1, 0, 3, 0, 0] : List ℤ).getD 3 0 = -1 from rfl] at hwm
        exact ⟨h, by omega⟩
      · exfalso; rw [show (dseq (m-1) % 10).toNat = 5 from by simp [h],
          show ([0, 2, 0, -1, 0, 1, 0, 3, 0, 0] : List ℤ).getD 5 0 = 1 from rfl] at hwm; omega
      · exfalso; rw [show (dseq (m-1) % 10).toNat = 7 from by simp [h],
          show ([0, 2, 0, -1, 0, 1, 0, 3, 0, 0] : List ℤ).getD 7 0 = 3 from rfl] at hwm; omega
      · exfalso; rw [show (dseq (m-1) % 10).toNat = 9 from by simp [h],
          show ([0, 2, 0, -1, 0, 1, 0, 3, 0, 0] : List ℤ).getD 9 0 = 0 from rfl] at hwm; omega
    obtain ⟨hpar, hwm1z⟩ := hr2
    -- reach the canonical state at `m-1`, which is `(0,0,0, (dseq (m-1)).toNat, 1)`
    have hreach := reach_canon (m - 1) (fun k hk => hball k (by omega))
    rw [show (wseq (m - 1)).toNat + 1 = 1 from by rw [hwm1z]; rfl] at hreach
    -- one more `d ≡ 3` macro reaches counter 0, then `R5` drains the size to a dead state
    have hDeq : (dseq (m - 1)).toNat = 10 * ((dseq (m - 1)).toNat / 10) + 3 := by omega
    have hDm : (dseq m).toNat = 16 * ((dseq (m - 1)).toNat / 10) + 5 := by
      have hs := dseq_step (m - 1); rw [hmeq] at hs
      rw [hs, show (dseq (m-1) % 10).toNat = 3 from by simp [hpar],
          show ([0, 3, 0, 5, 0, 9, 0, 13, 0, 15] : List ℤ).getD 3 0 = 5 from rfl]; omega
    have hmac := macro3 ((dseq (m - 1)).toNat / 10) 0
    rw [Nat.zero_add, ← hDeq, ← hDm] at hmac
    have hdrain := drain5 (dseq m).toNat 0 0
    rw [Nat.zero_add] at hdrain
    have hchain : c₀ [fm]⊢* (⟨0, 0, (dseq m).toNat, 0, 0⟩ : Q) :=
      stepStar_trans bootstrap
        (stepStar_trans hreach (stepStar_trans (stepPlus_stepStar hmac) hdrain))
    exact hnh (stepStar_halts hchain
      (halted_halts (show halted fm (⟨0, 0, (dseq m).toNat, 0, 0⟩ : Q) from rfl)))
  · -- Backward: if the walk never goes negative, the machine never halts.
    intro hw
    apply stepStar_not_halts_not_halts bootstrap
    apply progress_nonhalt_simple (fm := fm) (A := ℕ)
      (fun n => (⟨0, 0, 0, (dseq n).toNat, (wseq n).toNat + 1⟩ : Q)) 0
    intro n
    exact ⟨n + 1, canon_round n (hw n) (hw (n + 1))⟩

end Sz23_694_unofficial_151
