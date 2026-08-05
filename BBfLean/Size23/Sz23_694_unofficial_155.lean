import BBfLean.FM
import BBfLean.Cryptid
import BBfLean.Size23.Conjugacy
import BBfLean.Size23.Sz23_694_unofficial_77
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #155: [14/15, 1/18, 11/3, 63/2, 5/7, 2/11]

Vector representation:
```
 1 -1 -1  1  0
-1 -2  0  0  0
 0 -1  0  0  1
-1  2  0  1  0
 0  0  1 -1  0
 1  0  0  0 -1
```

This Fractran program may be a Cryptid. It most likely does NOT halt.

## Orbit structure

The orbit runs through a single canonical family `(0, 0, c, 0, e)` carrying an
exponentially growing "size" register `c` (register `3`) and a slowly-growing
"carry" counter `e` (register `5`). Every canonical state maps to the next by a
clean macro-step: it is a **base-4 odometer** that multiplies `c` by about `7/4`,
with the branch selected only by `c mod 4`. Writing `c = 4m + r`:

* `c = 4m`   : `(0,0,4m,  0,e) ⊢⁺ (0,0,7m+1,0,e+1)`  (`c ↦ (7c  )/4 + 1`, `e += 1`)
* `c = 4m+1` : `(0,0,4m+1,0,e) ⊢⁺ (0,0,7m+3,0,e+2)`  (`c ↦ (7c+5)/4`,     `e += 2`)
* `c = 4m+2` : `(0,0,4m+2,0,e) ⊢⁺ (0,0,7m+4,0,e-1)`  (`c ↦ (7c+2)/4`,     `e -= 1`)
* `c = 4m+3` : `(0,0,4m+3,0,e) ⊢⁺ (0,0,7m+6,0,e  )`  (`c ↦ (7c+3)/4`,     `e += 0`)

So `c` is transformed by a "multiply-by-7/4" map and grows by a factor of about
`7/4` at every macro-step, while the carry `e` accumulates the increments
`+1 / +2 / -1 / 0` selected by `c mod 4`. The machine HALTS iff it ever reaches a
canonical state with `e = 0`: then the kick-off rule `R6` (which needs `e ≥ 1`)
cannot fire and the orbit is stuck at `(0,0,c,0,0)`, which no rule can leave.

## Why it is a Cryptid

Because `c` grows by a factor `7/4` at every step, `c → ∞` and the orbit almost
certainly never halts; the only halting route is for the carry `e` to hit `0` on a
`c ≡ 2 (mod 4)` step, the sole step that decreases `e`. Which residue class the
current `c` falls into is governed by the base-`4` digits produced by a `7/4`-map
orbit — number-theoretically as unpredictable as a Collatz orbit, with no
elementary invariant. Empirically the increments average about `+0.5` per
macro-step, so `e` has a positive average drift; simulating `200000` macro-steps
(during which `c` grows past `160000` binary digits) `e` climbs steadily to about
`10^5` and never drops below its initial value `2`. The program therefore most
likely does NOT halt, but a rigorous non-halting proof would require controlling
the residue distribution of a `7/4`-map orbit, which is intractable, so it is
treated as a Cryptid.

## What is proven (essentially complete high-level rules)

The lemmas below cover EVERY canonical state (all four residue classes of `c`), so
they simulate the machine canonical-to-canonical for arbitrarily long; the only
thing left unproven is that the carry `e` stays positive on `c ≡ 2` steps forever.

* `bootstrap` : `c₀ ⊢* (0,0,1,0,2)`, the first canonical state covered by the macros.
* `macro0` / `macro1` / `macro2` / `macro3` : the canonical → next-canonical
  macro-steps for `c ≡ 0, 1, 2, 3 (mod 4)` respectively — the complete transition
  table, each written with the carry as `f+1` so that `e ≥ 1`.

The macro-steps are assembled from the reusable phase lemmas `openR6` (the `R6`
kick-off), `walkS` (the `R4,R1,R1` super-round that consumes `c` two at a time
while building `d` and `a`), `oddtail` (the `R4,R1,R3` finish for an odd leftover
of `c`), `drainA` (the `R4,R2` interleave draining the carry `a` into `d`), `aodd`
(the `R4,R3,R3` finish for an odd leftover of `a`) and `drainD` (the `R5`
register-transfer moving `d` back into `c`).

Author: Claude Opus 4.8
Tokens used: 107608
-/

namespace Sz23_694_unofficial_155

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+1, b, c, d+1, e⟩
  | ⟨a+1, b+2, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+2, c, d+1, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a+1, b, c, d, e⟩
  | _ => none

/-- Kick-off (`R6`): with `a = b = d = 0` and `e = f+1`, one step produces `a = 1`
and drops the carry to `f`. -/
theorem openR6 : ∀ c f, (⟨0, 0, c, 0, f+1⟩ : Q) [fm]⊢ ⟨1, 0, c, 0, f⟩ := by
  intro c f; rfl

/-- Growth super-round (`R4,R1,R1` repeated): from `a = 1, b = 0`, every two units
of `c` add one to `a` and three to `d`, leaving the remainder `r` of `c` behind. -/
theorem walkS : ∀ k A r D f,
    (⟨A+1, 0, 2*k+r, D, f⟩ : Q) [fm]⊢* ⟨A+1+k, 0, r, D+3*k, f⟩ := by
  intro k; induction k with
  | zero =>
    intro A r D f
    rw [show 2*0+r = r from by ring, show A+1+0 = A+1 from by ring,
      show D+3*0 = D from by ring]; finish
  | succ k ih =>
    intro A r D f
    rw [show 2*(k+1)+r = (2*k+r)+1+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (A+1) r (D+3) f)
    rw [show (A+1)+1+k = A+1+(k+1) from by ring,
      show (D+3)+3*k = D+3*(k+1) from by ring]; finish

/-- Odd-leftover finish (`R4,R1,R3`): consumes the last unit of `c`, adding two to
`d` and one to the carry `e`. -/
theorem oddtail : ∀ k D f,
    (⟨k+1, 0, 1, D, f⟩ : Q) [fm]⊢* ⟨k+1, 0, 0, D+2, f+1⟩ := by
  intro k D f
  step fm; step fm; step fm; finish

/-- Carry drain (`R4,R2` repeated): with `b = c = 0`, every two units of `a` add one
to `d`. -/
theorem drainA : ∀ m A D g,
    (⟨A+2*m, 0, 0, D, g⟩ : Q) [fm]⊢* ⟨A, 0, 0, D+m, g⟩ := by
  intro m; induction m with
  | zero =>
    intro A D g
    rw [show A+2*0 = A from by ring, show D+0 = D from by ring]; finish
  | succ m ih =>
    intro A D g
    rw [show A+2*(m+1) = (A+2*m+1)+1 from by ring]
    step fm; step fm
    apply stepStar_trans (ih A (D+1) g)
    rw [show (D+1)+m = D+(m+1) from by ring]; finish

/-- Odd-leftover carry finish (`R4,R3,R3`): consumes the last unit of `a`, adding one
to `d` and two to the carry `e`. -/
theorem aodd : ∀ D g, (⟨1, 0, 0, D, g⟩ : Q) [fm]⊢* ⟨0, 0, 0, D+1, g+2⟩ := by
  intro D g
  step fm; step fm; step fm; finish

/-- Register-transfer drain (`R5` repeated): with `a = b = 0`, every unit of `d` is
moved into `c`. -/
theorem drainD : ∀ d c e, (⟨0, 0, c, d, e⟩ : Q) [fm]⊢* ⟨0, 0, c+d, 0, e⟩ := by
  intro d; induction d with
  | zero => intro c e; rw [show c+0 = c from by ring]; finish
  | succ d ih =>
    intro c e
    step fm
    apply stepStar_trans (ih (c+1) e)
    rw [show (c+1)+d = c+(d+1) from by ring]; finish

/-- Macro-step for `c ≡ 0 (mod 4)` (`c = 4m`): `(0,0,4m,0,f+1) ⊢⁺ (0,0,7m+1,0,f+2)`. -/
theorem macro0 : ∀ m f, (⟨0, 0, 4*m, 0, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 7*m+1, 0, f+2⟩ := by
  intro m f
  apply step_stepStar_stepPlus (openR6 (4*m) f)
  rw [show 4*m = 2*(2*m)+0 from by ring]
  apply stepStar_trans (walkS (2*m) 0 0 0 f)
  rw [show 0+1+2*m = 1+2*m from by ring, show (0:ℕ)+3*(2*m) = 6*m from by ring]
  apply stepStar_trans (drainA m 1 (6*m) f)
  rw [show 6*m+m = 7*m from by ring]
  apply stepStar_trans (aodd (7*m) f)
  apply stepStar_trans (drainD (7*m+1) 0 (f+2))
  rw [show 0+(7*m+1) = 7*m+1 from by ring]; finish

/-- Macro-step for `c ≡ 1 (mod 4)` (`c = 4m+1`): `(0,0,4m+1,0,f+1) ⊢⁺ (0,0,7m+3,0,f+3)`. -/
theorem macro1 : ∀ m f, (⟨0, 0, 4*m+1, 0, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 7*m+3, 0, f+3⟩ := by
  intro m f
  apply step_stepStar_stepPlus (openR6 (4*m+1) f)
  rw [show 4*m+1 = 2*(2*m)+1 from by ring]
  apply stepStar_trans (walkS (2*m) 0 1 0 f)
  rw [show 0+1+2*m = 2*m+1 from by ring, show (0:ℕ)+3*(2*m) = 6*m from by ring]
  apply stepStar_trans (oddtail (2*m) (6*m) f)
  rw [show 2*m+1 = 1+2*m from by ring]
  apply stepStar_trans (drainA m 1 (6*m+2) (f+1))
  rw [show (6*m+2)+m = 7*m+2 from by ring]
  apply stepStar_trans (aodd (7*m+2) (f+1))
  apply stepStar_trans (drainD (7*m+3) 0 (f+3))
  rw [show 0+(7*m+3) = 7*m+3 from by ring]; finish

/-- Macro-step for `c ≡ 2 (mod 4)` (`c = 4m+2`): `(0,0,4m+2,0,f+1) ⊢⁺ (0,0,7m+4,0,f)`. -/
theorem macro2 : ∀ m f, (⟨0, 0, 4*m+2, 0, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 7*m+4, 0, f⟩ := by
  intro m f
  apply step_stepStar_stepPlus (openR6 (4*m+2) f)
  rw [show 4*m+2 = 2*(2*m+1)+0 from by ring]
  apply stepStar_trans (walkS (2*m+1) 0 0 0 f)
  rw [show 0+1+(2*m+1) = 0+2*(m+1) from by ring,
    show (0:ℕ)+3*(2*m+1) = 6*m+3 from by ring]
  apply stepStar_trans (drainA (m+1) 0 (6*m+3) f)
  rw [show (6*m+3)+(m+1) = 7*m+4 from by ring]
  apply stepStar_trans (drainD (7*m+4) 0 f)
  rw [show 0+(7*m+4) = 7*m+4 from by ring]; finish

/-- Macro-step for `c ≡ 3 (mod 4)` (`c = 4m+3`): `(0,0,4m+3,0,f+1) ⊢⁺ (0,0,7m+6,0,f+1)`. -/
theorem macro3 : ∀ m f, (⟨0, 0, 4*m+3, 0, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 7*m+6, 0, f+1⟩ := by
  intro m f
  apply step_stepStar_stepPlus (openR6 (4*m+3) f)
  rw [show 4*m+3 = 2*(2*m+1)+1 from by ring]
  apply stepStar_trans (walkS (2*m+1) 0 1 0 f)
  rw [show 0+1+(2*m+1) = (2*m+1)+1 from by ring,
    show (0:ℕ)+3*(2*m+1) = 6*m+3 from by ring]
  apply stepStar_trans (oddtail (2*m+1) (6*m+3) f)
  rw [show (2*m+1)+1 = 0+2*(m+1) from by ring, show (6*m+3)+2 = 6*m+5 from by ring]
  apply stepStar_trans (drainA (m+1) 0 (6*m+5) (f+1))
  rw [show (6*m+5)+(m+1) = 7*m+6 from by ring]
  apply stepStar_trans (drainD (7*m+6) 0 (f+1))
  rw [show 0+(7*m+6) = 7*m+6 from by ring]; finish

/-- Opening: `c₀` reaches the first canonical state `(0,0,1,0,2)`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 1, 0, 2⟩ : Q) := by
  execute fm 4

-- ============================================================
-- Connecting the FM to the `Hydra` Cryptid formulation
-- ============================================================

/-- Canonical size sequence `c` (kept as `ℤ` so it matches `hydra_iterate` on the nose):
`c ↦ 7·(c/4) + [1,3,4,6][c%4]`, starting at `c = 1`. -/
def dseq : ℕ → ℤ
  | 0 => 1
  | n + 1 => 7 * (dseq n / 4) + ([1, 3, 4, 6] : List ℤ).getD (dseq n % 4).toNat 0

/-- Canonical random walk `y = e - 1` (`e` the counter), starting at `y = 1` (`e = 2`). -/
def wseq : ℕ → ℤ
  | 0 => 1
  | n + 1 => wseq n + ([1, 2, -1, 0] : List ℤ).getD (dseq n % 4).toNat 0

theorem dseq_step (n : ℕ) :
    dseq (n + 1) = 7 * (dseq n / 4) + ([1, 3, 4, 6] : List ℤ).getD (dseq n % 4).toNat 0 := rfl

theorem wseq_step (n : ℕ) :
    wseq (n + 1) = wseq n + ([1, 2, -1, 0] : List ℤ).getD (dseq n % 4).toNat 0 := rfl

/-- The size stays `≥ 1`. -/
theorem dseq_pos : ∀ n, dseq n ≥ 1 := by
  intro n
  induction n with
  | zero => decide
  | succ n ih =>
    have hr : dseq n % 4 = 0 ∨ dseq n % 4 = 1 ∨ dseq n % 4 = 2 ∨ dseq n % 4 = 3 := by omega
    rcases hr with h | h | h | h
    · rw [dseq_step, show (dseq n % 4).toNat = 0 from by simp [h],
          show ([1, 3, 4, 6] : List ℤ).getD 0 0 = 1 from rfl]; omega
    · rw [dseq_step, show (dseq n % 4).toNat = 1 from by simp [h],
          show ([1, 3, 4, 6] : List ℤ).getD 1 0 = 3 from rfl]; omega
    · rw [dseq_step, show (dseq n % 4).toNat = 2 from by simp [h],
          show ([1, 3, 4, 6] : List ℤ).getD 2 0 = 4 from rfl]; omega
    · rw [dseq_step, show (dseq n % 4).toNat = 3 from by simp [h],
          show ([1, 3, 4, 6] : List ℤ).getD 3 0 = 6 from rfl]; omega

/-- Iterating `hydra_iterate 7 4 [1,3,4,6] [1,2,-1,0]` from `(1, 1)` produces `(dseq n, wseq n)`.
Because `dseq`/`wseq` are defined by exactly the same recurrence, this is definitional. -/
theorem iterate_eq : ∀ n,
    (hydra_iterate 7 4 [1, 3, 4, 6] [1, 2, -1, 0])^[n] (1, 1) = (dseq n, wseq n) := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih]; rfl

/-- Canonical → next-canonical FM transition, keyed on `c mod 4`. The canonical state is
`(0, 0, dseq n, 0, e)` with counter `e = (wseq n).toNat + 1`. -/
theorem canon_round (n : ℕ) (h0 : wseq n ≥ 0) (h1 : wseq (n + 1) ≥ 0) :
    (⟨0, 0, (dseq n).toNat, 0, (wseq n).toNat + 1⟩ : Q) [fm]⊢⁺
    ⟨0, 0, (dseq (n + 1)).toNat, 0, (wseq (n + 1)).toNat + 1⟩ := by
  have hdp := dseq_pos n
  have hr : dseq n % 4 = 0 ∨ dseq n % 4 = 1 ∨ dseq n % 4 = 2 ∨ dseq n % 4 = 3 := by omega
  rcases hr with h | h | h | h
  · have e0 : (⟨0, 0, (dseq n).toNat, 0, (wseq n).toNat + 1⟩ : Q)
        = ⟨0, 0, 4 * ((dseq n).toNat / 4), 0, (wseq n).toNat + 1⟩ := by
      simp only [Prod.mk.injEq, true_and, and_true]; omega
    have hd1 : (dseq (n + 1)).toNat = 7 * ((dseq n).toNat / 4) + 1 := by
      rw [dseq_step, show (dseq n % 4).toNat = 0 from by simp [h],
          show ([1, 3, 4, 6] : List ℤ).getD 0 0 = 1 from rfl]; omega
    have hw1 : (wseq (n + 1)).toNat + 1 = (wseq n).toNat + 2 := by
      rw [wseq_step, show (dseq n % 4).toNat = 0 from by simp [h],
          show ([1, 2, -1, 0] : List ℤ).getD 0 0 = 1 from rfl]; omega
    rw [e0, hd1, hw1]
    exact macro0 ((dseq n).toNat / 4) ((wseq n).toNat)
  · have e0 : (⟨0, 0, (dseq n).toNat, 0, (wseq n).toNat + 1⟩ : Q)
        = ⟨0, 0, 4 * ((dseq n).toNat / 4) + 1, 0, (wseq n).toNat + 1⟩ := by
      simp only [Prod.mk.injEq, true_and, and_true]; omega
    have hd1 : (dseq (n + 1)).toNat = 7 * ((dseq n).toNat / 4) + 3 := by
      rw [dseq_step, show (dseq n % 4).toNat = 1 from by simp [h],
          show ([1, 3, 4, 6] : List ℤ).getD 1 0 = 3 from rfl]; omega
    have hw1 : (wseq (n + 1)).toNat + 1 = (wseq n).toNat + 3 := by
      rw [wseq_step, show (dseq n % 4).toNat = 1 from by simp [h],
          show ([1, 2, -1, 0] : List ℤ).getD 1 0 = 2 from rfl]; omega
    rw [e0, hd1, hw1]
    exact macro1 ((dseq n).toNat / 4) ((wseq n).toNat)
  · have e0 : (⟨0, 0, (dseq n).toNat, 0, (wseq n).toNat + 1⟩ : Q)
        = ⟨0, 0, 4 * ((dseq n).toNat / 4) + 2, 0, (wseq n).toNat + 1⟩ := by
      simp only [Prod.mk.injEq, true_and, and_true]; omega
    have hd1 : (dseq (n + 1)).toNat = 7 * ((dseq n).toNat / 4) + 4 := by
      rw [dseq_step, show (dseq n % 4).toNat = 2 from by simp [h],
          show ([1, 3, 4, 6] : List ℤ).getD 2 0 = 4 from rfl]; omega
    have hwv : wseq (n + 1) = wseq n - 1 := by
      rw [wseq_step, show (dseq n % 4).toNat = 2 from by simp [h],
          show ([1, 2, -1, 0] : List ℤ).getD 2 0 = -1 from rfl]; omega
    have hw1 : (wseq (n + 1)).toNat + 1 = (wseq n).toNat := by rw [hwv]; omega
    rw [e0, hd1, hw1]
    exact macro2 ((dseq n).toNat / 4) ((wseq n).toNat)
  · have e0 : (⟨0, 0, (dseq n).toNat, 0, (wseq n).toNat + 1⟩ : Q)
        = ⟨0, 0, 4 * ((dseq n).toNat / 4) + 3, 0, (wseq n).toNat + 1⟩ := by
      simp only [Prod.mk.injEq, true_and, and_true]; omega
    have hd1 : (dseq (n + 1)).toNat = 7 * ((dseq n).toNat / 4) + 6 := by
      rw [dseq_step, show (dseq n % 4).toNat = 3 from by simp [h],
          show ([1, 3, 4, 6] : List ℤ).getD 3 0 = 6 from rfl]; omega
    have hw1 : (wseq (n + 1)).toNat + 1 = (wseq n).toNat + 1 := by
      rw [wseq_step, show (dseq n % 4).toNat = 3 from by simp [h],
          show ([1, 2, -1, 0] : List ℤ).getD 3 0 = 0 from rfl]; omega
    rw [e0, hd1, hw1]
    exact macro3 ((dseq n).toNat / 4) ((wseq n).toNat)

/-- Reach the `n`-th canonical state, provided the walk stays `≥ 0`. -/
theorem reach_canon (n : ℕ) (hw : ∀ k, k ≤ n → wseq k ≥ 0) :
    (⟨0, 0, 1, 0, 2⟩ : Q) [fm]⊢* ⟨0, 0, (dseq n).toNat, 0, (wseq n).toNat + 1⟩ := by
  induction n with
  | zero => finish
  | succ n ih =>
    apply stepStar_trans (ih (fun k hk => hw k (by omega)))
    exact stepPlus_stepStar (canon_round n (hw n (by omega)) (hw (n + 1) (by omega)))

/-- **Main theorem.** `#155` is non-halting iff the exact `Hydra` Cryptid
`Hydra 7 4 [1,3,4,6] [1,2,-1,0] (1,1)` holds. -/
theorem nonhalt_iff_hydra : ¬halts fm c₀ ↔ Hydra 7 4 [1, 3, 4, 6] [1, 2, -1, 0] (1, 1) := by
  have hydra_iff : Hydra 7 4 [1, 3, 4, 6] [1, 2, -1, 0] (1, 1) ↔ ∀ n, wseq n ≥ 0 := by
    unfold Hydra
    simp only [show ((7 : ℕ) : ℤ) = 7 from Nat.cast_ofNat,
      show ((4 : ℕ) : ℤ) = 4 from Nat.cast_ofNat]
    constructor
    · intro h n; have hn := h n; rw [iterate_eq n] at hn; exact hn
    · intro h n; rw [iterate_eq n]; exact h n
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
    -- the first violation is the `c ≡ 2` step from a state with `wseq = 0` (counter `1 → 0`)
    have hwm : wseq m = wseq (m - 1) + ([1, 2, -1, 0] : List ℤ).getD (dseq (m - 1) % 4).toNat 0 := by
      have hs := wseq_step (m - 1); rwa [hmeq] at hs
    have hdp := dseq_pos (m - 1)
    have hr2 : dseq (m - 1) % 4 = 2 ∧ wseq (m - 1) = 0 := by
      have hr : dseq (m-1) % 4 = 0 ∨ dseq (m-1) % 4 = 1 ∨ dseq (m-1) % 4 = 2 ∨ dseq (m-1) % 4 = 3 := by omega
      rcases hr with h | h | h | h
      · exfalso; rw [show (dseq (m-1) % 4).toNat = 0 from by simp [h],
          show ([1, 2, -1, 0] : List ℤ).getD 0 0 = 1 from rfl] at hwm; omega
      · exfalso; rw [show (dseq (m-1) % 4).toNat = 1 from by simp [h],
          show ([1, 2, -1, 0] : List ℤ).getD 1 0 = 2 from rfl] at hwm; omega
      · rw [show (dseq (m-1) % 4).toNat = 2 from by simp [h],
          show ([1, 2, -1, 0] : List ℤ).getD 2 0 = -1 from rfl] at hwm
        exact ⟨h, by omega⟩
      · exfalso; rw [show (dseq (m-1) % 4).toNat = 3 from by simp [h],
          show ([1, 2, -1, 0] : List ℤ).getD 3 0 = 0 from rfl] at hwm; omega
    obtain ⟨hpar, hwm1z⟩ := hr2
    -- reach the canonical state at `m-1`, which is `(0,0, (dseq (m-1)).toNat, 0, 1)`
    have hreach := reach_canon (m - 1) (fun k hk => hball k (by omega))
    rw [show (wseq (m - 1)).toNat + 1 = 1 from by rw [hwm1z]; rfl] at hreach
    -- one more `c ≡ 2` macro reaches counter 0, giving the dead state `(0,0, (dseq m).toNat, 0, 0)`
    have hDeq : (dseq (m - 1)).toNat = 4 * ((dseq (m - 1)).toNat / 4) + 2 := by omega
    have hDm : (dseq m).toNat = 7 * ((dseq (m - 1)).toNat / 4) + 4 := by
      have hs := dseq_step (m - 1); rw [hmeq] at hs
      rw [hs, show (dseq (m-1) % 4).toNat = 2 from by simp [hpar],
          show ([1, 3, 4, 6] : List ℤ).getD 2 0 = 4 from rfl]; omega
    have hmac := macro2 ((dseq (m - 1)).toNat / 4) 0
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
## Relation to #77

This machine's odometer is #77's translated by one, one step in: `x₁₅₅ n = x₇₇ (n+1) - 1`.
The shift relabels the digit by `d ↦ d - 1 mod 4`, so the two `Hydra` props differ by a
cyclic rotation of both `geo` and `walk` (`[1,2,-1,0]` here against `[0,1,2,-1]` there).
The taxonomy notes that #77 and #11 "share the walk `[0,1,2,-1]` but differ in `geo_offset`
by a constant"; the relation to *this* machine is the other kind, a rotation, and it is an
exact conjugacy rather than a mere resemblance.

Unlike the `#218 ⟹ #304`, `#159 ⟹ #48` and `#151 ⟹ #152` reductions, here the two counters
line up with **no gap**: `y₁₅₅ n = y₇₇ (n+1)`, and #77's discarded first value `y₇₇ 0 = 0`
is `≥ 0` outright.  So the two walks are non-negative together and this is a genuine
equivalence — the two machines are the same Cryptid.
-/

/-- Machine #77. -/
abbrev fm77 := Sz23_694_unofficial_77.fm

/-- The start configuration of #77. -/
abbrev c77₀ := Sz23_694_unofficial_77.c₀

/-- The change of coordinates carrying #77's odometer onto this machine's. -/
def T77 : ℤ × ℤ → ℤ × ℤ := fun q ↦ (q.1 - 1, q.2)

/-- `T77` intertwines the two `hydra_iterate` maps: one case per residue of the digit. -/
theorem key77 (p : ℤ × ℤ) :
    hydra_iterate 7 4 [1, 3, 4, 6] [1, 2, -1, 0] (T77 p)
      = T77 (hydra_iterate 7 4 [0, 2, 4, 5] [0, 1, 2, -1] p) := by
  obtain ⟨x, y⟩ := p
  simp only [T77, hydra_iterate, Prod.mk.injEq]
  rcases (show x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 by omega) with h | h | h | h
  · rw [show (x % 4).toNat = 0 from by omega,
        show ((x - 1) % 4).toNat = 3 from by omega,
        show (x - 1) / 4 = x / 4 - 1 from by omega,
        show ([1, 3, 4, 6] : List ℤ).getD 3 0 = 6 from rfl,
        show ([1, 2, -1, 0] : List ℤ).getD 3 0 = 0 from rfl,
        show ([0, 2, 4, 5] : List ℤ).getD 0 0 = 0 from rfl,
        show ([0, 1, 2, -1] : List ℤ).getD 0 0 = 0 from rfl]
    omega
  · rw [show (x % 4).toNat = 1 from by omega,
        show ((x - 1) % 4).toNat = 0 from by omega,
        show (x - 1) / 4 = x / 4 from by omega,
        show ([1, 3, 4, 6] : List ℤ).getD 0 0 = 1 from rfl,
        show ([1, 2, -1, 0] : List ℤ).getD 0 0 = 1 from rfl,
        show ([0, 2, 4, 5] : List ℤ).getD 1 0 = 2 from rfl,
        show ([0, 1, 2, -1] : List ℤ).getD 1 0 = 1 from rfl]
    omega
  · rw [show (x % 4).toNat = 2 from by omega,
        show ((x - 1) % 4).toNat = 1 from by omega,
        show (x - 1) / 4 = x / 4 from by omega,
        show ([1, 3, 4, 6] : List ℤ).getD 1 0 = 3 from rfl,
        show ([1, 2, -1, 0] : List ℤ).getD 1 0 = 2 from rfl,
        show ([0, 2, 4, 5] : List ℤ).getD 2 0 = 4 from rfl,
        show ([0, 1, 2, -1] : List ℤ).getD 2 0 = 2 from rfl]
    omega
  · rw [show (x % 4).toNat = 3 from by omega,
        show ((x - 1) % 4).toNat = 2 from by omega,
        show (x - 1) / 4 = x / 4 from by omega,
        show ([1, 3, 4, 6] : List ℤ).getD 2 0 = 4 from rfl,
        show ([1, 2, -1, 0] : List ℤ).getD 2 0 = -1 from rfl,
        show ([0, 2, 4, 5] : List ℤ).getD 3 0 = 5 from rfl,
        show ([0, 1, 2, -1] : List ℤ).getD 3 0 = -1 from rfl]
    omega

/-- This machine's walk *is* #77's, re-indexed: `y₁₅₅ n = y₇₇ (n+1)`. -/
theorem walk_eq_77 (n : ℕ) :
    ((hydra_iterate 7 4 [1, 3, 4, 6] [1, 2, -1, 0])^[n] ((1 : ℤ), (1 : ℤ))).2
      = ((hydra_iterate 7 4 [0, 2, 4, 5] [0, 1, 2, -1])^[n + 1] ((1 : ℤ), (0 : ℤ))).2 := by
  rw [show ((1 : ℤ), (1 : ℤ))
        = T77 (hydra_iterate 7 4 [0, 2, 4, 5] [0, 1, 2, -1] ((1 : ℤ), (0 : ℤ))) from rfl,
    Conj.semiconj_iterate _ key77 n, ← Function.iterate_succ_apply]
  rfl

/-- The two walks are non-negative together: the only value of #77's walk this machine's
does not see is `y₇₇ 0 = 0`, which is `≥ 0` anyway. -/
theorem hydra_iff_hydra77 :
    Hydra 7 4 [1, 3, 4, 6] [1, 2, -1, 0] (1, 1)
      ↔ Hydra 7 4 [0, 2, 4, 5] [0, 1, 2, -1] (1, 0) := by
  constructor
  · intro h n
    rcases n with _ | k
    · decide
    · have hk : ((hydra_iterate 7 4 [1, 3, 4, 6] [1, 2, -1, 0])^[k]
          ((1 : ℤ), (1 : ℤ))).2 ≥ 0 := h k
      show ((hydra_iterate 7 4 [0, 2, 4, 5] [0, 1, 2, -1])^[k + 1] ((1 : ℤ), (0 : ℤ))).2 ≥ 0
      rw [← walk_eq_77 k]; exact hk
  · intro h n
    have hk : ((hydra_iterate 7 4 [0, 2, 4, 5] [0, 1, 2, -1])^[n + 1]
        ((1 : ℤ), (0 : ℤ))).2 ≥ 0 := h (n + 1)
    show ((hydra_iterate 7 4 [1, 3, 4, 6] [1, 2, -1, 0])^[n] ((1 : ℤ), (1 : ℤ))).2 ≥ 0
    rw [walk_eq_77 n]; exact hk

/-- **This machine halts iff #77 halts.** -/
theorem halts_iff_77 : halts fm c₀ ↔ halts fm77 c77₀ :=
  not_iff_not.mp
    (nonhalt_iff_hydra.trans
      (hydra_iff_hydra77.trans Sz23_694_unofficial_77.nonhalt_iff_hydra.symm))

end Sz23_694_unofficial_155
