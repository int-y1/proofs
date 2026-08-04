import BBfLean.FM
import BBfLean.Cryptid
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #317: [4/15, 1/18, 63/2, 11/3, 5/7, 2/11]

Vector representation:
```
 2 -1 -1  0  0
-1 -2  0  0  0
-1  2  0  1  0
 0 -1  0  0  1
 0  0  1 -1  0
 1  0  0  0 -1
```

This Fractran program may be a Cryptid.

## Orbit structure

The orbit runs through a single canonical family `(0, 0, 0, d, e)` carrying an
exponentially growing "size" `d` and a slowly-moving counter `e`. Every canonical
state with `e ≥ 1` maps to the next canonical state by a clean macro-step whose
behaviour depends only on `d mod 4` (writing `d = 4m + r`):

* `r = 0` : `(0,0,0,4m,  e+1) ⊢⁺ (0,0,0,5m+1,e+2)`  (`d ↦ 5m+1`, `e += 1`)
* `r = 1` : `(0,0,0,4m+1,e+1) ⊢⁺ (0,0,0,5m+2,e+1)`  (`d ↦ 5m+2`, `e += 0`)
* `r = 2` : `(0,0,0,4m+2,e+1) ⊢⁺ (0,0,0,5m+3,e)`    (`d ↦ 5m+3`, `e -= 1`)
* `r = 3` : `(0,0,0,4m+3,e+1) ⊢⁺ (0,0,0,5m+5,e+3)`  (`d ↦ 5m+5`, `e += 2`)

So `d` is transformed by a "multiply-by-5/4 base-4 odometer" and grows like
`(5/4)ⁿ`, while `e` accumulates increments `+1 / +0 / -1 / +2` selected by the
current base-4 digit of `d`. The `d`-recurrence is autonomous (independent of `e`);
`e` is a pure accumulator over the digit sequence of the `d`-orbit. The machine
HALTS iff it ever reaches a canonical state `(0,0,0,d,0)`, i.e. iff the counter `e`
ever hits `0`.

## Why it is a Cryptid

Whether `e` ever reaches `0` is governed by the base-4 digit sequence of an
exponentially growing orbit, a Collatz-like statement with no elementary
invariant: the obvious lower-bound induction on `e` fails exactly at the
`d ≡ 2 (mod 4)` digits (where `e` decreases), and any finite-state potential is
defeated because the digit at step `n+1` depends on `d mod 4ⁿ`, so the residues
are not eventually periodic. Empirically `e` has positive average drift (`≈ +0.5`
per macro-step); simulating `2·10⁵` macro-steps (during which `d` grows past
`10⁴` decimal digits) `e` climbs steadily, reaching `1` exactly once at the very
start (`d=3, e=1`, immediately followed by the `+2` digit) and never once hitting
`0`. The program therefore most likely does NOT halt, but a rigorous non-halting
proof would require controlling the base-4 digit distribution of the orbit, which
is intractable, so it is treated as a Cryptid.

## What is proven (essentially complete high-level rules)

The lemmas below cover EVERY canonical state (all four residue classes), so they
simulate the machine canonical-to-canonical for arbitrarily long; the only thing
left unproven is that the counter `e` stays positive forever.

* `bootstrap` : `c₀ ⊢* (0,0,0,1,2)`, the first canonical state.
* `macro0` / `macro1` / `macro2` / `macro3` : the canonical → next-canonical
  macro-steps for `d ≡ 0, 1, 2, 3 (mod 4)` respectively — the complete table.

The macro-steps are assembled from the reusable phase lemmas `ddrain` (the `R5`
register-transfer `d → c`), `srchain` (the `R3,R1,R1` growth super-round) and
`bd0` / `bd1` (the `R3,R2` drain super-rounds keeping `b = 0` resp. `b = 1`).

Author: Claude
Tokens used: 112713
-/

namespace Sz23_694_unofficial_317

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b+2, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+2, c, d+1, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a+1, b, c, d, e⟩
  | _ => none

/-- Opening: `c₀ = (1,0,0,0,0)` reaches the first canonical state `(0,0,0,1,2)`
(index `d = 1`, counter `e = 2`) via `R3,R4,R4`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 0, 1, 2⟩ : Q) := by
  execute fm 3

/-- Register-transfer drain (`R5` repeated): move register `d` into `c`. -/
theorem ddrain : ∀ D C e, (⟨0, 0, C, D, e⟩ : Q) [fm]⊢* ⟨0, 0, C+D, 0, e⟩ := by
  intro D; induction D with
  | zero => intro C e; rw [show C+0 = C from by ring]; finish
  | succ D ih =>
    intro C e
    step fm
    apply stepStar_trans (ih (C+1) e)
    rw [show (C+1)+D = C+(D+1) from by ring]; finish

/-- Growth super-round (`R3,R1,R1`): with `b = 0` and `a ≥ 1`, each pair of units
of `c` is consumed, adding `3` to `a` and `1` to `d`. -/
theorem srchain : ∀ k a c d e, (⟨a+1, 0, c+2*k, d, e⟩ : Q) [fm]⊢* ⟨a+3*k+1, 0, c, d+k, e⟩ := by
  intro k; induction k with
  | zero =>
    intro a c d e
    rw [show c+2*0 = c from by ring, show a+3*0+1 = a+1 from by ring, show d+0 = d from by ring]
    finish
  | succ k ih =>
    intro a c d e
    rw [show c+2*(k+1) = (c+2*k)+2 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (a+3) c (d+1) e)
    rw [show (a+3)+3*k+1 = a+3*(k+1)+1 from by ring, show (d+1)+k = d+(k+1) from by ring]
    finish

/-- Drain super-round (`R3,R2`) keeping `b = 0`: with `c = 0`, every two units of
`a` are consumed, adding `1` to `d`. -/
theorem bd0 : ∀ k a d e, (⟨a+2*k, 0, 0, d, e⟩ : Q) [fm]⊢* ⟨a, 0, 0, d+k, e⟩ := by
  intro k; induction k with
  | zero => intro a d e; rw [show a+2*0 = a from by ring, show d+0 = d from by ring]; finish
  | succ k ih =>
    intro a d e
    rw [show a+2*(k+1) = (a+2*k)+2 from by ring]
    step fm; step fm
    apply stepStar_trans (ih a (d+1) e)
    rw [show (d+1)+k = d+(k+1) from by ring]; finish

/-- Drain super-round (`R3,R2`) keeping `b = 1`: with `c = 0`, every two units of
`a` are consumed, adding `1` to `d`. -/
theorem bd1 : ∀ k a d e, (⟨a+2*k, 1, 0, d, e⟩ : Q) [fm]⊢* ⟨a, 1, 0, d+k, e⟩ := by
  intro k; induction k with
  | zero => intro a d e; rw [show a+2*0 = a from by ring, show d+0 = d from by ring]; finish
  | succ k ih =>
    intro a d e
    rw [show a+2*(k+1) = (a+2*k)+2 from by ring]
    step fm; step fm
    apply stepStar_trans (ih a (d+1) e)
    rw [show (d+1)+k = d+(k+1) from by ring]; finish

/-- Macro-step for `d ≡ 0 (mod 4)`: `(0,0,0,4m,e+1) ⊢⁺ (0,0,0,5m+1,e+2)`. -/
theorem macro0 : ∀ m e, (⟨0, 0, 0, 4*m, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 5*m+1, e+2⟩ := by
  intro m e
  have hd := ddrain (4*m) 0 (e+1)
  rw [show (0:ℕ)+4*m = 4*m from by ring] at hd
  apply stepStar_stepPlus_stepPlus hd
  step fm
  have hs := srchain (2*m) 0 0 0 e
  rw [show (0:ℕ)+1 = 1 from by ring, show (0:ℕ)+2*(2*m) = 4*m from by ring,
      show (0:ℕ)+3*(2*m)+1 = 6*m+1 from by ring, show (0:ℕ)+2*m = 2*m from by ring] at hs
  apply stepStar_trans hs
  have hb := bd0 (3*m) 1 (2*m) e
  rw [show (1:ℕ)+2*(3*m) = 6*m+1 from by ring, show (2*m)+3*m = 5*m from by ring] at hb
  apply stepStar_trans hb
  step fm; step fm; step fm
  finish

/-- Macro-step for `d ≡ 1 (mod 4)`: `(0,0,0,4m+1,e+1) ⊢⁺ (0,0,0,5m+2,e+1)`. -/
theorem macro1 : ∀ m e, (⟨0, 0, 0, 4*m+1, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 5*m+2, e+1⟩ := by
  intro m e
  have hd := ddrain (4*m+1) 0 (e+1)
  rw [show (0:ℕ)+(4*m+1) = 4*m+1 from by ring] at hd
  apply stepStar_stepPlus_stepPlus hd
  step fm
  have hs := srchain (2*m) 0 1 0 e
  rw [show (0:ℕ)+1 = 1 from by ring, show (1:ℕ)+2*(2*m) = 4*m+1 from by ring,
      show (0:ℕ)+3*(2*m)+1 = 6*m+1 from by ring, show (0:ℕ)+2*m = 2*m from by ring] at hs
  apply stepStar_trans hs
  step fm; step fm
  have hb := bd1 (3*m+1) 0 (2*m+1) e
  rw [show (0:ℕ)+2*(3*m+1) = 6*m+2 from by ring, show (2*m+1)+(3*m+1) = 5*m+2 from by ring] at hb
  apply stepStar_trans hb
  step fm
  finish

/-- Macro-step for `d ≡ 2 (mod 4)`: `(0,0,0,4m+2,e+1) ⊢⁺ (0,0,0,5m+3,e)`. -/
theorem macro2 : ∀ m e, (⟨0, 0, 0, 4*m+2, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 5*m+3, e⟩ := by
  intro m e
  have hd := ddrain (4*m+2) 0 (e+1)
  rw [show (0:ℕ)+(4*m+2) = 4*m+2 from by ring] at hd
  apply stepStar_stepPlus_stepPlus hd
  step fm
  have hs := srchain (2*m+1) 0 0 0 e
  rw [show (0:ℕ)+1 = 1 from by ring, show (0:ℕ)+2*(2*m+1) = 4*m+2 from by ring,
      show (0:ℕ)+3*(2*m+1)+1 = 6*m+4 from by ring, show (0:ℕ)+(2*m+1) = 2*m+1 from by ring] at hs
  apply stepStar_trans hs
  have hb := bd0 (3*m+2) 0 (2*m+1) e
  rw [show (0:ℕ)+2*(3*m+2) = 6*m+4 from by ring, show (2*m+1)+(3*m+2) = 5*m+3 from by ring] at hb
  apply stepStar_trans hb
  finish

/-- Macro-step for `d ≡ 3 (mod 4)`: `(0,0,0,4m+3,e+1) ⊢⁺ (0,0,0,5m+5,e+3)`. -/
theorem macro3 : ∀ m e, (⟨0, 0, 0, 4*m+3, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 5*m+5, e+3⟩ := by
  intro m e
  have hd := ddrain (4*m+3) 0 (e+1)
  rw [show (0:ℕ)+(4*m+3) = 4*m+3 from by ring] at hd
  apply stepStar_stepPlus_stepPlus hd
  step fm
  have hs := srchain (2*m+1) 0 1 0 e
  rw [show (0:ℕ)+1 = 1 from by ring, show (1:ℕ)+2*(2*m+1) = 4*m+3 from by ring,
      show (0:ℕ)+3*(2*m+1)+1 = 6*m+4 from by ring, show (0:ℕ)+(2*m+1) = 2*m+1 from by ring] at hs
  apply stepStar_trans hs
  step fm; step fm
  have hb := bd1 (3*m+2) 1 (2*m+2) e
  rw [show (1:ℕ)+2*(3*m+2) = 6*m+5 from by ring, show (2*m+2)+(3*m+2) = 5*m+4 from by ring] at hb
  apply stepStar_trans hb
  step fm; step fm; step fm; step fm
  finish

-- ============================================================
-- Connecting the FM to the `Hydra` Cryptid formulation
-- ============================================================

/-- Canonical size sequence `d` (kept as `ℤ` so it matches `hydra_iterate` on the nose):
`d ↦ 5·(d/4) + [1,2,3,5][d%4]`, starting at `d = 1`. -/
def dseq : ℕ → ℤ
  | 0 => 1
  | n + 1 => 5 * (dseq n / 4) + ([1, 2, 3, 5] : List ℤ).getD (dseq n % 4).toNat 0

/-- Canonical random walk `y = e - 1` (`e` the counter), starting at `y = 1` (`e = 2`). -/
def wseq : ℕ → ℤ
  | 0 => 1
  | n + 1 => wseq n + ([1, 0, -1, 2] : List ℤ).getD (dseq n % 4).toNat 0

theorem dseq_step (n : ℕ) :
    dseq (n + 1) = 5 * (dseq n / 4) + ([1, 2, 3, 5] : List ℤ).getD (dseq n % 4).toNat 0 := rfl

theorem wseq_step (n : ℕ) :
    wseq (n + 1) = wseq n + ([1, 0, -1, 2] : List ℤ).getD (dseq n % 4).toNat 0 := rfl

/-- The size stays `≥ 1`. -/
theorem dseq_pos : ∀ n, dseq n ≥ 1 := by
  intro n
  induction n with
  | zero => decide
  | succ n ih =>
    have hr : dseq n % 4 = 0 ∨ dseq n % 4 = 1 ∨ dseq n % 4 = 2 ∨ dseq n % 4 = 3 := by omega
    rcases hr with h | h | h | h
    · rw [dseq_step, show (dseq n % 4).toNat = 0 from by simp [h],
          show ([1, 2, 3, 5] : List ℤ).getD 0 0 = 1 from rfl]; omega
    · rw [dseq_step, show (dseq n % 4).toNat = 1 from by simp [h],
          show ([1, 2, 3, 5] : List ℤ).getD 1 0 = 2 from rfl]; omega
    · rw [dseq_step, show (dseq n % 4).toNat = 2 from by simp [h],
          show ([1, 2, 3, 5] : List ℤ).getD 2 0 = 3 from rfl]; omega
    · rw [dseq_step, show (dseq n % 4).toNat = 3 from by simp [h],
          show ([1, 2, 3, 5] : List ℤ).getD 3 0 = 5 from rfl]; omega

/-- Iterating `hydra_iterate 5 4 [1,2,3,5] [1,0,-1,2]` from `(1, 1)` produces `(dseq n, wseq n)`.
Because `dseq`/`wseq` are defined by exactly the same recurrence, this is definitional. -/
theorem iterate_eq : ∀ n,
    (hydra_iterate 5 4 [1, 2, 3, 5] [1, 0, -1, 2])^[n] (1, 1) = (dseq n, wseq n) := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih]; rfl

/-- Canonical → next-canonical FM transition, keyed on `d mod 4`. -/
theorem canon_round (n : ℕ) (h0 : wseq n ≥ 0) (h1 : wseq (n + 1) ≥ 0) :
    (⟨0, 0, 0, (dseq n).toNat, (wseq n).toNat + 1⟩ : Q) [fm]⊢⁺
    ⟨0, 0, 0, (dseq (n + 1)).toNat, (wseq (n + 1)).toNat + 1⟩ := by
  have hdp := dseq_pos n
  have hr : dseq n % 4 = 0 ∨ dseq n % 4 = 1 ∨ dseq n % 4 = 2 ∨ dseq n % 4 = 3 := by omega
  rcases hr with h | h | h | h
  · have e0 : (⟨0, 0, 0, (dseq n).toNat, (wseq n).toNat + 1⟩ : Q)
        = ⟨0, 0, 0, 4 * ((dseq n).toNat / 4), (wseq n).toNat + 1⟩ := by
      simp only [Prod.mk.injEq, true_and, and_true]; omega
    have hd1 : (dseq (n + 1)).toNat = 5 * ((dseq n).toNat / 4) + 1 := by
      rw [dseq_step, show (dseq n % 4).toNat = 0 from by simp [h],
          show ([1, 2, 3, 5] : List ℤ).getD 0 0 = 1 from rfl]; omega
    have hw1 : (wseq (n + 1)).toNat + 1 = (wseq n).toNat + 2 := by
      rw [wseq_step, show (dseq n % 4).toNat = 0 from by simp [h],
          show ([1, 0, -1, 2] : List ℤ).getD 0 0 = 1 from rfl]; omega
    rw [e0, hd1, hw1]
    exact macro0 ((dseq n).toNat / 4) ((wseq n).toNat)
  · have e0 : (⟨0, 0, 0, (dseq n).toNat, (wseq n).toNat + 1⟩ : Q)
        = ⟨0, 0, 0, 4 * ((dseq n).toNat / 4) + 1, (wseq n).toNat + 1⟩ := by
      simp only [Prod.mk.injEq, true_and, and_true]; omega
    have hd1 : (dseq (n + 1)).toNat = 5 * ((dseq n).toNat / 4) + 2 := by
      rw [dseq_step, show (dseq n % 4).toNat = 1 from by simp [h],
          show ([1, 2, 3, 5] : List ℤ).getD 1 0 = 2 from rfl]; omega
    have hw1 : (wseq (n + 1)).toNat + 1 = (wseq n).toNat + 1 := by
      rw [wseq_step, show (dseq n % 4).toNat = 1 from by simp [h],
          show ([1, 0, -1, 2] : List ℤ).getD 1 0 = 0 from rfl]; omega
    rw [e0, hd1, hw1]
    exact macro1 ((dseq n).toNat / 4) ((wseq n).toNat)
  · have e0 : (⟨0, 0, 0, (dseq n).toNat, (wseq n).toNat + 1⟩ : Q)
        = ⟨0, 0, 0, 4 * ((dseq n).toNat / 4) + 2, (wseq n).toNat + 1⟩ := by
      simp only [Prod.mk.injEq, true_and, and_true]; omega
    have hd1 : (dseq (n + 1)).toNat = 5 * ((dseq n).toNat / 4) + 3 := by
      rw [dseq_step, show (dseq n % 4).toNat = 2 from by simp [h],
          show ([1, 2, 3, 5] : List ℤ).getD 2 0 = 3 from rfl]; omega
    have hwv : wseq (n + 1) = wseq n - 1 := by
      rw [wseq_step, show (dseq n % 4).toNat = 2 from by simp [h],
          show ([1, 0, -1, 2] : List ℤ).getD 2 0 = -1 from rfl]; omega
    have hw1 : (wseq (n + 1)).toNat + 1 = (wseq n).toNat := by rw [hwv]; omega
    rw [e0, hd1, hw1]
    exact macro2 ((dseq n).toNat / 4) ((wseq n).toNat)
  · have e0 : (⟨0, 0, 0, (dseq n).toNat, (wseq n).toNat + 1⟩ : Q)
        = ⟨0, 0, 0, 4 * ((dseq n).toNat / 4) + 3, (wseq n).toNat + 1⟩ := by
      simp only [Prod.mk.injEq, true_and, and_true]; omega
    have hd1 : (dseq (n + 1)).toNat = 5 * ((dseq n).toNat / 4) + 5 := by
      rw [dseq_step, show (dseq n % 4).toNat = 3 from by simp [h],
          show ([1, 2, 3, 5] : List ℤ).getD 3 0 = 5 from rfl]; omega
    have hw1 : (wseq (n + 1)).toNat + 1 = (wseq n).toNat + 3 := by
      rw [wseq_step, show (dseq n % 4).toNat = 3 from by simp [h],
          show ([1, 0, -1, 2] : List ℤ).getD 3 0 = 2 from rfl]; omega
    rw [e0, hd1, hw1]
    exact macro3 ((dseq n).toNat / 4) ((wseq n).toNat)

/-- Reach the `n`-th canonical state, provided the walk stays `≥ 0`. -/
theorem reach_canon (n : ℕ) (hw : ∀ k, k ≤ n → wseq k ≥ 0) :
    (⟨0, 0, 0, 1, 2⟩ : Q) [fm]⊢* ⟨0, 0, 0, (dseq n).toNat, (wseq n).toNat + 1⟩ := by
  induction n with
  | zero => finish
  | succ n ih =>
    apply stepStar_trans (ih (fun k hk => hw k (by omega)))
    exact stepPlus_stepStar (canon_round n (hw n (by omega)) (hw (n + 1) (by omega)))

/-- **Main theorem.** `#317` is non-halting iff the exact `Hydra` Cryptid
`Hydra 5 4 [1,2,3,5] [1,0,-1,2] (1,1)` holds. -/
theorem nonhalt_iff_hydra : ¬halts fm c₀ ↔ Hydra 5 4 [1, 2, 3, 5] [1, 0, -1, 2] (1, 1) := by
  have hydra_iff : Hydra 5 4 [1, 2, 3, 5] [1, 0, -1, 2] (1, 1) ↔ ∀ n, wseq n ≥ 0 := by
    unfold Hydra
    simp only [show ((5 : ℕ) : ℤ) = 5 from Nat.cast_ofNat,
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
    -- the first violation is the `d ≡ 2` step from a state with `wseq = 0` (counter `1 → 0`)
    have hwm : wseq m = wseq (m - 1) + ([1, 0, -1, 2] : List ℤ).getD (dseq (m - 1) % 4).toNat 0 := by
      have hs := wseq_step (m - 1); rwa [hmeq] at hs
    have hdp := dseq_pos (m - 1)
    -- the first violation is the `d ≡ 2` step from a state with `wseq = 0` (counter `1 → 0`)
    have hr2 : dseq (m - 1) % 4 = 2 ∧ wseq (m - 1) = 0 := by
      have hr : dseq (m-1) % 4 = 0 ∨ dseq (m-1) % 4 = 1 ∨ dseq (m-1) % 4 = 2 ∨ dseq (m-1) % 4 = 3 := by omega
      rcases hr with h | h | h | h
      · exfalso; rw [show (dseq (m-1) % 4).toNat = 0 from by simp [h],
          show ([1, 0, -1, 2] : List ℤ).getD 0 0 = 1 from rfl] at hwm; omega
      · exfalso; rw [show (dseq (m-1) % 4).toNat = 1 from by simp [h],
          show ([1, 0, -1, 2] : List ℤ).getD 1 0 = 0 from rfl] at hwm; omega
      · rw [show (dseq (m-1) % 4).toNat = 2 from by simp [h],
          show ([1, 0, -1, 2] : List ℤ).getD 2 0 = -1 from rfl] at hwm
        exact ⟨h, by omega⟩
      · exfalso; rw [show (dseq (m-1) % 4).toNat = 3 from by simp [h],
          show ([1, 0, -1, 2] : List ℤ).getD 3 0 = 2 from rfl] at hwm; omega
    obtain ⟨hpar, hwm1z⟩ := hr2
    -- reach the canonical state at `m-1`, which is `(0,0,0, (dseq (m-1)).toNat, 1)`
    have hreach := reach_canon (m - 1) (fun k hk => hball k (by omega))
    rw [show (wseq (m - 1)).toNat + 1 = 1 from by rw [hwm1z]; rfl] at hreach
    -- one more `d ≡ 2` macro reaches counter 0, then `R5` drains the size to a dead state
    have hDeq : (dseq (m - 1)).toNat = 4 * ((dseq (m - 1)).toNat / 4) + 2 := by omega
    have hDm : (dseq m).toNat = 5 * ((dseq (m - 1)).toNat / 4) + 3 := by
      have hs := dseq_step (m - 1); rw [hmeq] at hs
      rw [hs, show (dseq (m-1) % 4).toNat = 2 from by simp [hpar],
          show ([1, 2, 3, 5] : List ℤ).getD 2 0 = 3 from rfl]; omega
    have hmac := macro2 ((dseq (m - 1)).toNat / 4) 0
    rw [Nat.zero_add, ← hDeq, ← hDm] at hmac
    have hdrain := ddrain (dseq m).toNat 0 0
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

end Sz23_694_unofficial_317
