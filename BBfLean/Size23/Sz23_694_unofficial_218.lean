import BBfLean.FM
import BBfLean.Cryptid
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #218: [2/15, 1/6, 441/2, 121/3, 5/7, 2/11]

Vector representation:
```
 1 -1 -1  0  0
-1 -1  0  0  0
-1  2  0  2  0
 0 -1  0  0  2
 0  0  1 -1  0
 1  0  0  0 -1
```

This Fractran program may be a Cryptid. It most likely does NOT halt.

## Orbit structure

The orbit runs through a single canonical family `(0, 0, 0, D, E)` carrying an
exponentially growing "size" register `D` (always even) and a slowly-moving
counter `E`. Every canonical state with `E ≥ 1` maps to the next canonical state
by a clean macro-step whose behaviour depends only on `D mod 6` (writing the
size as `6m`, `6m+2` or `6m+4`):

* `D ≡ 0 (mod 6)` : `(0,0,0,6m,e+1)   ⊢⁺ (0,0,0,8m+2,e+4)`  (`D ↦ 8m+2`, `E += 3`)
* `D ≡ 2 (mod 6)` : `(0,0,0,6m+2,e+1) ⊢⁺ (0,0,0,8m+4,e+2)`  (`D ↦ 8m+4`, `E += 1`)
* `D ≡ 4 (mod 6)` : `(0,0,0,6m+4,e+1) ⊢⁺ (0,0,0,8m+6,e)`    (`D ↦ 8m+6`, `E -= 1`)

So `D` is transformed by a "multiply-by-4/3 base-3 odometer" and grows like
`(4/3)ⁿ`, while `E` accumulates increments `+3 / +1 / -1` selected by the current
base-3 digit of `D/2`. The machine HALTS iff it ever reaches `(0,0,0,D,0)` (which
drains to `(0,0,D,0,0)` and dies), i.e. iff the counter `E` ever hits `0`.

## Why it is a Cryptid

Whether `E` ever reaches `0` is governed by the base-3 digit sequence of an
exponentially growing orbit, a Collatz-like statement with no elementary
invariant. Empirically the residues `D mod 6` equidistribute over `{0,2,4}`, so
`E` has average drift `+1` per macro-step; simulating `6000` macro-steps (during
which `D` grows past `750` decimal digits) `E` climbs steadily past `6000` and
never once drops below its initial value `4`. The program therefore most likely
does NOT halt, but a rigorous non-halting proof would require controlling the
base-3 digit distribution of the orbit, which is intractable, so it is treated as
a Cryptid.

## What is proven (essentially complete high-level rules)

The lemmas below cover EVERY canonical state (all three residue classes), so they
simulate the machine canonical-to-canonical for arbitrarily long; the only thing
left unproven is that the counter `E` stays positive forever.

* `bootstrap` : `c₀ ⊢* (0,0,0,2,4)`, the first canonical state (`D = 2`, `E = 4`).
* `macro0` / `macro1` / `macro2` : the canonical → next-canonical macro-steps for
  `D ≡ 0, 2, 4 (mod 6)` respectively — the complete transition table.

The macro-steps are assembled from the reusable phase lemmas `ddrain` (the `R5`
register-transfer `d → c`), `grind` (the `R3,R1,R1` growth super-round that turns
`c` into `d` while filling `a`) and `tdrain` (the `R3,R2,R2` drain super-round
that empties `a`).

Author: Claude Opus 4.8
Tokens used: 102941
-/

namespace Sz23_694_unofficial_218

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+1, b, c, d, e⟩
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+2, c, d+2, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d, e+2⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a+1, b, c, d, e⟩
  | _ => none

/-- Opening: `c₀` reaches the first canonical state `(0,0,0,2,4)` (size `D = 2`,
counter `E = 4`) via `R3, R4, R4`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 0, 2, 4⟩ : Q) := by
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

/-- Growth super-round (`R3, R1, R1`): with `a ≥ 1` and `b = 0`, every two units
of `c` are consumed, adding `2` to `d` and `1` to `a`. -/
theorem grind : ∀ K A D e, (⟨A+1, 0, 2*K, D, e⟩ : Q) [fm]⊢* ⟨A+1+K, 0, 0, D+2*K, e⟩ := by
  intro K; induction K with
  | zero => intro A D e; rw [show 2*0 = 0 from by ring, show A+1+0 = A+1 from by ring,
      show D+2*0 = D from by ring]; finish
  | succ K ih =>
    intro A D e
    rw [show 2*(K+1) = 2*K+1+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (A+1) (D+2) e)
    rw [show (A+1)+1+K = A+1+(K+1) from by ring, show (D+2)+2*K = D+2*(K+1) from by ring]; finish

/-- Drain super-round (`R3, R2, R2`): with `b = c = 0`, every three units of `a`
are consumed, adding `2` to `d`. -/
theorem tdrain : ∀ q A D e, (⟨A+3*q, 0, 0, D, e⟩ : Q) [fm]⊢* ⟨A, 0, 0, D+2*q, e⟩ := by
  intro q; induction q with
  | zero => intro A D e; rw [show A+3*0 = A from by ring, show D+2*0 = D from by ring]; finish
  | succ q ih =>
    intro A D e
    rw [show A+3*(q+1) = (A+3*q)+3 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih A (D+2) e)
    rw [show (D+2)+2*q = D+2*(q+1) from by ring]; finish

/-- Macro-step for `D ≡ 0 (mod 6)`: `(0,0,0,6m,e+1) ⊢⁺ (0,0,0,8m+2,e+4)`. -/
theorem macro0 : ∀ m e, (⟨0, 0, 0, 6*m, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 8*m+2, e+4⟩ := by
  intro m e
  apply stepStar_stepPlus_stepPlus (ddrain (6*m) 0 (e+1))
  rw [show (0:ℕ)+6*m = 2*(3*m) from by ring]
  step fm
  apply stepStar_trans (grind (3*m) 0 0 e)
  rw [show (0:ℕ)+1+3*m = 1+3*m from by ring, show (0:ℕ)+2*(3*m) = 6*m from by ring]
  apply stepStar_trans (tdrain m 1 (6*m) e)
  rw [show (6*m)+2*m = 8*m from by ring]
  step fm; step fm; step fm; finish

/-- Macro-step for `D ≡ 2 (mod 6)`: `(0,0,0,6m+2,e+1) ⊢⁺ (0,0,0,8m+4,e+2)`. -/
theorem macro1 : ∀ m e, (⟨0, 0, 0, 6*m+2, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 8*m+4, e+2⟩ := by
  intro m e
  apply stepStar_stepPlus_stepPlus (ddrain (6*m+2) 0 (e+1))
  rw [show (0:ℕ)+(6*m+2) = 2*(3*m+1) from by ring]
  step fm
  apply stepStar_trans (grind (3*m+1) 0 0 e)
  rw [show (0:ℕ)+1+(3*m+1) = 2+3*m from by ring, show (0:ℕ)+2*(3*m+1) = 6*m+2 from by ring]
  apply stepStar_trans (tdrain m 2 (6*m+2) e)
  rw [show (6*m+2)+2*m = 8*m+2 from by ring]
  step fm; step fm; step fm; finish

/-- Macro-step for `D ≡ 4 (mod 6)`: `(0,0,0,6m+4,e+1) ⊢⁺ (0,0,0,8m+6,e)`. -/
theorem macro2 : ∀ m e, (⟨0, 0, 0, 6*m+4, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 8*m+6, e⟩ := by
  intro m e
  apply stepStar_stepPlus_stepPlus (ddrain (6*m+4) 0 (e+1))
  rw [show (0:ℕ)+(6*m+4) = 2*(3*m+2) from by ring]
  step fm
  apply stepStar_trans (grind (3*m+2) 0 0 e)
  rw [show (0:ℕ)+1+(3*m+2) = 0+3*(m+1) from by ring, show (0:ℕ)+2*(3*m+2) = 6*m+4 from by ring]
  apply stepStar_trans (tdrain (m+1) 0 (6*m+4) e)
  rw [show (6*m+4)+2*(m+1) = 8*m+6 from by ring]; finish

-- ============================================================
-- Connecting the FM to the `Hydra` Cryptid formulation
-- ============================================================

/-- Canonical size sequence `D` (kept as `ℤ` so it matches `hydra_iterate` on the nose):
`D ↦ 8·(D/6) + [2,0,4,0,6,0][D%6]`, starting at `D = 2`. `D` is always even, so only the
residues `0, 2, 4 (mod 6)` occur. -/
def dseq : ℕ → ℤ
  | 0 => 2
  | n + 1 => 8 * (dseq n / 6) + ([2, 0, 4, 0, 6, 0] : List ℤ).getD (dseq n % 6).toNat 0

/-- Canonical random walk `y = E - 1` (`E` the counter), starting at `y = 3` (`E = 4`). -/
def wseq : ℕ → ℤ
  | 0 => 3
  | n + 1 => wseq n + ([3, 0, 1, 0, -1, 0] : List ℤ).getD (dseq n % 6).toNat 0

theorem dseq_step (n : ℕ) :
    dseq (n + 1) = 8 * (dseq n / 6) + ([2, 0, 4, 0, 6, 0] : List ℤ).getD (dseq n % 6).toNat 0 := rfl

theorem wseq_step (n : ℕ) :
    wseq (n + 1) = wseq n + ([3, 0, 1, 0, -1, 0] : List ℤ).getD (dseq n % 6).toNat 0 := rfl

/-- The size stays even, so only residues `0, 2, 4 (mod 6)` occur (no odd macro needed). -/
theorem dseq_even : ∀ n, dseq n % 2 = 0 := by
  intro n
  induction n with
  | zero => decide
  | succ n ih =>
    have hr : dseq n % 6 = 0 ∨ dseq n % 6 = 2 ∨ dseq n % 6 = 4 := by omega
    rcases hr with h | h | h
    · rw [dseq_step, show (dseq n % 6).toNat = 0 from by simp [h],
          show ([2, 0, 4, 0, 6, 0] : List ℤ).getD 0 0 = 2 from rfl]; omega
    · rw [dseq_step, show (dseq n % 6).toNat = 2 from by simp [h],
          show ([2, 0, 4, 0, 6, 0] : List ℤ).getD 2 0 = 4 from rfl]; omega
    · rw [dseq_step, show (dseq n % 6).toNat = 4 from by simp [h],
          show ([2, 0, 4, 0, 6, 0] : List ℤ).getD 4 0 = 6 from rfl]; omega

/-- The size stays `≥ 1`. -/
theorem dseq_pos : ∀ n, dseq n ≥ 1 := by
  intro n
  induction n with
  | zero => decide
  | succ n ih =>
    have hr : dseq n % 6 = 0 ∨ dseq n % 6 = 2 ∨ dseq n % 6 = 4 := by
      have := dseq_even n; omega
    rcases hr with h | h | h
    · rw [dseq_step, show (dseq n % 6).toNat = 0 from by simp [h],
          show ([2, 0, 4, 0, 6, 0] : List ℤ).getD 0 0 = 2 from rfl]; omega
    · rw [dseq_step, show (dseq n % 6).toNat = 2 from by simp [h],
          show ([2, 0, 4, 0, 6, 0] : List ℤ).getD 2 0 = 4 from rfl]; omega
    · rw [dseq_step, show (dseq n % 6).toNat = 4 from by simp [h],
          show ([2, 0, 4, 0, 6, 0] : List ℤ).getD 4 0 = 6 from rfl]; omega

/-- Iterating `hydra_iterate 8 6 [2,0,4,0,6,0] [3,0,1,0,-1,0]` from `(2, 3)` produces
`(dseq n, wseq n)`. Because `dseq`/`wseq` are defined by the same recurrence, this is
definitional. -/
theorem iterate_eq : ∀ n,
    (hydra_iterate 8 6 [2, 0, 4, 0, 6, 0] [3, 0, 1, 0, -1, 0])^[n] (2, 3) = (dseq n, wseq n) := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih]; rfl

/-- Iterating the gcd-reduced `hydra_iterate 4 3 [1,2,3] [3,1,-1]` from `(1, 3)` produces
`(dseq n / 2, wseq n)`. Writing the size as `dseq n = 2·u`, the base-6 odometer on `dseq`
becomes the base-3 odometer on `u = dseq n / 2`. -/
theorem iterate_eq_s : ∀ n,
    (hydra_iterate 4 3 [1, 2, 3] [3, 1, -1])^[n] (1, 3) = (dseq n / 2, wseq n) := by
  intro n
  induction n with
  | zero => simp [dseq, wseq]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    have hev := dseq_even n
    have hdp := dseq_pos n
    simp only [hydra_iterate]
    rw [dseq_step, wseq_step]
    have hr : (dseq n / 2) % 3 = 0 ∨ (dseq n / 2) % 3 = 1 ∨ (dseq n / 2) % 3 = 2 := by omega
    rcases hr with h | h | h
    · rw [show ((dseq n / 2) % 3).toNat = 0 from by omega,
          show (dseq n % 6).toNat = 0 from by omega,
          show ([1, 2, 3] : List ℤ).getD 0 0 = 1 from rfl,
          show ([3, 1, -1] : List ℤ).getD 0 0 = 3 from rfl,
          show ([2, 0, 4, 0, 6, 0] : List ℤ).getD 0 0 = 2 from rfl,
          show ([3, 0, 1, 0, -1, 0] : List ℤ).getD 0 0 = 3 from rfl]
      rw [Prod.mk.injEq]; exact ⟨by omega, by omega⟩
    · rw [show ((dseq n / 2) % 3).toNat = 1 from by omega,
          show (dseq n % 6).toNat = 2 from by omega,
          show ([1, 2, 3] : List ℤ).getD 1 0 = 2 from rfl,
          show ([3, 1, -1] : List ℤ).getD 1 0 = 1 from rfl,
          show ([2, 0, 4, 0, 6, 0] : List ℤ).getD 2 0 = 4 from rfl,
          show ([3, 0, 1, 0, -1, 0] : List ℤ).getD 2 0 = 1 from rfl]
      rw [Prod.mk.injEq]; exact ⟨by omega, by omega⟩
    · rw [show ((dseq n / 2) % 3).toNat = 2 from by omega,
          show (dseq n % 6).toNat = 4 from by omega,
          show ([1, 2, 3] : List ℤ).getD 2 0 = 3 from rfl,
          show ([3, 1, -1] : List ℤ).getD 2 0 = -1 from rfl,
          show ([2, 0, 4, 0, 6, 0] : List ℤ).getD 4 0 = 6 from rfl,
          show ([3, 0, 1, 0, -1, 0] : List ℤ).getD 4 0 = -1 from rfl]
      rw [Prod.mk.injEq]; exact ⟨by omega, by omega⟩

/-- Canonical → next-canonical FM transition, keyed on `D mod 6` (only `0, 2, 4` occur). -/
theorem canon_round (n : ℕ) (h0 : wseq n ≥ 0) (h1 : wseq (n + 1) ≥ 0) :
    (⟨0, 0, 0, (dseq n).toNat, (wseq n).toNat + 1⟩ : Q) [fm]⊢⁺
    ⟨0, 0, 0, (dseq (n + 1)).toNat, (wseq (n + 1)).toNat + 1⟩ := by
  have hdp := dseq_pos n
  have hr : dseq n % 6 = 0 ∨ dseq n % 6 = 2 ∨ dseq n % 6 = 4 := by
    have := dseq_even n; omega
  rcases hr with h | h | h
  · have e0 : (⟨0, 0, 0, (dseq n).toNat, (wseq n).toNat + 1⟩ : Q)
        = ⟨0, 0, 0, 6 * ((dseq n).toNat / 6), (wseq n).toNat + 1⟩ := by
      simp only [Prod.mk.injEq, true_and, and_true]; omega
    have hd1 : (dseq (n + 1)).toNat = 8 * ((dseq n).toNat / 6) + 2 := by
      rw [dseq_step, show (dseq n % 6).toNat = 0 from by simp [h],
          show ([2, 0, 4, 0, 6, 0] : List ℤ).getD 0 0 = 2 from rfl]; omega
    have hw1 : (wseq (n + 1)).toNat + 1 = (wseq n).toNat + 4 := by
      rw [wseq_step, show (dseq n % 6).toNat = 0 from by simp [h],
          show ([3, 0, 1, 0, -1, 0] : List ℤ).getD 0 0 = 3 from rfl]; omega
    rw [e0, hd1, hw1]
    exact macro0 ((dseq n).toNat / 6) ((wseq n).toNat)
  · have e0 : (⟨0, 0, 0, (dseq n).toNat, (wseq n).toNat + 1⟩ : Q)
        = ⟨0, 0, 0, 6 * ((dseq n).toNat / 6) + 2, (wseq n).toNat + 1⟩ := by
      simp only [Prod.mk.injEq, true_and, and_true]; omega
    have hd1 : (dseq (n + 1)).toNat = 8 * ((dseq n).toNat / 6) + 4 := by
      rw [dseq_step, show (dseq n % 6).toNat = 2 from by simp [h],
          show ([2, 0, 4, 0, 6, 0] : List ℤ).getD 2 0 = 4 from rfl]; omega
    have hw1 : (wseq (n + 1)).toNat + 1 = (wseq n).toNat + 2 := by
      rw [wseq_step, show (dseq n % 6).toNat = 2 from by simp [h],
          show ([3, 0, 1, 0, -1, 0] : List ℤ).getD 2 0 = 1 from rfl]; omega
    rw [e0, hd1, hw1]
    exact macro1 ((dseq n).toNat / 6) ((wseq n).toNat)
  · have e0 : (⟨0, 0, 0, (dseq n).toNat, (wseq n).toNat + 1⟩ : Q)
        = ⟨0, 0, 0, 6 * ((dseq n).toNat / 6) + 4, (wseq n).toNat + 1⟩ := by
      simp only [Prod.mk.injEq, true_and, and_true]; omega
    have hd1 : (dseq (n + 1)).toNat = 8 * ((dseq n).toNat / 6) + 6 := by
      rw [dseq_step, show (dseq n % 6).toNat = 4 from by simp [h],
          show ([2, 0, 4, 0, 6, 0] : List ℤ).getD 4 0 = 6 from rfl]; omega
    have hwv : wseq (n + 1) = wseq n - 1 := by
      rw [wseq_step, show (dseq n % 6).toNat = 4 from by simp [h],
          show ([3, 0, 1, 0, -1, 0] : List ℤ).getD 4 0 = -1 from rfl]; omega
    have hw1 : (wseq (n + 1)).toNat + 1 = (wseq n).toNat := by rw [hwv]; omega
    rw [e0, hd1, hw1]
    exact macro2 ((dseq n).toNat / 6) ((wseq n).toNat)

/-- Reach the `n`-th canonical state, provided the walk stays `≥ 0`. -/
theorem reach_canon (n : ℕ) (hw : ∀ k, k ≤ n → wseq k ≥ 0) :
    (⟨0, 0, 0, 2, 4⟩ : Q) [fm]⊢* ⟨0, 0, 0, (dseq n).toNat, (wseq n).toNat + 1⟩ := by
  induction n with
  | zero => finish
  | succ n ih =>
    apply stepStar_trans (ih (fun k hk => hw k (by omega)))
    exact stepPlus_stepStar (canon_round n (hw n (by omega)) (hw (n + 1) (by omega)))

/-- **Main theorem.** `#218` is non-halting iff the exact `Hydra` Cryptid
`Hydra 8 6 [2,0,4,0,6,0] [3,0,1,0,-1,0] (2,3)` holds. -/
theorem nonhalt_iff_hydra :
    ¬halts fm c₀ ↔ Hydra 4 3 [1, 2, 3] [3, 1, -1] (1, 3) := by
  have hydra_iff :
      Hydra 4 3 [1, 2, 3] [3, 1, -1] (1, 3) ↔ ∀ n, wseq n ≥ 0 := by
    unfold Hydra
    simp only [show ((4 : ℕ) : ℤ) = 4 from Nat.cast_ofNat,
      show ((3 : ℕ) : ℤ) = 3 from Nat.cast_ofNat]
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
      rw [hm00, show wseq 0 = (3 : ℤ) from rfl] at hmneg
      omega
    have hbm1 : wseq (m - 1) ≥ 0 := hball (m - 1) (by omega)
    have hmeq : (m - 1) + 1 = m := by omega
    have hwm : wseq m
        = wseq (m - 1) + ([3, 0, 1, 0, -1, 0] : List ℤ).getD (dseq (m - 1) % 6).toNat 0 := by
      have hs := wseq_step (m - 1); rwa [hmeq] at hs
    have hdp := dseq_pos (m - 1)
    -- the first violation is the `D ≡ 4` step from a state with `wseq = 0` (counter `1 → 0`)
    have hr2 : dseq (m - 1) % 6 = 4 ∧ wseq (m - 1) = 0 := by
      have hr : dseq (m-1) % 6 = 0 ∨ dseq (m-1) % 6 = 2 ∨ dseq (m-1) % 6 = 4 := by
        have := dseq_even (m-1); omega
      rcases hr with h | h | h
      · exfalso; rw [show (dseq (m-1) % 6).toNat = 0 from by simp [h],
          show ([3, 0, 1, 0, -1, 0] : List ℤ).getD 0 0 = 3 from rfl] at hwm; omega
      · exfalso; rw [show (dseq (m-1) % 6).toNat = 2 from by simp [h],
          show ([3, 0, 1, 0, -1, 0] : List ℤ).getD 2 0 = 1 from rfl] at hwm; omega
      · rw [show (dseq (m-1) % 6).toNat = 4 from by simp [h],
          show ([3, 0, 1, 0, -1, 0] : List ℤ).getD 4 0 = -1 from rfl] at hwm
        exact ⟨h, by omega⟩
    obtain ⟨hpar, hwm1z⟩ := hr2
    -- reach the canonical state at `m-1`, which is `(0,0,0, (dseq (m-1)).toNat, 1)`
    have hreach := reach_canon (m - 1) (fun k hk => hball k (by omega))
    rw [show (wseq (m - 1)).toNat + 1 = 1 from by rw [hwm1z]; rfl] at hreach
    -- one more `D ≡ 4` macro reaches counter 0, then `R5` drains the size to a dead state
    have hDeq : (dseq (m - 1)).toNat = 6 * ((dseq (m - 1)).toNat / 6) + 4 := by omega
    have hDm : (dseq m).toNat = 8 * ((dseq (m - 1)).toNat / 6) + 6 := by
      have hs := dseq_step (m - 1); rw [hmeq] at hs
      rw [hs, show (dseq (m-1) % 6).toNat = 4 from by simp [hpar],
          show ([2, 0, 4, 0, 6, 0] : List ℤ).getD 4 0 = 6 from rfl]; omega
    have hmac := macro2 ((dseq (m - 1)).toNat / 6) 0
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

end Sz23_694_unofficial_218
