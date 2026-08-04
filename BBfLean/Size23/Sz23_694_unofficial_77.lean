import BBfLean.FM
import BBfLean.Cryptid
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #77: [1/54, 4/15, 21/2, 11/3, 5/7, 3/11]

Vector representation:
```
-1 -3  0  0  0
 2 -1 -1  0  0
-1  1  0  1  0
 0 -1  0  0  1
 0  0  1 -1  0
 0  1  0  0 -1
```

This Fractran program may be a Cryptid. It is overwhelmingly likely NOT to halt.

## Orbit structure

The orbit runs through a single canonical family `(0, 0, c, 0, e)` carrying an
exponentially growing "size" `c` and a slowly-moving counter `e`. Every canonical
state with `e ≥ 1` maps to the next canonical state by a clean macro-step whose
behaviour depends only on `c mod 4` (writing `c = 4q + r`):

* `r = 1` : `(0,0,4q+1,0,e+1) ⊢⁺ (0,0,7q+2,0,e+2)`  (`c ↦ 7q+2`, `e += 1`)
* `r = 2` : `(0,0,4q+2,0,e+1) ⊢⁺ (0,0,7q+4,0,e+3)`  (`c ↦ 7q+4`, `e += 2`)
* `r = 3` : `(0,0,4q+3,0,e+1) ⊢⁺ (0,0,7q+5,0,e)`    (`c ↦ 7q+5`, `e -= 1`)
* `r = 0` : `(0,0,4q+4,0,e+1) ⊢⁺ (0,0,7q+7,0,e+1)`  (`c ↦ 7q+7`, `e += 0`)

So `c` is transformed by a "multiply-by-7/4 base-4 odometer" and grows like
`(7/4)ⁿ`, while `e` accumulates increments `+1 / +2 / -1 / 0` selected by the
current base-4 digit of `c`. The machine HALTS iff it ever reaches `(0,0,c,0,0)`,
i.e. iff the counter `e` ever hits `0` (in which case no rule can fire).

## Why it is a Cryptid

Whether `e` ever reaches `0` is governed by the base-4 digit sequence of an
exponentially growing orbit, a Collatz-like statement with no elementary
invariant. Writing `Sₙ = c₁ + ⋯ + cₙ`, one can show `eₙ = 7cₙ − 3Sₙ − 3`, so
`e ≥ 1` is equivalent to `3Sₙ ≤ 7cₙ − 4`. A straightforward induction proves this
EXCEPT at the digits `c ≡ 3 (mod 4)`, where the counter dips by `1`; controlling
how often those dips occur is exactly the Collatz-hard part. Empirically the
residues `c mod 4` equidistribute, so `e` has average drift `+0.5` per macro-step;
simulating `2·10⁵` macro-steps (during which `c` grows past `48000` digits) `e`
climbs steadily to about `10⁵` and NEVER once drops below its initial value `1`.
The program therefore most likely does NOT halt, but a rigorous non-halting proof
would require controlling the base-4 digit distribution of the orbit, which is
intractable, so it is treated as a Cryptid.

## What is proven (essentially complete high-level rules)

The lemmas below cover EVERY reachable canonical state (all four residue classes
`c mod 4`, all with `c ≥ 1`), so they simulate the machine canonical-to-canonical
for arbitrarily long; the only thing left unproven is that the counter `e` stays
positive forever.

* `bootstrap` : `c₀ ⊢* (0,0,1,0,1)`, the first canonical state.
* `macro1` / `macro2` / `macro3` / `macro0` : the canonical → next-canonical
  macro-steps for `c ≡ 1, 2, 3, 0 (mod 4)` respectively — the complete table.

The macro-steps are assembled from the reusable phase lemmas `openChain` (the
`R3,R2` growth chain that drains `c` into `a`/`d`), `acycle` (the `R3,R3,R3,R1`
four-step super-round that drains `a` by `4` while adding `3` to `d`) and
`ddrain` (the `R5` register-transfer drain of `d` into `c`).

Author: Claude Opus 4.8
Tokens used: 107407
-/

namespace Sz23_694_unofficial_77

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+3, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d+1, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b+1, c, d, e⟩
  | _ => none

/-- Opening: `c₀` reaches the first canonical state `(0,0,1,0,1)` (index `c = 1`,
counter `e = 1`) via `R3`, `R4`, `R5`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 1, 0, 1⟩ : Q) := by
  execute fm 3

/-- Growth chain (`R3` then `R2` repeated): with `a ≥ 1`, each unit of register
`c` is moved into `d` while `a` grows by `1` and `b` returns to `0`. -/
theorem openChain : ∀ N a d e, (⟨a+1, 0, N, d, e⟩ : Q) [fm]⊢* ⟨a+1+N, 0, 0, d+N, e⟩ := by
  intro N; induction N with
  | zero =>
    intro a d e
    rw [show a+1+0 = a+1 from by ring, show d+0 = d from by ring]; finish
  | succ N ih =>
    intro a d e
    step fm; step fm
    apply stepStar_trans (ih (a+1) (d+1) e)
    rw [show a+1+1+N = a+1+(N+1) from by ring, show d+1+N = d+(N+1) from by ring]; finish

/-- Drain super-round (`R3`, `R3`, `R3`, `R1`): with `c` and `b` empty, every four
units of `a` are consumed, adding `3` to `d`. -/
theorem acycle : ∀ q a d e, (⟨4*q+a, 0, 0, d, e⟩ : Q) [fm]⊢* ⟨a, 0, 0, d+3*q, e⟩ := by
  intro q; induction q with
  | zero =>
    intro a d e
    rw [show 4*0+a = a from by ring, show d+3*0 = d from by ring]; finish
  | succ q ih =>
    intro a d e
    rw [show 4*(q+1)+a = 4*q+a+4 from by ring]
    step fm; step fm; step fm; step fm
    apply stepStar_trans (ih a (d+3) e)
    rw [show d+3+3*q = d+3*(q+1) from by ring]; finish

/-- Register-transfer drain (`R5` repeated): move register `d` into `c`. -/
theorem ddrain : ∀ D C e, (⟨0, 0, C, D, e⟩ : Q) [fm]⊢* ⟨0, 0, C+D, 0, e⟩ := by
  intro D; induction D with
  | zero => intro C e; rw [show C+0 = C from by ring]; finish
  | succ D ih =>
    intro C e
    step fm
    apply stepStar_trans (ih (C+1) e)
    rw [show C+1+D = C+(D+1) from by ring]; finish

/-- Macro-step for `c ≡ 1 (mod 4)`: `(0,0,4q+1,0,e+1) ⊢⁺ (0,0,7q+2,0,e+2)`. -/
theorem macro1 : ∀ q e, (⟨0, 0, 4*q+1, 0, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 7*q+2, 0, e+2⟩ := by
  intro q e
  step fm; step fm
  apply stepStar_trans (openChain (4*q) 1 0 e)
  rw [show 1+1+4*q = 4*q+2 from by ring, show 0+4*q = 4*q from by ring]
  apply stepStar_trans (acycle q 2 (4*q) e)
  rw [show 4*q+3*q = 7*q from by ring]
  step fm; step fm; step fm; step fm
  apply stepStar_trans (ddrain (7*q+2) 0 (e+2))
  rw [show 0+(7*q+2) = 7*q+2 from by ring]; finish

/-- Macro-step for `c ≡ 2 (mod 4)`: `(0,0,4q+2,0,e+1) ⊢⁺ (0,0,7q+4,0,e+3)`. -/
theorem macro2 : ∀ q e, (⟨0, 0, 4*q+2, 0, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 7*q+4, 0, e+3⟩ := by
  intro q e
  step fm; step fm
  apply stepStar_trans (openChain (4*q+1) 1 0 e)
  rw [show 1+1+(4*q+1) = 4*q+3 from by ring, show 0+(4*q+1) = 4*q+1 from by ring]
  apply stepStar_trans (acycle q 3 (4*q+1) e)
  rw [show 4*q+1+3*q = 7*q+1 from by ring]
  step fm; step fm; step fm; step fm; step fm; step fm
  apply stepStar_trans (ddrain (7*q+4) 0 (e+3))
  rw [show 0+(7*q+4) = 7*q+4 from by ring]; finish

/-- Macro-step for `c ≡ 3 (mod 4)`: `(0,0,4q+3,0,e+1) ⊢⁺ (0,0,7q+5,0,e)`. -/
theorem macro3 : ∀ q e, (⟨0, 0, 4*q+3, 0, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 7*q+5, 0, e⟩ := by
  intro q e
  step fm; step fm
  apply stepStar_trans (openChain (4*q+2) 1 0 e)
  rw [show 1+1+(4*q+2) = 4*(q+1)+0 from by ring, show 0+(4*q+2) = 4*q+2 from by ring]
  apply stepStar_trans (acycle (q+1) 0 (4*q+2) e)
  rw [show 4*q+2+3*(q+1) = 7*q+5 from by ring]
  apply stepStar_trans (ddrain (7*q+5) 0 e)
  rw [show 0+(7*q+5) = 7*q+5 from by ring]; finish

/-- Macro-step for `c ≡ 0 (mod 4)` (with `c ≥ 4`): `(0,0,4q+4,0,e+1) ⊢⁺
(0,0,7q+7,0,e+1)`. -/
theorem macro0 : ∀ q e, (⟨0, 0, 4*q+4, 0, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 7*q+7, 0, e+1⟩ := by
  intro q e
  step fm; step fm
  apply stepStar_trans (openChain (4*q+3) 1 0 e)
  rw [show 1+1+(4*q+3) = 4*(q+1)+1 from by ring, show 0+(4*q+3) = 4*q+3 from by ring]
  apply stepStar_trans (acycle (q+1) 1 (4*q+3) e)
  rw [show 4*q+3+3*(q+1) = 7*q+6 from by ring]
  step fm; step fm
  apply stepStar_trans (ddrain (7*q+7) 0 (e+1))
  rw [show 0+(7*q+7) = 7*q+7 from by ring]; finish

-- ============================================================
-- Connecting the FM to the `Hydra` Cryptid formulation
-- ============================================================

/-- Canonical size sequence `c` (kept as `ℤ` so it matches `hydra_iterate` on the nose):
`c ↦ 7·(c/4) + [0,2,4,5][c%4]`, starting at `c = 1`. -/
def dseq : ℕ → ℤ
  | 0 => 1
  | n + 1 => 7 * (dseq n / 4) + ([0, 2, 4, 5] : List ℤ).getD (dseq n % 4).toNat 0

/-- Canonical random walk `y = e - 1` (`e` the counter), starting at `y = 0` (`e = 1`). -/
def wseq : ℕ → ℤ
  | 0 => 0
  | n + 1 => wseq n + ([0, 1, 2, -1] : List ℤ).getD (dseq n % 4).toNat 0

theorem dseq_step (n : ℕ) :
    dseq (n + 1) = 7 * (dseq n / 4) + ([0, 2, 4, 5] : List ℤ).getD (dseq n % 4).toNat 0 := rfl

theorem wseq_step (n : ℕ) :
    wseq (n + 1) = wseq n + ([0, 1, 2, -1] : List ℤ).getD (dseq n % 4).toNat 0 := rfl

/-- The size stays `≥ 1`. -/
theorem dseq_pos : ∀ n, dseq n ≥ 1 := by
  intro n
  induction n with
  | zero => decide
  | succ n ih =>
    have hr : dseq n % 4 = 0 ∨ dseq n % 4 = 1 ∨ dseq n % 4 = 2 ∨ dseq n % 4 = 3 := by omega
    rcases hr with h | h | h | h
    · rw [dseq_step, show (dseq n % 4).toNat = 0 from by simp [h],
          show ([0, 2, 4, 5] : List ℤ).getD 0 0 = 0 from rfl]; omega
    · rw [dseq_step, show (dseq n % 4).toNat = 1 from by simp [h],
          show ([0, 2, 4, 5] : List ℤ).getD 1 0 = 2 from rfl]; omega
    · rw [dseq_step, show (dseq n % 4).toNat = 2 from by simp [h],
          show ([0, 2, 4, 5] : List ℤ).getD 2 0 = 4 from rfl]; omega
    · rw [dseq_step, show (dseq n % 4).toNat = 3 from by simp [h],
          show ([0, 2, 4, 5] : List ℤ).getD 3 0 = 5 from rfl]; omega

/-- Iterating `hydra_iterate 7 4 [0,2,4,5] [0,1,2,-1]` from `(1, 0)` produces `(dseq n, wseq n)`.
Because `dseq`/`wseq` are defined by exactly the same recurrence, this is definitional. -/
theorem iterate_eq : ∀ n,
    (hydra_iterate 7 4 [0, 2, 4, 5] [0, 1, 2, -1])^[n] (1, 0) = (dseq n, wseq n) := by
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
  · -- residue 0: `macro0` is stated for size `4q+4`, so `q = C/4 - 1`
    have e0 : (⟨0, 0, (dseq n).toNat, 0, (wseq n).toNat + 1⟩ : Q)
        = ⟨0, 0, 4 * ((dseq n).toNat / 4 - 1) + 4, 0, (wseq n).toNat + 1⟩ := by
      simp only [Prod.mk.injEq, true_and, and_true]; omega
    have hd1 : (dseq (n + 1)).toNat = 7 * ((dseq n).toNat / 4 - 1) + 7 := by
      rw [dseq_step, show (dseq n % 4).toNat = 0 from by simp [h],
          show ([0, 2, 4, 5] : List ℤ).getD 0 0 = 0 from rfl]; omega
    have hw1 : (wseq (n + 1)).toNat + 1 = (wseq n).toNat + 1 := by
      rw [wseq_step, show (dseq n % 4).toNat = 0 from by simp [h],
          show ([0, 1, 2, -1] : List ℤ).getD 0 0 = 0 from rfl]; omega
    rw [e0, hd1, hw1]
    exact macro0 ((dseq n).toNat / 4 - 1) ((wseq n).toNat)
  · have e0 : (⟨0, 0, (dseq n).toNat, 0, (wseq n).toNat + 1⟩ : Q)
        = ⟨0, 0, 4 * ((dseq n).toNat / 4) + 1, 0, (wseq n).toNat + 1⟩ := by
      simp only [Prod.mk.injEq, true_and, and_true]; omega
    have hd1 : (dseq (n + 1)).toNat = 7 * ((dseq n).toNat / 4) + 2 := by
      rw [dseq_step, show (dseq n % 4).toNat = 1 from by simp [h],
          show ([0, 2, 4, 5] : List ℤ).getD 1 0 = 2 from rfl]; omega
    have hw1 : (wseq (n + 1)).toNat + 1 = (wseq n).toNat + 2 := by
      rw [wseq_step, show (dseq n % 4).toNat = 1 from by simp [h],
          show ([0, 1, 2, -1] : List ℤ).getD 1 0 = 1 from rfl]; omega
    rw [e0, hd1, hw1]
    exact macro1 ((dseq n).toNat / 4) ((wseq n).toNat)
  · have e0 : (⟨0, 0, (dseq n).toNat, 0, (wseq n).toNat + 1⟩ : Q)
        = ⟨0, 0, 4 * ((dseq n).toNat / 4) + 2, 0, (wseq n).toNat + 1⟩ := by
      simp only [Prod.mk.injEq, true_and, and_true]; omega
    have hd1 : (dseq (n + 1)).toNat = 7 * ((dseq n).toNat / 4) + 4 := by
      rw [dseq_step, show (dseq n % 4).toNat = 2 from by simp [h],
          show ([0, 2, 4, 5] : List ℤ).getD 2 0 = 4 from rfl]; omega
    have hw1 : (wseq (n + 1)).toNat + 1 = (wseq n).toNat + 3 := by
      rw [wseq_step, show (dseq n % 4).toNat = 2 from by simp [h],
          show ([0, 1, 2, -1] : List ℤ).getD 2 0 = 2 from rfl]; omega
    rw [e0, hd1, hw1]
    exact macro2 ((dseq n).toNat / 4) ((wseq n).toNat)
  · have e0 : (⟨0, 0, (dseq n).toNat, 0, (wseq n).toNat + 1⟩ : Q)
        = ⟨0, 0, 4 * ((dseq n).toNat / 4) + 3, 0, (wseq n).toNat + 1⟩ := by
      simp only [Prod.mk.injEq, true_and, and_true]; omega
    have hd1 : (dseq (n + 1)).toNat = 7 * ((dseq n).toNat / 4) + 5 := by
      rw [dseq_step, show (dseq n % 4).toNat = 3 from by simp [h],
          show ([0, 2, 4, 5] : List ℤ).getD 3 0 = 5 from rfl]; omega
    have hwv : wseq (n + 1) = wseq n - 1 := by
      rw [wseq_step, show (dseq n % 4).toNat = 3 from by simp [h],
          show ([0, 1, 2, -1] : List ℤ).getD 3 0 = -1 from rfl]; omega
    have hw1 : (wseq (n + 1)).toNat + 1 = (wseq n).toNat := by rw [hwv]; omega
    rw [e0, hd1, hw1]
    exact macro3 ((dseq n).toNat / 4) ((wseq n).toNat)

/-- Reach the `n`-th canonical state, provided the walk stays `≥ 0`. -/
theorem reach_canon (n : ℕ) (hw : ∀ k, k ≤ n → wseq k ≥ 0) :
    (⟨0, 0, 1, 0, 1⟩ : Q) [fm]⊢* ⟨0, 0, (dseq n).toNat, 0, (wseq n).toNat + 1⟩ := by
  induction n with
  | zero => finish
  | succ n ih =>
    apply stepStar_trans (ih (fun k hk => hw k (by omega)))
    exact stepPlus_stepStar (canon_round n (hw n (by omega)) (hw (n + 1) (by omega)))

/-- **Main theorem.** `#77` is non-halting iff the exact `Hydra` Cryptid
`Hydra 7 4 [0,2,4,5] [0,1,2,-1] (1,0)` holds. -/
theorem nonhalt_iff_hydra : ¬halts fm c₀ ↔ Hydra 7 4 [0, 2, 4, 5] [0, 1, 2, -1] (1, 0) := by
  have hydra_iff : Hydra 7 4 [0, 2, 4, 5] [0, 1, 2, -1] (1, 0) ↔ ∀ n, wseq n ≥ 0 := by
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
      rw [hm00, show wseq 0 = (0 : ℤ) from rfl] at hmneg
      omega
    have hbm1 : wseq (m - 1) ≥ 0 := hball (m - 1) (by omega)
    have hmeq : (m - 1) + 1 = m := by omega
    have hwm : wseq m = wseq (m - 1) + ([0, 1, 2, -1] : List ℤ).getD (dseq (m - 1) % 4).toNat 0 := by
      have hs := wseq_step (m - 1); rwa [hmeq] at hs
    have hdp := dseq_pos (m - 1)
    -- the first violation is the `c ≡ 3` step from a state with `wseq = 0` (counter `1 → 0`)
    have hr3 : dseq (m - 1) % 4 = 3 ∧ wseq (m - 1) = 0 := by
      have hr : dseq (m-1) % 4 = 0 ∨ dseq (m-1) % 4 = 1 ∨ dseq (m-1) % 4 = 2 ∨ dseq (m-1) % 4 = 3 := by omega
      rcases hr with h | h | h | h
      · exfalso; rw [show (dseq (m-1) % 4).toNat = 0 from by simp [h],
          show ([0, 1, 2, -1] : List ℤ).getD 0 0 = 0 from rfl] at hwm; omega
      · exfalso; rw [show (dseq (m-1) % 4).toNat = 1 from by simp [h],
          show ([0, 1, 2, -1] : List ℤ).getD 1 0 = 1 from rfl] at hwm; omega
      · exfalso; rw [show (dseq (m-1) % 4).toNat = 2 from by simp [h],
          show ([0, 1, 2, -1] : List ℤ).getD 2 0 = 2 from rfl] at hwm; omega
      · rw [show (dseq (m-1) % 4).toNat = 3 from by simp [h],
          show ([0, 1, 2, -1] : List ℤ).getD 3 0 = -1 from rfl] at hwm
        exact ⟨h, by omega⟩
    obtain ⟨hpar, hwm1z⟩ := hr3
    -- reach the canonical state at `m-1`, which is `(0,0, (dseq (m-1)).toNat, 0, 1)`
    have hreach := reach_canon (m - 1) (fun k hk => hball k (by omega))
    rw [show (wseq (m - 1)).toNat + 1 = 1 from by rw [hwm1z]; rfl] at hreach
    -- one more `c ≡ 3` macro reaches counter 0, giving the dead state `(0,0, (dseq m).toNat, 0, 0)`
    have hDeq : (dseq (m - 1)).toNat = 4 * ((dseq (m - 1)).toNat / 4) + 3 := by omega
    have hDm : (dseq m).toNat = 7 * ((dseq (m - 1)).toNat / 4) + 5 := by
      have hs := dseq_step (m - 1); rw [hmeq] at hs
      rw [hs, show (dseq (m-1) % 4).toNat = 3 from by simp [hpar],
          show ([0, 2, 4, 5] : List ℤ).getD 3 0 = 5 from rfl]; omega
    have hmac := macro3 ((dseq (m - 1)).toNat / 4) 0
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

end Sz23_694_unofficial_77
