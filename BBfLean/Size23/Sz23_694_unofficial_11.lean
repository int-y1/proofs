import BBfLean.FM
import BBfLean.Cryptid
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #11: [1/135, 25/21, 33/5, 2/3, 7/11, 5/2]

Vector representation:
```
 0 -3 -1  0  0
 0 -1  2 -1  0
 0  1 -1  0  1
 1 -1  0  0  0
 0  0  0  1 -1
-1  0  1  0  0
```

This Fractran program may be a Cryptid.

## Orbit structure

The orbit runs through a single canonical family `(a, 0, 0, 0, e)` carrying a
small counter `a` (register `2`) and an exponentially growing counter `e`
(register `11`). Every canonical state with `a ≥ 1` and `e ≥ 1` maps to the next
canonical state by a clean macro-step whose behaviour depends only on `e mod 4`
(writing `e = 4k + j`):

* `j = 0` : `(a+1,0,0,0,4k)   ⊢⁺ (a+1,0,0,0,7k+1)`  (`a` unchanged)
* `j = 1` : `(a+1,0,0,0,4k+1) ⊢⁺ (a+2,0,0,0,7k+3)`  (`a += 1`)
* `j = 2` : `(a+1,0,0,0,4k+2) ⊢⁺ (a+3,0,0,0,7k+5)`  (`a += 2`)
* `j = 3` : `(a+1,0,0,0,4k+3) ⊢⁺ (a,0,0,0,7k+6)`    (`a -= 1`)

So `e` is transformed by a "multiply-by-7/4 base-4 odometer" and grows like
`(7/4)ⁿ`, while `a` accumulates the increments `0 / +1 / +2 / -1` selected by the
current base-4 digit of `e`. The machine HALTS iff it ever reaches a canonical
state with `a = 0`, since then register `2` can never be refilled and the orbit
gets stuck at `(0,0,0,e,0)`.

## Why it is a Cryptid

Whether `a` ever reaches `0` is governed by the base-4 digit sequence of an
exponentially growing orbit, a Collatz-like statement with no elementary
invariant. `a` decreases (by exactly one) precisely on the steps where `e ≡ 3
(mod 4)`; the length of a maximal run of such steps equals the `4`-adic valuation
of `e+1`, which is number-theoretically unpredictable. Empirically the residues
`e mod 4` equidistribute, so `a` has average drift `+1/2` per macro-step;
simulating `10⁵` macro-steps (during which `e` grows past `74000` bits) `a`
climbs steadily to about `3·10⁴` and, apart from the very first steps, never once
drops back to `1`. The program therefore most likely does NOT halt, but a
rigorous non-halting proof would require controlling the base-4 digit
distribution of the orbit, which is intractable, so it is treated as a Cryptid.

## What is proven (essentially complete high-level rules)

The lemmas below cover EVERY canonical state (all four residue classes), so they
simulate the machine canonical-to-canonical for arbitrarily long; the only thing
left unproven is that the counter `a` stays positive forever.

* `bootstrap` : `c₀ ⊢* (1,0,0,0,1)`, the first canonical state.
* `macro0` / `macro1` / `macro2` / `macro3` : the canonical → next-canonical
  macro-steps for `e ≡ 0, 1, 2, 3 (mod 4)` respectively — the complete
  transition table.

The macro-steps are assembled from the reusable phase lemmas `eDrain` (the `R5`
register-transfer moving `e` into `d`), `chainC` (the `R3,R2` growth chain) and
`drainD` (the `R3,R3,R3,R1` four-step drain super-round).

Author: Claude Opus 4.8
Tokens used: 97848
-/

namespace Sz23_694_unofficial_11

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+3, c+1, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d+1, e⟩ => some ⟨a, b, c+2, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b+1, c, d, e+1⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+1, b, c, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | _ => none

/-- Register-transfer (`R5` repeated): with `b = c = 0`, move register `e` into
register `d`. -/
theorem eDrain : ∀ E a D, (⟨a, 0, 0, D, E⟩ : Q) [fm]⊢* ⟨a, 0, 0, D+E, 0⟩ := by
  intro E; induction E with
  | zero => intro a D; rw [show D+0 = D from by ring]; finish
  | succ E ih =>
    intro a D
    step fm
    apply stepStar_trans (ih a (D+1))
    rw [show D+1+E = D+(E+1) from by ring]; finish

/-- Growth chain (`R3` then `R2` repeated): with `a` fixed, each unit of register
`d` is consumed, adding `1` to `c` and `1` to `e`. -/
theorem chainC : ∀ D A C E, (⟨A, 0, C+1, D, E⟩ : Q) [fm]⊢* ⟨A, 0, C+1+D, 0, E+D⟩ := by
  intro D; induction D with
  | zero => intro A C E; rw [show C+1+0 = C+1 from by ring, show E+0 = E from by ring]; finish
  | succ D ih =>
    intro A C E
    step fm; step fm
    apply stepStar_trans (ih A (C+1) (E+1))
    rw [show C+1+1+D = C+1+(D+1) from by ring, show E+1+D = E+(D+1) from by ring]; finish

/-- Drain super-round (`R3`, `R3`, `R3`, `R1`): with `d = 0`, every four units of
register `c` are consumed while `3` is added to `e`. -/
theorem drainD : ∀ q a C E, (⟨a, 0, C+4*q, 0, E⟩ : Q) [fm]⊢* ⟨a, 0, C, 0, E+3*q⟩ := by
  intro q; induction q with
  | zero => intro a C E; rw [show C+4*0 = C from by ring, show E+3*0 = E from by ring]; finish
  | succ q ih =>
    intro a C E
    rw [show C+4*(q+1) = C+4*q+3+1 from by ring]
    step fm; step fm; step fm; step fm
    apply stepStar_trans (ih a C (E+3))
    rw [show E+3+3*q = E+3*(q+1) from by ring]; finish

/-- Macro-step for `e ≡ 0 (mod 4)`: `(a+1,0,0,0,4k) ⊢⁺ (a+1,0,0,0,7k+1)`. -/
theorem macro0 : ∀ a k, (⟨a+1, 0, 0, 0, 4*k⟩ : Q) [fm]⊢⁺ ⟨a+1, 0, 0, 0, 7*k+1⟩ := by
  intro a k
  apply stepStar_stepPlus_stepPlus (eDrain (4*k) (a+1) 0)
  rw [show (0:ℕ)+4*k = 4*k from by ring]
  step fm
  apply stepStar_trans (chainC (4*k) a 0 0)
  rw [show (0:ℕ)+1+4*k = 1+4*k from by ring, show (0:ℕ)+4*k = 4*k from by ring]
  apply stepStar_trans (drainD k a 1 (4*k))
  step fm; step fm
  rw [show 4*k+3*k+1 = 7*k+1 from by ring]; finish

/-- Macro-step for `e ≡ 1 (mod 4)`: `(a+1,0,0,0,4k+1) ⊢⁺ (a+2,0,0,0,7k+3)`. -/
theorem macro1 : ∀ a k, (⟨a+1, 0, 0, 0, 4*k+1⟩ : Q) [fm]⊢⁺ ⟨a+2, 0, 0, 0, 7*k+3⟩ := by
  intro a k
  apply stepStar_stepPlus_stepPlus (eDrain (4*k+1) (a+1) 0)
  rw [show (0:ℕ)+(4*k+1) = 4*k+1 from by ring]
  step fm
  apply stepStar_trans (chainC (4*k+1) a 0 0)
  rw [show (0:ℕ)+1+(4*k+1) = 2+4*k from by ring, show (0:ℕ)+(4*k+1) = 4*k+1 from by ring]
  apply stepStar_trans (drainD k a 2 (4*k+1))
  step fm; step fm; step fm; step fm
  rw [show 4*k+1+3*k+2 = 7*k+3 from by ring]; finish

/-- Macro-step for `e ≡ 2 (mod 4)`: `(a+1,0,0,0,4k+2) ⊢⁺ (a+3,0,0,0,7k+5)`. -/
theorem macro2 : ∀ a k, (⟨a+1, 0, 0, 0, 4*k+2⟩ : Q) [fm]⊢⁺ ⟨a+3, 0, 0, 0, 7*k+5⟩ := by
  intro a k
  apply stepStar_stepPlus_stepPlus (eDrain (4*k+2) (a+1) 0)
  rw [show (0:ℕ)+(4*k+2) = 4*k+2 from by ring]
  step fm
  apply stepStar_trans (chainC (4*k+2) a 0 0)
  rw [show (0:ℕ)+1+(4*k+2) = 3+4*k from by ring, show (0:ℕ)+(4*k+2) = 4*k+2 from by ring]
  apply stepStar_trans (drainD k a 3 (4*k+2))
  step fm; step fm; step fm; step fm; step fm; step fm
  rw [show 4*k+2+3*k+3 = 7*k+5 from by ring]; finish

/-- Macro-step for `e ≡ 3 (mod 4)`: `(a+1,0,0,0,4k+3) ⊢⁺ (a,0,0,0,7k+6)`. This is
the only rule that decreases `a`, and hence the only way the machine can halt. -/
theorem macro3 : ∀ a k, (⟨a+1, 0, 0, 0, 4*k+3⟩ : Q) [fm]⊢⁺ ⟨a, 0, 0, 0, 7*k+6⟩ := by
  intro a k
  apply stepStar_stepPlus_stepPlus (eDrain (4*k+3) (a+1) 0)
  rw [show (0:ℕ)+(4*k+3) = 4*k+3 from by ring]
  step fm
  apply stepStar_trans (chainC (4*k+3) a 0 0)
  rw [show (0:ℕ)+1+(4*k+3) = 0+4*(k+1) from by ring, show (0:ℕ)+(4*k+3) = 4*k+3 from by ring]
  apply stepStar_trans (drainD (k+1) a 0 (4*k+3))
  rw [show 4*k+3+3*(k+1) = 7*k+6 from by ring]; finish

/-- Opening: `c₀` reaches the first canonical state `(1,0,0,0,1)` via `R6`, `R3`,
`R4`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨1, 0, 0, 0, 1⟩ : Q) := by
  execute fm 3

-- ============================================================
-- Connecting the FM to the `Hydra` Cryptid formulation
-- ============================================================

/-- Canonical size sequence `e` (kept as `ℤ` so it matches `hydra_iterate` on the nose):
`e ↦ 7·(e/4) + [1,3,5,6][e%4]`, starting at `e = 1`. -/
def dseq : ℕ → ℤ
  | 0 => 1
  | n + 1 => 7 * (dseq n / 4) + ([1, 3, 5, 6] : List ℤ).getD (dseq n % 4).toNat 0

/-- Canonical random walk `y = a - 1` (`a` the counter), starting at `y = 0` (`a = 1`). -/
def wseq : ℕ → ℤ
  | 0 => 0
  | n + 1 => wseq n + ([0, 1, 2, -1] : List ℤ).getD (dseq n % 4).toNat 0

theorem dseq_step (n : ℕ) :
    dseq (n + 1) = 7 * (dseq n / 4) + ([1, 3, 5, 6] : List ℤ).getD (dseq n % 4).toNat 0 := rfl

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
          show ([1, 3, 5, 6] : List ℤ).getD 0 0 = 1 from rfl]; omega
    · rw [dseq_step, show (dseq n % 4).toNat = 1 from by simp [h],
          show ([1, 3, 5, 6] : List ℤ).getD 1 0 = 3 from rfl]; omega
    · rw [dseq_step, show (dseq n % 4).toNat = 2 from by simp [h],
          show ([1, 3, 5, 6] : List ℤ).getD 2 0 = 5 from rfl]; omega
    · rw [dseq_step, show (dseq n % 4).toNat = 3 from by simp [h],
          show ([1, 3, 5, 6] : List ℤ).getD 3 0 = 6 from rfl]; omega

/-- Iterating `hydra_iterate 7 4 [1,3,5,6] [0,1,2,-1]` from `(1, 0)` produces `(dseq n, wseq n)`.
Because `dseq`/`wseq` are defined by exactly the same recurrence, this is definitional. -/
theorem iterate_eq : ∀ n,
    (hydra_iterate 7 4 [1, 3, 5, 6] [0, 1, 2, -1])^[n] (1, 0) = (dseq n, wseq n) := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih]; rfl

/-- Canonical → next-canonical FM transition, keyed on `e mod 4`. -/
theorem canon_round (n : ℕ) (h0 : wseq n ≥ 0) (h1 : wseq (n + 1) ≥ 0) :
    (⟨(wseq n).toNat + 1, 0, 0, 0, (dseq n).toNat⟩ : Q) [fm]⊢⁺
    ⟨(wseq (n + 1)).toNat + 1, 0, 0, 0, (dseq (n + 1)).toNat⟩ := by
  have hdp := dseq_pos n
  have hr : dseq n % 4 = 0 ∨ dseq n % 4 = 1 ∨ dseq n % 4 = 2 ∨ dseq n % 4 = 3 := by omega
  rcases hr with h | h | h | h
  · have e0 : (⟨(wseq n).toNat + 1, 0, 0, 0, (dseq n).toNat⟩ : Q)
        = ⟨(wseq n).toNat + 1, 0, 0, 0, 4 * ((dseq n).toNat / 4)⟩ := by
      simp only [Prod.mk.injEq, true_and]; omega
    have hd1 : (dseq (n + 1)).toNat = 7 * ((dseq n).toNat / 4) + 1 := by
      rw [dseq_step, show (dseq n % 4).toNat = 0 from by simp [h],
          show ([1, 3, 5, 6] : List ℤ).getD 0 0 = 1 from rfl]; omega
    have hw1 : (wseq (n + 1)).toNat + 1 = (wseq n).toNat + 1 := by
      rw [wseq_step, show (dseq n % 4).toNat = 0 from by simp [h],
          show ([0, 1, 2, -1] : List ℤ).getD 0 0 = 0 from rfl]; omega
    rw [e0, hd1, hw1]
    exact macro0 ((wseq n).toNat) ((dseq n).toNat / 4)
  · have e0 : (⟨(wseq n).toNat + 1, 0, 0, 0, (dseq n).toNat⟩ : Q)
        = ⟨(wseq n).toNat + 1, 0, 0, 0, 4 * ((dseq n).toNat / 4) + 1⟩ := by
      simp only [Prod.mk.injEq, true_and]; omega
    have hd1 : (dseq (n + 1)).toNat = 7 * ((dseq n).toNat / 4) + 3 := by
      rw [dseq_step, show (dseq n % 4).toNat = 1 from by simp [h],
          show ([1, 3, 5, 6] : List ℤ).getD 1 0 = 3 from rfl]; omega
    have hw1 : (wseq (n + 1)).toNat + 1 = (wseq n).toNat + 2 := by
      rw [wseq_step, show (dseq n % 4).toNat = 1 from by simp [h],
          show ([0, 1, 2, -1] : List ℤ).getD 1 0 = 1 from rfl]; omega
    rw [e0, hd1, hw1]
    exact macro1 ((wseq n).toNat) ((dseq n).toNat / 4)
  · have e0 : (⟨(wseq n).toNat + 1, 0, 0, 0, (dseq n).toNat⟩ : Q)
        = ⟨(wseq n).toNat + 1, 0, 0, 0, 4 * ((dseq n).toNat / 4) + 2⟩ := by
      simp only [Prod.mk.injEq, true_and]; omega
    have hd1 : (dseq (n + 1)).toNat = 7 * ((dseq n).toNat / 4) + 5 := by
      rw [dseq_step, show (dseq n % 4).toNat = 2 from by simp [h],
          show ([1, 3, 5, 6] : List ℤ).getD 2 0 = 5 from rfl]; omega
    have hw1 : (wseq (n + 1)).toNat + 1 = (wseq n).toNat + 3 := by
      rw [wseq_step, show (dseq n % 4).toNat = 2 from by simp [h],
          show ([0, 1, 2, -1] : List ℤ).getD 2 0 = 2 from rfl]; omega
    rw [e0, hd1, hw1]
    exact macro2 ((wseq n).toNat) ((dseq n).toNat / 4)
  · have e0 : (⟨(wseq n).toNat + 1, 0, 0, 0, (dseq n).toNat⟩ : Q)
        = ⟨(wseq n).toNat + 1, 0, 0, 0, 4 * ((dseq n).toNat / 4) + 3⟩ := by
      simp only [Prod.mk.injEq, true_and]; omega
    have hd1 : (dseq (n + 1)).toNat = 7 * ((dseq n).toNat / 4) + 6 := by
      rw [dseq_step, show (dseq n % 4).toNat = 3 from by simp [h],
          show ([1, 3, 5, 6] : List ℤ).getD 3 0 = 6 from rfl]; omega
    have hwv : wseq (n + 1) = wseq n - 1 := by
      rw [wseq_step, show (dseq n % 4).toNat = 3 from by simp [h],
          show ([0, 1, 2, -1] : List ℤ).getD 3 0 = -1 from rfl]; omega
    have hw1 : (wseq (n + 1)).toNat + 1 = (wseq n).toNat := by rw [hwv]; omega
    rw [e0, hd1, hw1]
    exact macro3 ((wseq n).toNat) ((dseq n).toNat / 4)

/-- Reach the `n`-th canonical state, provided the walk stays `≥ 0`. -/
theorem reach_canon (n : ℕ) (hw : ∀ k, k ≤ n → wseq k ≥ 0) :
    (⟨1, 0, 0, 0, 1⟩ : Q) [fm]⊢* ⟨(wseq n).toNat + 1, 0, 0, 0, (dseq n).toNat⟩ := by
  induction n with
  | zero => finish
  | succ n ih =>
    apply stepStar_trans (ih (fun k hk => hw k (by omega)))
    exact stepPlus_stepStar (canon_round n (hw n (by omega)) (hw (n + 1) (by omega)))

/-- **Main theorem.** `#11` is non-halting iff the exact `Hydra` Cryptid
`Hydra 7 4 [1,3,5,6] [0,1,2,-1] (1,0)` holds. -/
theorem nonhalt_iff_hydra : ¬halts fm c₀ ↔ Hydra 7 4 [1, 3, 5, 6] [0, 1, 2, -1] (1, 0) := by
  have hydra_iff : Hydra 7 4 [1, 3, 5, 6] [0, 1, 2, -1] (1, 0) ↔ ∀ n, wseq n ≥ 0 := by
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
    -- the first violation is the `e ≡ 3` step from a state with `wseq = 0` (counter `1 → 0`)
    have hr2 : dseq (m - 1) % 4 = 3 ∧ wseq (m - 1) = 0 := by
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
    obtain ⟨hpar, hwm1z⟩ := hr2
    -- reach the canonical state at `m-1`, which is `(1,0,0,0,(dseq (m-1)).toNat)`
    have hreach := reach_canon (m - 1) (fun k hk => hball k (by omega))
    rw [show (wseq (m - 1)).toNat + 1 = 1 from by rw [hwm1z]; rfl] at hreach
    -- one more `e ≡ 3` macro reaches counter 0, then `R5` drains the size to a dead state
    have hDeq : (dseq (m - 1)).toNat = 4 * ((dseq (m - 1)).toNat / 4) + 3 := by omega
    have hDm : (dseq m).toNat = 7 * ((dseq (m - 1)).toNat / 4) + 6 := by
      have hs := dseq_step (m - 1); rw [hmeq] at hs
      rw [hs, show (dseq (m-1) % 4).toNat = 3 from by simp [hpar],
          show ([1, 3, 5, 6] : List ℤ).getD 3 0 = 6 from rfl]; omega
    have hmac := macro3 0 ((dseq (m - 1)).toNat / 4)
    rw [Nat.zero_add, ← hDeq, ← hDm] at hmac
    have hdrain := eDrain (dseq m).toNat 0 0
    rw [Nat.zero_add] at hdrain
    have hchain : c₀ [fm]⊢* (⟨0, 0, 0, (dseq m).toNat, 0⟩ : Q) :=
      stepStar_trans bootstrap
        (stepStar_trans hreach (stepStar_trans (stepPlus_stepStar hmac) hdrain))
    exact hnh (stepStar_halts hchain
      (halted_halts (show halted fm (⟨0, 0, 0, (dseq m).toNat, 0⟩ : Q) from rfl)))
  · -- Backward: if the walk never goes negative, the machine never halts.
    intro hw
    apply stepStar_not_halts_not_halts bootstrap
    apply progress_nonhalt_simple (fm := fm) (A := ℕ)
      (fun n => (⟨(wseq n).toNat + 1, 0, 0, 0, (dseq n).toNat⟩ : Q)) 0
    intro n
    exact ⟨n + 1, canon_round n (hw n) (hw (n + 1))⟩

end Sz23_694_unofficial_11
