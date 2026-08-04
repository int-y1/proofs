import BBfLean.FM
import BBfLean.Cryptid
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #220: [2/15, 1/6, 49/3, 99/2, 25/11, 2/7]

Vector representation:
```
 1 -1 -1  0  0
-1 -1  0  0  0
 0 -1  0  2  0
-1  2  0  0  1
 0  0  2  0 -1
 1  0  0 -1  0
```

This Fractran program may be a Cryptid.

## Orbit structure

The orbit runs through a single canonical family `(0, 0, 0, d, e)` carrying a
slowly-moving counter `d` and an exponentially growing "size" `e`. Every canonical
state with `d ≥ 1` and `e ≥ 1` maps to the next canonical state by a clean
macro-step whose behaviour depends only on `e mod 3` (writing `e = 3m + r`):

* `r = 0` : `(0,0,0,d,3m+3) ⊢⁺ (0,0,0,d+3,4m+5)`  (`e ↦ 4m+5`, `d += 3`)
* `r = 1` : `(0,0,0,d,3m+1) ⊢⁺ (0,0,0,d+1,4m+2)`  (`e ↦ 4m+2`, `d += 1`)
* `r = 2` : `(0,0,0,d,3m+2) ⊢⁺ (0,0,0,d-1,4m+3)`  (`e ↦ 4m+3`, `d -= 1`)

So `e` is transformed by a "multiply-by-4/3 base-3 odometer" (`e = 3m+r ↦ 4m+r+1`)
and grows like `(4/3)ⁿ`, while `d` accumulates increments `+3 / +1 / -1` selected by
the current base-3 digit of `e`. The machine HALTS iff it ever reaches
`(0,0,0,0,e)`, i.e. iff the counter `d` ever hits `0` (that state drains `e` into
`c` and dead-ends at `(0,0,2e,0,0)`).

## Why it is a Cryptid

Whether `d` ever reaches `0` is governed by the base-3 digit sequence of an
exponentially growing orbit, a Collatz-like statement with no elementary
invariant. Empirically the residues `e mod 3` equidistribute over `{0,1,2}`, so
`d` has average drift `+1` per macro-step; simulating `6·10⁴` macro-steps (during
which `e` grows past `7000` digits) `d` climbs steadily and never once drops below
its initial value `4`. The program therefore most likely does NOT halt, but a
rigorous non-halting proof would require controlling the base-3 digit distribution
of the orbit, which is intractable, so it is treated as a Cryptid.

## What is proven (essentially complete high-level rules)

The lemmas below cover EVERY canonical state (all three residue classes), so they
simulate the machine canonical-to-canonical for arbitrarily long; the only thing
left unproven is that the counter `d` stays positive forever.

* `bootstrap` : `c₀ ⊢* (0,0,0,4,1)`, the first canonical state.
* `macro0` / `macro1` / `macro2` : the canonical → next-canonical macro-steps for
  `e ≡ 0, 1, 2 (mod 3)` respectively — the complete transition table. Each input
  is written with `d = D+1` so the counter is manifestly `≥ 1`.

The macro-steps are assembled from the reusable phase lemmas `phaseA` (the `R5`
register-transfer drain of `e` into `c`), `phaseC` (the `R4,R1,R1` growth chain
that pumps `c` into `a`) and `phaseD` (the `R4,R2,R2` three-step drain of `a`).

Author: Claude Opus 4.8
Tokens used: 91873
-/

namespace Sz23_694_unofficial_220

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+1, b, c, d, e⟩
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d+2, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+2, c, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+2, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a+1, b, c, d, e⟩
  | _ => none

/-- Opening: `c₀` reaches the first canonical state `(0,0,0,4,1)`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 0, 4, 1⟩ : Q) := by
  execute fm 3

/-- Register-transfer drain (`R5` repeated): with `a = b = 0`, move register `e`
into `c` two units at a time. -/
theorem phaseA : ∀ E C D, (⟨0, 0, C, D, E⟩ : Q) [fm]⊢* ⟨0, 0, C+2*E, D, 0⟩ := by
  intro E
  induction E with
  | zero => intro C D; rw [show C+2*0 = C from by ring]; finish
  | succ E ih =>
    intro C D
    step fm
    apply stepStar_trans (ih (C+2) D)
    rw [show (C+2)+2*E = C+2*(E+1) from by ring]; finish

/-- Growth chain (`R4,R1,R1` repeated): each two units of `c` are pumped into `a`
while `e` grows by one, keeping `b = 0`. -/
theorem phaseC : ∀ K a D e, (⟨a+1, 0, 2*K, D, e⟩ : Q) [fm]⊢* ⟨a+1+K, 0, 0, D, e+K⟩ := by
  intro K
  induction K with
  | zero => intro a D e; rw [show 2*0 = 0 from by ring, show a+1+0 = a+1 from by ring,
      show e+0 = e from by ring]; finish
  | succ K ih =>
    intro a D e
    rw [show 2*(K+1) = 2*K+1+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (a+1) D (e+1))
    rw [show a+1+1+K = a+1+(K+1) from by ring, show e+1+K = e+(K+1) from by ring]; finish

/-- Three-step drain (`R4,R2,R2` repeated): with `b = c = 0`, every three units of
`a` are consumed while `e` grows by one. -/
theorem phaseD : ∀ K a D e, (⟨a+3*K, 0, 0, D, e⟩ : Q) [fm]⊢* ⟨a, 0, 0, D, e+K⟩ := by
  intro K
  induction K with
  | zero => intro a D e; rw [show a+3*0 = a from by ring, show e+0 = e from by ring]; finish
  | succ K ih =>
    intro a D e
    rw [show a+3*(K+1) = a+3*K+2+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih a D (e+1))
    rw [show e+1+K = e+(K+1) from by ring]; finish

/-- Macro-step for `e ≡ 0 (mod 3)`: `(0,0,0,D+1,3m+3) ⊢⁺ (0,0,0,D+4,4m+5)`. -/
theorem macro0 : ∀ D m, (⟨0, 0, 0, D+1, 3*m+3⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, D+4, 4*m+5⟩ := by
  intro D m
  apply stepStar_stepPlus_stepPlus (phaseA (3*m+3) 0 (D+1))
  rw [show (0:ℕ)+2*(3*m+3) = 2*(3*m+3) from by ring]
  step fm
  apply stepStar_trans (phaseC (3*m+3) 0 D 0)
  rw [show 0+1+(3*m+3) = 1+3*(m+1) from by ring, show (0:ℕ)+(3*m+3) = 3*m+3 from by ring]
  apply stepStar_trans (phaseD (m+1) 1 D (3*m+3))
  rw [show (3*m+3)+(m+1) = 4*m+4 from by ring]
  step fm; step fm; step fm
  finish

/-- Macro-step for `e ≡ 1 (mod 3)`: `(0,0,0,D+1,3m+1) ⊢⁺ (0,0,0,D+2,4m+2)`. -/
theorem macro1 : ∀ D m, (⟨0, 0, 0, D+1, 3*m+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, D+2, 4*m+2⟩ := by
  intro D m
  apply stepStar_stepPlus_stepPlus (phaseA (3*m+1) 0 (D+1))
  rw [show (0:ℕ)+2*(3*m+1) = 2*(3*m+1) from by ring]
  step fm
  apply stepStar_trans (phaseC (3*m+1) 0 D 0)
  rw [show 0+1+(3*m+1) = 2+3*m from by ring, show (0:ℕ)+(3*m+1) = 3*m+1 from by ring]
  apply stepStar_trans (phaseD m 2 D (3*m+1))
  rw [show (3*m+1)+m = 4*m+1 from by ring]
  step fm; step fm; step fm
  finish

/-- Macro-step for `e ≡ 2 (mod 3)`: `(0,0,0,D+1,3m+2) ⊢⁺ (0,0,0,D,4m+3)`. -/
theorem macro2 : ∀ D m, (⟨0, 0, 0, D+1, 3*m+2⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, D, 4*m+3⟩ := by
  intro D m
  apply stepStar_stepPlus_stepPlus (phaseA (3*m+2) 0 (D+1))
  rw [show (0:ℕ)+2*(3*m+2) = 2*(3*m+2) from by ring]
  step fm
  apply stepStar_trans (phaseC (3*m+2) 0 D 0)
  rw [show 0+1+(3*m+2) = 0+3*(m+1) from by ring, show (0:ℕ)+(3*m+2) = 3*m+2 from by ring]
  apply stepStar_trans (phaseD (m+1) 0 D (3*m+2))
  rw [show (3*m+2)+(m+1) = 4*m+3 from by ring]
  finish

-- ============================================================
-- Connecting the FM to the `Hydra` Cryptid formulation
-- ============================================================

/-- Canonical size sequence `e` (register `e`, kept as `ℤ` so it matches
`hydra_iterate` on the nose): `e ↦ 4·(e/3) + [1,2,3][e%3]`, starting at `e = 1`. -/
def dseq : ℕ → ℤ
  | 0 => 1
  | n + 1 => 4 * (dseq n / 3) + ([1, 2, 3] : List ℤ).getD (dseq n % 3).toNat 0

/-- Canonical random walk `y = d - 1` (`d` the counter), starting at `y = 3` (`d = 4`). -/
def wseq : ℕ → ℤ
  | 0 => 3
  | n + 1 => wseq n + ([3, 1, -1] : List ℤ).getD (dseq n % 3).toNat 0

theorem dseq_step (n : ℕ) :
    dseq (n + 1) = 4 * (dseq n / 3) + ([1, 2, 3] : List ℤ).getD (dseq n % 3).toNat 0 := rfl

theorem wseq_step (n : ℕ) :
    wseq (n + 1) = wseq n + ([3, 1, -1] : List ℤ).getD (dseq n % 3).toNat 0 := rfl

/-- The size stays `≥ 1`. -/
theorem dseq_pos : ∀ n, dseq n ≥ 1 := by
  intro n
  induction n with
  | zero => decide
  | succ n ih =>
    have hr : dseq n % 3 = 0 ∨ dseq n % 3 = 1 ∨ dseq n % 3 = 2 := by omega
    rcases hr with h | h | h
    · rw [dseq_step, show (dseq n % 3).toNat = 0 from by simp [h],
          show ([1, 2, 3] : List ℤ).getD 0 0 = 1 from rfl]; omega
    · rw [dseq_step, show (dseq n % 3).toNat = 1 from by simp [h],
          show ([1, 2, 3] : List ℤ).getD 1 0 = 2 from rfl]; omega
    · rw [dseq_step, show (dseq n % 3).toNat = 2 from by simp [h],
          show ([1, 2, 3] : List ℤ).getD 2 0 = 3 from rfl]; omega

/-- Iterating `hydra_iterate 4 3 [1,2,3] [3,1,-1]` from `(1, 3)` produces `(dseq n, wseq n)`.
Because `dseq`/`wseq` are defined by exactly the same recurrence, this is definitional. -/
theorem iterate_eq : ∀ n,
    (hydra_iterate 4 3 [1, 2, 3] [3, 1, -1])^[n] (1, 3) = (dseq n, wseq n) := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih]; rfl

/-- Canonical → next-canonical FM transition, keyed on `e mod 3` (size in slot `e`,
counter in slot `d`). -/
theorem canon_round (n : ℕ) (h0 : wseq n ≥ 0) (h1 : wseq (n + 1) ≥ 0) :
    (⟨0, 0, 0, (wseq n).toNat + 1, (dseq n).toNat⟩ : Q) [fm]⊢⁺
    ⟨0, 0, 0, (wseq (n + 1)).toNat + 1, (dseq (n + 1)).toNat⟩ := by
  have hdp := dseq_pos n
  have hr : dseq n % 3 = 0 ∨ dseq n % 3 = 1 ∨ dseq n % 3 = 2 := by omega
  rcases hr with h | h | h
  · -- residue 0: `macro0` is stated for size `3m+3`, so `m = e/3 - 1`
    have e0 : (⟨0, 0, 0, (wseq n).toNat + 1, (dseq n).toNat⟩ : Q)
        = ⟨0, 0, 0, (wseq n).toNat + 1, 3 * ((dseq n).toNat / 3 - 1) + 3⟩ := by
      simp only [Prod.mk.injEq, true_and]; omega
    have hd1 : (dseq (n + 1)).toNat = 4 * ((dseq n).toNat / 3 - 1) + 5 := by
      rw [dseq_step, show (dseq n % 3).toNat = 0 from by simp [h],
          show ([1, 2, 3] : List ℤ).getD 0 0 = 1 from rfl]; omega
    have hw1 : (wseq (n + 1)).toNat + 1 = (wseq n).toNat + 4 := by
      rw [wseq_step, show (dseq n % 3).toNat = 0 from by simp [h],
          show ([3, 1, -1] : List ℤ).getD 0 0 = 3 from rfl]; omega
    rw [e0, hd1, hw1]
    exact macro0 ((wseq n).toNat) ((dseq n).toNat / 3 - 1)
  · have e0 : (⟨0, 0, 0, (wseq n).toNat + 1, (dseq n).toNat⟩ : Q)
        = ⟨0, 0, 0, (wseq n).toNat + 1, 3 * ((dseq n).toNat / 3) + 1⟩ := by
      simp only [Prod.mk.injEq, true_and]; omega
    have hd1 : (dseq (n + 1)).toNat = 4 * ((dseq n).toNat / 3) + 2 := by
      rw [dseq_step, show (dseq n % 3).toNat = 1 from by simp [h],
          show ([1, 2, 3] : List ℤ).getD 1 0 = 2 from rfl]; omega
    have hw1 : (wseq (n + 1)).toNat + 1 = (wseq n).toNat + 2 := by
      rw [wseq_step, show (dseq n % 3).toNat = 1 from by simp [h],
          show ([3, 1, -1] : List ℤ).getD 1 0 = 1 from rfl]; omega
    rw [e0, hd1, hw1]
    exact macro1 ((wseq n).toNat) ((dseq n).toNat / 3)
  · have e0 : (⟨0, 0, 0, (wseq n).toNat + 1, (dseq n).toNat⟩ : Q)
        = ⟨0, 0, 0, (wseq n).toNat + 1, 3 * ((dseq n).toNat / 3) + 2⟩ := by
      simp only [Prod.mk.injEq, true_and]; omega
    have hd1 : (dseq (n + 1)).toNat = 4 * ((dseq n).toNat / 3) + 3 := by
      rw [dseq_step, show (dseq n % 3).toNat = 2 from by simp [h],
          show ([1, 2, 3] : List ℤ).getD 2 0 = 3 from rfl]; omega
    have hwv : wseq (n + 1) = wseq n - 1 := by
      rw [wseq_step, show (dseq n % 3).toNat = 2 from by simp [h],
          show ([3, 1, -1] : List ℤ).getD 2 0 = -1 from rfl]; omega
    have hw1 : (wseq (n + 1)).toNat + 1 = (wseq n).toNat := by rw [hwv]; omega
    rw [e0, hd1, hw1]
    exact macro2 ((wseq n).toNat) ((dseq n).toNat / 3)

/-- Reach the `n`-th canonical state, provided the walk stays `≥ 0`. -/
theorem reach_canon (n : ℕ) (hw : ∀ k, k ≤ n → wseq k ≥ 0) :
    (⟨0, 0, 0, 4, 1⟩ : Q) [fm]⊢* ⟨0, 0, 0, (wseq n).toNat + 1, (dseq n).toNat⟩ := by
  induction n with
  | zero => finish
  | succ n ih =>
    apply stepStar_trans (ih (fun k hk => hw k (by omega)))
    exact stepPlus_stepStar (canon_round n (hw n (by omega)) (hw (n + 1) (by omega)))

/-- **Main theorem.** `#220` is non-halting iff the exact `Hydra` Cryptid
`Hydra 4 3 [1,2,3] [3,1,-1] (1,3)` holds. -/
theorem nonhalt_iff_hydra : ¬halts fm c₀ ↔ Hydra 4 3 [1, 2, 3] [3, 1, -1] (1, 3) := by
  have hydra_iff : Hydra 4 3 [1, 2, 3] [3, 1, -1] (1, 3) ↔ ∀ n, wseq n ≥ 0 := by
    unfold Hydra
    simp only [show ((4 : ℕ) : ℤ) = 4 from Nat.cast_ofNat,
      show ((3 : ℕ) : ℤ) = 3 from Nat.cast_ofNat]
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
      rw [hm00, show wseq 0 = (3 : ℤ) from rfl] at hmneg
      omega
    have hbm1 : wseq (m - 1) ≥ 0 := hball (m - 1) (by omega)
    have hmeq : (m - 1) + 1 = m := by omega
    have hwm : wseq m = wseq (m - 1) + ([3, 1, -1] : List ℤ).getD (dseq (m - 1) % 3).toNat 0 := by
      have hs := wseq_step (m - 1); rwa [hmeq] at hs
    have hdp := dseq_pos (m - 1)
    -- the first violation is the `e ≡ 2` step from a state with `wseq = 0` (counter `1 → 0`)
    have hr2 : dseq (m - 1) % 3 = 2 ∧ wseq (m - 1) = 0 := by
      have hr : dseq (m-1) % 3 = 0 ∨ dseq (m-1) % 3 = 1 ∨ dseq (m-1) % 3 = 2 := by omega
      rcases hr with h | h | h
      · exfalso; rw [show (dseq (m-1) % 3).toNat = 0 from by simp [h],
          show ([3, 1, -1] : List ℤ).getD 0 0 = 3 from rfl] at hwm; omega
      · exfalso; rw [show (dseq (m-1) % 3).toNat = 1 from by simp [h],
          show ([3, 1, -1] : List ℤ).getD 1 0 = 1 from rfl] at hwm; omega
      · rw [show (dseq (m-1) % 3).toNat = 2 from by simp [h],
          show ([3, 1, -1] : List ℤ).getD 2 0 = -1 from rfl] at hwm
        exact ⟨h, by omega⟩
    obtain ⟨hpar, hwm1z⟩ := hr2
    -- reach the canonical state at `m-1`, which is `(0,0,0, 1, (dseq (m-1)).toNat)`
    have hreach := reach_canon (m - 1) (fun k hk => hball k (by omega))
    rw [show (wseq (m - 1)).toNat + 1 = 1 from by rw [hwm1z]; rfl] at hreach
    -- one more `e ≡ 2` macro reaches counter 0, then `R5` drains the size to a dead state
    have hDeq : (dseq (m - 1)).toNat = 3 * ((dseq (m - 1)).toNat / 3) + 2 := by omega
    have hDm : (dseq m).toNat = 4 * ((dseq (m - 1)).toNat / 3) + 3 := by
      have hs := dseq_step (m - 1); rw [hmeq] at hs
      rw [hs, show (dseq (m-1) % 3).toNat = 2 from by simp [hpar],
          show ([1, 2, 3] : List ℤ).getD 2 0 = 3 from rfl]; omega
    have hmac := macro2 0 ((dseq (m - 1)).toNat / 3)
    rw [Nat.zero_add, ← hDeq, ← hDm] at hmac
    have hdrain := phaseA (dseq m).toNat 0 0
    rw [Nat.zero_add] at hdrain
    have hchain : c₀ [fm]⊢* (⟨0, 0, 2 * (dseq m).toNat, 0, 0⟩ : Q) :=
      stepStar_trans bootstrap
        (stepStar_trans hreach (stepStar_trans (stepPlus_stepStar hmac) hdrain))
    exact hnh (stepStar_halts hchain
      (halted_halts (show halted fm (⟨0, 0, 2 * (dseq m).toNat, 0, 0⟩ : Q) from rfl)))
  · -- Backward: if the walk never goes negative, the machine never halts.
    intro hw
    apply stepStar_not_halts_not_halts bootstrap
    apply progress_nonhalt_simple (fm := fm) (A := ℕ)
      (fun n => (⟨0, 0, 0, (wseq n).toNat + 1, (dseq n).toNat⟩ : Q)) 0
    intro n
    exact ⟨n + 1, canon_round n (hw n) (hw (n + 1))⟩

end Sz23_694_unofficial_220
