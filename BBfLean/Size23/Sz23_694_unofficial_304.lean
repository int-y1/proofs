import BBfLean.FM
import BBfLean.Cryptid
import BBfLean.Size23.Conjugacy
import BBfLean.Size23.Sz23_694_unofficial_218
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #304: [4/15, 1/12, 21/2, 121/3, 5/7, 2/11]

Vector representation:
```
 2 -1 -1  0  0
-2 -1  0  0  0
-1  1  0  1  0
 0 -1  0  0  2
 0  0  1 -1  0
 1  0  0  0 -1
```

This Fractran program may be a Cryptid.

## Orbit structure

The orbit runs through a single canonical family `(0, 0, 0, d, e)` carrying a
growing "size" `d` and a slowly-moving counter `e`. From `(0,0,0,d,e)` register
`d` is first moved into `c` (`R5`), one `R6` pulls a unit into `a`, an `R3,R1`
growth chain rebuilds `a` up to `d+1` while emptying `c`, and finally an `R3,R2`
drain empties `a` back into `d`. The net map depends only on `d mod 3`:

* `d ≡ 0` : `(0,0,0,3m+3,e+1) ⊢⁺ (0,0,0,4m+5,e+2)`  (`d ↦ (4d)/3+1`, `e += 1`)
* `d ≡ 1` : `(0,0,0,3m+1,e+1) ⊢⁺ (0,0,0,4m+3,e+4)`  (`d ↦ (4d+5)/3`, `e += 3`)
* `d ≡ 2` : `(0,0,0,3m+2,e+1) ⊢⁺ (0,0,0,4m+3,e)`    (`d ↦ (4d+1)/3`, `e -= 1`)

So `d` is transformed by a "multiply-by-4/3 base-3 odometer" and grows like
`(4/3)ⁿ`, while `e` accumulates increments `+1 / +3 / -1` selected by the current
base-3 digit of `d`. The machine HALTS iff it reaches a state `(0,0,0,d,0)`, i.e.
iff the counter `e` ever hits `0` (then `R5` empties `d` into `c` and `(0,0,c,0,0)`
is dead).

## Why it is a Cryptid

Whether `e` ever reaches `0` is governed by the base-3 digit sequence of an
exponentially growing orbit — a Collatz-like statement with no elementary
invariant. Empirically the residues `d mod 3` equidistribute over `{0,1,2}`, so
`e` has average drift `(+1+3-1)/3 = +1` per macro-step; simulating `5·10⁶` FM
steps (during which `d` climbs past `170000`) `e` rises steadily and never once
drops below its initial value `2`. The program therefore most likely does NOT
halt, but a rigorous non-halting proof would require controlling the base-3 digit
distribution of the orbit, which is intractable, so it is treated as a Cryptid.

## What is proven (essentially complete high-level rules)

The lemmas below cover EVERY canonical state (all three residue classes `d mod 3`,
each written so the counter is `≥ 1`), so they simulate the machine
canonical-to-canonical for arbitrarily long; the only thing left unproven is that
the counter `e` stays positive forever.

* `bootstrap` : `c₀ ⊢* (0,0,0,1,2)`, the first canonical state (`d ≡ 1`, `m = 0`).
* `macro0` / `macro1` / `macro2` : the canonical → next-canonical macro-steps for
  `d ≡ 0, 1, 2 (mod 3)` respectively — the complete transition table.

The macro-steps are assembled from the reusable phase lemmas `transferR5` (the
`R5` register-transfer of `d` into `c`), `growth` (the `R3,R1` growth chain that
rebuilds `a` while emptying `c`) and `drain` (the `R3,R2` super-round draining `a`
back into `d`).

Author: Claude
Tokens used: 78355
-/

namespace Sz23_694_unofficial_304

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+2, b+1, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d+1, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d, e+2⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a+1, b, c, d, e⟩
  | _ => none

/-- Opening: `c₀` reaches the first canonical state `(0,0,0,1,2)` (index `d = 1`,
counter `e = 2`) via `R3` then `R4`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 0, 1, 2⟩ : Q) := by
  execute fm 2

/-- Register-transfer (`R5` repeated): move register `d` into `c`. -/
theorem transferR5 : ∀ D C e, (⟨0, 0, C, D, e⟩ : Q) [fm]⊢* ⟨0, 0, C+D, 0, e⟩ := by
  intro D; induction D with
  | zero => intro C e; rw [show C+0 = C from by ring]; finish
  | succ D ih =>
    intro C e
    step fm
    apply stepStar_trans (ih (C+1) e)
    rw [show (C+1)+D = C+(D+1) from by ring]; finish

/-- Growth chain (`R3` then `R1` repeated): with `a = D+1`, each unit of register
`c` is moved into `a` (net `+1`) and `d` while `a` keeps its running value. -/
theorem growth : ∀ N D e, (⟨D+1, 0, N, D, e⟩ : Q) [fm]⊢* ⟨D+N+1, 0, 0, D+N, e⟩ := by
  intro N; induction N with
  | zero => intro D e; rw [show D+0 = D from by ring]; finish
  | succ N ih =>
    intro D e
    step fm; step fm
    apply stepStar_trans (ih (D+1) e)
    rw [show D+1+N = D+(N+1) from by ring]; finish

/-- Drain super-round (`R3` then `R2`): with `c = 0`, every three units of `a` are
consumed while `d` gains one, leaving the remainder `A` in `a`. -/
theorem drain : ∀ q A D e, (⟨A + 3*q, 0, 0, D, e⟩ : Q) [fm]⊢* ⟨A, 0, 0, D+q, e⟩ := by
  intro q; induction q with
  | zero => intro A D e; rw [show A+3*0 = A from by ring, show D+0 = D from by ring]; finish
  | succ q ih =>
    intro A D e
    rw [show A+3*(q+1) = (A+3*q+2)+1 from by ring]
    step fm; step fm
    apply stepStar_trans (ih A (D+1) e)
    rw [show (D+1)+q = D+(q+1) from by ring]; finish

/-- Macro-step for `d ≡ 0 (mod 3)`: `(0,0,0,3m+3,e+1) ⊢⁺ (0,0,0,4m+5,e+2)`. -/
theorem macro0 : ∀ m e, (⟨0, 0, 0, 3*m+3, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 4*m+5, e+2⟩ := by
  intro m e
  apply stepStar_stepPlus_stepPlus (transferR5 (3*m+3) 0 (e+1))
  rw [show (0:ℕ)+(3*m+3) = 3*m+3 from by ring]
  step fm
  apply stepStar_trans (growth (3*m+3) 0 e)
  rw [show (0:ℕ)+(3*m+3)+1 = 1+3*(m+1) from by ring,
      show (0:ℕ)+(3*m+3) = 3*m+3 from by ring]
  apply stepStar_trans (drain (m+1) 1 (3*m+3) e)
  step fm; step fm
  rw [show (3*m+3)+(m+1)+1 = 4*m+5 from by ring]; finish

/-- Macro-step for `d ≡ 1 (mod 3)`: `(0,0,0,3m+1,e+1) ⊢⁺ (0,0,0,4m+3,e+4)`. -/
theorem macro1 : ∀ m e, (⟨0, 0, 0, 3*m+1, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 4*m+3, e+4⟩ := by
  intro m e
  apply stepStar_stepPlus_stepPlus (transferR5 (3*m+1) 0 (e+1))
  rw [show (0:ℕ)+(3*m+1) = 3*m+1 from by ring]
  step fm
  apply stepStar_trans (growth (3*m+1) 0 e)
  rw [show (0:ℕ)+(3*m+1)+1 = 2+3*m from by ring,
      show (0:ℕ)+(3*m+1) = 3*m+1 from by ring]
  apply stepStar_trans (drain m 2 (3*m+1) e)
  step fm; step fm; step fm; step fm
  rw [show (3*m+1)+m+1+1 = 4*m+3 from by ring]; finish

/-- Macro-step for `d ≡ 2 (mod 3)`: `(0,0,0,3m+2,e+1) ⊢⁺ (0,0,0,4m+3,e)`. -/
theorem macro2 : ∀ m e, (⟨0, 0, 0, 3*m+2, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 4*m+3, e⟩ := by
  intro m e
  apply stepStar_stepPlus_stepPlus (transferR5 (3*m+2) 0 (e+1))
  rw [show (0:ℕ)+(3*m+2) = 3*m+2 from by ring]
  step fm
  apply stepStar_trans (growth (3*m+2) 0 e)
  rw [show (0:ℕ)+(3*m+2)+1 = 0+3*(m+1) from by ring,
      show (0:ℕ)+(3*m+2) = 3*m+2 from by ring]
  apply stepStar_trans (drain (m+1) 0 (3*m+2) e)
  rw [show (3*m+2)+(m+1) = 4*m+3 from by ring]; finish

-- ============================================================
-- Connecting the FM to the `Hydra` Cryptid formulation
-- ============================================================

/-- Canonical size sequence `d` (kept as `ℤ` so it matches `hydra_iterate` on the nose):
`d ↦ 4·(d/3) + [1,3,3][d%3]`, starting at `d = 1`. -/
def dseq : ℕ → ℤ
  | 0 => 1
  | n + 1 => 4 * (dseq n / 3) + ([1, 3, 3] : List ℤ).getD (dseq n % 3).toNat 0

/-- Canonical random walk `y = e - 1` (`e` the counter), starting at `y = 1` (`e = 2`). -/
def wseq : ℕ → ℤ
  | 0 => 1
  | n + 1 => wseq n + ([1, 3, -1] : List ℤ).getD (dseq n % 3).toNat 0

theorem dseq_step (n : ℕ) :
    dseq (n + 1) = 4 * (dseq n / 3) + ([1, 3, 3] : List ℤ).getD (dseq n % 3).toNat 0 := rfl

theorem wseq_step (n : ℕ) :
    wseq (n + 1) = wseq n + ([1, 3, -1] : List ℤ).getD (dseq n % 3).toNat 0 := rfl

/-- The size stays `≥ 1`. -/
theorem dseq_pos : ∀ n, dseq n ≥ 1 := by
  intro n
  induction n with
  | zero => decide
  | succ n ih =>
    have hr : dseq n % 3 = 0 ∨ dseq n % 3 = 1 ∨ dseq n % 3 = 2 := by omega
    rcases hr with h | h | h
    · rw [dseq_step, show (dseq n % 3).toNat = 0 from by simp [h],
          show ([1, 3, 3] : List ℤ).getD 0 0 = 1 from rfl]; omega
    · rw [dseq_step, show (dseq n % 3).toNat = 1 from by simp [h],
          show ([1, 3, 3] : List ℤ).getD 1 0 = 3 from rfl]; omega
    · rw [dseq_step, show (dseq n % 3).toNat = 2 from by simp [h],
          show ([1, 3, 3] : List ℤ).getD 2 0 = 3 from rfl]; omega

/-- Iterating `hydra_iterate 4 3 [1,3,3] [1,3,-1]` from `(1, 1)` produces `(dseq n, wseq n)`.
Because `dseq`/`wseq` are defined by exactly the same recurrence, this is definitional. -/
theorem iterate_eq : ∀ n,
    (hydra_iterate 4 3 [1, 3, 3] [1, 3, -1])^[n] (1, 1) = (dseq n, wseq n) := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih]; rfl

/-- Canonical → next-canonical FM transition, keyed on `d mod 3`. -/
theorem canon_round (n : ℕ) (h0 : wseq n ≥ 0) (h1 : wseq (n + 1) ≥ 0) :
    (⟨0, 0, 0, (dseq n).toNat, (wseq n).toNat + 1⟩ : Q) [fm]⊢⁺
    ⟨0, 0, 0, (dseq (n + 1)).toNat, (wseq (n + 1)).toNat + 1⟩ := by
  have hdp := dseq_pos n
  have hr : dseq n % 3 = 0 ∨ dseq n % 3 = 1 ∨ dseq n % 3 = 2 := by omega
  rcases hr with h | h | h
  · -- residue 0: `macro0` is stated for size `3m+3`, so `m = D/3 - 1`
    have e0 : (⟨0, 0, 0, (dseq n).toNat, (wseq n).toNat + 1⟩ : Q)
        = ⟨0, 0, 0, 3 * ((dseq n).toNat / 3 - 1) + 3, (wseq n).toNat + 1⟩ := by
      simp only [Prod.mk.injEq, true_and, and_true]; omega
    have hd1 : (dseq (n + 1)).toNat = 4 * ((dseq n).toNat / 3 - 1) + 5 := by
      rw [dseq_step, show (dseq n % 3).toNat = 0 from by simp [h],
          show ([1, 3, 3] : List ℤ).getD 0 0 = 1 from rfl]; omega
    have hw1 : (wseq (n + 1)).toNat + 1 = (wseq n).toNat + 2 := by
      rw [wseq_step, show (dseq n % 3).toNat = 0 from by simp [h],
          show ([1, 3, -1] : List ℤ).getD 0 0 = 1 from rfl]; omega
    rw [e0, hd1, hw1]
    exact macro0 ((dseq n).toNat / 3 - 1) ((wseq n).toNat)
  · have e0 : (⟨0, 0, 0, (dseq n).toNat, (wseq n).toNat + 1⟩ : Q)
        = ⟨0, 0, 0, 3 * ((dseq n).toNat / 3) + 1, (wseq n).toNat + 1⟩ := by
      simp only [Prod.mk.injEq, true_and, and_true]; omega
    have hd1 : (dseq (n + 1)).toNat = 4 * ((dseq n).toNat / 3) + 3 := by
      rw [dseq_step, show (dseq n % 3).toNat = 1 from by simp [h],
          show ([1, 3, 3] : List ℤ).getD 1 0 = 3 from rfl]; omega
    have hw1 : (wseq (n + 1)).toNat + 1 = (wseq n).toNat + 4 := by
      rw [wseq_step, show (dseq n % 3).toNat = 1 from by simp [h],
          show ([1, 3, -1] : List ℤ).getD 1 0 = 3 from rfl]; omega
    rw [e0, hd1, hw1]
    exact macro1 ((dseq n).toNat / 3) ((wseq n).toNat)
  · have e0 : (⟨0, 0, 0, (dseq n).toNat, (wseq n).toNat + 1⟩ : Q)
        = ⟨0, 0, 0, 3 * ((dseq n).toNat / 3) + 2, (wseq n).toNat + 1⟩ := by
      simp only [Prod.mk.injEq, true_and, and_true]; omega
    have hd1 : (dseq (n + 1)).toNat = 4 * ((dseq n).toNat / 3) + 3 := by
      rw [dseq_step, show (dseq n % 3).toNat = 2 from by simp [h],
          show ([1, 3, 3] : List ℤ).getD 2 0 = 3 from rfl]; omega
    have hwv : wseq (n + 1) = wseq n - 1 := by
      rw [wseq_step, show (dseq n % 3).toNat = 2 from by simp [h],
          show ([1, 3, -1] : List ℤ).getD 2 0 = -1 from rfl]; omega
    have hw1 : (wseq (n + 1)).toNat + 1 = (wseq n).toNat := by rw [hwv]; omega
    rw [e0, hd1, hw1]
    exact macro2 ((dseq n).toNat / 3) ((wseq n).toNat)

/-- Reach the `n`-th canonical state, provided the walk stays `≥ 0`. -/
theorem reach_canon (n : ℕ) (hw : ∀ k, k ≤ n → wseq k ≥ 0) :
    (⟨0, 0, 0, 1, 2⟩ : Q) [fm]⊢* ⟨0, 0, 0, (dseq n).toNat, (wseq n).toNat + 1⟩ := by
  induction n with
  | zero => finish
  | succ n ih =>
    apply stepStar_trans (ih (fun k hk => hw k (by omega)))
    exact stepPlus_stepStar (canon_round n (hw n (by omega)) (hw (n + 1) (by omega)))

/-- **Main theorem.** `#304` is non-halting iff the exact `Hydra` Cryptid
`Hydra 4 3 [1,3,3] [1,3,-1] (1,1)` holds. -/
theorem nonhalt_iff_hydra : ¬halts fm c₀ ↔ Hydra 4 3 [1, 3, 3] [1, 3, -1] (1, 1) := by
  have hydra_iff : Hydra 4 3 [1, 3, 3] [1, 3, -1] (1, 1) ↔ ∀ n, wseq n ≥ 0 := by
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
      rw [hm00, show wseq 0 = (1 : ℤ) from rfl] at hmneg
      omega
    have hbm1 : wseq (m - 1) ≥ 0 := hball (m - 1) (by omega)
    have hmeq : (m - 1) + 1 = m := by omega
    have hwm : wseq m = wseq (m - 1) + ([1, 3, -1] : List ℤ).getD (dseq (m - 1) % 3).toNat 0 := by
      have hs := wseq_step (m - 1); rwa [hmeq] at hs
    have hdp := dseq_pos (m - 1)
    -- the first violation is the `d ≡ 2` step from a state with `wseq = 0` (counter `1 → 0`)
    have hr2 : dseq (m - 1) % 3 = 2 ∧ wseq (m - 1) = 0 := by
      have hr : dseq (m-1) % 3 = 0 ∨ dseq (m-1) % 3 = 1 ∨ dseq (m-1) % 3 = 2 := by omega
      rcases hr with h | h | h
      · exfalso; rw [show (dseq (m-1) % 3).toNat = 0 from by simp [h],
          show ([1, 3, -1] : List ℤ).getD 0 0 = 1 from rfl] at hwm; omega
      · exfalso; rw [show (dseq (m-1) % 3).toNat = 1 from by simp [h],
          show ([1, 3, -1] : List ℤ).getD 1 0 = 3 from rfl] at hwm; omega
      · rw [show (dseq (m-1) % 3).toNat = 2 from by simp [h],
          show ([1, 3, -1] : List ℤ).getD 2 0 = -1 from rfl] at hwm
        exact ⟨h, by omega⟩
    obtain ⟨hpar, hwm1z⟩ := hr2
    -- reach the canonical state at `m-1`, which is `(0,0,0, (dseq (m-1)).toNat, 1)`
    have hreach := reach_canon (m - 1) (fun k hk => hball k (by omega))
    rw [show (wseq (m - 1)).toNat + 1 = 1 from by rw [hwm1z]; rfl] at hreach
    -- one more `d ≡ 2` macro reaches counter 0, then `R5` drains the size to a dead state
    have hDeq : (dseq (m - 1)).toNat = 3 * ((dseq (m - 1)).toNat / 3) + 2 := by omega
    have hDm : (dseq m).toNat = 4 * ((dseq (m - 1)).toNat / 3) + 3 := by
      have hs := dseq_step (m - 1); rw [hmeq] at hs
      rw [hs, show (dseq (m-1) % 3).toNat = 2 from by simp [hpar],
          show ([1, 3, 3] : List ℤ).getD 2 0 = 3 from rfl]; omega
    have hmac := macro2 ((dseq (m - 1)).toNat / 3) 0
    rw [Nat.zero_add, ← hDeq, ← hDm] at hmac
    have hdrain := transferR5 (dseq m).toNat 0 0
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

/-!
## Relation to #218

This machine's odometer is #218's *doubled*: `x₃₀₄ (n+1) = 2 * x₂₁₈ n + 1`.  The two `Hydra`
props look different — `geo` is `[1,3,3]` here against `[1,2,3]` there, and `walk` is
`[1,3,-1]` against `[3,1,-1]` — but that is only the digit relabeling `d ↦ 1 - d mod 3`
induced by `x ↦ 2x + 1`, which is exactly the reason #218's as-measured base-6 form
(`Hydra 8 6 [2,0,4,0,6,0] …`) had `gcd = 2`: this machine tracks the *odd* shadow of the
same base-6 system.  Both walks then take the same increments, one step out of phase, and
this machine's counter sits `1` above #218's.  So #218's counter is the one that would
reach `0` first and its non-halting forces this machine's.  The converse does not follow.
-/

/-- Machine #218. -/
abbrev fm218 := Sz23_694_unofficial_218.fm

/-- The start configuration of #218. -/
abbrev c218₀ := Sz23_694_unofficial_218.c₀

/-- The change of coordinates carrying #218's odometer onto this machine's. -/
def T218 : ℤ × ℤ → ℤ × ℤ := fun q ↦ (2 * q.1 + 1, q.2 + 1)

/-- `T218` intertwines the two `hydra_iterate` maps: one case per residue of the digit. -/
theorem key218 (p : ℤ × ℤ) :
    hydra_iterate 4 3 [1, 3, 3] [1, 3, -1] (T218 p)
      = T218 (hydra_iterate 4 3 [1, 2, 3] [3, 1, -1] p) := by
  obtain ⟨x, y⟩ := p
  simp only [T218, hydra_iterate, Prod.mk.injEq]
  rcases (show x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 by omega) with h | h | h
  · rw [show (x % 3).toNat = 0 from by omega,
        show ((2 * x + 1) % 3).toNat = 1 from by omega,
        show (2 * x + 1) / 3 = 2 * (x / 3) from by omega,
        show ([1, 3, 3] : List ℤ).getD 1 0 = 3 from rfl,
        show ([1, 3, -1] : List ℤ).getD 1 0 = 3 from rfl,
        show ([1, 2, 3] : List ℤ).getD 0 0 = 1 from rfl,
        show ([3, 1, -1] : List ℤ).getD 0 0 = 3 from rfl]
    omega
  · rw [show (x % 3).toNat = 1 from by omega,
        show ((2 * x + 1) % 3).toNat = 0 from by omega,
        show (2 * x + 1) / 3 = 2 * (x / 3) + 1 from by omega,
        show ([1, 3, 3] : List ℤ).getD 0 0 = 1 from rfl,
        show ([1, 3, -1] : List ℤ).getD 0 0 = 1 from rfl,
        show ([1, 2, 3] : List ℤ).getD 1 0 = 2 from rfl,
        show ([3, 1, -1] : List ℤ).getD 1 0 = 1 from rfl]
    omega
  · rw [show (x % 3).toNat = 2 from by omega,
        show ((2 * x + 1) % 3).toNat = 2 from by omega,
        show (2 * x + 1) / 3 = 2 * (x / 3) + 1 from by omega,
        show ([1, 3, 3] : List ℤ).getD 2 0 = 3 from rfl,
        show ([1, 3, -1] : List ℤ).getD 2 0 = -1 from rfl,
        show ([1, 2, 3] : List ℤ).getD 2 0 = 3 from rfl,
        show ([3, 1, -1] : List ℤ).getD 2 0 = -1 from rfl]
    omega

/-- #218's walk staying `≥ 0` forces this machine's to, since the latter is the former
shifted one step and lifted by `1`. -/
theorem hydra_218_imp_hydra :
    Hydra 4 3 [1, 2, 3] [3, 1, -1] (1, 3) → Hydra 4 3 [1, 3, 3] [1, 3, -1] (1, 1) := by
  intro h n
  rcases n with _ | k
  · decide
  · show ((hydra_iterate 4 3 [1, 3, 3] [1, 3, -1])^[k + 1] ((1 : ℤ), (1 : ℤ))).2 ≥ 0
    rw [Function.iterate_succ_apply,
      show hydra_iterate 4 3 [1, 3, 3] [1, 3, -1] ((1 : ℤ), (1 : ℤ))
        = T218 ((1 : ℤ), (3 : ℤ)) from rfl,
      Conj.semiconj_iterate _ key218 k]
    have hk : ((hydra_iterate 4 3 [1, 2, 3] [3, 1, -1])^[k] ((1 : ℤ), (3 : ℤ))).2 ≥ 0 := h k
    show ((hydra_iterate 4 3 [1, 2, 3] [3, 1, -1])^[k] ((1 : ℤ), (3 : ℤ))).2 + 1 ≥ 0
    omega

/-- **If #218 never halts then neither does this machine.** -/
theorem nonhalt_218_imp_nonhalt : ¬halts fm218 c218₀ → ¬halts fm c₀ := fun h ↦
  nonhalt_iff_hydra.mpr (hydra_218_imp_hydra (Sz23_694_unofficial_218.nonhalt_iff_hydra.mp h))

end Sz23_694_unofficial_304
