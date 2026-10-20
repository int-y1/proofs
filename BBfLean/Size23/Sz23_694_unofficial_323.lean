import BBfLean.FM
import BBfLean.Cryptid
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #323: [4/15, 1/6, 21/2, 1331/3, 5/7, 2/11]

Vector representation:
```
 2 -1 -1  0  0
-1 -1  0  0  0
-1  1  0  1  0
 0 -1  0  0  3
 0  0  1 -1  0
 1  0  0  0 -1
```

This Fractran program may be a Cryptid.

## Orbit structure

The orbit runs through a single canonical family `(0, 0, 0, D, e)` carrying an
exponentially growing "size" register `D` and a slowly-moving counter `e`. Every
canonical state with `e ≥ 1` maps to the next canonical state by a clean
macro-step whose behaviour depends only on `D mod 2`:

* `D = 2m`   : `(0,0,0,2m,e+1)   ⊢⁺ (0,0,0,3m+1,e+3)`  (`D ↦ 3m+1`, `e += 2`)
* `D = 2m+1` : `(0,0,0,2m+1,e+1) ⊢⁺ (0,0,0,3m+2,e)`    (`D ↦ 3m+2`, `e -= 1`)

So `D` is transformed by `D ↦ ⌊3D/2⌋ + 1`, a "multiply-by-3/2 base-2 odometer"
growing like `(3/2)ⁿ`, while `e` accumulates increments `+2 / -1` selected by the
current low bit of `D`. Each macro fires `R5` (transfer `D` into `c`), one `R6`
(spending one unit of `e`), an `R3,R1` ascending chain and an `R3,R2` draining
chain, the even branch finishing with one extra `R4` that returns `+3` to `e`.
The machine HALTS iff it ever reaches `(0,0,0,D,0)` (or `(0,0,D,0,0)`), i.e. iff
the counter `e` ever hits `0`.

## Why it is a Cryptid

Whether `e` ever reaches `0` is governed by the parity sequence of the
exponentially growing `⌊3D/2⌋+1` orbit, a Collatz-like statement with no
elementary invariant (`e_n = 3 + 3·(#even D's) − n`, so positivity needs the even
residues to keep density above `1/3`). Empirically the low bit of `D`
equidistributes, so `e` has average drift `+1/2` per macro-step; simulating
`60000` macro-steps (during which `D` grows past `10000` decimal digits) `e`
climbs steadily to ~`3·10⁴` and never once drops below its initial value `2`. The
program therefore most likely does NOT halt, but a rigorous non-halting proof
would require controlling the parity distribution of the orbit, which is
intractable, so it is treated as a Cryptid.

## What is proven (essentially complete high-level rules)

The lemmas below cover EVERY canonical state (both parities of `D`), so they
simulate the machine canonical-to-canonical for arbitrarily long; the only thing
left unproven is that the counter `e` stays positive forever.

* `bootstrap` : `c₀ ⊢* (0,0,0,1,3)`, the first canonical state.
* `macro_even` / `macro_odd` : the canonical → next-canonical macro-steps for
  `D` even / odd — the complete transition table.

The macro-steps are assembled from the reusable phase lemmas `ddrain` (the `R5`
register-transfer), `ascend` (the `R3,R1` growth chain) and `drainE` / `drainO`
(the `R3,R2` drain super-rounds, odd length closing with an extra `R4`).

Author: Claude
Tokens used: 77789
-/

namespace Sz23_694_unofficial_323

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d+1, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d, e+3⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a+1, b, c, d, e⟩
  | _ => none

/-- Opening: `c₀` reaches the first canonical state `(0,0,0,1,3)` (index `D = 1`,
counter `e = 3`) via `R3` then `R4`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 0, 1, 3⟩ : Q) := by
  execute fm 2

/-- Register-transfer (`R5` repeated): move register `d` into `c`. -/
theorem ddrain : ∀ D C e, (⟨0, 0, C, D, e⟩ : Q) [fm]⊢* ⟨0, 0, C+D, 0, e⟩ := by
  intro D; induction D with
  | zero => intro C e; rw [show C+0 = C from by ring]; finish
  | succ D ih =>
    intro C e
    step fm
    apply stepStar_trans (ih (C+1) e)
    rw [show (C+1)+D = C+(D+1) from by ring]; finish

/-- Ascending chain (`R3` then `R1` repeated): with the counter idle, every unit
of register `c` is pumped into `a` and `d`, doubling into `a`. -/
theorem ascend : ∀ N A d f, (⟨A+1, 0, N, d, f⟩ : Q) [fm]⊢* ⟨A+1+N, 0, 0, d+N, f⟩ := by
  intro N; induction N with
  | zero => intro A d f; rw [show A+1+0 = A+1 from by ring, show d+0 = d from by ring]; finish
  | succ N ih =>
    intro A d f
    step fm; step fm
    apply stepStar_trans (ih (A+1) (d+1) f)
    rw [show (A+1)+1+N = A+1+(N+1) from by ring, show (d+1)+N = d+(N+1) from by ring]; finish

/-- Draining super-round, even length (`R3`, `R2` repeated): with `c` empty, every
two units of `a` are consumed, adding `1` to `d`. -/
theorem drainE : ∀ q d f, (⟨2*q, 0, 0, d, f⟩ : Q) [fm]⊢* ⟨0, 0, 0, d+q, f⟩ := by
  intro q; induction q with
  | zero => intro d f; rw [show d+0 = d from by ring]; finish
  | succ q ih =>
    intro d f
    rw [show 2*(q+1) = (2*q+1)+1 from by ring]
    step fm; step fm
    apply stepStar_trans (ih (d+1) f)
    rw [show (d+1)+q = d+(q+1) from by ring]; finish

/-- Draining super-round, odd length: the `R3,R2` chain plus a closing `R3,R4`
that returns `+3` to the counter `e`. -/
theorem drainO : ∀ q d f, (⟨2*q+1, 0, 0, d, f⟩ : Q) [fm]⊢* ⟨0, 0, 0, d+q+1, f+3⟩ := by
  intro q; induction q with
  | zero =>
    intro d f
    rw [show 2*0+1 = 0+1 from by ring]
    step fm; step fm
    rw [show d+1 = d+0+1 from by ring]; finish
  | succ q ih =>
    intro d f
    rw [show 2*(q+1)+1 = (2*q+1)+1+1 from by ring]
    step fm; step fm
    apply stepStar_trans (ih (d+1) f)
    rw [show (d+1)+q+1 = d+(q+1)+1 from by ring]; finish

/-- Macro-step for `D` even: `(0,0,0,2m,e+1) ⊢⁺ (0,0,0,3m+1,e+3)`. -/
theorem macro_even : ∀ m e, (⟨0, 0, 0, 2*m, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 3*m+1, e+3⟩ := by
  intro m e
  apply stepStar_stepPlus_stepPlus (ddrain (2*m) 0 (e+1))
  rw [show (0:ℕ)+2*m = 2*m from by ring]
  step fm
  apply stepStar_trans (ascend (2*m) 0 0 e)
  rw [show (0:ℕ)+1+2*m = 2*m+1 from by ring, show (0:ℕ)+2*m = 2*m from by ring]
  apply stepStar_trans (drainO m (2*m) e)
  rw [show 2*m+m+1 = 3*m+1 from by ring]; finish

/-- Macro-step for `D` odd: `(0,0,0,2m+1,e+1) ⊢⁺ (0,0,0,3m+2,e)`. -/
theorem macro_odd : ∀ m e, (⟨0, 0, 0, 2*m+1, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 3*m+2, e⟩ := by
  intro m e
  apply stepStar_stepPlus_stepPlus (ddrain (2*m+1) 0 (e+1))
  rw [show (0:ℕ)+(2*m+1) = 2*m+1 from by ring]
  step fm
  apply stepStar_trans (ascend (2*m+1) 0 0 e)
  rw [show (0:ℕ)+1+(2*m+1) = 2*(m+1) from by ring, show (0:ℕ)+(2*m+1) = 2*m+1 from by ring]
  apply stepStar_trans (drainE (m+1) (2*m+1) e)
  rw [show (2*m+1)+(m+1) = 3*m+2 from by ring]; finish

-- ============================================================
-- Connecting the FM to the `Hydra` Cryptid formulation
-- ============================================================

/-- Canonical size sequence `D`: `D ↦ 3·(D/2) + (1 if even, 2 if odd) = ⌊3D/2⌋ + 1`,
starting at `D = 1`. -/
def dseq : ℕ → ℕ
  | 0 => 1
  | n + 1 => if dseq n % 2 = 0 then 3 * (dseq n / 2) + 1 else 3 * (dseq n / 2) + 2

/-- Canonical random walk `y = e - 1` (`e` the counter), starting at `y = 2` (`e = 3`).
The machine halts exactly when `e` hits `0`, i.e. when this walk drops below `0`. -/
def wseq : ℕ → ℤ
  | 0 => 2
  | n + 1 => if dseq n % 2 = 0 then wseq n + 2 else wseq n - 1

theorem dseq_step (n : ℕ) :
    dseq (n + 1) = if dseq n % 2 = 0 then 3 * (dseq n / 2) + 1 else 3 * (dseq n / 2) + 2 := rfl

theorem wseq_step (n : ℕ) :
    wseq (n + 1) = if dseq n % 2 = 0 then wseq n + 2 else wseq n - 1 := rfl

/-- Iterating `hydra_iterate 3 2 [1,2] [2,-1]` from `(1, 2)` produces exactly `(dseq n, wseq n)`. -/
theorem iterate_eq : ∀ n,
    (hydra_iterate 3 2 [1, 2] [2, -1])^[n] (1, 2) = ((dseq n : ℤ), wseq n) := by
  intro n
  induction n with
  | zero => simp [dseq, wseq]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, dseq_step, wseq_step]
    have hidx : ((dseq n : ℤ) % 2).toNat = dseq n % 2 := by omega
    simp only [hydra_iterate, hidx]
    by_cases h : dseq n % 2 = 0
    · rw [ite_eq_left h, ite_eq_left h, h]
      rw [show ([1, 2] : List ℤ).getD 0 0 = 1 from rfl,
          show ([2, -1] : List ℤ).getD 0 0 = 2 from rfl]
      rw [Prod.mk.injEq]
      exact ⟨by omega, by omega⟩
    · have h1 : dseq n % 2 = 1 := by omega
      rw [ite_eq_right h, ite_eq_right h, h1]
      rw [show ([1, 2] : List ℤ).getD 1 0 = 2 from rfl,
          show ([2, -1] : List ℤ).getD 1 0 = -1 from rfl]
      rw [Prod.mk.injEq]
      exact ⟨by omega, by omega⟩

/-- Canonical → next-canonical FM transition, keyed on the parity of the size `dseq n`.
The canonical state is `(0, 0, 0, dseq n, e)` with counter `e = (wseq n).toNat + 1`. -/
theorem canon_round (n : ℕ) (h0 : wseq n ≥ 0) (h1 : wseq (n + 1) ≥ 0) :
    (⟨0, 0, 0, dseq n, (wseq n).toNat + 1⟩ : Q) [fm]⊢⁺
    ⟨0, 0, 0, dseq (n + 1), (wseq (n + 1)).toNat + 1⟩ := by
  by_cases h : dseq n % 2 = 0
  · -- even: `dseq n = 2m`, counter `+2`
    have hd : dseq n = 2 * (dseq n / 2) := by omega
    have hd1 : dseq (n + 1) = 3 * (dseq n / 2) + 1 := by rw [dseq_step, ite_eq_left h]
    have hwt : (wseq (n + 1)).toNat + 1 = (wseq n).toNat + 3 := by
      rw [wseq_step, ite_eq_left h]; omega
    rw [hd1, hwt]
    nth_rewrite 1 [hd]
    exact macro_even (dseq n / 2) ((wseq n).toNat)
  · -- odd: `dseq n = 2m+1`, counter `-1`
    have hd : dseq n = 2 * (dseq n / 2) + 1 := by omega
    have hd1 : dseq (n + 1) = 3 * (dseq n / 2) + 2 := by rw [dseq_step, ite_eq_right h]
    have hw1 : wseq (n + 1) = wseq n - 1 := by rw [wseq_step, ite_eq_right h]
    have hwt : (wseq (n + 1)).toNat + 1 = (wseq n).toNat := by rw [hw1]; omega
    rw [hd1, hwt]
    nth_rewrite 1 [hd]
    exact macro_odd (dseq n / 2) ((wseq n).toNat)

/-- Reach the `n`-th canonical state from the first canonical state, provided the walk stays
`≥ 0` throughout. -/
theorem reach_canon (n : ℕ) (hw : ∀ k, k ≤ n → wseq k ≥ 0) :
    (⟨0, 0, 0, 1, 3⟩ : Q) [fm]⊢* ⟨0, 0, 0, dseq n, (wseq n).toNat + 1⟩ := by
  induction n with
  | zero => finish
  | succ n ih =>
    apply stepStar_trans (ih (fun k hk => hw k (by omega)))
    exact stepPlus_stepStar (canon_round n (hw n (by omega)) (hw (n + 1) (by omega)))

/-- **Main theorem.** `#323` is non-halting iff the exact `Hydra` Cryptid
`Hydra 3 2 [1,2] [2,-1] (1,2)` holds — i.e. iff the `⌊3D/2⌋+1` odometer's random walk
(`Δ = [+2, −1]`) never goes negative. -/
theorem nonhalt_iff_hydra : ¬halts fm c₀ ↔ Hydra 3 2 [1, 2] [2, -1] (1, 2) := by
  have hydra_iff : Hydra 3 2 [1, 2] [2, -1] (1, 2) ↔ ∀ n, wseq n ≥ 0 := by
    unfold Hydra
    simp only [show ((3 : ℕ) : ℤ) = 3 from Nat.cast_ofNat,
      show ((2 : ℕ) : ℤ) = 2 from Nat.cast_ofNat]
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
      rw [hm00, show wseq 0 = (2 : ℤ) from rfl] at hmneg
      omega
    have hbm1 : wseq (m - 1) ≥ 0 := hball (m - 1) (by omega)
    have hmeq : (m - 1) + 1 = m := by omega
    -- the first violation is an odd step from a state with `wseq = 0` (counter `e = 1 → 0`)
    have hstep : wseq m =
        if dseq (m - 1) % 2 = 0 then wseq (m - 1) + 2 else wseq (m - 1) - 1 := by
      have hs := wseq_step (m - 1); rwa [hmeq] at hs
    have hpar : dseq (m - 1) % 2 ≠ 0 := by
      intro hpar; rw [ite_eq_left hpar] at hstep; omega
    have hwm1z : wseq (m - 1) = 0 := by rw [ite_eq_right hpar] at hstep; omega
    -- reach the canonical state at `m-1`, which is `(0,0,0, dseq(m-1), 1)`
    have hreach := reach_canon (m - 1) (fun k hk => hball k (by omega))
    rw [show (wseq (m - 1)).toNat + 1 = 1 from by rw [hwm1z]; rfl] at hreach
    -- one more odd macro reaches `(0,0,0, dseq m, 0)`, then `R5` drains it to a dead state
    have hd : dseq (m - 1) = 2 * (dseq (m - 1) / 2) + 1 := by omega
    have hdm : dseq m = 3 * (dseq (m - 1) / 2) + 2 := by
      have hs := dseq_step (m - 1); rw [hmeq] at hs; rw [hs, ite_eq_right hpar]
    have hmac := macro_odd (dseq (m - 1) / 2) 0
    rw [Nat.zero_add, ← hd, ← hdm] at hmac
    have hdrain := ddrain (dseq m) 0 0
    rw [Nat.zero_add] at hdrain
    have hchain : c₀ [fm]⊢* (⟨0, 0, dseq m, 0, 0⟩ : Q) :=
      stepStar_trans bootstrap
        (stepStar_trans hreach (stepStar_trans (stepPlus_stepStar hmac) hdrain))
    exact hnh (stepStar_halts hchain
      (halted_halts (show halted fm (⟨0, 0, dseq m, 0, 0⟩ : Q) from rfl)))
  · -- Backward: if the walk never goes negative, the machine never halts.
    intro hw
    apply stepStar_not_halts_not_halts bootstrap
    apply progress_nonhalt_simple (fm := fm) (A := ℕ)
      (fun n => (⟨0, 0, 0, dseq n, (wseq n).toNat + 1⟩ : Q)) 0
    intro n
    exact ⟨n + 1, canon_round n (hw n) (hw (n + 1))⟩

end Sz23_694_unofficial_323
