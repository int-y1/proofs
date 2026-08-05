import BBfLean.FM
import BBfLean.Cryptid
import BBfLean.Size23.Conjugacy
import BBfLean.Size23.Sz23_694_unofficial_159
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #48: [1/18, 4/15, 21/2, 121/3, 5/7, 3/11]

Vector representation:
```
-1 -2  0  0  0
 2 -1 -1  0  0
-1  1  0  1  0
 0 -1  0  0  2
 0  0  1 -1  0
 0  1  0  0 -1
```

This Fractran program may be a Cryptid.

## Orbit structure

The orbit runs through a single canonical family `(0, 0, c, 0, e)` carrying an
exponentially growing "size" `c` and a slowly-moving counter `e`. Every canonical
state with `e ≥ 1` maps to the next canonical state by a clean macro-step whose
behaviour depends only on `c mod 3` (writing `c = 3q + r`):

* `r = 0` : `(0,0,3q+3,0,e+1) ⊢⁺ (0,0,5q+5,0,e+2)`  (`c ↦ 5(q+1)`, counter `+= 1`)
* `r = 1` : `(0,0,3q+1,0,e+1) ⊢⁺ (0,0,5q+2,0,e+4)`  (`c ↦ 5q+2`,   counter `+= 3`)
* `r = 2` : `(0,0,3q+2,0,e+1) ⊢⁺ (0,0,5q+3,0,e)`    (`c ↦ 5q+3`,   counter `-= 1`)

So `c` is transformed by a "multiply-by-5/3 base-3 odometer" and grows like
`(5/3)ⁿ`, while `e` accumulates increments `+1 / +3 / -1` selected by the current
base-3 digit of `c`. The machine HALTS iff it ever reaches `(0,0,c,0,0)`, i.e. iff
the counter `e` ever hits `0` (from `(0,0,c,0,0)` no rule can fire).

## Why it is a Cryptid

Whether `e` ever reaches `0` is governed by the base-3 digit sequence of an
exponentially growing orbit, a Collatz-like statement with no elementary
invariant (the register recurrence `3·c' = 5·c + r − 1` is a genuine ×5/3 map, so
there is no conserved or telescoping linear combination). Empirically the
residues `c mod 3` equidistribute over `{0,1,2}`, so `e` has average drift `+1`
per macro-step; simulating `10⁵` macro-steps (during which `c` grows past `73000`
bits) `e` climbs steadily to about `10⁵` and never once drops below its initial
value `2`. The program therefore most likely does NOT halt, but a rigorous
non-halting proof would require controlling the base-3 digit distribution of the
orbit, which is intractable, so it is treated as a Cryptid.

## What is proven (essentially complete high-level rules)

The lemmas below cover EVERY canonical state (all three residue classes), so they
simulate the machine canonical-to-canonical for arbitrarily long; the only thing
left unproven is that the counter `e` stays positive forever.

* `bootstrap` : `c₀ ⊢* (0,0,1,0,2)`, the first canonical state.
* `macro0` / `macro1` / `macro2` : the canonical → next-canonical macro-steps for
  `c ≡ 0, 1, 2 (mod 3)` respectively — the complete transition table.

The macro-steps are assembled from the reusable phase lemmas `chainI` (the
`R3,R2` growth chain that drains `c` into `a` and `d`), `adrain3` (the `R3,R3,R1`
three-step drain super-round that converts `a` into `d`) and `ddrain` (the `R5`
register-transfer drain moving `d` into `c`).

Author: Claude Opus 4.8
Tokens used: 89682
-/

namespace Sz23_694_unofficial_48

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+2, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d+1, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d, e+2⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b+1, c, d, e⟩
  | _ => none

/-- Opening: `c₀` reaches the first canonical state `(0,0,1,0,2)` via `R3, R4, R5`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 1, 0, 2⟩ : Q) := by
  execute fm 3

/-- Growth chain (`R3` then `R2` repeated): each unit of register `c` is moved into
`a` (net `+1`) and `d` (`+1`), draining `c` to zero. -/
theorem chainI : ∀ C a d e, (⟨a+1, 0, C, d, e⟩ : Q) [fm]⊢* ⟨a+1+C, 0, 0, d+C, e⟩ := by
  intro C; induction C with
  | zero => intro a d e; rw [show a+1+0 = a+1 from by ring, show d+0 = d from by ring]; finish
  | succ C ih =>
    intro a d e
    step fm; step fm
    apply stepStar_trans (ih (a+1) (d+1) e)
    rw [show a+1+1+C = a+1+(C+1) from by ring, show d+1+C = d+(C+1) from by ring]; finish

/-- Drain super-round (`R3`, `R3`, `R1`): with `b`, `c` empty, every three units of
`a` are consumed, adding `2` to `d`. -/
theorem adrain3 : ∀ q a D e, (⟨a+3*q, 0, 0, D, e⟩ : Q) [fm]⊢* ⟨a, 0, 0, D+2*q, e⟩ := by
  intro q; induction q with
  | zero => intro a D e; rw [show a+3*0 = a from by ring, show D+2*0 = D from by ring]; finish
  | succ q ih =>
    intro a D e
    rw [show a+3*(q+1) = (a+3*q)+3 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih a (D+2) e)
    rw [show (D+2)+2*q = D+2*(q+1) from by ring]; finish

/-- Register-transfer drain (`R5` repeated): move register `d` into `c`. -/
theorem ddrain : ∀ D C e, (⟨0, 0, C, D, e⟩ : Q) [fm]⊢* ⟨0, 0, C+D, 0, e⟩ := by
  intro D; induction D with
  | zero => intro C e; rw [show C+0 = C from by ring]; finish
  | succ D ih =>
    intro C e
    step fm
    apply stepStar_trans (ih (C+1) e)
    rw [show (C+1)+D = C+(D+1) from by ring]; finish

/-- Macro-step for `c ≡ 0 (mod 3)`: `(0,0,3q+3,0,e+1) ⊢⁺ (0,0,5q+5,0,e+2)`. -/
theorem macro0 : ∀ q e, (⟨0, 0, 3*q+3, 0, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 5*q+5, 0, e+2⟩ := by
  intro q e
  step fm; step fm
  apply stepStar_trans (chainI (3*q+2) 1 0 e)
  rw [show 1+1+(3*q+2) = 1+3*(q+1) from by ring, show (0:ℕ)+(3*q+2) = 3*q+2 from by ring]
  apply stepStar_trans (adrain3 (q+1) 1 (3*q+2) e)
  rw [show (3*q+2)+2*(q+1) = 5*q+4 from by ring]
  step fm; step fm
  apply stepStar_trans (ddrain (5*q+4+1) 0 (e+2))
  rw [show (0:ℕ)+(5*q+4+1) = 5*q+5 from by ring]; finish

/-- Macro-step for `c ≡ 1 (mod 3)`: `(0,0,3q+1,0,e+1) ⊢⁺ (0,0,5q+2,0,e+4)`. -/
theorem macro1 : ∀ q e, (⟨0, 0, 3*q+1, 0, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 5*q+2, 0, e+4⟩ := by
  intro q e
  step fm; step fm
  apply stepStar_trans (chainI (3*q) 1 0 e)
  rw [show 1+1+3*q = 2+3*q from by ring, show (0:ℕ)+3*q = 3*q from by ring]
  apply stepStar_trans (adrain3 q 2 (3*q) e)
  rw [show 3*q+2*q = 5*q from by ring]
  step fm; step fm; step fm; step fm
  apply stepStar_trans (ddrain (5*q+1+1) 0 (e+2+2))
  rw [show (0:ℕ)+(5*q+1+1) = 5*q+2 from by ring, show e+2+2 = e+4 from by ring]; finish

/-- Macro-step for `c ≡ 2 (mod 3)`: `(0,0,3q+2,0,e+1) ⊢⁺ (0,0,5q+3,0,e)`. -/
theorem macro2 : ∀ q e, (⟨0, 0, 3*q+2, 0, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 5*q+3, 0, e⟩ := by
  intro q e
  step fm; step fm
  apply stepStar_trans (chainI (3*q+1) 1 0 e)
  rw [show 1+1+(3*q+1) = 0+3*(q+1) from by ring, show (0:ℕ)+(3*q+1) = 3*q+1 from by ring]
  apply stepStar_trans (adrain3 (q+1) 0 (3*q+1) e)
  apply stepStar_trans (ddrain ((3*q+1)+2*(q+1)) 0 e)
  rw [show (0:ℕ)+((3*q+1)+2*(q+1)) = 5*q+3 from by ring]; finish

-- ============================================================
-- Connecting the FM to the `Hydra` Cryptid formulation
-- ============================================================

/-- Canonical size sequence `c` (kept as `ℤ` so it matches `hydra_iterate` on the nose):
`c ↦ 5·(c/3) + [0,2,3][c%3]`, starting at `c = 1`. -/
def dseq : ℕ → ℤ
  | 0 => 1
  | n + 1 => 5 * (dseq n / 3) + ([0, 2, 3] : List ℤ).getD (dseq n % 3).toNat 0

/-- Canonical random walk `y = e - 1` (`e` the counter), starting at `y = 1` (`e = 2`). -/
def wseq : ℕ → ℤ
  | 0 => 1
  | n + 1 => wseq n + ([1, 3, -1] : List ℤ).getD (dseq n % 3).toNat 0

theorem dseq_step (n : ℕ) :
    dseq (n + 1) = 5 * (dseq n / 3) + ([0, 2, 3] : List ℤ).getD (dseq n % 3).toNat 0 := rfl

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
          show ([0, 2, 3] : List ℤ).getD 0 0 = 0 from rfl]; omega
    · rw [dseq_step, show (dseq n % 3).toNat = 1 from by simp [h],
          show ([0, 2, 3] : List ℤ).getD 1 0 = 2 from rfl]; omega
    · rw [dseq_step, show (dseq n % 3).toNat = 2 from by simp [h],
          show ([0, 2, 3] : List ℤ).getD 2 0 = 3 from rfl]; omega

/-- Iterating `hydra_iterate 5 3 [0,2,3] [1,3,-1]` from `(1, 1)` produces `(dseq n, wseq n)`.
Because `dseq`/`wseq` are defined by exactly the same recurrence, this is definitional. -/
theorem iterate_eq : ∀ n,
    (hydra_iterate 5 3 [0, 2, 3] [1, 3, -1])^[n] (1, 1) = (dseq n, wseq n) := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih]; rfl

/-- Canonical → next-canonical FM transition, keyed on `c mod 3`. The canonical state is
`(0, 0, dseq n, 0, e)` with counter `e = (wseq n).toNat + 1`. -/
theorem canon_round (n : ℕ) (h0 : wseq n ≥ 0) (h1 : wseq (n + 1) ≥ 0) :
    (⟨0, 0, (dseq n).toNat, 0, (wseq n).toNat + 1⟩ : Q) [fm]⊢⁺
    ⟨0, 0, (dseq (n + 1)).toNat, 0, (wseq (n + 1)).toNat + 1⟩ := by
  have hdp := dseq_pos n
  have hr : dseq n % 3 = 0 ∨ dseq n % 3 = 1 ∨ dseq n % 3 = 2 := by omega
  rcases hr with h | h | h
  · -- residue 0: `macro0` is stated for size `3q+3`, so `q = C/3 - 1`
    have e0 : (⟨0, 0, (dseq n).toNat, 0, (wseq n).toNat + 1⟩ : Q)
        = ⟨0, 0, 3 * ((dseq n).toNat / 3 - 1) + 3, 0, (wseq n).toNat + 1⟩ := by
      simp only [Prod.mk.injEq, true_and, and_true]; omega
    have hd1 : (dseq (n + 1)).toNat = 5 * ((dseq n).toNat / 3 - 1) + 5 := by
      rw [dseq_step, show (dseq n % 3).toNat = 0 from by simp [h],
          show ([0, 2, 3] : List ℤ).getD 0 0 = 0 from rfl]; omega
    have hw1 : (wseq (n + 1)).toNat + 1 = (wseq n).toNat + 2 := by
      rw [wseq_step, show (dseq n % 3).toNat = 0 from by simp [h],
          show ([1, 3, -1] : List ℤ).getD 0 0 = 1 from rfl]; omega
    rw [e0, hd1, hw1]
    exact macro0 ((dseq n).toNat / 3 - 1) ((wseq n).toNat)
  · have e0 : (⟨0, 0, (dseq n).toNat, 0, (wseq n).toNat + 1⟩ : Q)
        = ⟨0, 0, 3 * ((dseq n).toNat / 3) + 1, 0, (wseq n).toNat + 1⟩ := by
      simp only [Prod.mk.injEq, true_and, and_true]; omega
    have hd1 : (dseq (n + 1)).toNat = 5 * ((dseq n).toNat / 3) + 2 := by
      rw [dseq_step, show (dseq n % 3).toNat = 1 from by simp [h],
          show ([0, 2, 3] : List ℤ).getD 1 0 = 2 from rfl]; omega
    have hw1 : (wseq (n + 1)).toNat + 1 = (wseq n).toNat + 4 := by
      rw [wseq_step, show (dseq n % 3).toNat = 1 from by simp [h],
          show ([1, 3, -1] : List ℤ).getD 1 0 = 3 from rfl]; omega
    rw [e0, hd1, hw1]
    exact macro1 ((dseq n).toNat / 3) ((wseq n).toNat)
  · have e0 : (⟨0, 0, (dseq n).toNat, 0, (wseq n).toNat + 1⟩ : Q)
        = ⟨0, 0, 3 * ((dseq n).toNat / 3) + 2, 0, (wseq n).toNat + 1⟩ := by
      simp only [Prod.mk.injEq, true_and, and_true]; omega
    have hd1 : (dseq (n + 1)).toNat = 5 * ((dseq n).toNat / 3) + 3 := by
      rw [dseq_step, show (dseq n % 3).toNat = 2 from by simp [h],
          show ([0, 2, 3] : List ℤ).getD 2 0 = 3 from rfl]; omega
    have hwv : wseq (n + 1) = wseq n - 1 := by
      rw [wseq_step, show (dseq n % 3).toNat = 2 from by simp [h],
          show ([1, 3, -1] : List ℤ).getD 2 0 = -1 from rfl]; omega
    have hw1 : (wseq (n + 1)).toNat + 1 = (wseq n).toNat := by rw [hwv]; omega
    rw [e0, hd1, hw1]
    exact macro2 ((dseq n).toNat / 3) ((wseq n).toNat)

/-- Reach the `n`-th canonical state, provided the walk stays `≥ 0`. -/
theorem reach_canon (n : ℕ) (hw : ∀ k, k ≤ n → wseq k ≥ 0) :
    (⟨0, 0, 1, 0, 2⟩ : Q) [fm]⊢* ⟨0, 0, (dseq n).toNat, 0, (wseq n).toNat + 1⟩ := by
  induction n with
  | zero => finish
  | succ n ih =>
    apply stepStar_trans (ih (fun k hk => hw k (by omega)))
    exact stepPlus_stepStar (canon_round n (hw n (by omega)) (hw (n + 1) (by omega)))

/-- **Main theorem.** `#48` is non-halting iff the exact `Hydra` Cryptid
`Hydra 5 3 [0,2,3] [1,3,-1] (1,1)` holds. -/
theorem nonhalt_iff_hydra : ¬halts fm c₀ ↔ Hydra 5 3 [0, 2, 3] [1, 3, -1] (1, 1) := by
  have hydra_iff : Hydra 5 3 [0, 2, 3] [1, 3, -1] (1, 1) ↔ ∀ n, wseq n ≥ 0 := by
    unfold Hydra
    simp only [show ((5 : ℕ) : ℤ) = 5 from Nat.cast_ofNat,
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
    -- the first violation is the `c ≡ 2` step from a state with `wseq = 0` (counter `1 → 0`)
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
    -- reach the canonical state at `m-1`, which is `(0,0, (dseq (m-1)).toNat, 0, 1)`
    have hreach := reach_canon (m - 1) (fun k hk => hball k (by omega))
    rw [show (wseq (m - 1)).toNat + 1 = 1 from by rw [hwm1z]; rfl] at hreach
    -- one more `c ≡ 2` macro reaches counter 0, giving the dead state `(0,0, (dseq m).toNat, 0, 0)`
    have hDeq : (dseq (m - 1)).toNat = 3 * ((dseq (m - 1)).toNat / 3) + 2 := by omega
    have hDm : (dseq m).toNat = 5 * ((dseq (m - 1)).toNat / 3) + 3 := by
      have hs := dseq_step (m - 1); rw [hmeq] at hs
      rw [hs, show (dseq (m-1) % 3).toNat = 2 from by simp [hpar],
          show ([0, 2, 3] : List ℤ).getD 2 0 = 3 from rfl]; omega
    have hmac := macro2 ((dseq (m - 1)).toNat / 3) 0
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
## Relation to #159

This machine's odometer is #159's translated by one: `x₄₈ (n+1) = x₁₅₉ n + 1`.  That shift
relabels the digit by `d ↦ d + 1 mod 3`, which is why the two `Hydra` props differ by a
cyclic rotation of `walk` (`[1,3,-1]` here against `[3,-1,1]` there) on top of the `geo`
change — the taxonomy's "differ by a constant in `geo_offset`" test does not see it.  The
two walks therefore take the *same* increments one step out of phase, with this machine's
counter `1` above #159's, so #159's counter is the one that would reach `0` first.  The
converse does not follow.
-/

/-- Machine #159. -/
abbrev fm159 := Sz23_694_unofficial_159.fm

/-- The start configuration of #159. -/
abbrev c159₀ := Sz23_694_unofficial_159.c₀

/-- The change of coordinates carrying #159's odometer onto this machine's. -/
def T159 : ℤ × ℤ → ℤ × ℤ := fun q ↦ (q.1 + 1, q.2 + 1)

/-- `T159` intertwines the two `hydra_iterate` maps: one case per residue of the digit. -/
theorem key159 (p : ℤ × ℤ) :
    hydra_iterate 5 3 [0, 2, 3] [1, 3, -1] (T159 p)
      = T159 (hydra_iterate 5 3 [1, 2, 4] [3, -1, 1] p) := by
  obtain ⟨x, y⟩ := p
  simp only [T159, hydra_iterate, Prod.mk.injEq]
  rcases (show x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 by omega) with h | h | h
  · rw [show (x % 3).toNat = 0 from by omega,
        show ((x + 1) % 3).toNat = 1 from by omega,
        show (x + 1) / 3 = x / 3 from by omega,
        show ([0, 2, 3] : List ℤ).getD 1 0 = 2 from rfl,
        show ([1, 3, -1] : List ℤ).getD 1 0 = 3 from rfl,
        show ([1, 2, 4] : List ℤ).getD 0 0 = 1 from rfl,
        show ([3, -1, 1] : List ℤ).getD 0 0 = 3 from rfl]
    omega
  · rw [show (x % 3).toNat = 1 from by omega,
        show ((x + 1) % 3).toNat = 2 from by omega,
        show (x + 1) / 3 = x / 3 from by omega,
        show ([0, 2, 3] : List ℤ).getD 2 0 = 3 from rfl,
        show ([1, 3, -1] : List ℤ).getD 2 0 = -1 from rfl,
        show ([1, 2, 4] : List ℤ).getD 1 0 = 2 from rfl,
        show ([3, -1, 1] : List ℤ).getD 1 0 = -1 from rfl]
    omega
  · rw [show (x % 3).toNat = 2 from by omega,
        show ((x + 1) % 3).toNat = 0 from by omega,
        show (x + 1) / 3 = x / 3 + 1 from by omega,
        show ([0, 2, 3] : List ℤ).getD 0 0 = 0 from rfl,
        show ([1, 3, -1] : List ℤ).getD 0 0 = 1 from rfl,
        show ([1, 2, 4] : List ℤ).getD 2 0 = 4 from rfl,
        show ([3, -1, 1] : List ℤ).getD 2 0 = 1 from rfl]
    omega

/-- #159's walk staying `≥ 0` forces this machine's to, since the latter is the former
shifted one step and lifted by `1`. -/
theorem hydra_159_imp_hydra :
    Hydra 5 3 [1, 2, 4] [3, -1, 1] (1, 3) → Hydra 5 3 [0, 2, 3] [1, 3, -1] (1, 1) := by
  intro h n
  rcases n with _ | k
  · decide
  · show ((hydra_iterate 5 3 [0, 2, 3] [1, 3, -1])^[k + 1] ((1 : ℤ), (1 : ℤ))).2 ≥ 0
    rw [Function.iterate_succ_apply,
      show hydra_iterate 5 3 [0, 2, 3] [1, 3, -1] ((1 : ℤ), (1 : ℤ))
        = T159 ((1 : ℤ), (3 : ℤ)) from rfl,
      Conj.semiconj_iterate _ key159 k]
    have hk : ((hydra_iterate 5 3 [1, 2, 4] [3, -1, 1])^[k] ((1 : ℤ), (3 : ℤ))).2 ≥ 0 := h k
    show ((hydra_iterate 5 3 [1, 2, 4] [3, -1, 1])^[k] ((1 : ℤ), (3 : ℤ))).2 + 1 ≥ 0
    omega

/-- **If #159 never halts then neither does this machine.** -/
theorem nonhalt_159_imp_nonhalt : ¬halts fm159 c159₀ → ¬halts fm c₀ := fun h ↦
  nonhalt_iff_hydra.mpr (hydra_159_imp_hydra (Sz23_694_unofficial_159.nonhalt_iff_hydra.mp h))

end Sz23_694_unofficial_48
