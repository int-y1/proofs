import BBfLean.FM
import BBfLean.Cryptid
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #47: [1/18, 4/15, 21/2, 121/3, 5/7, 2/11]

Vector representation:
```
-1 -2  0  0  0
 2 -1 -1  0  0
-1  1  0  1  0
 0 -1  0  0  2
 0  0  1 -1  0
 1  0  0  0 -1
```

This Fractran program may be a Cryptid. It most likely does NOT halt.

## Orbit structure

The orbit runs through a single canonical family `(0, 0, 0, d, e)` carrying an
exponentially growing counter `d` (register `4`) and a slowly-growing "carry"
counter `e` (register `5`). Every canonical state maps to the next by a clean
macro-step whose branch depends only on `d mod 3`:

* `d = 3m`   : `(0,0,0,3m,  e) ⊢⁺ (0,0,0,5m+1, e+1)`  (`d ↦ (5d+3)/3`, `e += 1`)
* `d = 3m+1` : `(0,0,0,3m+1,e) ⊢⁺ (0,0,0,5m+3, e+3)`  (`d ↦ (5d+4)/3`, `e += 3`)
* `d = 3m+2` : `(0,0,0,3m+2,e) ⊢⁺ (0,0,0,5m+4, e-1)`  (`d ↦ (5d+2)/3`, `e -= 1`)

So `d` is transformed by a "multiply-by-5/3" map and grows by a factor of about
`5/3` at every macro-step, while the carry `e` accumulates the increments
`+1 / +3 / -1` selected by `d mod 3`. The machine HALTS iff it ever reaches a
canonical state with `e = 0`, because then, after `R5` drains `d` into `c`, the
kick-off rule `R6` (which needs `e ≥ 1`) cannot fire and the orbit gets stuck at
`(0,0,d,0,0)`.

## Why it is a Cryptid

Because `d` grows by a factor `5/3` at every step, `d → ∞` and the orbit almost
certainly never halts; the only halting route is for the carry `e` to hit `0` on a
`d ≡ 2 (mod 3)` step, the sole step that decreases `e`. Which residue class the
current `d` falls into is governed by the base-`3` digits produced by a `5/3`-map
orbit — number-theoretically as unpredictable as a Collatz orbit, with no
elementary invariant. Empirically the residues `d mod 3` equidistribute
(`≈ 0.340 / 0.331 / 0.330` over `12000` macro-steps), so `e` has a positive
average drift of about `+1` per macro-step; simulating `12000` macro-steps (during
which `d` grows past `2600` decimal digits) `e` climbs steadily to about `12000`,
the longest run of consecutive `d ≡ 2` steps is `8`, and `e` never drops below its
initial value `2`. The program therefore most likely does NOT halt, but a rigorous
non-halting proof would require controlling the residue distribution of a
`5/3`-map orbit, which is intractable, so it is treated as a Cryptid.

## What is proven (essentially complete high-level rules)

The lemmas below cover EVERY canonical state (all three residue classes of `d`), so
they simulate the machine canonical-to-canonical for arbitrarily long; the only
thing left unproven is that the carry `e` stays positive on `d ≡ 2` steps forever.

* `bootstrap` : `c₀ ⊢* (0,0,0,1,2)`, the first canonical state covered by the macros.
* `macro0` / `macro1` / `macro2` : the canonical → next-canonical macro-steps for
  `d ≡ 0, 1, 2 (mod 3)` respectively — the complete transition table.

The macro-steps are assembled from the reusable phase lemmas `drain5` (the `R5`
register-transfer draining `d` into `c`), `pair32` (the `R3,R2` interleave that
rebuilds `a` and `d` from `c`), `block331` (the `R3,R3,R1` super-round draining the
carry `a`) and `drain4` (the `R4` drain moving the residual `b` into `e`).

Author: Claude Opus 4.8
Tokens used: 125443
-/

namespace Sz23_694_unofficial_47

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+2, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d+1, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d, e+2⟩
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

/-- Growth interleave (`R3,R2` repeated): with `b = 0`, every unit of `c` adds one
to `a` and one to `d`. -/
theorem pair32 : ∀ k a d e, (⟨a+1, 0, k, d, e⟩ : Q) [fm]⊢* ⟨a+1+k, 0, 0, d+k, e⟩ := by
  intro k; induction k with
  | zero => intro a d e; rw [show a+1+0 = a+1 from by ring, show d+0 = d from by ring]; finish
  | succ k ih =>
    intro a d e
    step fm; step fm
    apply stepStar_trans (ih (a+1) (d+1) e)
    rw [show a+1+(k+1) = (a+1)+1+k from by ring, show d+(k+1) = (d+1)+k from by ring]; finish

/-- Carry drain super-round (`R3,R3,R1` repeated): with `b = c = 0`, every three
units of `a` add two to `d`. -/
theorem block331 : ∀ g a d e, (⟨a+3*g, 0, 0, d, e⟩ : Q) [fm]⊢* ⟨a, 0, 0, d+2*g, e⟩ := by
  intro g; induction g with
  | zero => intro a d e; rw [show a+3*0 = a from by ring, show d+2*0 = d from by ring]; finish
  | succ g ih =>
    intro a d e
    rw [show a+3*(g+1) = ((a+3*g)+2)+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih a (d+2) e)
    rw [show (d+2)+2*g = d+2*(g+1) from by ring]; finish

/-- Register-transfer drain (`R4` repeated): with `a = c = 0`, every unit of `b` is
moved into `e`, adding two. -/
theorem drain4 : ∀ b d e, (⟨0, b, 0, d, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, d, e+2*b⟩ := by
  intro b; induction b with
  | zero => intro d e; rw [show e+2*0 = e from by ring]; finish
  | succ b ih =>
    intro d e
    step fm
    apply stepStar_trans (ih d (e+2))
    rw [show (e+2)+2*b = e+2*(b+1) from by ring]; finish

/-- Macro-step for `d ≡ 0 (mod 3)` (`d = 3m`): `(0,0,0,3m,f+1) ⊢⁺ (0,0,0,5m+1,f+2)`. -/
theorem macro0 : ∀ m f, (⟨0, 0, 0, 3*m, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 5*m+1, f+2⟩ := by
  intro m f
  apply stepStar_stepPlus_stepPlus (drain5 (3*m) 0 (f+1))
  simp only [Nat.zero_add]
  step fm
  apply stepStar_trans (pair32 (3*m) 0 0 f)
  simp only [Nat.zero_add]
  apply stepStar_trans (block331 m 1 (3*m) f)
  step fm
  apply stepStar_trans (drain4 1 (3*m+2*m+1) f)
  rw [show 3*m+2*m+1 = 5*m+1 from by ring, show f+2*1 = f+2 from by ring]
  finish

/-- Macro-step for `d ≡ 1 (mod 3)` (`d = 3m+1`): `(0,0,0,3m+1,f+1) ⊢⁺ (0,0,0,5m+3,f+4)`. -/
theorem macro1 : ∀ m f, (⟨0, 0, 0, 3*m+1, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 5*m+3, f+4⟩ := by
  intro m f
  apply stepStar_stepPlus_stepPlus (drain5 (3*m+1) 0 (f+1))
  simp only [Nat.zero_add]
  step fm
  apply stepStar_trans (pair32 (3*m+1) 0 0 f)
  simp only [Nat.zero_add]
  rw [show 1+(3*m+1) = 2+3*m from by ring]
  apply stepStar_trans (block331 m 2 (3*m+1) f)
  step fm; step fm
  apply stepStar_trans (drain4 2 (3*m+1+2*m+2) f)
  rw [show 3*m+1+2*m+2 = 5*m+3 from by ring, show f+2*2 = f+4 from by ring]
  finish

/-- Macro-step for `d ≡ 2 (mod 3)` (`d = 3m+2`): `(0,0,0,3m+2,f+1) ⊢⁺ (0,0,0,5m+4,f)`. -/
theorem macro2 : ∀ m f, (⟨0, 0, 0, 3*m+2, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 5*m+4, f⟩ := by
  intro m f
  apply stepStar_stepPlus_stepPlus (drain5 (3*m+2) 0 (f+1))
  simp only [Nat.zero_add]
  step fm
  apply stepStar_trans (pair32 (3*m+2) 0 0 f)
  simp only [Nat.zero_add]
  rw [show 1+(3*m+2) = 0+3*(m+1) from by ring]
  apply stepStar_trans (block331 (m+1) 0 (3*m+2) f)
  rw [show (3*m+2)+2*(m+1) = 5*m+4 from by ring]
  finish

/-- Opening: `c₀` reaches the first canonical state `(0,0,0,1,2)`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 0, 1, 2⟩ : Q) := by
  execute fm 2

-- ============================================================
-- Connecting the FM to the `Hydra` Cryptid formulation
-- ============================================================

/-- Canonical size sequence `d` (kept as `ℤ` so it matches `hydra_iterate` on the nose):
`d ↦ 5·(d/3) + [1,3,4][d%3]`, starting at `d = 1`. -/
def dseq : ℕ → ℤ
  | 0 => 1
  | n + 1 => 5 * (dseq n / 3) + ([1, 3, 4] : List ℤ).getD (dseq n % 3).toNat 0

/-- Canonical random walk `y = e - 1` (`e` the counter), starting at `y = 1` (`e = 2`). -/
def wseq : ℕ → ℤ
  | 0 => 1
  | n + 1 => wseq n + ([1, 3, -1] : List ℤ).getD (dseq n % 3).toNat 0

theorem dseq_step (n : ℕ) :
    dseq (n + 1) = 5 * (dseq n / 3) + ([1, 3, 4] : List ℤ).getD (dseq n % 3).toNat 0 := rfl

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
          show ([1, 3, 4] : List ℤ).getD 0 0 = 1 from rfl]; omega
    · rw [dseq_step, show (dseq n % 3).toNat = 1 from by simp [h],
          show ([1, 3, 4] : List ℤ).getD 1 0 = 3 from rfl]; omega
    · rw [dseq_step, show (dseq n % 3).toNat = 2 from by simp [h],
          show ([1, 3, 4] : List ℤ).getD 2 0 = 4 from rfl]; omega

/-- Iterating `hydra_iterate 5 3 [1,3,4] [1,3,-1]` from `(1, 1)` produces `(dseq n, wseq n)`.
Because `dseq`/`wseq` are defined by exactly the same recurrence, this is definitional. -/
theorem iterate_eq : ∀ n,
    (hydra_iterate 5 3 [1, 3, 4] [1, 3, -1])^[n] (1, 1) = (dseq n, wseq n) := by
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
  · have e0 : (⟨0, 0, 0, (dseq n).toNat, (wseq n).toNat + 1⟩ : Q)
        = ⟨0, 0, 0, 3 * ((dseq n).toNat / 3), (wseq n).toNat + 1⟩ := by
      simp only [Prod.mk.injEq, true_and, and_true]; omega
    have hd1 : (dseq (n + 1)).toNat = 5 * ((dseq n).toNat / 3) + 1 := by
      rw [dseq_step, show (dseq n % 3).toNat = 0 from by simp [h],
          show ([1, 3, 4] : List ℤ).getD 0 0 = 1 from rfl]; omega
    have hw1 : (wseq (n + 1)).toNat + 1 = (wseq n).toNat + 2 := by
      rw [wseq_step, show (dseq n % 3).toNat = 0 from by simp [h],
          show ([1, 3, -1] : List ℤ).getD 0 0 = 1 from rfl]; omega
    rw [e0, hd1, hw1]
    exact macro0 ((dseq n).toNat / 3) ((wseq n).toNat)
  · have e0 : (⟨0, 0, 0, (dseq n).toNat, (wseq n).toNat + 1⟩ : Q)
        = ⟨0, 0, 0, 3 * ((dseq n).toNat / 3) + 1, (wseq n).toNat + 1⟩ := by
      simp only [Prod.mk.injEq, true_and, and_true]; omega
    have hd1 : (dseq (n + 1)).toNat = 5 * ((dseq n).toNat / 3) + 3 := by
      rw [dseq_step, show (dseq n % 3).toNat = 1 from by simp [h],
          show ([1, 3, 4] : List ℤ).getD 1 0 = 3 from rfl]; omega
    have hw1 : (wseq (n + 1)).toNat + 1 = (wseq n).toNat + 4 := by
      rw [wseq_step, show (dseq n % 3).toNat = 1 from by simp [h],
          show ([1, 3, -1] : List ℤ).getD 1 0 = 3 from rfl]; omega
    rw [e0, hd1, hw1]
    exact macro1 ((dseq n).toNat / 3) ((wseq n).toNat)
  · have e0 : (⟨0, 0, 0, (dseq n).toNat, (wseq n).toNat + 1⟩ : Q)
        = ⟨0, 0, 0, 3 * ((dseq n).toNat / 3) + 2, (wseq n).toNat + 1⟩ := by
      simp only [Prod.mk.injEq, true_and, and_true]; omega
    have hd1 : (dseq (n + 1)).toNat = 5 * ((dseq n).toNat / 3) + 4 := by
      rw [dseq_step, show (dseq n % 3).toNat = 2 from by simp [h],
          show ([1, 3, 4] : List ℤ).getD 2 0 = 4 from rfl]; omega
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

/-- **Main theorem.** `#47` is non-halting iff the exact `Hydra` Cryptid
`Hydra 5 3 [1,3,4] [1,3,-1] (1,1)` holds. -/
theorem nonhalt_iff_hydra : ¬halts fm c₀ ↔ Hydra 5 3 [1, 3, 4] [1, 3, -1] (1, 1) := by
  have hydra_iff : Hydra 5 3 [1, 3, 4] [1, 3, -1] (1, 1) ↔ ∀ n, wseq n ≥ 0 := by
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
    have hDm : (dseq m).toNat = 5 * ((dseq (m - 1)).toNat / 3) + 4 := by
      have hs := dseq_step (m - 1); rw [hmeq] at hs
      rw [hs, show (dseq (m-1) % 3).toNat = 2 from by simp [hpar],
          show ([1, 3, 4] : List ℤ).getD 2 0 = 4 from rfl]; omega
    have hmac := macro2 ((dseq (m - 1)).toNat / 3) 0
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

end Sz23_694_unofficial_47
