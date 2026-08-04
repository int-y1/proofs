import BBfLean.FM
import BBfLean.Cryptid
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #319: [4/15, 1/24, 21/2, 11/3, 5/7, 3/11]

Vector representation:
```
 2 -1 -1  0  0
-3 -1  0  0  0
-1  1  0  1  0
 0 -1  0  0  1
 0  0  1 -1  0
 0  1  0  0 -1
```

This Fractran program may be a Cryptid. It most likely does NOT halt.

## Orbit structure

The orbit runs through a single canonical family `(0, 0, c, 0, e)`, carrying an
exponentially growing "size" register `c` (register `3`) and a slowly-drifting
"carry" counter `e` (register `5`). Every canonical state maps to the next by a
clean macro-step whose branch depends only on `c mod 4` (write `c = 4k + r`):

* `c = 4k`   : `(0,0,4k,  0,e) ⊢⁺ (0,0,5k,  0,e)`    (`c ↦ 5c/4`,      `e += 0`)
* `c = 4k+1` : `(0,0,4k+1,0,e) ⊢⁺ (0,0,5k+2,0,e+1)`  (`c ↦ (5c+3)/4`,  `e += 1`)
* `c = 4k+2` : `(0,0,4k+2,0,e) ⊢⁺ (0,0,5k+4,0,e+2)`  (`c ↦ (5c+6)/4`,  `e += 2`)
* `c = 4k+3` : `(0,0,4k+3,0,e) ⊢⁺ (0,0,5k+3,0,e-1)`  (`c ↦ (5c-3)/4`,  `e -= 1`)

So `c` is a base-`4` odometer transformed by a "multiply-by-5/4" map and grows by a
factor of about `5/4` at every macro-step, while the carry `e` accumulates the
increments `+0 / +1 / +2 / -1` selected by `c mod 4`. Each macro fires register `6`
(`R6`, which needs `e ≥ 1`) once to kick off, then rebuilds and drains through the
other registers. The machine HALTS iff it ever reaches a canonical state with
`e = 0`, because then `R6` cannot fire and the orbit gets stuck at the dead state
`(0,0,c,0,0)`.

## Why it is a Cryptid

Because `c` grows by a factor `5/4` every step, `c → ∞` and the orbit almost
certainly never halts; the only halting route is for the carry `e` to hit `0` on a
`c ≡ 3 (mod 4)` step, the sole step that decreases `e`. Which residue class the
current `c` falls into is governed by the base-`4` digits produced by a `5/4`-map
orbit — number-theoretically as unpredictable as a Collatz orbit, with no
elementary invariant. Empirically the residues `c mod 4` equidistribute
(`≈ 0.258 / 0.258 / 0.245 / 0.252` over `30000` macro-steps), so `e` has a positive
average drift of about `+0.5` per macro-step; simulating `2 000 000` macro-steps
(during which `c` grows past `640 000` bits) `e` climbs steadily to about `10^6`
and never drops below its initial value `1`. The program therefore most likely does
NOT halt, but a rigorous non-halting proof would require controlling the residue
distribution of a `5/4`-map orbit, which is intractable, so it is treated as a
Cryptid.

## What is proven (essentially complete high-level rules)

The lemmas below cover EVERY canonical state (all four residue classes of `c`, with
the counter written `e = f + 1 ≥ 1`), so they simulate the machine
canonical-to-canonical for arbitrarily long; the only thing left unproven is that
the carry `e` stays positive on `c ≡ 3 (mod 4)` steps forever.

* `bootstrap` : `c₀ ⊢* (0,0,1,0,1)`, the first canonical state covered by the macros.
* `macro0` / `macro1` / `macro2` / `macro3` : the canonical → next-canonical
  macro-steps for `c ≡ 0, 1, 2, 3 (mod 4)` respectively — the complete table.

The macro-steps are assembled from the reusable phase lemmas `build` (the `R1,R3`
interleave that turns `c` into a carry `a` and a fresh `d`), `superdrain` (the
`R2,R3` super-round draining `a` by four per unit) and `drain5` (the `R5`
register-transfer moving `d` back into `c`).

Author: Claude
Tokens used: 93970
-/

namespace Sz23_694_unofficial_319

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+3, b+1, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d+1, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b+1, c, d, e⟩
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

/-- Build interleave (`R1,R3` repeated): with `b = 1`, every unit of `c` is turned
into one unit of the carry `a` and one unit of `d`. -/
theorem build : ∀ c a d f, (⟨a, 1, c, d, f⟩ : Q) [fm]⊢* ⟨a+c, 1, 0, d+c, f⟩ := by
  intro c; induction c with
  | zero => intro a d f; rw [show a+0 = a from by ring, show d+0 = d from by ring]; finish
  | succ c ih =>
    intro a d f
    step fm; step fm
    apply stepStar_trans (ih (a+1) (d+1) f)
    rw [show (a+1)+c = a+(c+1) from by ring, show (d+1)+c = d+(c+1) from by ring]; finish

/-- Carry super-round (`R2,R3` repeated): with `b = 1` and `c = 0`, every four units
of the carry `a` add one to `d`. -/
theorem superdrain : ∀ q A D f, (⟨A+4*q, 1, 0, D, f⟩ : Q) [fm]⊢* ⟨A, 1, 0, D+q, f⟩ := by
  intro q; induction q with
  | zero => intro A D f; rw [show A+4*0 = A from by ring, show D+0 = D from by ring]; finish
  | succ q ih =>
    intro A D f
    rw [show A+4*(q+1) = (A+4*q+1)+3 from by ring]
    step fm; step fm
    apply stepStar_trans (ih A (D+1) f)
    rw [show (D+1)+q = D+(q+1) from by ring]; finish

/-- Macro-step for `c ≡ 0 (mod 4)` (`c = 4k`): `(0,0,4k,0,f+1) ⊢⁺ (0,0,5k,0,f+1)`. -/
theorem macro0 : ∀ k f, (⟨0, 0, 4*k, 0, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 5*k, 0, f+1⟩ := by
  intro k f
  step fm
  apply stepStar_trans (build (4*k) 0 0 f)
  simp only [Nat.zero_add]
  rw [show 4*k = 0+4*k from by ring]
  apply stepStar_trans (superdrain k 0 (0+4*k) f)
  rw [show (0+4*k)+k = 5*k from by ring]
  step fm
  apply stepStar_trans (drain5 (5*k) 0 (f+1))
  rw [show 0+5*k = 5*k from by ring]; finish

/-- Macro-step for `c ≡ 1 (mod 4)` (`c = 4k+1`): `(0,0,4k+1,0,f+1) ⊢⁺ (0,0,5k+2,0,f+2)`. -/
theorem macro1 : ∀ k f, (⟨0, 0, 4*k+1, 0, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 5*k+2, 0, f+2⟩ := by
  intro k f
  step fm
  apply stepStar_trans (build (4*k+1) 0 0 f)
  simp only [Nat.zero_add]
  rw [show 4*k+1 = 1+4*k from by ring]
  apply stepStar_trans (superdrain k 1 (1+4*k) f)
  rw [show (1+4*k)+k = 5*k+1 from by ring]
  step fm; step fm; step fm
  apply stepStar_trans (drain5 (5*k+2) 0 (f+2))
  rw [show 0+(5*k+2) = 5*k+2 from by ring]; finish

/-- Macro-step for `c ≡ 2 (mod 4)` (`c = 4k+2`): `(0,0,4k+2,0,f+1) ⊢⁺ (0,0,5k+4,0,f+3)`. -/
theorem macro2 : ∀ k f, (⟨0, 0, 4*k+2, 0, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 5*k+4, 0, f+3⟩ := by
  intro k f
  step fm
  apply stepStar_trans (build (4*k+2) 0 0 f)
  simp only [Nat.zero_add]
  rw [show 4*k+2 = 2+4*k from by ring]
  apply stepStar_trans (superdrain k 2 (2+4*k) f)
  rw [show (2+4*k)+k = 5*k+2 from by ring]
  step fm; step fm; step fm; step fm; step fm
  apply stepStar_trans (drain5 (5*k+4) 0 (f+3))
  rw [show 0+(5*k+4) = 5*k+4 from by ring]; finish

/-- Macro-step for `c ≡ 3 (mod 4)` (`c = 4k+3`): `(0,0,4k+3,0,f+1) ⊢⁺ (0,0,5k+3,0,f)`. -/
theorem macro3 : ∀ k f, (⟨0, 0, 4*k+3, 0, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 5*k+3, 0, f⟩ := by
  intro k f
  step fm
  apply stepStar_trans (build (4*k+3) 0 0 f)
  simp only [Nat.zero_add]
  rw [show 4*k+3 = 3+4*k from by ring]
  apply stepStar_trans (superdrain k 3 (3+4*k) f)
  rw [show (3+4*k)+k = 5*k+3 from by ring]
  step fm
  apply stepStar_trans (drain5 (5*k+3) 0 f)
  rw [show 0+(5*k+3) = 5*k+3 from by ring]; finish

/-- Opening: `c₀` reaches the first canonical state `(0,0,1,0,1)`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 1, 0, 1⟩ : Q) := by
  execute fm 3

-- ============================================================
-- Connecting the FM to the `Hydra` Cryptid formulation
-- ============================================================

/-- Canonical size sequence `c` (kept as `ℤ` so it matches `hydra_iterate` on the nose):
`c ↦ 5·(c/4) + [0,2,4,3][c%4]`, starting at `c = 1`. -/
def dseq : ℕ → ℤ
  | 0 => 1
  | n + 1 => 5 * (dseq n / 4) + ([0, 2, 4, 3] : List ℤ).getD (dseq n % 4).toNat 0

/-- Canonical random walk `y = e - 1` (`e` the counter), starting at `y = 0` (`e = 1`). -/
def wseq : ℕ → ℤ
  | 0 => 0
  | n + 1 => wseq n + ([0, 1, 2, -1] : List ℤ).getD (dseq n % 4).toNat 0

theorem dseq_step (n : ℕ) :
    dseq (n + 1) = 5 * (dseq n / 4) + ([0, 2, 4, 3] : List ℤ).getD (dseq n % 4).toNat 0 := rfl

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
          show ([0, 2, 4, 3] : List ℤ).getD 0 0 = 0 from rfl]; omega
    · rw [dseq_step, show (dseq n % 4).toNat = 1 from by simp [h],
          show ([0, 2, 4, 3] : List ℤ).getD 1 0 = 2 from rfl]; omega
    · rw [dseq_step, show (dseq n % 4).toNat = 2 from by simp [h],
          show ([0, 2, 4, 3] : List ℤ).getD 2 0 = 4 from rfl]; omega
    · rw [dseq_step, show (dseq n % 4).toNat = 3 from by simp [h],
          show ([0, 2, 4, 3] : List ℤ).getD 3 0 = 3 from rfl]; omega

/-- Iterating `hydra_iterate 5 4 [0,2,4,3] [0,1,2,-1]` from `(1, 0)` produces `(dseq n, wseq n)`.
Because `dseq`/`wseq` are defined by exactly the same recurrence, this is definitional. -/
theorem iterate_eq : ∀ n,
    (hydra_iterate 5 4 [0, 2, 4, 3] [0, 1, 2, -1])^[n] (1, 0) = (dseq n, wseq n) := by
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
    have hd1 : (dseq (n + 1)).toNat = 5 * ((dseq n).toNat / 4) := by
      rw [dseq_step, show (dseq n % 4).toNat = 0 from by simp [h],
          show ([0, 2, 4, 3] : List ℤ).getD 0 0 = 0 from rfl]; omega
    have hw1 : (wseq (n + 1)).toNat + 1 = (wseq n).toNat + 1 := by
      rw [wseq_step, show (dseq n % 4).toNat = 0 from by simp [h],
          show ([0, 1, 2, -1] : List ℤ).getD 0 0 = 0 from rfl]; omega
    rw [e0, hd1, hw1]
    exact macro0 ((dseq n).toNat / 4) ((wseq n).toNat)
  · have e0 : (⟨0, 0, (dseq n).toNat, 0, (wseq n).toNat + 1⟩ : Q)
        = ⟨0, 0, 4 * ((dseq n).toNat / 4) + 1, 0, (wseq n).toNat + 1⟩ := by
      simp only [Prod.mk.injEq, true_and, and_true]; omega
    have hd1 : (dseq (n + 1)).toNat = 5 * ((dseq n).toNat / 4) + 2 := by
      rw [dseq_step, show (dseq n % 4).toNat = 1 from by simp [h],
          show ([0, 2, 4, 3] : List ℤ).getD 1 0 = 2 from rfl]; omega
    have hw1 : (wseq (n + 1)).toNat + 1 = (wseq n).toNat + 2 := by
      rw [wseq_step, show (dseq n % 4).toNat = 1 from by simp [h],
          show ([0, 1, 2, -1] : List ℤ).getD 1 0 = 1 from rfl]; omega
    rw [e0, hd1, hw1]
    exact macro1 ((dseq n).toNat / 4) ((wseq n).toNat)
  · have e0 : (⟨0, 0, (dseq n).toNat, 0, (wseq n).toNat + 1⟩ : Q)
        = ⟨0, 0, 4 * ((dseq n).toNat / 4) + 2, 0, (wseq n).toNat + 1⟩ := by
      simp only [Prod.mk.injEq, true_and, and_true]; omega
    have hd1 : (dseq (n + 1)).toNat = 5 * ((dseq n).toNat / 4) + 4 := by
      rw [dseq_step, show (dseq n % 4).toNat = 2 from by simp [h],
          show ([0, 2, 4, 3] : List ℤ).getD 2 0 = 4 from rfl]; omega
    have hw1 : (wseq (n + 1)).toNat + 1 = (wseq n).toNat + 3 := by
      rw [wseq_step, show (dseq n % 4).toNat = 2 from by simp [h],
          show ([0, 1, 2, -1] : List ℤ).getD 2 0 = 2 from rfl]; omega
    rw [e0, hd1, hw1]
    exact macro2 ((dseq n).toNat / 4) ((wseq n).toNat)
  · have e0 : (⟨0, 0, (dseq n).toNat, 0, (wseq n).toNat + 1⟩ : Q)
        = ⟨0, 0, 4 * ((dseq n).toNat / 4) + 3, 0, (wseq n).toNat + 1⟩ := by
      simp only [Prod.mk.injEq, true_and, and_true]; omega
    have hd1 : (dseq (n + 1)).toNat = 5 * ((dseq n).toNat / 4) + 3 := by
      rw [dseq_step, show (dseq n % 4).toNat = 3 from by simp [h],
          show ([0, 2, 4, 3] : List ℤ).getD 3 0 = 3 from rfl]; omega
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

/-- **Main theorem.** `#319` is non-halting iff the exact `Hydra` Cryptid
`Hydra 5 4 [0,2,4,3] [0,1,2,-1] (1,0)` holds. -/
theorem nonhalt_iff_hydra : ¬halts fm c₀ ↔ Hydra 5 4 [0, 2, 4, 3] [0, 1, 2, -1] (1, 0) := by
  have hydra_iff : Hydra 5 4 [0, 2, 4, 3] [0, 1, 2, -1] (1, 0) ↔ ∀ n, wseq n ≥ 0 := by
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
      rw [hm00, show wseq 0 = (0 : ℤ) from rfl] at hmneg
      omega
    have hbm1 : wseq (m - 1) ≥ 0 := hball (m - 1) (by omega)
    have hmeq : (m - 1) + 1 = m := by omega
    -- the first violation is the `c ≡ 3` step from a state with `wseq = 0` (counter `1 → 0`)
    have hwm : wseq m = wseq (m - 1) + ([0, 1, 2, -1] : List ℤ).getD (dseq (m - 1) % 4).toNat 0 := by
      have hs := wseq_step (m - 1); rwa [hmeq] at hs
    have hdp := dseq_pos (m - 1)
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
    have hDm : (dseq m).toNat = 5 * ((dseq (m - 1)).toNat / 4) + 3 := by
      have hs := dseq_step (m - 1); rw [hmeq] at hs
      rw [hs, show (dseq (m-1) % 4).toNat = 3 from by simp [hpar],
          show ([0, 2, 4, 3] : List ℤ).getD 3 0 = 3 from rfl]; omega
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

end Sz23_694_unofficial_319
