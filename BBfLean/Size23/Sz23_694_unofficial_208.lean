import BBfLean.FM
import BBfLean.Cryptid
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #208: [2/15, 1/12, 63/2, 11/3, 25/7, 2/11]

Vector representation:
```
 1 -1 -1  0  0
-2 -1  0  0  0
-1  2  0  1  0
 0 -1  0  0  1
 0  0  2 -1  0
 1  0  0  0 -1
```

This Fractran program may be a Cryptid. It most likely does NOT halt.

## Orbit structure

The orbit runs through a single canonical family `(0, 0, 0, d, e)` carrying an
exponentially growing "size" register `d` (register `4`) and a slowly-growing
"carry"/counter register `e` (register `5`). Every canonical state maps to the
next by a clean macro-step whose branch depends only on `d mod 5`:

* `d = 5m`   : `(0,0,0,5m,  e) ⊢⁺ (0,0,0,6m+1,e+1)`  (`d ↦ (6d+5)/5`, `e += 1`)
* `d = 5m+1` : `(0,0,0,5m+1,e) ⊢⁺ (0,0,0,6m+3,e+3)`  (`d ↦ (6d+9)/5`, `e += 3`)
* `d = 5m+2` : `(0,0,0,5m+2,e) ⊢⁺ (0,0,0,6m+3,e  )`  (`d ↦ (6d+3)/5`, `e += 0`)
* `d = 5m+3` : `(0,0,0,5m+3,e) ⊢⁺ (0,0,0,6m+5,e+2)`  (`d ↦ (6d+7)/5`, `e += 2`)
* `d = 5m+4` : `(0,0,0,5m+4,e) ⊢⁺ (0,0,0,6m+5,e-1)`  (`d ↦ (6d+1)/5`, `e -= 1`)

So `d` is transformed by a "multiply-by-6/5" base-5 odometer and grows by a factor
of about `6/5` at every macro-step, while the carry `e` accumulates the increments
`+1 / +3 / 0 / +2 / -1` selected by `d mod 5`. The machine HALTS iff it ever reaches
a canonical state with `e = 0`, because then the kick-off rule `R6` (which needs
`e ≥ 1`) cannot fire and the orbit gets stuck at `(0,0,2d,0,0)`.

## Why it is a Cryptid

Because `d` grows by a factor `6/5` at every step, `d → ∞` and the orbit almost
certainly never halts; the only halting route is for the carry `e` to hit `0` on a
`d ≡ 4 (mod 5)` step (the sole step that decreases `e`). Which residue class the
current `d` falls into is governed by the base-`5` digits produced by a `6/5`-map
orbit — number-theoretically as unpredictable as a Collatz orbit, with no
elementary invariant. Empirically `e` has a positive average drift of about `+1`
per macro-step; simulating `10^5` macro-steps (during which `d` grows past `7000`
decimal digits) `e` climbs steadily to about `10^5` and never drops below its
initial value `2`. The program therefore most likely does NOT halt, but a rigorous
non-halting proof would require controlling the residue distribution of a `6/5`-map
orbit, which is intractable, so it is treated as a Cryptid.

## What is proven (essentially complete high-level rules)

The five macro-steps `macro_d0 … macro_d4` cover EVERY canonical state (all residue
classes of `d mod 5`), so they simulate the machine canonical-to-canonical for
arbitrarily long; the only thing left unproven is that the carry `e` stays positive
on `d ≡ 4 (mod 5)` steps forever. Each macro is written so the input carry is
`e = f + 1 ≥ 1` (the precondition for the kick-off `R6`).

* `bootstrap` : `c₀ ⊢* (0,0,0,1,2)`, the first canonical state (covered by `macro_d1`).
* `macro_d0 … macro_d4` : the canonical → next-canonical macro-steps.

The macro-steps are assembled from the reusable phase lemmas `growc` (the `R5`
register-transfer that doubles `d` into `c`), `build` (the `R3,R1,R1` super-round
draining two units of `c` per round while building `a` and `d`), and `sdrain`
(the `R3,R2,R2` super-round draining five units of the carry `a` per round while
adding one to `d`), plus a short residue-specific `R3(/R2)/R4` tail.

Author: Claude Opus 4.8
Tokens used: 137394
-/

namespace Sz23_694_unofficial_208

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+1, b, c, d, e⟩
  | ⟨a+2, b+1, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+2, c, d+1, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+2, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a+1, b, c, d, e⟩
  | _ => none

/-- Register-transfer (`R5` repeated): with `a = b = 0`, every unit of `d` is moved
into `c`, adding two units of `c` per unit of `d`. -/
theorem growc : ∀ d c f, (⟨0, 0, c, d, f⟩ : Q) [fm]⊢* ⟨0, 0, c+2*d, 0, f⟩ := by
  intro d; induction d with
  | zero => intro c f; rw [show c+2*0 = c from by ring]; finish
  | succ d ih =>
    intro c f
    step fm
    apply stepStar_trans (ih (c+2) f)
    rw [show (c+2)+2*d = c+2*(d+1) from by ring]; finish

/-- Size-drain super-round (`R3,R1,R1` repeated): with `b = 0`, every round removes
two units of `c`, adds one to `a` and one to `d`. -/
theorem build : ∀ p a c d f, (⟨a+1, 0, c+2*p, d, f⟩ : Q) [fm]⊢* ⟨a+1+p, 0, c, d+p, f⟩ := by
  intro p; induction p with
  | zero =>
    intro a c d f
    rw [show c+2*0 = c from by ring, show a+1+0 = a+1 from by ring, show d+0 = d from by ring]
    finish
  | succ p ih =>
    intro a c d f
    rw [show c+2*(p+1) = (c+2*p)+1+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (a+1) c (d+1) f)
    rw [show a+1+1+p = a+1+(p+1) from by ring, show (d+1)+p = d+(p+1) from by ring]
    finish

/-- Carry-drain super-round (`R3,R2,R2` repeated): with `b = c = 0`, every five
units of `a` add one to `d`. -/
theorem sdrain : ∀ k a d f, (⟨a+5*k, 0, 0, d, f⟩ : Q) [fm]⊢* ⟨a, 0, 0, d+k, f⟩ := by
  intro k; induction k with
  | zero => intro a d f; rw [show a+5*0 = a from by ring, show d+0 = d from by ring]; finish
  | succ k ih =>
    intro a d f
    rw [show a+5*(k+1) = (a+5*k)+4+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih a (d+1) f)
    rw [show (d+1)+k = d+(k+1) from by ring]; finish

/-- Macro-step for `d ≡ 0 (mod 5)` (`d = 5m`): `e += 1`. -/
theorem macro_d0 : ∀ m f, (⟨0, 0, 0, 5*m, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 6*m+1, f+2⟩ := by
  intro m f
  apply stepStar_stepPlus_stepPlus (growc (5*m) 0 (f+1))
  step fm
  apply stepStar_trans (build (5*m) 0 0 0 f)
  rw [show (0:ℕ)+1+(5*m) = 1+5*m from by ring, show (0:ℕ)+(5*m) = 5*m from by ring]
  apply stepStar_trans (sdrain m 1 (5*m) f)
  rw [show 5*m+m = 6*m from by ring]
  step fm; step fm; step fm
  finish

/-- Macro-step for `d ≡ 1 (mod 5)` (`d = 5m+1`): `e += 3`. -/
theorem macro_d1 : ∀ m f, (⟨0, 0, 0, 5*m+1, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 6*m+3, f+4⟩ := by
  intro m f
  apply stepStar_stepPlus_stepPlus (growc (5*m+1) 0 (f+1))
  step fm
  apply stepStar_trans (build (5*m+1) 0 0 0 f)
  rw [show (0:ℕ)+1+(5*m+1) = 2+5*m from by ring, show (0:ℕ)+(5*m+1) = 5*m+1 from by ring]
  apply stepStar_trans (sdrain m 2 (5*m+1) f)
  rw [show (5*m+1)+m = 6*m+1 from by ring]
  step fm; step fm; step fm; step fm; step fm; step fm
  finish

/-- Macro-step for `d ≡ 2 (mod 5)` (`d = 5m+2`): `e += 0`. -/
theorem macro_d2 : ∀ m f, (⟨0, 0, 0, 5*m+2, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 6*m+3, f+1⟩ := by
  intro m f
  apply stepStar_stepPlus_stepPlus (growc (5*m+2) 0 (f+1))
  step fm
  apply stepStar_trans (build (5*m+2) 0 0 0 f)
  rw [show (0:ℕ)+1+(5*m+2) = 3+5*m from by ring, show (0:ℕ)+(5*m+2) = 5*m+2 from by ring]
  apply stepStar_trans (sdrain m 3 (5*m+2) f)
  rw [show (5*m+2)+m = 6*m+2 from by ring]
  step fm; step fm; step fm
  finish

/-- Macro-step for `d ≡ 3 (mod 5)` (`d = 5m+3`): `e += 2`. -/
theorem macro_d3 : ∀ m f, (⟨0, 0, 0, 5*m+3, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 6*m+5, f+3⟩ := by
  intro m f
  apply stepStar_stepPlus_stepPlus (growc (5*m+3) 0 (f+1))
  step fm
  apply stepStar_trans (build (5*m+3) 0 0 0 f)
  rw [show (0:ℕ)+1+(5*m+3) = 4+5*m from by ring, show (0:ℕ)+(5*m+3) = 5*m+3 from by ring]
  apply stepStar_trans (sdrain m 4 (5*m+3) f)
  rw [show (5*m+3)+m = 6*m+3 from by ring]
  step fm; step fm; step fm; step fm; step fm; step fm
  finish

/-- Macro-step for `d ≡ 4 (mod 5)` (`d = 5m+4`): `e -= 1`. -/
theorem macro_d4 : ∀ m f, (⟨0, 0, 0, 5*m+4, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 6*m+5, f⟩ := by
  intro m f
  apply stepStar_stepPlus_stepPlus (growc (5*m+4) 0 (f+1))
  step fm
  apply stepStar_trans (build (5*m+4) 0 0 0 f)
  rw [show (0:ℕ)+1+(5*m+4) = 0+5*(m+1) from by ring, show (0:ℕ)+(5*m+4) = 5*m+4 from by ring]
  apply stepStar_trans (sdrain (m+1) 0 (5*m+4) f)
  rw [show (5*m+4)+(m+1) = 6*m+5 from by ring]; finish

/-- Opening: `c₀` reaches the first canonical state `(0,0,0,1,2)`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 0, 1, 2⟩ : Q) := by
  execute fm 3

-- ============================================================
-- Connecting the FM to the `Hydra` Cryptid formulation
-- ============================================================

/-- Canonical size sequence `d` (kept as `ℤ` so it matches `hydra_iterate` on the nose):
`d ↦ 6·(d/5) + [1,3,3,5,5][d%5]`, starting at `d = 1`. -/
def dseq : ℕ → ℤ
  | 0 => 1
  | n + 1 => 6 * (dseq n / 5) + ([1, 3, 3, 5, 5] : List ℤ).getD (dseq n % 5).toNat 0

/-- Canonical random walk `y = e - 1` (`e` the counter), starting at `y = 1` (`e = 2`). -/
def wseq : ℕ → ℤ
  | 0 => 1
  | n + 1 => wseq n + ([1, 3, 0, 2, -1] : List ℤ).getD (dseq n % 5).toNat 0

theorem dseq_step (n : ℕ) :
    dseq (n + 1) = 6 * (dseq n / 5) + ([1, 3, 3, 5, 5] : List ℤ).getD (dseq n % 5).toNat 0 := rfl

theorem wseq_step (n : ℕ) :
    wseq (n + 1) = wseq n + ([1, 3, 0, 2, -1] : List ℤ).getD (dseq n % 5).toNat 0 := rfl

/-- The size stays `≥ 1`. -/
theorem dseq_pos : ∀ n, dseq n ≥ 1 := by
  intro n
  induction n with
  | zero => decide
  | succ n ih =>
    have hr : dseq n % 5 = 0 ∨ dseq n % 5 = 1 ∨ dseq n % 5 = 2 ∨ dseq n % 5 = 3 ∨ dseq n % 5 = 4 := by omega
    rcases hr with h | h | h | h | h
    · rw [dseq_step, show (dseq n % 5).toNat = 0 from by simp [h],
          show ([1, 3, 3, 5, 5] : List ℤ).getD 0 0 = 1 from rfl]; omega
    · rw [dseq_step, show (dseq n % 5).toNat = 1 from by simp [h],
          show ([1, 3, 3, 5, 5] : List ℤ).getD 1 0 = 3 from rfl]; omega
    · rw [dseq_step, show (dseq n % 5).toNat = 2 from by simp [h],
          show ([1, 3, 3, 5, 5] : List ℤ).getD 2 0 = 3 from rfl]; omega
    · rw [dseq_step, show (dseq n % 5).toNat = 3 from by simp [h],
          show ([1, 3, 3, 5, 5] : List ℤ).getD 3 0 = 5 from rfl]; omega
    · rw [dseq_step, show (dseq n % 5).toNat = 4 from by simp [h],
          show ([1, 3, 3, 5, 5] : List ℤ).getD 4 0 = 5 from rfl]; omega

/-- Iterating `hydra_iterate 6 5 [1,3,3,5,5] [1,3,0,2,-1]` from `(1, 1)` produces `(dseq n, wseq n)`.
Because `dseq`/`wseq` are defined by exactly the same recurrence, this is definitional. -/
theorem iterate_eq : ∀ n,
    (hydra_iterate 6 5 [1, 3, 3, 5, 5] [1, 3, 0, 2, -1])^[n] (1, 1) = (dseq n, wseq n) := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih]; rfl

/-- Canonical → next-canonical FM transition, keyed on `d mod 5`. -/
theorem canon_round (n : ℕ) (h0 : wseq n ≥ 0) (h1 : wseq (n + 1) ≥ 0) :
    (⟨0, 0, 0, (dseq n).toNat, (wseq n).toNat + 1⟩ : Q) [fm]⊢⁺
    ⟨0, 0, 0, (dseq (n + 1)).toNat, (wseq (n + 1)).toNat + 1⟩ := by
  have hdp := dseq_pos n
  have hr : dseq n % 5 = 0 ∨ dseq n % 5 = 1 ∨ dseq n % 5 = 2 ∨ dseq n % 5 = 3 ∨ dseq n % 5 = 4 := by omega
  rcases hr with h | h | h | h | h
  · have e0 : (⟨0, 0, 0, (dseq n).toNat, (wseq n).toNat + 1⟩ : Q)
        = ⟨0, 0, 0, 5 * ((dseq n).toNat / 5), (wseq n).toNat + 1⟩ := by
      simp only [Prod.mk.injEq, true_and, and_true]; omega
    have hd1 : (dseq (n + 1)).toNat = 6 * ((dseq n).toNat / 5) + 1 := by
      rw [dseq_step, show (dseq n % 5).toNat = 0 from by simp [h],
          show ([1, 3, 3, 5, 5] : List ℤ).getD 0 0 = 1 from rfl]; omega
    have hw1 : (wseq (n + 1)).toNat + 1 = (wseq n).toNat + 2 := by
      rw [wseq_step, show (dseq n % 5).toNat = 0 from by simp [h],
          show ([1, 3, 0, 2, -1] : List ℤ).getD 0 0 = 1 from rfl]; omega
    rw [e0, hd1, hw1]
    exact macro_d0 ((dseq n).toNat / 5) ((wseq n).toNat)
  · have e0 : (⟨0, 0, 0, (dseq n).toNat, (wseq n).toNat + 1⟩ : Q)
        = ⟨0, 0, 0, 5 * ((dseq n).toNat / 5) + 1, (wseq n).toNat + 1⟩ := by
      simp only [Prod.mk.injEq, true_and, and_true]; omega
    have hd1 : (dseq (n + 1)).toNat = 6 * ((dseq n).toNat / 5) + 3 := by
      rw [dseq_step, show (dseq n % 5).toNat = 1 from by simp [h],
          show ([1, 3, 3, 5, 5] : List ℤ).getD 1 0 = 3 from rfl]; omega
    have hw1 : (wseq (n + 1)).toNat + 1 = (wseq n).toNat + 4 := by
      rw [wseq_step, show (dseq n % 5).toNat = 1 from by simp [h],
          show ([1, 3, 0, 2, -1] : List ℤ).getD 1 0 = 3 from rfl]; omega
    rw [e0, hd1, hw1]
    exact macro_d1 ((dseq n).toNat / 5) ((wseq n).toNat)
  · have e0 : (⟨0, 0, 0, (dseq n).toNat, (wseq n).toNat + 1⟩ : Q)
        = ⟨0, 0, 0, 5 * ((dseq n).toNat / 5) + 2, (wseq n).toNat + 1⟩ := by
      simp only [Prod.mk.injEq, true_and, and_true]; omega
    have hd1 : (dseq (n + 1)).toNat = 6 * ((dseq n).toNat / 5) + 3 := by
      rw [dseq_step, show (dseq n % 5).toNat = 2 from by simp [h],
          show ([1, 3, 3, 5, 5] : List ℤ).getD 2 0 = 3 from rfl]; omega
    have hw1 : (wseq (n + 1)).toNat + 1 = (wseq n).toNat + 1 := by
      rw [wseq_step, show (dseq n % 5).toNat = 2 from by simp [h],
          show ([1, 3, 0, 2, -1] : List ℤ).getD 2 0 = 0 from rfl]; omega
    rw [e0, hd1, hw1]
    exact macro_d2 ((dseq n).toNat / 5) ((wseq n).toNat)
  · have e0 : (⟨0, 0, 0, (dseq n).toNat, (wseq n).toNat + 1⟩ : Q)
        = ⟨0, 0, 0, 5 * ((dseq n).toNat / 5) + 3, (wseq n).toNat + 1⟩ := by
      simp only [Prod.mk.injEq, true_and, and_true]; omega
    have hd1 : (dseq (n + 1)).toNat = 6 * ((dseq n).toNat / 5) + 5 := by
      rw [dseq_step, show (dseq n % 5).toNat = 3 from by simp [h],
          show ([1, 3, 3, 5, 5] : List ℤ).getD 3 0 = 5 from rfl]; omega
    have hw1 : (wseq (n + 1)).toNat + 1 = (wseq n).toNat + 3 := by
      rw [wseq_step, show (dseq n % 5).toNat = 3 from by simp [h],
          show ([1, 3, 0, 2, -1] : List ℤ).getD 3 0 = 2 from rfl]; omega
    rw [e0, hd1, hw1]
    exact macro_d3 ((dseq n).toNat / 5) ((wseq n).toNat)
  · have e0 : (⟨0, 0, 0, (dseq n).toNat, (wseq n).toNat + 1⟩ : Q)
        = ⟨0, 0, 0, 5 * ((dseq n).toNat / 5) + 4, (wseq n).toNat + 1⟩ := by
      simp only [Prod.mk.injEq, true_and, and_true]; omega
    have hd1 : (dseq (n + 1)).toNat = 6 * ((dseq n).toNat / 5) + 5 := by
      rw [dseq_step, show (dseq n % 5).toNat = 4 from by simp [h],
          show ([1, 3, 3, 5, 5] : List ℤ).getD 4 0 = 5 from rfl]; omega
    have hwv : wseq (n + 1) = wseq n - 1 := by
      rw [wseq_step, show (dseq n % 5).toNat = 4 from by simp [h],
          show ([1, 3, 0, 2, -1] : List ℤ).getD 4 0 = -1 from rfl]; omega
    have hw1 : (wseq (n + 1)).toNat + 1 = (wseq n).toNat := by rw [hwv]; omega
    rw [e0, hd1, hw1]
    exact macro_d4 ((dseq n).toNat / 5) ((wseq n).toNat)

/-- Reach the `n`-th canonical state, provided the walk stays `≥ 0`. -/
theorem reach_canon (n : ℕ) (hw : ∀ k, k ≤ n → wseq k ≥ 0) :
    (⟨0, 0, 0, 1, 2⟩ : Q) [fm]⊢* ⟨0, 0, 0, (dseq n).toNat, (wseq n).toNat + 1⟩ := by
  induction n with
  | zero => finish
  | succ n ih =>
    apply stepStar_trans (ih (fun k hk => hw k (by omega)))
    exact stepPlus_stepStar (canon_round n (hw n (by omega)) (hw (n + 1) (by omega)))

/-- **Main theorem.** `#208` is non-halting iff the exact `Hydra` Cryptid
`Hydra 6 5 [1,3,3,5,5] [1,3,0,2,-1] (1,1)` holds. -/
theorem nonhalt_iff_hydra : ¬halts fm c₀ ↔ Hydra 6 5 [1, 3, 3, 5, 5] [1, 3, 0, 2, -1] (1, 1) := by
  have hydra_iff : Hydra 6 5 [1, 3, 3, 5, 5] [1, 3, 0, 2, -1] (1, 1) ↔ ∀ n, wseq n ≥ 0 := by
    unfold Hydra
    simp only [show ((6 : ℕ) : ℤ) = 6 from Nat.cast_ofNat,
      show ((5 : ℕ) : ℤ) = 5 from Nat.cast_ofNat]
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
    have hwm : wseq m = wseq (m - 1) + ([1, 3, 0, 2, -1] : List ℤ).getD (dseq (m - 1) % 5).toNat 0 := by
      have hs := wseq_step (m - 1); rwa [hmeq] at hs
    have hdp := dseq_pos (m - 1)
    -- the first violation is the `d ≡ 4` step from a state with `wseq = 0` (counter `1 → 0`)
    have hr4 : dseq (m - 1) % 5 = 4 ∧ wseq (m - 1) = 0 := by
      have hr : dseq (m-1) % 5 = 0 ∨ dseq (m-1) % 5 = 1 ∨ dseq (m-1) % 5 = 2 ∨ dseq (m-1) % 5 = 3 ∨ dseq (m-1) % 5 = 4 := by omega
      rcases hr with h | h | h | h | h
      · exfalso; rw [show (dseq (m-1) % 5).toNat = 0 from by simp [h],
          show ([1, 3, 0, 2, -1] : List ℤ).getD 0 0 = 1 from rfl] at hwm; omega
      · exfalso; rw [show (dseq (m-1) % 5).toNat = 1 from by simp [h],
          show ([1, 3, 0, 2, -1] : List ℤ).getD 1 0 = 3 from rfl] at hwm; omega
      · exfalso; rw [show (dseq (m-1) % 5).toNat = 2 from by simp [h],
          show ([1, 3, 0, 2, -1] : List ℤ).getD 2 0 = 0 from rfl] at hwm; omega
      · exfalso; rw [show (dseq (m-1) % 5).toNat = 3 from by simp [h],
          show ([1, 3, 0, 2, -1] : List ℤ).getD 3 0 = 2 from rfl] at hwm; omega
      · rw [show (dseq (m-1) % 5).toNat = 4 from by simp [h],
          show ([1, 3, 0, 2, -1] : List ℤ).getD 4 0 = -1 from rfl] at hwm
        exact ⟨h, by omega⟩
    obtain ⟨hpar, hwm1z⟩ := hr4
    -- reach the canonical state at `m-1`, which is `(0,0,0, (dseq (m-1)).toNat, 1)`
    have hreach := reach_canon (m - 1) (fun k hk => hball k (by omega))
    rw [show (wseq (m - 1)).toNat + 1 = 1 from by rw [hwm1z]; rfl] at hreach
    -- one more `d ≡ 4` macro reaches counter 0, then `R5` drains the size to a dead state
    have hDeq : (dseq (m - 1)).toNat = 5 * ((dseq (m - 1)).toNat / 5) + 4 := by omega
    have hDm : (dseq m).toNat = 6 * ((dseq (m - 1)).toNat / 5) + 5 := by
      have hs := dseq_step (m - 1); rw [hmeq] at hs
      rw [hs, show (dseq (m-1) % 5).toNat = 4 from by simp [hpar],
          show ([1, 3, 3, 5, 5] : List ℤ).getD 4 0 = 5 from rfl]; omega
    have hmac := macro_d4 ((dseq (m - 1)).toNat / 5) 0
    rw [Nat.zero_add, ← hDeq, ← hDm] at hmac
    have hdrain := growc (dseq m).toNat 0 0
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
      (fun n => (⟨0, 0, 0, (dseq n).toNat, (wseq n).toNat + 1⟩ : Q)) 0
    intro n
    exact ⟨n + 1, canon_round n (hw n) (hw (n + 1))⟩

end Sz23_694_unofficial_208
