import BBfLean.FM
import BBfLean.Cryptid
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #159: [14/15, 1/6, 121/3, 63/2, 5/7, 2/11]

Vector representation:
```
 1 -1 -1  1  0
-1 -1  0  0  0
 0 -1  0  0  2
-1  2  0  1  0
 0  0  1 -1  0
 1  0  0  0 -1
```

This Fractran program may be a Cryptid. It most likely does NOT halt.

## Orbit structure

The orbit runs through a single canonical family `(0, 0, c, 0, e)` carrying an
exponentially growing "size" register `c` (register `3`) and a slowly-growing
"carry"/counter register `e` (register `5`). Every canonical state maps to the
next by a clean macro-step whose branch depends only on `c mod 3`:

* `c = 3m`   : `(0,0,3m,  0,e) ⊢⁺ (0,0,5m+1,0,e+3)`  (`c ↦ (5c+3)/3`, `e += 3`)
* `c = 3m+1` : `(0,0,3m+1,0,e) ⊢⁺ (0,0,5m+2,0,e-1)`  (`c ↦ (5c+1)/3`, `e -= 1`)
* `c = 3m+2` : `(0,0,3m+2,0,e) ⊢⁺ (0,0,5m+4,0,e+1)`  (`c ↦ (5c+2)/3`, `e += 1`)

So `c` is transformed by a "multiply-by-5/3" odometer and grows by a factor of
about `5/3` at every macro-step, while the carry `e` accumulates the increments
`+3 / -1 / +1` selected by `c mod 3`. The machine HALTS iff it ever reaches a
canonical state with `e = 0`, because then the kick-off rule `R6` (which needs
`e ≥ 1`) cannot fire and the orbit gets stuck at `(0,0,c,0,0)`.

## Why it is a Cryptid

Because `c` grows by a factor `5/3` at every step, `c → ∞` and the orbit almost
certainly never halts; the only halting route is for the carry `e` to hit `0` on a
`c ≡ 1 (mod 3)` step (the sole step that decreases `e`). Which residue class the
current `c` falls into is governed by the base-`3` digits produced by a `5/3`-map
orbit — number-theoretically as unpredictable as a Collatz orbit, with no
elementary invariant. Empirically the residues `c mod 3` equidistribute
(`≈ 0.332 / 0.332 / 0.336` over `10^5` macro-steps), so `e` has a positive average
drift of about `+1` per macro-step; simulating `2·10^5` macro-steps (during which
`c` grows past `40000` decimal digits) `e` climbs steadily to about `2·10^5` and
never drops below its initial minimum `2`. The program therefore most likely does
NOT halt, but a rigorous non-halting proof would require controlling the residue
distribution of a `5/3`-map orbit, which is intractable, so it is treated as a
Cryptid.

## What is proven (essentially complete high-level rules)

The macro-steps below are stated by `c mod 6` (a refinement of the `c mod 3` table
above, needed because the internal draining phase splits on the parity of `c`).
Together they cover EVERY canonical state (all residue classes of `c`), so they
simulate the machine canonical-to-canonical for arbitrarily long; the only thing
left unproven is that the carry `e` stays positive on `c ≡ 1 (mod 3)` steps forever.

* `bootstrap` : `c₀ ⊢* (0,0,1,0,4)`, the first canonical state (covered by `macro_c1`).
* `macro_c0 … macro_c5` : the canonical → next-canonical macro-steps for
  `c ≡ 0,1,2,3,4,5 (mod 6)` respectively — the complete transition table, each
  written so the carry is `e = f + 1 ≥ 1`.

The macro-steps are assembled from the reusable phase lemmas `grind` (the `R4,R1,R1`
super-round draining two units of `c` per round while building `a` and `d`),
`oddtail` (the `R4,R1,R2` finish that consumes the last unit of `c` when `c` is
odd), `bdrain` (the `R4,R2,R2` super-round draining three units of the carry `a`),
and `drain5` (the `R5` register-transfer draining `d` back into `c`).

Author: Claude Opus 4.8
Tokens used: 109053
-/

namespace Sz23_694_unofficial_159

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+1, b, c, d+1, e⟩
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d, e+2⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+2, c, d+1, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a+1, b, c, d, e⟩
  | _ => none

/-- Register-transfer drain (`R5` repeated): with `a = b = 0`, every unit of `d` is
moved into `c`. -/
theorem drain5 : ∀ d c f, (⟨0, 0, c, d, f⟩ : Q) [fm]⊢* ⟨0, 0, c+d, 0, f⟩ := by
  intro d; induction d with
  | zero => intro c f; rw [show c+0 = c from by ring]; finish
  | succ d ih =>
    intro c f
    step fm
    apply stepStar_trans (ih (c+1) f)
    rw [show (c+1)+d = c+(d+1) from by ring]; finish

/-- Size-drain super-round (`R4,R1,R1` repeated): with `b = 0`, every round removes
two units of `c`, adds one to `a` and three to `d`. -/
theorem grind : ∀ p a c d f, (⟨a+1, 0, c+2*p, d, f⟩ : Q) [fm]⊢* ⟨a+1+p, 0, c, d+3*p, f⟩ := by
  intro p; induction p with
  | zero =>
    intro a c d f
    rw [show c+2*0 = c from by ring, show a+1+0 = a+1 from by ring, show d+3*0 = d from by ring]
    finish
  | succ p ih =>
    intro a c d f
    rw [show c+2*(p+1) = (c+2*p)+1+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (a+1) c (d+3) f)
    rw [show a+1+1+p = a+1+(p+1) from by ring, show (d+3)+3*p = d+3*(p+1) from by ring]
    finish

/-- Odd-`c` finish (`R4,R1,R2`): consume the final unit of `c`, moving it to `d`. -/
theorem oddtail : ∀ a d f, (⟨a+1, 0, 1, d, f⟩ : Q) [fm]⊢* ⟨a, 0, 0, d+2, f⟩ := by
  intro a d f
  step fm; step fm; step fm; finish

/-- Carry-drain super-round (`R4,R2,R2` repeated): with `b = c = 0`, every three
units of `a` add one to `d`. -/
theorem bdrain : ∀ k a d f, (⟨a+3*k, 0, 0, d, f⟩ : Q) [fm]⊢* ⟨a, 0, 0, d+k, f⟩ := by
  intro k; induction k with
  | zero => intro a d f; rw [show a+3*0 = a from by ring, show d+0 = d from by ring]; finish
  | succ k ih =>
    intro a d f
    rw [show a+3*(k+1) = (a+3*k)+2+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih a (d+1) f)
    rw [show (d+1)+k = d+(k+1) from by ring]; finish

/-- Macro-step for `c ≡ 0 (mod 6)` (`c = 6j+6`): `e += 3`. -/
theorem macro_c0 : ∀ j f, (⟨0, 0, 6*j+6, 0, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 10*j+11, 0, f+4⟩ := by
  intro j f
  step fm
  rw [show 6*j+6 = 0+2*(3*j+3) from by ring]
  apply stepStar_trans (grind (3*j+3) 0 0 0 f)
  rw [show 0+1+(3*j+3) = 1+3*(j+1) from by ring, show 0+3*(3*j+3) = 9*j+9 from by ring]
  apply stepStar_trans (bdrain (j+1) 1 (9*j+9) f)
  step fm; step fm; step fm
  apply stepStar_trans (drain5 ((9*j+9)+(j+1)+1) 0 (f+4))
  rw [show 0+((9*j+9)+(j+1)+1) = 10*j+11 from by ring]; finish

/-- Macro-step for `c ≡ 1 (mod 6)` (`c = 6j+1`): `e -= 1`. -/
theorem macro_c1 : ∀ j f, (⟨0, 0, 6*j+1, 0, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 10*j+2, 0, f⟩ := by
  intro j f
  step fm
  rw [show 6*j+1 = 1+2*(3*j) from by ring]
  apply stepStar_trans (grind (3*j) 0 1 0 f)
  rw [show 0+1+3*j = 3*j+1 from by ring, show 0+3*(3*j) = 9*j from by ring]
  apply stepStar_trans (oddtail (3*j) (9*j) f)
  rw [show (3*j:ℕ) = 0+3*j from by ring]
  apply stepStar_trans (bdrain j 0 ((9*j)+2) f)
  apply stepStar_trans (drain5 ((9*j+2)+j) 0 f)
  rw [show 0+((9*j+2)+j) = 10*j+2 from by ring]; finish

/-- Macro-step for `c ≡ 2 (mod 6)` (`c = 6j+2`): `e += 1`. -/
theorem macro_c2 : ∀ j f, (⟨0, 0, 6*j+2, 0, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 10*j+4, 0, f+2⟩ := by
  intro j f
  step fm
  rw [show 6*j+2 = 0+2*(3*j+1) from by ring]
  apply stepStar_trans (grind (3*j+1) 0 0 0 f)
  rw [show 0+1+(3*j+1) = 2+3*j from by ring, show 0+3*(3*j+1) = 9*j+3 from by ring]
  apply stepStar_trans (bdrain j 2 (9*j+3) f)
  step fm; step fm; step fm
  apply stepStar_trans (drain5 ((9*j+3)+j+1) 0 (f+2))
  rw [show 0+((9*j+3)+j+1) = 10*j+4 from by ring]; finish

/-- Macro-step for `c ≡ 3 (mod 6)` (`c = 6j+3`): `e += 3`. -/
theorem macro_c3 : ∀ j f, (⟨0, 0, 6*j+3, 0, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 10*j+6, 0, f+4⟩ := by
  intro j f
  step fm
  rw [show 6*j+3 = 1+2*(3*j+1) from by ring]
  apply stepStar_trans (grind (3*j+1) 0 1 0 f)
  rw [show 0+1+(3*j+1) = (3*j+1)+1 from by ring, show 0+3*(3*j+1) = 9*j+3 from by ring]
  apply stepStar_trans (oddtail (3*j+1) (9*j+3) f)
  rw [show 3*j+1 = 1+3*j from by ring, show (9*j+3)+2 = 9*j+5 from by ring]
  apply stepStar_trans (bdrain j 1 (9*j+5) f)
  step fm; step fm; step fm
  apply stepStar_trans (drain5 ((9*j+5)+j+1) 0 (f+4))
  rw [show 0+((9*j+5)+j+1) = 10*j+6 from by ring]; finish

/-- Macro-step for `c ≡ 4 (mod 6)` (`c = 6j+4`): `e -= 1`. -/
theorem macro_c4 : ∀ j f, (⟨0, 0, 6*j+4, 0, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 10*j+7, 0, f⟩ := by
  intro j f
  step fm
  rw [show 6*j+4 = 0+2*(3*j+2) from by ring]
  apply stepStar_trans (grind (3*j+2) 0 0 0 f)
  rw [show 0+1+(3*j+2) = 0+3*(j+1) from by ring, show 0+3*(3*j+2) = 9*j+6 from by ring]
  apply stepStar_trans (bdrain (j+1) 0 (9*j+6) f)
  apply stepStar_trans (drain5 ((9*j+6)+(j+1)) 0 f)
  rw [show 0+((9*j+6)+(j+1)) = 10*j+7 from by ring]; finish

/-- Macro-step for `c ≡ 5 (mod 6)` (`c = 6j+5`): `e += 1`. -/
theorem macro_c5 : ∀ j f, (⟨0, 0, 6*j+5, 0, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 10*j+9, 0, f+2⟩ := by
  intro j f
  step fm
  rw [show 6*j+5 = 1+2*(3*j+2) from by ring]
  apply stepStar_trans (grind (3*j+2) 0 1 0 f)
  rw [show 0+1+(3*j+2) = (3*j+2)+1 from by ring, show 0+3*(3*j+2) = 9*j+6 from by ring]
  apply stepStar_trans (oddtail (3*j+2) (9*j+6) f)
  rw [show 3*j+2 = 2+3*j from by ring, show (9*j+6)+2 = 9*j+8 from by ring]
  apply stepStar_trans (bdrain j 2 (9*j+8) f)
  step fm; step fm; step fm
  apply stepStar_trans (drain5 ((9*j+8)+j+1) 0 (f+2))
  rw [show 0+((9*j+8)+j+1) = 10*j+9 from by ring]; finish

/-- Opening: `c₀` reaches the first canonical state `(0,0,1,0,4)`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 1, 0, 4⟩ : Q) := by
  execute fm 4

-- ============================================================
-- Connecting the FM to the `Hydra` Cryptid formulation
-- ============================================================

/-- Canonical size sequence `c` (kept as `ℤ` so it matches `hydra_iterate` on the nose):
`c ↦ 10·(c/6) + [1,2,4,6,7,9][c%6]`, starting at `c = 1`. -/
def dseq : ℕ → ℤ
  | 0 => 1
  | n + 1 => 10 * (dseq n / 6) + ([1, 2, 4, 6, 7, 9] : List ℤ).getD (dseq n % 6).toNat 0

/-- Canonical random walk `y = e - 1` (`e` the counter), starting at `y = 3` (`e = 4`). -/
def wseq : ℕ → ℤ
  | 0 => 3
  | n + 1 => wseq n + ([3, -1, 1, 3, -1, 1] : List ℤ).getD (dseq n % 6).toNat 0

theorem dseq_step (n : ℕ) :
    dseq (n + 1) = 10 * (dseq n / 6) + ([1, 2, 4, 6, 7, 9] : List ℤ).getD (dseq n % 6).toNat 0 := rfl

theorem wseq_step (n : ℕ) :
    wseq (n + 1) = wseq n + ([3, -1, 1, 3, -1, 1] : List ℤ).getD (dseq n % 6).toNat 0 := rfl

/-- The size stays `≥ 1`. -/
theorem dseq_pos : ∀ n, dseq n ≥ 1 := by
  intro n
  induction n with
  | zero => decide
  | succ n ih =>
    have hr : dseq n % 6 = 0 ∨ dseq n % 6 = 1 ∨ dseq n % 6 = 2 ∨ dseq n % 6 = 3
        ∨ dseq n % 6 = 4 ∨ dseq n % 6 = 5 := by omega
    rcases hr with h | h | h | h | h | h
    · rw [dseq_step, show (dseq n % 6).toNat = 0 from by simp [h],
          show ([1, 2, 4, 6, 7, 9] : List ℤ).getD 0 0 = 1 from rfl]; omega
    · rw [dseq_step, show (dseq n % 6).toNat = 1 from by simp [h],
          show ([1, 2, 4, 6, 7, 9] : List ℤ).getD 1 0 = 2 from rfl]; omega
    · rw [dseq_step, show (dseq n % 6).toNat = 2 from by simp [h],
          show ([1, 2, 4, 6, 7, 9] : List ℤ).getD 2 0 = 4 from rfl]; omega
    · rw [dseq_step, show (dseq n % 6).toNat = 3 from by simp [h],
          show ([1, 2, 4, 6, 7, 9] : List ℤ).getD 3 0 = 6 from rfl]; omega
    · rw [dseq_step, show (dseq n % 6).toNat = 4 from by simp [h],
          show ([1, 2, 4, 6, 7, 9] : List ℤ).getD 4 0 = 7 from rfl]; omega
    · rw [dseq_step, show (dseq n % 6).toNat = 5 from by simp [h],
          show ([1, 2, 4, 6, 7, 9] : List ℤ).getD 5 0 = 9 from rfl]; omega

/-- Iterating `hydra_iterate 10 6 [1,2,4,6,7,9] [3,-1,1,3,-1,1]` from `(1, 3)` produces
`(dseq n, wseq n)`. Because `dseq`/`wseq` are defined by exactly the same recurrence, this
is definitional. -/
theorem iterate_eq : ∀ n,
    (hydra_iterate 10 6 [1, 2, 4, 6, 7, 9] [3, -1, 1, 3, -1, 1])^[n] (1, 3) = (dseq n, wseq n) := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih]; rfl

/-- Canonical → next-canonical FM transition, keyed on `c mod 6`. The canonical state is
`(0, 0, dseq n, 0, e)` with counter `e = (wseq n).toNat + 1`. -/
theorem canon_round (n : ℕ) (h0 : wseq n ≥ 0) (h1 : wseq (n + 1) ≥ 0) :
    (⟨0, 0, (dseq n).toNat, 0, (wseq n).toNat + 1⟩ : Q) [fm]⊢⁺
    ⟨0, 0, (dseq (n + 1)).toNat, 0, (wseq (n + 1)).toNat + 1⟩ := by
  have hdp := dseq_pos n
  have hr : dseq n % 6 = 0 ∨ dseq n % 6 = 1 ∨ dseq n % 6 = 2 ∨ dseq n % 6 = 3
      ∨ dseq n % 6 = 4 ∨ dseq n % 6 = 5 := by omega
  rcases hr with h | h | h | h | h | h
  · -- residue 0: `macro_c0` is stated for size `6j+6`, so `j = C/6 - 1`
    have e0 : (⟨0, 0, (dseq n).toNat, 0, (wseq n).toNat + 1⟩ : Q)
        = ⟨0, 0, 6 * ((dseq n).toNat / 6 - 1) + 6, 0, (wseq n).toNat + 1⟩ := by
      simp only [Prod.mk.injEq, true_and, and_true]; omega
    have hd1 : (dseq (n + 1)).toNat = 10 * ((dseq n).toNat / 6 - 1) + 11 := by
      rw [dseq_step, show (dseq n % 6).toNat = 0 from by simp [h],
          show ([1, 2, 4, 6, 7, 9] : List ℤ).getD 0 0 = 1 from rfl]; omega
    have hw1 : (wseq (n + 1)).toNat + 1 = (wseq n).toNat + 4 := by
      rw [wseq_step, show (dseq n % 6).toNat = 0 from by simp [h],
          show ([3, -1, 1, 3, -1, 1] : List ℤ).getD 0 0 = 3 from rfl]; omega
    rw [e0, hd1, hw1]
    exact macro_c0 ((dseq n).toNat / 6 - 1) ((wseq n).toNat)
  · have e0 : (⟨0, 0, (dseq n).toNat, 0, (wseq n).toNat + 1⟩ : Q)
        = ⟨0, 0, 6 * ((dseq n).toNat / 6) + 1, 0, (wseq n).toNat + 1⟩ := by
      simp only [Prod.mk.injEq, true_and, and_true]; omega
    have hd1 : (dseq (n + 1)).toNat = 10 * ((dseq n).toNat / 6) + 2 := by
      rw [dseq_step, show (dseq n % 6).toNat = 1 from by simp [h],
          show ([1, 2, 4, 6, 7, 9] : List ℤ).getD 1 0 = 2 from rfl]; omega
    have hwv : wseq (n + 1) = wseq n - 1 := by
      rw [wseq_step, show (dseq n % 6).toNat = 1 from by simp [h],
          show ([3, -1, 1, 3, -1, 1] : List ℤ).getD 1 0 = -1 from rfl]; omega
    have hw1 : (wseq (n + 1)).toNat + 1 = (wseq n).toNat := by rw [hwv]; omega
    rw [e0, hd1, hw1]
    exact macro_c1 ((dseq n).toNat / 6) ((wseq n).toNat)
  · have e0 : (⟨0, 0, (dseq n).toNat, 0, (wseq n).toNat + 1⟩ : Q)
        = ⟨0, 0, 6 * ((dseq n).toNat / 6) + 2, 0, (wseq n).toNat + 1⟩ := by
      simp only [Prod.mk.injEq, true_and, and_true]; omega
    have hd1 : (dseq (n + 1)).toNat = 10 * ((dseq n).toNat / 6) + 4 := by
      rw [dseq_step, show (dseq n % 6).toNat = 2 from by simp [h],
          show ([1, 2, 4, 6, 7, 9] : List ℤ).getD 2 0 = 4 from rfl]; omega
    have hw1 : (wseq (n + 1)).toNat + 1 = (wseq n).toNat + 2 := by
      rw [wseq_step, show (dseq n % 6).toNat = 2 from by simp [h],
          show ([3, -1, 1, 3, -1, 1] : List ℤ).getD 2 0 = 1 from rfl]; omega
    rw [e0, hd1, hw1]
    exact macro_c2 ((dseq n).toNat / 6) ((wseq n).toNat)
  · have e0 : (⟨0, 0, (dseq n).toNat, 0, (wseq n).toNat + 1⟩ : Q)
        = ⟨0, 0, 6 * ((dseq n).toNat / 6) + 3, 0, (wseq n).toNat + 1⟩ := by
      simp only [Prod.mk.injEq, true_and, and_true]; omega
    have hd1 : (dseq (n + 1)).toNat = 10 * ((dseq n).toNat / 6) + 6 := by
      rw [dseq_step, show (dseq n % 6).toNat = 3 from by simp [h],
          show ([1, 2, 4, 6, 7, 9] : List ℤ).getD 3 0 = 6 from rfl]; omega
    have hw1 : (wseq (n + 1)).toNat + 1 = (wseq n).toNat + 4 := by
      rw [wseq_step, show (dseq n % 6).toNat = 3 from by simp [h],
          show ([3, -1, 1, 3, -1, 1] : List ℤ).getD 3 0 = 3 from rfl]; omega
    rw [e0, hd1, hw1]
    exact macro_c3 ((dseq n).toNat / 6) ((wseq n).toNat)
  · have e0 : (⟨0, 0, (dseq n).toNat, 0, (wseq n).toNat + 1⟩ : Q)
        = ⟨0, 0, 6 * ((dseq n).toNat / 6) + 4, 0, (wseq n).toNat + 1⟩ := by
      simp only [Prod.mk.injEq, true_and, and_true]; omega
    have hd1 : (dseq (n + 1)).toNat = 10 * ((dseq n).toNat / 6) + 7 := by
      rw [dseq_step, show (dseq n % 6).toNat = 4 from by simp [h],
          show ([1, 2, 4, 6, 7, 9] : List ℤ).getD 4 0 = 7 from rfl]; omega
    have hwv : wseq (n + 1) = wseq n - 1 := by
      rw [wseq_step, show (dseq n % 6).toNat = 4 from by simp [h],
          show ([3, -1, 1, 3, -1, 1] : List ℤ).getD 4 0 = -1 from rfl]; omega
    have hw1 : (wseq (n + 1)).toNat + 1 = (wseq n).toNat := by rw [hwv]; omega
    rw [e0, hd1, hw1]
    exact macro_c4 ((dseq n).toNat / 6) ((wseq n).toNat)
  · have e0 : (⟨0, 0, (dseq n).toNat, 0, (wseq n).toNat + 1⟩ : Q)
        = ⟨0, 0, 6 * ((dseq n).toNat / 6) + 5, 0, (wseq n).toNat + 1⟩ := by
      simp only [Prod.mk.injEq, true_and, and_true]; omega
    have hd1 : (dseq (n + 1)).toNat = 10 * ((dseq n).toNat / 6) + 9 := by
      rw [dseq_step, show (dseq n % 6).toNat = 5 from by simp [h],
          show ([1, 2, 4, 6, 7, 9] : List ℤ).getD 5 0 = 9 from rfl]; omega
    have hw1 : (wseq (n + 1)).toNat + 1 = (wseq n).toNat + 2 := by
      rw [wseq_step, show (dseq n % 6).toNat = 5 from by simp [h],
          show ([3, -1, 1, 3, -1, 1] : List ℤ).getD 5 0 = 1 from rfl]; omega
    rw [e0, hd1, hw1]
    exact macro_c5 ((dseq n).toNat / 6) ((wseq n).toNat)

/-- Reach the `n`-th canonical state, provided the walk stays `≥ 0`. -/
theorem reach_canon (n : ℕ) (hw : ∀ k, k ≤ n → wseq k ≥ 0) :
    (⟨0, 0, 1, 0, 4⟩ : Q) [fm]⊢* ⟨0, 0, (dseq n).toNat, 0, (wseq n).toNat + 1⟩ := by
  induction n with
  | zero => finish
  | succ n ih =>
    apply stepStar_trans (ih (fun k hk => hw k (by omega)))
    exact stepPlus_stepStar (canon_round n (hw n (by omega)) (hw (n + 1) (by omega)))

/-- The gcd-reduced iterate `hydra_iterate 5 3 [1,2,4] [3,-1,1]` is *the same function* on
`ℤ × ℤ` as the un-reduced `hydra_iterate 10 6 [1,2,4,6,7,9] [3,-1,1,3,-1,1]`: for every `x`,
`5·(x/3) + [1,2,4][x%3] = 10·(x/6) + [1,2,4,6,7,9][x%6]` and likewise for the walk offsets,
because `[..6..][r] = [..3..][r%3]` and `5·(x/3) = 10·(x/6) + 5·⌊(x%6)/3⌋`. -/
theorem hydra_funeq :
    hydra_iterate 5 3 [1, 2, 4] [3, -1, 1]
      = hydra_iterate 10 6 [1, 2, 4, 6, 7, 9] [3, -1, 1, 3, -1, 1] := by
  funext p
  obtain ⟨x, y⟩ := p
  simp only [hydra_iterate, Prod.mk.injEq]
  have hr : x % 6 = 0 ∨ x % 6 = 1 ∨ x % 6 = 2 ∨ x % 6 = 3 ∨ x % 6 = 4 ∨ x % 6 = 5 := by omega
  rcases hr with h | h | h | h | h | h
  · rw [show (x % 6).toNat = 0 from by omega, show (x % 3).toNat = 0 from by omega,
        show ([1, 2, 4] : List ℤ).getD 0 0 = 1 from rfl,
        show ([1, 2, 4, 6, 7, 9] : List ℤ).getD 0 0 = 1 from rfl,
        show ([3, -1, 1] : List ℤ).getD 0 0 = 3 from rfl,
        show ([3, -1, 1, 3, -1, 1] : List ℤ).getD 0 0 = 3 from rfl]
    exact ⟨by omega, by omega⟩
  · rw [show (x % 6).toNat = 1 from by omega, show (x % 3).toNat = 1 from by omega,
        show ([1, 2, 4] : List ℤ).getD 1 0 = 2 from rfl,
        show ([1, 2, 4, 6, 7, 9] : List ℤ).getD 1 0 = 2 from rfl,
        show ([3, -1, 1] : List ℤ).getD 1 0 = -1 from rfl,
        show ([3, -1, 1, 3, -1, 1] : List ℤ).getD 1 0 = -1 from rfl]
    exact ⟨by omega, by omega⟩
  · rw [show (x % 6).toNat = 2 from by omega, show (x % 3).toNat = 2 from by omega,
        show ([1, 2, 4] : List ℤ).getD 2 0 = 4 from rfl,
        show ([1, 2, 4, 6, 7, 9] : List ℤ).getD 2 0 = 4 from rfl,
        show ([3, -1, 1] : List ℤ).getD 2 0 = 1 from rfl,
        show ([3, -1, 1, 3, -1, 1] : List ℤ).getD 2 0 = 1 from rfl]
    exact ⟨by omega, by omega⟩
  · rw [show (x % 6).toNat = 3 from by omega, show (x % 3).toNat = 0 from by omega,
        show ([1, 2, 4] : List ℤ).getD 0 0 = 1 from rfl,
        show ([1, 2, 4, 6, 7, 9] : List ℤ).getD 3 0 = 6 from rfl,
        show ([3, -1, 1] : List ℤ).getD 0 0 = 3 from rfl,
        show ([3, -1, 1, 3, -1, 1] : List ℤ).getD 3 0 = 3 from rfl]
    exact ⟨by omega, by omega⟩
  · rw [show (x % 6).toNat = 4 from by omega, show (x % 3).toNat = 1 from by omega,
        show ([1, 2, 4] : List ℤ).getD 1 0 = 2 from rfl,
        show ([1, 2, 4, 6, 7, 9] : List ℤ).getD 4 0 = 7 from rfl,
        show ([3, -1, 1] : List ℤ).getD 1 0 = -1 from rfl,
        show ([3, -1, 1, 3, -1, 1] : List ℤ).getD 4 0 = -1 from rfl]
    exact ⟨by omega, by omega⟩
  · rw [show (x % 6).toNat = 5 from by omega, show (x % 3).toNat = 2 from by omega,
        show ([1, 2, 4] : List ℤ).getD 2 0 = 4 from rfl,
        show ([1, 2, 4, 6, 7, 9] : List ℤ).getD 5 0 = 9 from rfl,
        show ([3, -1, 1] : List ℤ).getD 2 0 = 1 from rfl,
        show ([3, -1, 1, 3, -1, 1] : List ℤ).getD 5 0 = 1 from rfl]
    exact ⟨by omega, by omega⟩

/-- **Main theorem.** `#159` is non-halting iff the exact (gcd-reduced) `Hydra` Cryptid
`Hydra 5 3 [1,2,4] [3,-1,1] (1,3)` holds. -/
theorem nonhalt_iff_hydra :
    ¬halts fm c₀ ↔ Hydra 5 3 [1, 2, 4] [3, -1, 1] (1, 3) := by
  have hydra_iff : Hydra 5 3 [1, 2, 4] [3, -1, 1] (1, 3) ↔ ∀ n, wseq n ≥ 0 := by
    unfold Hydra
    simp only [show ((5 : ℕ) : ℤ) = 5 from Nat.cast_ofNat,
      show ((3 : ℕ) : ℤ) = 3 from Nat.cast_ofNat, hydra_funeq]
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
    have hwm : wseq m
        = wseq (m - 1) + ([3, -1, 1, 3, -1, 1] : List ℤ).getD (dseq (m - 1) % 6).toNat 0 := by
      have hs := wseq_step (m - 1); rwa [hmeq] at hs
    have hdp := dseq_pos (m - 1)
    -- the first violation is a decrement step (`c ≡ 1` or `c ≡ 4`) from a state with `wseq = 0`
    have hr2 : (dseq (m - 1) % 6 = 1 ∧ wseq (m - 1) = 0)
        ∨ (dseq (m - 1) % 6 = 4 ∧ wseq (m - 1) = 0) := by
      have hr : dseq (m - 1) % 6 = 0 ∨ dseq (m - 1) % 6 = 1 ∨ dseq (m - 1) % 6 = 2
          ∨ dseq (m - 1) % 6 = 3 ∨ dseq (m - 1) % 6 = 4 ∨ dseq (m - 1) % 6 = 5 := by omega
      rcases hr with h | h | h | h | h | h
      · exfalso; rw [show (dseq (m-1) % 6).toNat = 0 from by simp [h],
          show ([3, -1, 1, 3, -1, 1] : List ℤ).getD 0 0 = 3 from rfl] at hwm; omega
      · left; rw [show (dseq (m-1) % 6).toNat = 1 from by simp [h],
          show ([3, -1, 1, 3, -1, 1] : List ℤ).getD 1 0 = -1 from rfl] at hwm
        exact ⟨h, by omega⟩
      · exfalso; rw [show (dseq (m-1) % 6).toNat = 2 from by simp [h],
          show ([3, -1, 1, 3, -1, 1] : List ℤ).getD 2 0 = 1 from rfl] at hwm; omega
      · exfalso; rw [show (dseq (m-1) % 6).toNat = 3 from by simp [h],
          show ([3, -1, 1, 3, -1, 1] : List ℤ).getD 3 0 = 3 from rfl] at hwm; omega
      · right; rw [show (dseq (m-1) % 6).toNat = 4 from by simp [h],
          show ([3, -1, 1, 3, -1, 1] : List ℤ).getD 4 0 = -1 from rfl] at hwm
        exact ⟨h, by omega⟩
      · exfalso; rw [show (dseq (m-1) % 6).toNat = 5 from by simp [h],
          show ([3, -1, 1, 3, -1, 1] : List ℤ).getD 5 0 = 1 from rfl] at hwm; omega
    have hwm1z : wseq (m - 1) = 0 := by rcases hr2 with ⟨_, hz⟩ | ⟨_, hz⟩ <;> exact hz
    -- reach the canonical state at `m-1`, which is `(0,0, (dseq (m-1)).toNat, 0, 1)`
    have hreach := reach_canon (m - 1) (fun k hk => hball k (by omega))
    rw [show (wseq (m - 1)).toNat + 1 = 1 from by rw [hwm1z]; rfl] at hreach
    -- one more decrement macro reaches counter 0, giving the dead state `(0,0, (dseq m).toNat, 0, 0)`
    rcases hr2 with ⟨hpar, _⟩ | ⟨hpar, _⟩
    · have hDeq : (dseq (m - 1)).toNat = 6 * ((dseq (m - 1)).toNat / 6) + 1 := by omega
      have hDm : (dseq m).toNat = 10 * ((dseq (m - 1)).toNat / 6) + 2 := by
        have hs := dseq_step (m - 1); rw [hmeq] at hs
        rw [hs, show (dseq (m-1) % 6).toNat = 1 from by simp [hpar],
            show ([1, 2, 4, 6, 7, 9] : List ℤ).getD 1 0 = 2 from rfl]; omega
      have hmac := macro_c1 ((dseq (m - 1)).toNat / 6) 0
      rw [Nat.zero_add, ← hDeq, ← hDm] at hmac
      have hchain : c₀ [fm]⊢* (⟨0, 0, (dseq m).toNat, 0, 0⟩ : Q) :=
        stepStar_trans bootstrap
          (stepStar_trans hreach (stepPlus_stepStar hmac))
      exact hnh (stepStar_halts hchain
        (halted_halts (show halted fm (⟨0, 0, (dseq m).toNat, 0, 0⟩ : Q) from rfl)))
    · have hDeq : (dseq (m - 1)).toNat = 6 * ((dseq (m - 1)).toNat / 6) + 4 := by omega
      have hDm : (dseq m).toNat = 10 * ((dseq (m - 1)).toNat / 6) + 7 := by
        have hs := dseq_step (m - 1); rw [hmeq] at hs
        rw [hs, show (dseq (m-1) % 6).toNat = 4 from by simp [hpar],
            show ([1, 2, 4, 6, 7, 9] : List ℤ).getD 4 0 = 7 from rfl]; omega
      have hmac := macro_c4 ((dseq (m - 1)).toNat / 6) 0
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

end Sz23_694_unofficial_159
