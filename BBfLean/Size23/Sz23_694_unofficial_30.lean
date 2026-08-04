import BBfLean.FM
import BBfLean.Cryptid
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #30: [1/15, 81/77, 49/3, 10/49, 33/2]

Vector representation:
```
 0 -1 -1  0  0
 0  4  0 -1 -1
 0 -1  0  2  0
 1  0  1 -2  0
-1  1  0  0  1
```

This Fractran program may be a Cryptid.

## Orbit structure

The orbit runs through the canonical family `(a, 0, 0, D, 0)`, where `D` is a
large, exponentially growing "size" register and `a` is a small carry counter.
Every canonical state maps to the next one by a clean macro-step whose behaviour
depends only on the parity of `D` (each macro multiplies `D` by roughly `7/2`):

* `D = 2m` (even) : `(a+1, 0,0, 2m, 0)   ⊢⁺ (a, 0,0, 7m+9, 0)`   (`a -= 1`)
* `D = 9`         : `(a, 0,0, 9, 0)       ⊢⁺ (a+3, 0,0, 2, 0)`     (`a += 3`)
* `D = 2m+13`     : `(a, 0,0, 2m+13, 0)   ⊢⁺ (a+3, 0,0, 7m+16, 0)` (`a += 3`)

So `D` is transformed by a "multiply-by-7/2 base-2 odometer": both branches grow
`D`, while `a` receives `-1` on every even step and `+3` on every odd step,
selected by the current low bit of `D`. The machine HALTS iff it ever reaches a
state `(0, 0, 0, D_even, 0)` — i.e. iff the carry `a` ever hits `0` while `D` is
even.

## Why it is a Cryptid

Whether `a` can drop to `0` on an even step is governed by the low-bit sequence
of an exponentially growing orbit, a Collatz-like statement with no elementary
invariant. Empirically the parities of `D` equidistribute, so `a` has average
drift `+1` per macro-step and grows without bound: simulating `2·10⁴` macro-steps
(during which `D` grows past `36000` bits) `a` climbs steadily past `20000` and,
after the two initial transient visits to `a = 0` (both with `D` odd, hence
safe), never once returns to `0`. The program therefore almost certainly does
NOT halt, but a rigorous non-halting proof would require controlling the low-bit
distribution of the orbit, which is intractable, so it is treated as a Cryptid.

## What is proven (essentially complete high-level rules)

The macro lemmas below cover EVERY canonical state the orbit ever reaches (all
even `D`, the single small odd value `D = 9`, and every larger odd `D`), so they
simulate the machine canonical-to-canonical for arbitrarily long; the only thing
left unproven is the global invariant that the carry `a` stays positive on even
steps forever.

* `macro_even` : the even-`D` macro-step (also the bootstrap, `c₀ = (1,0,0,0,0)`
  is `macro_even` at `m = 0`).
* `macro9` / `macro_odd` : the odd-`D` macro-steps for `D = 9` and `D ≥ 13`.

The macro-steps are assembled from the reusable phase lemmas `up` (the `R4`
up-phase), `cdrain` (the `R5,R1` register transfer), `eng` (the `R3,R2,R2` growth
round), `bdrain` (the `R3` drain) and `phase3` (the `b`/`d`/`e` engine).

Author: Claude Opus 4.8
Tokens used: 175566
-/

namespace Sz23_694_unofficial_30

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b, c, d+1, e+1⟩ => some ⟨a, b+4, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d+2, e⟩
  | ⟨a, b, c, d+2, e⟩ => some ⟨a+1, b, c+1, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d, e+1⟩
  | _ => none

/-- Up-phase (`R4` repeated): with `b = e = 0`, every two units of `d` are moved,
one into `a` and one into `c`. -/
theorem up : ∀ k a c d, (⟨a, 0, c, d + 2*k, 0⟩ : Q) [fm]⊢* ⟨a+k, 0, c+k, d, 0⟩ := by
  intro k; induction k with
  | zero => intro a c d; rw [show d+2*0 = d from by ring, show a+0 = a from by ring,
      show c+0 = c from by ring]; finish
  | succ k ih =>
    intro a c d
    rw [show d+2*(k+1) = (d+2*k)+2 from by ring]
    step fm
    apply stepStar_trans (ih (a+1) (c+1) d)
    rw [show a+1+k = a+(k+1) from by ring, show c+1+k = c+(k+1) from by ring]; finish

/-- Register transfer (`R5`, `R1` alternating): with `d = 0`, register `c` is
moved into `e` while `a` decreases. -/
theorem cdrain : ∀ k a c e, (⟨a+k, 0, c+k, 0, e⟩ : Q) [fm]⊢* ⟨a, 0, c, 0, e+k⟩ := by
  intro k; induction k with
  | zero => intro a c e; rw [show a+0 = a from by ring, show c+0 = c from by ring,
      show e+0 = e from by ring]; finish
  | succ k ih =>
    intro a c e
    rw [show a+(k+1) = (a+k)+1 from by ring, show c+(k+1) = (c+k)+1 from by ring]
    step fm; step fm
    apply stepStar_trans (ih a c (e+1))
    rw [show e+1+k = e+(k+1) from by ring]; finish

/-- Growth round (`R3`, `R2`, `R2`): with `c = d = 0`, every two units of `e` are
consumed, adding `7` to `b`. -/
theorem eng : ∀ k A B e, (⟨A, B+1, 0, 0, e + 2*k⟩ : Q) [fm]⊢* ⟨A, B+1+7*k, 0, 0, e⟩ := by
  intro k; induction k with
  | zero => intro A B e; rw [show e+2*0 = e from by ring, show B+1+7*0 = B+1 from by ring]; finish
  | succ k ih =>
    intro A B e
    rw [show e+2*(k+1) = (e+2*k)+1+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih A (B+7) e)
    rw [show B+7+1+7*k = B+1+7*(k+1) from by ring]; finish

/-- Drain (`R3` repeated): with `c = e = 0`, all of register `b` is moved into
`d` (doubled). -/
theorem bdrain : ∀ B A d, (⟨A, B, 0, d, 0⟩ : Q) [fm]⊢* ⟨A, 0, 0, d + 2*B, 0⟩ := by
  intro B; induction B with
  | zero => intro A d; rw [show d+2*0 = d from by ring]; finish
  | succ B ih =>
    intro A d
    step fm
    apply stepStar_trans (ih A (d+2))
    rw [show d+2+2*B = d+2*(B+1) from by ring]; finish

/-- The `b`/`d`/`e` engine: from `(A, 1, 0, 0, e₀)` the machine reaches the
canonical state `(A, 0, 0, 7·e₀+2, 0)`. -/
theorem phase3 : ∀ e₀ A, (⟨A, 1, 0, 0, e₀⟩ : Q) [fm]⊢* ⟨A, 0, 0, 7*e₀+2, 0⟩ := by
  have stepR2 : ∀ (A n : ℕ), (⟨A, n, 0, 2, 1⟩ : Q) [fm]⊢ ⟨A, n+4, 0, 1, 0⟩ := by
    intro A n; cases n <;> rfl
  intro e₀ A
  rcases Nat.even_or_odd e₀ with ⟨k, hk⟩ | ⟨k, hk⟩
  · -- e₀ = k+k
    subst hk
    have h1 := eng k A 0 0
    simp only [Nat.zero_add] at h1
    rw [show k+k = 2*k from by ring]
    apply stepStar_trans h1
    have h2 := bdrain (1+7*k) A 0
    rw [show (0:ℕ)+2*(1+7*k) = 7*(2*k)+2 from by ring] at h2
    exact h2
  · -- e₀ = 2k+1
    subst hk
    have h1 := eng k A 0 1
    simp only [Nat.zero_add] at h1
    rw [show 2*k+1 = 1+2*k from by ring]
    apply stepStar_trans h1
    -- at (A, 1+7*k, 0, 0, 1)
    rw [show (1:ℕ)+7*k = 7*k+1 from by ring]
    step fm
    -- at (A, 7*k, 0, 2, 1)
    apply stepStar_trans (step_stepStar (stepR2 A (7*k)))
    have h2 := bdrain (7*k+4) A 1
    rw [show (1:ℕ)+2*(7*k+4) = 7*(1+2*k)+2 from by ring] at h2
    exact h2

/-- Even macro-step: `(a+1, 0,0, 2m, 0) ⊢⁺ (a, 0,0, 7m+9, 0)`. Taking `m = 0`
this is also the bootstrap `c₀ = (1,0,0,0,0) ⊢⁺ (0,0,0,9,0)`. -/
theorem macro_even : ∀ m a, (⟨a+1, 0, 0, 2*m, 0⟩ : Q) [fm]⊢⁺ ⟨a, 0, 0, 7*m+9, 0⟩ := by
  intro m a
  have hup := up m (a+1) 0 0
  have hcd := cdrain m (a+1) 0 0
  simp only [Nat.zero_add] at hup hcd
  apply stepStar_stepPlus_stepPlus (stepStar_trans hup hcd)
  -- now at (a+1, 0, 0, 0, m); do R5 then phase3
  apply step_stepStar_stepPlus (c₂ := ⟨a, 1, 0, 0, m+1⟩) (by rfl)
  have h3 := phase3 (m+1) a
  rw [show 7*(m+1)+2 = 7*m+9 from by ring] at h3
  exact h3

/-- Odd macro-step for `D = 9`: `(a, 0,0, 9, 0) ⊢⁺ (a+3, 0,0, 2, 0)`. -/
theorem macro9 : ∀ a, (⟨a, 0, 0, 9, 0⟩ : Q) [fm]⊢⁺ ⟨a+3, 0, 0, 2, 0⟩ := by
  intro a
  have hup := up 4 a 0 1
  simp only [Nat.zero_add] at hup
  rw [show (1:ℕ)+2*4 = 9 from by ring] at hup
  apply stepStar_stepPlus_stepPlus hup
  -- at (a+4, 0, 4, 1, 0)
  rw [show a+4 = (a+3)+1 from by ring]
  step fm; step fm; step fm; step fm; step fm; step fm; step fm
  finish

/-- Odd macro-step for `D = 2m+13 ≥ 13`: `(a, 0,0, 2m+13, 0) ⊢⁺ (a+3, 0,0, 7m+16, 0)`. -/
theorem macro_odd : ∀ m a, (⟨a, 0, 0, 2*m+13, 0⟩ : Q) [fm]⊢⁺ ⟨a+3, 0, 0, 7*m+16, 0⟩ := by
  intro m a
  have hup := up (m+6) a 0 1
  simp only [Nat.zero_add] at hup
  rw [show (1:ℕ)+2*(m+6) = 2*m+13 from by ring] at hup
  apply stepStar_stepPlus_stepPlus hup
  -- at (a+(m+6), 0, m+6, 1, 0)
  rw [show a+(m+6) = (a+m+5)+1 from by ring, show m+6 = (m+5)+1 from by ring]
  step fm; step fm; step fm; step fm; step fm; step fm; step fm
  -- at (a+m+5, 0, m+1, 0, 0)
  have hcd := cdrain (m+1) (a+4) 0 0
  simp only [Nat.zero_add] at hcd
  rw [show (a+4)+(m+1) = a+m+5 from by ring] at hcd
  apply stepStar_trans hcd
  -- at (a+4, 0, 0, 0, m+1); R5 then phase3
  rw [show a+4 = (a+3)+1 from by ring]
  apply stepStar_trans (c₂ := ⟨a+3, 1, 0, 0, (m+1)+1⟩) (step_stepStar (by rfl))
  have h3 := phase3 ((m+1)+1) (a+3)
  rw [show 7*((m+1)+1)+2 = 7*m+16 from by ring] at h3
  exact h3

-- ============================================================
-- Connecting the FM to the `Hydra` Cryptid formulation
-- ============================================================

/-- Canonical size sequence `d`: `d ↦ 7·(d/2) + (-1 if even, 8 if odd)`, starting at `d = 1`. -/
def dseq : ℕ → ℤ
  | 0 => 1
  | n + 1 => 7 * (dseq n / 2) + ([-1, 8] : List ℤ).getD (dseq n % 2).toNat 0

/-- Canonical random walk (the carry `a` minus one); starts at `y = 2` (`a = 3`).
The machine halts exactly when the carry hits `0`, i.e. when this walk drops below `0`. -/
def wseq : ℕ → ℤ
  | 0 => 2
  | n + 1 => wseq n + ([3, -1] : List ℤ).getD (dseq n % 2).toNat 0

theorem dseq_step (n : ℕ) :
    dseq (n + 1) = 7 * (dseq n / 2) + ([-1, 8] : List ℤ).getD (dseq n % 2).toNat 0 := rfl

theorem wseq_step (n : ℕ) :
    wseq (n + 1) = wseq n + ([3, -1] : List ℤ).getD (dseq n % 2).toNat 0 := rfl

/-- The size stays `≥ 1`. -/
theorem dseq_pos : ∀ n, dseq n ≥ 1 := by
  intro n
  induction n with
  | zero => decide
  | succ n ih =>
    have hr : dseq n % 2 = 0 ∨ dseq n % 2 = 1 := by omega
    rcases hr with h | h
    · rw [dseq_step, show (dseq n % 2).toNat = 0 from by simp [h],
          show ([-1, 8] : List ℤ).getD 0 0 = -1 from rfl]; omega
    · rw [dseq_step, show (dseq n % 2).toNat = 1 from by simp [h],
          show ([-1, 8] : List ℤ).getD 1 0 = 8 from rfl]; omega

/-- Iterating `hydra_iterate 7 2 [-1,8] [3,-1]` from `(1, 2)` produces `(dseq n, wseq n)`. -/
theorem iterate_eq : ∀ n,
    (hydra_iterate 7 2 [-1, 8] [3, -1])^[n] (1, 2) = (dseq n, wseq n) := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih]; rfl

-- ============================================================
-- E-snapshot round lemmas: E-form `(a+1, 0,0,0, D)` → E-form
-- ============================================================

/-- Odd-size E→E round: `(A+1, 0,0,0, 2K+1) ⊢⁺ (A, 0,0,0, 7K+8)` (carry `-= 1`). -/
theorem round_odd30 : ∀ A K,
    (⟨A + 1, 0, 0, 0, 2*K + 1⟩ : Q) [fm]⊢⁺ ⟨A, 0, 0, 0, 7*K + 8⟩ := by
  intro A K
  -- R5: (A+1,0,0,0,2K+1) → (A,1,0,0,2K+2)
  apply step_stepStar_stepPlus (c₂ := ⟨A, 1, 0, 0, 2*K + 2⟩) (by rfl)
  -- phase3: (A,1,0,0,2K+2) ⊢* (A,0,0, 7*(2K+2)+2, 0)
  have h3 := phase3 (2*K + 2) A
  rw [show 7*(2*K + 2) + 2 = 2*(7*K + 8) from by ring] at h3
  apply stepStar_trans h3
  -- up: (A,0,0, 2*(7K+8), 0) ⊢* (A+(7K+8), 0, (7K+8), 0, 0)
  have hup := up (7*K + 8) A 0 0
  simp only [Nat.zero_add] at hup
  apply stepStar_trans hup
  -- cdrain: (A+(7K+8), 0, (7K+8), 0, 0) ⊢* (A, 0,0,0, 7K+8)
  have hcd := cdrain (7*K + 8) A 0 0
  simp only [Nat.zero_add] at hcd
  exact hcd

/-- Odd-`D` cleanup, the internal part of `macro_odd` before its final R5+phase3:
`(a, 0,0, 2m+13, 0) ⊢* (a+4, 0,0,0, m+1)`. -/
theorem odd_D_to_E : ∀ m a, (⟨a, 0, 0, 2*m + 13, 0⟩ : Q) [fm]⊢* ⟨a + 4, 0, 0, 0, m + 1⟩ := by
  intro m a
  have hup := up (m + 6) a 0 1
  simp only [Nat.zero_add] at hup
  rw [show (1:ℕ) + 2*(m + 6) = 2*m + 13 from by ring] at hup
  apply stepStar_trans hup
  -- at (a+(m+6), 0, m+6, 1, 0)
  rw [show a + (m + 6) = (a + m + 5) + 1 from by ring, show m + 6 = (m + 5) + 1 from by ring]
  step fm; step fm; step fm; step fm; step fm; step fm; step fm
  -- at (a+m+5, 0, m+1, 0, 0)
  have hcd := cdrain (m + 1) (a + 4) 0 0
  simp only [Nat.zero_add] at hcd
  rw [show (a + 4) + (m + 1) = a + m + 5 from by ring] at hcd
  apply stepStar_trans hcd
  -- at (a+4, 0, 0, 0, m+1)
  finish

/-- Even-size E→E round: `(A+1, 0,0,0, 2K+2) ⊢⁺ (A+4, 0,0,0, 7K+6)` (carry `+= 3`). -/
theorem round_even30 : ∀ A K,
    (⟨A + 1, 0, 0, 0, 2*K + 2⟩ : Q) [fm]⊢⁺ ⟨A + 4, 0, 0, 0, 7*K + 6⟩ := by
  intro A K
  -- R5: (A+1,0,0,0,2K+2) → (A,1,0,0,2K+3)
  apply step_stepStar_stepPlus (c₂ := ⟨A, 1, 0, 0, 2*K + 3⟩) (by rfl)
  -- phase3: (A,1,0,0,2K+3) ⊢* (A,0,0, 7*(2K+3)+2, 0)
  have h3 := phase3 (2*K + 3) A
  rw [show 7*(2*K + 3) + 2 = 2*(7*K + 5) + 13 from by ring] at h3
  apply stepStar_trans h3
  -- odd_D_to_E: (A,0,0, 2*(7K+5)+13, 0) ⊢* (A+4, 0,0,0, (7K+5)+1)
  have he := odd_D_to_E (7*K + 5) A
  rw [show (7*K + 5) + 1 = 7*K + 6 from by ring] at he
  exact he

-- ============================================================
-- FM reduction
-- ============================================================

/-- Opening: `c₀` reaches the first canonical E-snapshot `(3,0,0,0,1)`. -/
theorem bootstrap30 : c₀ [fm]⊢* (⟨3, 0, 0, 0, 1⟩ : Q) := by
  execute fm 21

/-- Canonical → next-canonical FM transition, keyed on the parity of the size `dseq n`.
The canonical E-snapshot is `(y+1, 0,0,0, D)` with carry-walk `y = wseq n` and size
`D = (dseq n).toNat`. -/
theorem canon_round (n : ℕ) (h0 : wseq n ≥ 0) (h1 : wseq (n + 1) ≥ 0) :
    (⟨(wseq n).toNat + 1, 0, 0, 0, (dseq n).toNat⟩ : Q) [fm]⊢⁺
    ⟨(wseq (n + 1)).toNat + 1, 0, 0, 0, (dseq (n + 1)).toNat⟩ := by
  have hdp := dseq_pos n
  by_cases h : dseq n % 2 = 0
  · -- even size: carry += 3
    have hw1 : (wseq (n + 1)).toNat = (wseq n).toNat + 3 := by
      rw [wseq_step, show (dseq n % 2).toNat = 0 from by simp [h],
          show ([3, -1] : List ℤ).getD 0 0 = 3 from rfl]; omega
    have hd1 : (dseq (n + 1)).toNat = 7 * ((dseq n).toNat / 2 - 1) + 6 := by
      rw [dseq_step, show (dseq n % 2).toNat = 0 from by simp [h],
          show ([-1, 8] : List ℤ).getD 0 0 = -1 from rfl]; omega
    have e0 : (⟨(wseq n).toNat + 1, 0, 0, 0, (dseq n).toNat⟩ : Q)
        = ⟨(wseq n).toNat + 1, 0, 0, 0, 2 * ((dseq n).toNat / 2 - 1) + 2⟩ := by
      simp only [Prod.mk.injEq, true_and]; omega
    have e1 : (⟨(wseq n).toNat + 4, 0, 0, 0, 7 * ((dseq n).toNat / 2 - 1) + 6⟩ : Q)
        = ⟨(wseq (n + 1)).toNat + 1, 0, 0, 0, (dseq (n + 1)).toNat⟩ := by
      simp only [Prod.mk.injEq, true_and]; omega
    rw [e0, ← e1]
    exact round_even30 ((wseq n).toNat) ((dseq n).toNat / 2 - 1)
  · -- odd size: carry -= 1
    have h1' : dseq n % 2 = 1 := by omega
    have hwv : wseq (n + 1) = wseq n - 1 := by
      rw [wseq_step, show (dseq n % 2).toNat = 1 from by simp [h1'],
          show ([3, -1] : List ℤ).getD 1 0 = -1 from rfl]; omega
    have hw1 : (wseq (n + 1)).toNat + 1 = (wseq n).toNat := by rw [hwv]; omega
    have hd1 : (dseq (n + 1)).toNat = 7 * ((dseq n).toNat / 2) + 8 := by
      rw [dseq_step, show (dseq n % 2).toNat = 1 from by simp [h1'],
          show ([-1, 8] : List ℤ).getD 1 0 = 8 from rfl]; omega
    have e0 : (⟨(wseq n).toNat + 1, 0, 0, 0, (dseq n).toNat⟩ : Q)
        = ⟨(wseq n).toNat + 1, 0, 0, 0, 2 * ((dseq n).toNat / 2) + 1⟩ := by
      simp only [Prod.mk.injEq, true_and]; omega
    have e1 : (⟨(wseq n).toNat, 0, 0, 0, 7 * ((dseq n).toNat / 2) + 8⟩ : Q)
        = ⟨(wseq (n + 1)).toNat + 1, 0, 0, 0, (dseq (n + 1)).toNat⟩ := by
      simp only [Prod.mk.injEq, true_and]; omega
    rw [e0, ← e1]
    exact round_odd30 ((wseq n).toNat) ((dseq n).toNat / 2)

/-- Reach the `n`-th canonical state from the first, provided the walk stays `≥ 0`. -/
theorem reach_canon (n : ℕ) (hw : ∀ k, k ≤ n → wseq k ≥ 0) :
    (⟨3, 0, 0, 0, 1⟩ : Q) [fm]⊢* ⟨(wseq n).toNat + 1, 0, 0, 0, (dseq n).toNat⟩ := by
  induction n with
  | zero => finish
  | succ n ih =>
    apply stepStar_trans (ih (fun k hk => hw k (by omega)))
    exact stepPlus_stepStar (canon_round n (hw n (by omega)) (hw (n + 1) (by omega)))

/-- **Main theorem.** `#30` is non-halting iff the exact `Hydra` Cryptid
`Hydra 7 2 [-1,8] [3,-1] (1,2)` holds — the `×7/2` odometer whose carry-walk
(`Δ = [+3, −1]` on even/odd size) never reaches `0`. -/
theorem nonhalt_iff_hydra : ¬halts fm c₀ ↔ Hydra 7 2 [-1, 8] [3, -1] (1, 2) := by
  have hydra_iff : Hydra 7 2 [-1, 8] [3, -1] (1, 2) ↔ ∀ n, wseq n ≥ 0 := by
    unfold Hydra
    simp only [show ((7 : ℕ) : ℤ) = 7 from Nat.cast_ofNat,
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
    have hdp := dseq_pos (m - 1)
    -- the first violation is the odd-size step from a state with `wseq = 0` (carry `1 → 0`)
    have hwm : wseq m = wseq (m - 1) + ([3, -1] : List ℤ).getD (dseq (m - 1) % 2).toNat 0 := by
      have hs := wseq_step (m - 1); rwa [hmeq] at hs
    have hodd : dseq (m - 1) % 2 = 1 ∧ wseq (m - 1) = 0 := by
      have hr : dseq (m - 1) % 2 = 0 ∨ dseq (m - 1) % 2 = 1 := by omega
      rcases hr with h | h
      · exfalso; rw [show (dseq (m - 1) % 2).toNat = 0 from by simp [h],
          show ([3, -1] : List ℤ).getD 0 0 = 3 from rfl] at hwm; omega
      · rw [show (dseq (m - 1) % 2).toNat = 1 from by simp [h],
          show ([3, -1] : List ℤ).getD 1 0 = -1 from rfl] at hwm
        exact ⟨h, by omega⟩
    obtain ⟨hpar, hwm1z⟩ := hodd
    -- reach the canonical state at `m-1`, which is `(1, 0,0,0, (dseq (m-1)).toNat)`
    have hreach := reach_canon (m - 1) (fun k hk => hball k (by omega))
    -- one more odd round lands on the dead state `(0, 0,0,0, (dseq m).toNat)`
    have hd : (dseq (m - 1)).toNat = 2 * ((dseq (m - 1)).toNat / 2) + 1 := by omega
    have hdm : (dseq m).toNat = 7 * ((dseq (m - 1)).toNat / 2) + 8 := by
      have hs := dseq_step (m - 1); rw [hmeq] at hs
      rw [hs, show (dseq (m - 1) % 2).toNat = 1 from by simp [hpar],
          show ([-1, 8] : List ℤ).getD 1 0 = 8 from rfl]; omega
    have hmac := round_odd30 0 ((dseq (m - 1)).toNat / 2)
    have hlhs : (⟨0 + 1, 0, 0, 0, 2 * ((dseq (m - 1)).toNat / 2) + 1⟩ : Q)
        = ⟨(wseq (m - 1)).toNat + 1, 0, 0, 0, (dseq (m - 1)).toNat⟩ := by
      simp only [Prod.mk.injEq, true_and]; omega
    have hrhs : (⟨0, 0, 0, 0, 7 * ((dseq (m - 1)).toNat / 2) + 8⟩ : Q)
        = ⟨0, 0, 0, 0, (dseq m).toNat⟩ := by
      simp only [Prod.mk.injEq, true_and]; omega
    rw [hlhs, hrhs] at hmac
    have hchain : c₀ [fm]⊢* (⟨0, 0, 0, 0, (dseq m).toNat⟩ : Q) :=
      stepStar_trans bootstrap30 (stepStar_trans hreach (stepPlus_stepStar hmac))
    exact hnh (stepStar_halts hchain
      (halted_halts (show halted fm (⟨0, 0, 0, 0, (dseq m).toNat⟩ : Q) from rfl)))
  · -- Backward: if the walk never goes negative, the machine never halts.
    intro hw
    apply stepStar_not_halts_not_halts bootstrap30
    apply progress_nonhalt_simple (fm := fm) (A := ℕ)
      (fun n => (⟨(wseq n).toNat + 1, 0, 0, 0, (dseq n).toNat⟩ : Q)) 0
    intro n
    exact ⟨n + 1, canon_round n (hw n) (hw (n + 1))⟩

end Sz23_694_unofficial_30
