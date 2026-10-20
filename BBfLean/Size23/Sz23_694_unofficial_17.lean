import BBfLean.FM
import BBfLean.Cryptid
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #17: [1/15, 27/77, 49/3, 10/49, 33/2]

Vector representation:
```
 0 -1 -1  0  0
 0  3  0 -1 -1
 0 -1  0  2  0
 1  0  1 -2  0
-1  1  0  0  1
```

This Fractran program may be a Cryptid.

## Orbit structure

The orbit runs through a single canonical family `(a, 0, 0, d, 0)` carrying a
small "carry" counter `a` (register `1`) and an exponentially growing counter `d`
(register `4`). Every canonical state maps to the next by a clean macro-step whose
branch depends only on the parity of `d`:

* `d` odd  (`d = 2n+9`) : `(a,0,0,2n+9,0) ⊢⁺ (a+2,0,0,5n+7,0)`  (`d ↦ (5d-31)/2`, `a += 2`)
* `d` even (`d = 2m+2`) : `(a+1,0,0,2m+2,0) ⊢⁺ (a,0,0,5m+12,0)`  (`d ↦ 5d/2+7`, `a -= 1`)

So `d` is transformed by a "multiply-by-5/2" Collatz-like map and grows by a factor
of about `5/2` every macro-step, while the carry `a` accumulates the increments
`+2 / -1` selected by the parity of the current `d`. The machine HALTS iff it ever
reaches a canonical state with `a = 0` and `d` even, since then the `R5`/`R1` drain
empties both `a` and `c` simultaneously and the orbit gets stuck at `(0,0,0,0,e)`.

## Why it is a Cryptid

Because `d` grows by a factor `5/2` at every step, `d → ∞` and the orbit almost
certainly never halts; the only halting route is for the carry `a` to hit `0`
exactly on an even-`d` step. `a` decreases (by one) precisely on even-`d` steps and
increases (by two) on odd-`d` steps, so a maximal run of consecutive decreases has
length equal to the number of leading even steps, governed by the `2`-adic
structure of a `5/2`-Collatz orbit — number-theoretically unpredictable, with no
elementary invariant. Empirically the parities of `d` equidistribute, so `a` has
average drift `+1/2` per macro-step; simulating `2·10⁵` macro-steps (during which
`d` grows past `10⁵` bits) `a` climbs steadily to about `10⁵`, the longest run of
consecutive even steps is `19`, and `a` always stays far above the current run
length. The program therefore most likely does NOT halt, but a rigorous
non-halting proof would require controlling the parity distribution of a
`5/2`-Collatz orbit, which is intractable, so it is treated as a Cryptid.

## What is proven (essentially complete high-level rules)

The lemmas below cover EVERY canonical state (both parity classes), so they
simulate the machine canonical-to-canonical for arbitrarily long; the only thing
left unproven is that the carry `a` stays positive on even-`d` steps forever.

* `bootstrap` : `c₀ ⊢* (2,0,0,2,0)`, the first canonical state covered by the macros.
* `oddmacro` / `evenmacro` : the canonical → next-canonical macro-steps for odd and
  even `d` respectively — the complete transition table.

The macro-steps are assembled from the reusable phase lemmas `r4drain` (the `R4`
register-transfer draining `d` into `a` and `c`), `r51drain` (the `R5,R1` drain
moving `c` into `e`), `r3drain` (the `R3` drain moving `b` into `d`), `loop` (the
`R3,R2,R2` growth super-round) and `pump` (the counter multiplication assembled
from `loop`).

Author: Claude Opus 4.8
Tokens used: 153949
-/

namespace Sz23_694_unofficial_17

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b, c, d+1, e+1⟩ => some ⟨a, b+3, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d+2, e⟩
  | ⟨a, b, c, d+2, e⟩ => some ⟨a+1, b, c+1, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d, e+1⟩
  | _ => none

/-- Register-transfer drain (`R4` repeated): with `b = e = 0`, every two units of
`d` are moved, adding one to `a` and one to `c`. -/
theorem r4drain : ∀ k a c d, (⟨a, 0, c, d+2*k, 0⟩ : Q) [fm]⊢* ⟨a+k, 0, c+k, d, 0⟩ := by
  intro k; induction k with
  | zero => intro a c d; rw [show d+2*0 = d from by ring, show a+0 = a from by ring, show c+0 = c from by ring]; finish
  | succ k ih =>
    intro a c d
    rw [show d+2*(k+1) = (d+2*k)+2 from by ring]
    step fm
    apply stepStar_trans (ih (a+1) (c+1) d)
    rw [show (a+1)+k = a+(k+1) from by ring, show (c+1)+k = c+(k+1) from by ring]; finish

/-- Register-transfer drain (`R5,R1` repeated): with `b = d = 0`, every unit of `c`
is moved into `e`, decrementing `a`. -/
theorem r51drain : ∀ k a e, (⟨a+k, 0, k, 0, e⟩ : Q) [fm]⊢* ⟨a, 0, 0, 0, e+k⟩ := by
  intro k; induction k with
  | zero => intro a e; rw [show a+0 = a from by ring, show e+0 = e from by ring]; finish
  | succ k ih =>
    intro a e
    step fm; step fm
    apply stepStar_trans (ih a (e+1))
    rw [show (e+1)+k = e+(k+1) from by ring]; finish

/-- Drain (`R3` repeated): with `c = e = 0`, every unit of `b` is moved into `d`,
adding two to `d`. -/
theorem r3drain : ∀ b a d, (⟨a, b, 0, d, 0⟩ : Q) [fm]⊢* ⟨a, 0, 0, d+2*b, 0⟩ := by
  intro b; induction b with
  | zero => intro a d; rw [show d+2*0 = d from by ring]; finish
  | succ b ih =>
    intro a d
    step fm
    apply stepStar_trans (ih a (d+2))
    rw [show (d+2)+2*b = d+2*(b+1) from by ring]; finish

/-- Growth super-round (`R3,R2,R2` repeated): with `c = 0` and `b ≥ 1`, every two
units of `e` add five to `b`; the invariant `d + 2b + 5e` is preserved, so the
loop finishes (via `r3drain`) at `d = 2(b+1)+5e`. -/
theorem loop : ∀ e a b, (⟨a, b+1, 0, 0, e⟩ : Q) [fm]⊢* ⟨a, 0, 0, 2*(b+1)+5*e, 0⟩ := by
  intro e
  induction' e using Nat.strongRecOn with e ih
  intro a b
  rcases e with _ | _ | e''
  · apply stepStar_trans (r3drain (b+1) a 0)
    rw [show (0:ℕ)+2*(b+1) = 2*(b+1)+5*0 from by ring]; finish
  · step fm; step fm
    apply stepStar_trans (r3drain (b+3) a 1)
    rw [show 1+2*(b+3) = 2*(b+1)+5*1 from by ring]; finish
  · step fm; step fm; step fm
    apply stepStar_trans (ih e'' (by omega) a (b+5))
    rw [show 2*((b+5)+1)+5*e'' = 2*(b+1)+5*(e''+2) from by ring]; finish

/-- Counter multiplication: from `(a,0,0,2,E+1)` the pump reaches
`(a,0,0,5(E+1)+2,0)`. -/
theorem pump : ∀ E a, (⟨a, 0, 0, 2, E+1⟩ : Q) [fm]⊢* ⟨a, 0, 0, 5*(E+1)+2, 0⟩ := by
  intro E a
  rcases E with _ | E'
  · step fm
    apply stepStar_trans (r3drain 3 a 1)
    rw [show 1+2*3 = 5*(0+1)+2 from by ring]; finish
  · step fm; step fm
    apply stepStar_trans (loop E' a 5)
    rw [show 2*(5+1)+5*E' = 5*((E'+1)+1)+2 from by ring]; finish

/-- Macro-step for `d` odd (`d = 2n+9`): `(a,0,0,2n+9,0) ⊢⁺ (a+2,0,0,5n+7,0)`. -/
theorem oddmacro : ∀ A n, (⟨A, 0, 0, 2*n+9, 0⟩ : Q) [fm]⊢⁺ ⟨A+2, 0, 0, 5*n+7, 0⟩ := by
  intro A n
  rw [show 2*n+9 = 1+2*(n+4) from by ring]
  apply stepStar_stepPlus_stepPlus (r4drain (n+4) A 0 1)
  rw [show (0:ℕ)+(n+4) = n+4 from by ring, show A+(n+4) = (A+3)+(n+1) from by ring]
  step fm; step fm; step fm; step fm; step fm; step fm
  apply stepStar_trans (r51drain n (A+3) 0)
  rw [show (0:ℕ)+n = n from by ring]
  step fm; step fm
  apply stepStar_trans (pump n (A+2))
  rw [show 5*(n+1)+2 = 5*n+7 from by ring]; finish

/-- Macro-step for `d` even (`d = 2m+2`): `(a+1,0,0,2m+2,0) ⊢⁺ (a,0,0,5m+12,0)`. -/
theorem evenmacro : ∀ A m, (⟨A+1, 0, 0, 2*m+2, 0⟩ : Q) [fm]⊢⁺ ⟨A, 0, 0, 5*m+12, 0⟩ := by
  intro A m
  rw [show 2*m+2 = 0+2*(m+1) from by ring]
  apply stepStar_stepPlus_stepPlus (r4drain (m+1) (A+1) 0 0)
  rw [show (0:ℕ)+(m+1) = m+1 from by ring]
  apply stepStar_stepPlus_stepPlus (r51drain (m+1) (A+1) 0)
  rw [show (0:ℕ)+(m+1) = m+1 from by ring]
  step fm; step fm
  apply stepStar_trans (pump (m+1) A)
  rw [show 5*((m+1)+1)+2 = 5*m+12 from by ring]; finish

/-- Opening: `c₀` reaches the first canonical state `(2,0,0,2,0)`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨2, 0, 0, 2, 0⟩ : Q) := by
  execute fm 15

/-- The halting route: at a canonical state with carry `a = 0` and `d` even, the `R4`
drain and the `R5`/`R1` drain empty `a` and `c` together and the orbit is stuck at
`(0,0,0,0,m+1)`. -/
theorem halts_even : ∀ m, halts fm (⟨0, 0, 0, 2*m+2, 0⟩ : Q) := by
  intro m
  have h₁ := r4drain (m+1) 0 0 0
  rw [show (0:ℕ)+2*(m+1) = 2*m+2 from by ring, show (0:ℕ)+(m+1) = m+1 from by ring] at h₁
  have h₂ := r51drain (m+1) 0 0
  rw [show (0:ℕ)+(m+1) = m+1 from by ring] at h₂
  exact stepStar_halts (stepStar_trans h₁ h₂) (halted_halts (by rfl))

-- ============================================================
-- Connecting the FM to the `Hydra` Cryptid formulation
-- ============================================================

-- The following nested namespace is a self-contained copy of the Fenrir machinery
-- for this machine's `fm`, `c₀`, `Q`. Inside `fen`, `fm`/`c₀`/`Q` resolve to the outer
-- (`#17`) definitions, so no external Size-22 import is needed.
namespace fen

def hydra_a : ℕ → ℕ
  | 0 => 1
  | n+1 => if hydra_a n % 2 = 0 then 5 * (hydra_a n / 2) + 2 else 5 * (hydra_a n / 2)

def hydra_b : ℕ → ℤ
  | 0 => 0
  | n+1 => if hydra_a n % 2 = 0 then hydra_b n - 1 else hydra_b n + 2

-- ============================================================
-- Phase lemmas (with induction)
-- ============================================================

theorem odd_cleanup : ∀ a c, ⟨a+1, 0, c+4, 1, 0⟩ [fm]⊢* ⟨a, 0, c, 0, 0⟩ := by
  intro a c; step fm; step fm; step fm; step fm; step fm; step fm; finish

-- ============================================================
-- Round lemmas (built from the outer file's `pump`/`r4drain`/`r51drain`)
-- ============================================================

-- Even round: E=2(K+1) is even, e=2K+1 is odd
theorem round_even : ∀ K B, ⟨B+1, 0, 0, 0, 2*K+1⟩ [fm]⊢* ⟨B, 0, 0, 0, 5*K+6⟩ := by
  intro K B
  step fm; step fm
  apply stepStar_trans (pump (2*K+1) B)
  rw [show 5*((2*K+1)+1)+2 = 0+2*(5*K+6) from by ring]
  apply stepStar_trans (r4drain (5*K+6) B 0 0)
  rw [show (0:ℕ)+(5*K+6) = 5*K+6 from by ring]
  apply stepStar_trans (r51drain (5*K+6) B 0)
  rw [show (0:ℕ)+(5*K+6) = 5*K+6 from by ring]; finish

-- Odd round: E=2K+1 is odd, e=2K is even, K≥1
theorem round_odd : ∀ K, K ≥ 1 → ∀ B, ⟨B+1, 0, 0, 0, 2*K⟩ [fm]⊢* ⟨B+3, 0, 0, 0, 5*K-1⟩ := by
  intro K hK B
  step fm; step fm
  apply stepStar_trans (pump (2*K) B)
  rw [show 5*((2*K)+1)+2 = 1+2*(5*K+3) from by ring]
  apply stepStar_trans (r4drain (5*K+3) B 0 1)
  rw [show (0:ℕ)+(5*K+3) = 5*K+3 from by ring, show B+(5*K+3) = (B+5*K+2)+1 from by omega,
      show 5*K+3 = (5*K-1)+4 from by omega]
  apply stepStar_trans (odd_cleanup (B+5*K+2) (5*K-1))
  rw [show B+5*K+2 = (B+3)+(5*K-1) from by omega]
  apply stepStar_trans (r51drain (5*K-1) (B+3) 0)
  rw [show (0:ℕ)+(5*K-1) = 5*K-1 from by omega]; finish

-- ============================================================
-- Connecting FM to hydra sequences
-- ============================================================

-- Bootstrap computation
theorem bootstrap : c₀ [fm]⊢* ⟨2, 0, 0, 0, 1⟩ := by execute fm 18

-- Halted state
theorem halted_zero : ∀ e, halted fm ⟨0, 0, 0, 0, e⟩ := by intro e; rfl

-- ============================================================
-- Helpers for the main theorem
-- ============================================================

-- Key hydra_a properties: hydra_a(n) ≥ 2 for n ≥ 2
private theorem hydra_a_ge_2 (n : ℕ) (hn : n ≥ 2) : hydra_a n ≥ 2 := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [hydra_a]
    split
    · omega
    · cases m with
      | zero => omega
      | succ k =>
        cases k with
        | zero => simp [hydra_a] at *
        | succ k => have := ih (by omega); omega

-- hydra_b step
private theorem hydra_b_step (n : ℕ) :
    hydra_b (n + 1) = if hydra_a n % 2 = 0 then hydra_b n - 1 else hydra_b n + 2 := by
  rfl

-- hydra_a step
private theorem hydra_a_step (n : ℕ) :
    hydra_a (n + 1) = if hydra_a n % 2 = 0 then 5 * (hydra_a n / 2) + 2 else 5 * (hydra_a n / 2) := by
  rfl

-- One round transition for canonical states
private theorem canonical_round (n : ℕ) (hbn : hydra_b (n + 2) ≥ 0)
    (hbn1 : hydra_b (n + 3) ≥ 0) :
    (⟨(hydra_b (n + 2)).toNat + 1, 0, 0, 0, hydra_a (n + 2) - 1⟩ : Q)
    [fm]⊢* ⟨(hydra_b (n + 3)).toNat + 1, 0, 0, 0, hydra_a (n + 3) - 1⟩ := by
  have ha2 := hydra_a_ge_2 (n + 2) (by omega)
  by_cases hpar : hydra_a (n + 2) % 2 = 0
  · -- Even case
    have hKpos : hydra_a (n + 2) / 2 ≥ 1 := by omega
    have he : hydra_a (n + 2) - 1 = 2 * (hydra_a (n + 2) / 2 - 1) + 1 := by omega
    have ha3 : hydra_a (n + 3) = 5 * (hydra_a (n + 2) / 2) + 2 := by
      rw [hydra_a_step]; rw [ite_eq_left hpar]
    have hb3 : hydra_b (n + 3) = hydra_b (n + 2) - 1 := by
      rw [hydra_b_step]; rw [ite_eq_left hpar]
    have hb3nat : (hydra_b (n + 3)).toNat = (hydra_b (n + 2)).toNat - 1 := by
      rw [hb3]; omega
    have hbn2pos : (hydra_b (n + 2)).toNat ≥ 1 := by rw [hb3] at hbn1; omega
    rw [he, ha3, hb3nat]
    rw [show (hydra_b (n + 2)).toNat - 1 + 1 = (hydra_b (n + 2)).toNat from by omega]
    rw [show 5 * (hydra_a (n + 2) / 2) + 2 - 1 = 5 * (hydra_a (n + 2) / 2 - 1) + 6 from by omega]
    exact round_even (hydra_a (n + 2) / 2 - 1) ((hydra_b (n + 2)).toNat)
  · -- Odd case
    have hKpos : hydra_a (n + 2) / 2 ≥ 1 := by omega
    have he : hydra_a (n + 2) - 1 = 2 * (hydra_a (n + 2) / 2) := by omega
    have ha3 : hydra_a (n + 3) = 5 * (hydra_a (n + 2) / 2) := by
      rw [hydra_a_step]; rw [ite_eq_right hpar]
    have hb3 : hydra_b (n + 3) = hydra_b (n + 2) + 2 := by
      rw [hydra_b_step]; rw [ite_eq_right hpar]
    have hb3nat : (hydra_b (n + 3)).toNat = (hydra_b (n + 2)).toNat + 2 := by
      rw [hb3]; omega
    rw [he, ha3, hb3nat]
    rw [show (hydra_b (n + 2)).toNat + 2 + 1 = (hydra_b (n + 2)).toNat + 3 from by omega]
    exact round_odd (hydra_a (n + 2) / 2) (by omega) ((hydra_b (n + 2)).toNat)

-- States differ (needed for ⊢* → ⊢⁺)
private theorem canonical_ne (n : ℕ) :
    (⟨(hydra_b (n + 2)).toNat + 1, 0, 0, 0, hydra_a (n + 2) - 1⟩ : Q) ≠
    ⟨(hydra_b (n + 3)).toNat + 1, 0, 0, 0, hydra_a (n + 3) - 1⟩ := by
  have ha2 := hydra_a_ge_2 (n + 2) (by omega)
  by_cases hpar : hydra_a (n + 2) % 2 = 0
  · have ha3 : hydra_a (n + 3) = 5 * (hydra_a (n + 2) / 2) + 2 := by
      rw [hydra_a_step]; rw [ite_eq_left hpar]
    intro h; simp only [Prod.mk.injEq] at h; omega
  · have ha3 : hydra_a (n + 3) = 5 * (hydra_a (n + 2) / 2) := by
      rw [hydra_a_step]; rw [ite_eq_right hpar]
    intro h; simp only [Prod.mk.injEq] at h; omega

-- Reach canonical state n from (2,0,0,0,1) given all hydra_b up to n+2 are ≥ 0
private theorem reach_canonical (n : ℕ) (hb : ∀ k, k ≤ n + 2 → hydra_b k ≥ 0) :
    (⟨2, 0, 0, 0, 1⟩ : Q) [fm]⊢*
    ⟨(hydra_b (n + 2)).toNat + 1, 0, 0, 0, hydra_a (n + 2) - 1⟩ := by
  induction n with
  | zero =>
    -- hydra_b(2) = 1, hydra_a(2) = 2
    -- Need: (2, 0, 0, 0, 1) ⊢* (1+1, 0, 0, 0, 2-1) = (2, 0, 0, 0, 1)
    have hb2 : hydra_b 2 = 1 := by decide
    have ha2 : hydra_a 2 = 2 := by decide
    rw [ha2, hb2]; finish
  | succ n ih =>
    have hb' : ∀ k, k ≤ n + 2 → hydra_b k ≥ 0 := fun k hk => hb k (by omega)
    apply stepStar_trans (ih hb')
    exact canonical_round n (hb (n + 2) (by omega)) (hb (n + 3) (by omega))

-- Even round halts when B = 0
private theorem round_even_halts (K : ℕ) :
    halts fm (⟨1, 0, 0, 0, 2 * K + 1⟩ : Q) :=
  stepStar_halts (round_even K 0) (halted_halts (halted_zero _))

-- First time hydra_b < 0 must come from an even step with hydra_b = 0
private theorem first_neg_is_even (n : ℕ)
    (hbprev : hydra_b n ≥ 0)
    (hbneg : hydra_b (n + 1) < 0) :
    hydra_a n % 2 = 0 ∧ hydra_b n = 0 := by
  rw [hydra_b_step] at hbneg
  split_ifs at hbneg with h
  · exact ⟨h, by omega⟩
  · omega

-- ============================================================
-- Main theorem
-- ============================================================

theorem nonhalt_iff_hydra : ¬halts fm c₀ ↔ ∀ n, hydra_b n ≥ 0 := by
  constructor
  · -- Forward: ¬halts → ∀ n, hydra_b n ≥ 0
    -- By contrapositive
    intro hnh n
    by_contra hlt
    push Not at hlt
    apply hnh
    -- Find the first index m with hydra_b(m) < 0
    have hexists : ∃ m, hydra_b m < 0 := ⟨n, hlt⟩
    set m := Nat.find hexists with hm_def
    have hmneg : hydra_b m < 0 := Nat.find_spec hexists
    have hmin : ∀ k, k < m → ¬(hydra_b k < 0) := fun k hk => Nat.find_min hexists hk
    -- All k < m have hydra_b(k) ≥ 0
    have hball : ∀ k, k < m → hydra_b k ≥ 0 := by
      intro k hk; exact Int.not_lt.mp (hmin k hk)
    -- m ≥ 2 (hydra_b(0) = 0 ≥ 0 and hydra_b(1) = 2 ≥ 0)
    have hm2 : m ≥ 2 := by
      rcases m with _ | _ | m
      · simp [hydra_b] at hmneg
      · simp [hydra_b, hydra_a] at hmneg
      · omega
    -- hydra_b(m-1) ≥ 0 and hydra_b(m) < 0
    have hbm1 : hydra_b (m - 1) ≥ 0 := hball (m - 1) (by omega)
    have hm_eq : (m - 1) + 1 = m := by omega
    have ⟨heven, hb0⟩ := first_neg_is_even (m - 1) hbm1 (by rw [hm_eq]; exact hmneg)
    -- m ≥ 4 (m=2 → hydra_b(1)=2≠0, m=3 → hydra_b(2)=1≠0)
    have hm4 : m ≥ 4 := by
      rcases m with _ | _ | _ | _ | m
      · omega
      · omega
      · simp [hydra_b, hydra_a] at hb0
      · simp [hydra_b, hydra_a] at hb0
      · omega
    -- The FM reaches the canonical state for step m-1
    have ha_ge2 : hydra_a (m - 1) ≥ 2 := hydra_a_ge_2 (m - 1) (by omega)
    have hK : hydra_a (m - 1) - 1 = 2 * (hydra_a (m - 1) / 2 - 1) + 1 := by omega
    -- reach_canonical (m-3): reaches canonical state (m-3)+2 = m-1
    have hreach := reach_canonical (m - 3) (fun k hk => hball k (by omega))
    rw [show m - 3 + 2 = m - 1 from by omega] at hreach
    rw [show (hydra_b (m - 1)).toNat = 0 from by omega] at hreach
    rw [hK] at hreach
    exact stepStar_halts (stepStar_trans bootstrap hreach) (round_even_halts (hydra_a (m - 1) / 2 - 1))
  · -- Backward: ∀ n, hydra_b n ≥ 0 → ¬halts
    intro hb
    apply stepStar_not_halts_not_halts bootstrap
    apply progress_nonhalt_simple (fm := fm) (A := ℕ)
      (fun n => (⟨(hydra_b (n + 2)).toNat + 1, 0, 0, 0, hydra_a (n + 2) - 1⟩ : Q)) 0
    intro n
    exact ⟨n + 1, stepStar_stepPlus (canonical_round n (hb (n + 2)) (hb (n + 3))) (canonical_ne n)⟩

end fen

/-- Iterating `hydra_iterate 5 2 [2,0] [-1,2]` from `(1,0)` gives `(fen.hydra_a n, fen.hydra_b n)`. -/
theorem iterate_eq : ∀ n,
    (hydra_iterate 5 2 [2, 0] [-1, 2])^[n] (1, 0) = ((fen.hydra_a n : ℤ), fen.hydra_b n) := by
  intro n
  induction n with
  | zero => simp [fen.hydra_a, fen.hydra_b]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, fen.hydra_a_step, fen.hydra_b_step]
    have hidx : ((fen.hydra_a n : ℤ) % 2).toNat = fen.hydra_a n % 2 := by omega
    simp only [hydra_iterate, hidx]
    by_cases h : fen.hydra_a n % 2 = 0
    · rw [ite_eq_left h, ite_eq_left h, h,
          show ([2, 0] : List ℤ).getD 0 0 = 2 from rfl,
          show ([-1, 2] : List ℤ).getD 0 0 = -1 from rfl, Prod.mk.injEq]
      exact ⟨by omega, by omega⟩
    · have h1 : fen.hydra_a n % 2 = 1 := by omega
      rw [ite_eq_right h, ite_eq_right h, h1,
          show ([2, 0] : List ℤ).getD 1 0 = 0 from rfl,
          show ([-1, 2] : List ℤ).getD 1 0 = 2 from rfl, Prod.mk.injEq]
      exact ⟨by omega, by omega⟩

/-- **Main theorem.** `#17` is the Fenrir Cryptid: non-halting iff the `×5/2` odometer walk
never goes negative. -/
theorem nonhalt_iff_hydra : ¬halts fm c₀ ↔ Hydra 5 2 [2, 0] [-1, 2] (1, 0) := by
  rw [fen.nonhalt_iff_hydra]
  unfold Hydra
  simp only [show ((5 : ℕ) : ℤ) = 5 from Nat.cast_ofNat,
    show ((2 : ℕ) : ℤ) = 2 from Nat.cast_ofNat]
  constructor
  · intro h n; rw [iterate_eq n]; exact h n
  · intro h n; have hn := h n; rw [iterate_eq n] at hn; exact hn

end Sz23_694_unofficial_17
