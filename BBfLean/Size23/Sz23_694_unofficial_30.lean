import BBfLean.FM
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

end Sz23_694_unofficial_30
