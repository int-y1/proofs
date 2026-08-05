import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #163: [14/15, 1/66, 63/2, 11/3, 5/7, 3/11]

Vector representation:
```
 1 -1 -1  1  0
-1 -1  0  0 -1
-1  2  0  1  0
 0 -1  0  0  1
 0  0  1 -1  0
 0  1  0  0 -1
```

This Fractran program is **proven non-halting** (`nonhalt`, below) — formerly a suspected
Cryptid.

## Orbit structure

The orbit runs through a single canonical family `(0, 0, 0, d, e)` carrying an
exponentially growing "size" register `d` (register `4`) and a "carry"/counter
register `e` (register `5`). Every canonical macro-step first moves `d` into
register `3` (`R5` chain), then processes it in two internal phases: a base-`2`
"size" drain (rules `R1`,`R3`) that turns `d` into `≈ 3d/2` while building a small
register `a`, followed by a base-`3` "carry" drain (rules `R2`,`R3`,`R4`) that
either spends the carry `e` (when `e` is large) or, when `e` runs out, refills the
size register via `R3` and pumps a fresh large carry back through `R4`.

Concretely the induced map `(d, e) ↦ (d', e')` grows `d` by a factor of about
`1.8` per macro-step and moves `e` by an amount selected by `d mod 6` together with
the sign of `e − d/3` (two "regimes"). The machine HALTS iff it ever reaches a
canonical state with `e' = 0` (then the size register drains to `(0,0,c,0,0)` where
no rule fires); the halting inputs are exactly `d = 3e − 4` with `d ≡ 2 (mod 3)`.

## Why it looked hard — and what actually closes it

There is a genuine invariant `e ≡ d + 1 (mod 3)`, but it does NOT exclude halting (the
halting residue `(d,e) ≡ (2,0) (mod 3)` is reachable), and the same holds at every finer
modulus — there is no modular obstruction. That made the halt line `d = 3e − 4` look like a
Collatz-like question about the base-`2`/base-`3` digit distribution.

It is not. The two regimes **strictly alternate** (`R`, the reset `macro_r2_*`; `L`, the
large-carry `macro_r1_*`), the reset is a single affine map, and the counter/size ratio
`ρ = e/d` is *repelled* from the halt ratio `1/3` towards `≈ (9 − 2√19)/5 ≈ 0.056`. Since the
halt line sits at high `ρ`, a one-sided linear bound fences the orbit off from it — the
attracting-wedge idea that settled the `R1…R6` race groups. See the `## Non-halting proof`
section below for the two-phase invariant that formalises this.

## What is proven

The `nonhalt` theorem below is a **complete** machine-checked non-halting proof (axioms
`[propext, Classical.choice, Quot.sound]`). It is built from the complete macro table, which
covers EVERY canonical state `(0,0,0,d,e)` with `d ≥ 1`, `e ≥ 1` (all six residues `d mod 6`,
both regimes):

* `bootstrap` : `c₀ ⊢* (0,0,0,3,1)`, reaching the canonical family.
* `macro_r1_0 … macro_r1_5` : the "large-carry" regime macros for `d ≡ 0..5 (mod 6)`,
  each written so the carry is `e = ε + 1 ≥ 1` and lands on `e' ≥ 1`.
* `macro_r2_e_fe`, `macro_r2_e_fo`, `macro_r2_o_fe`, `macro_r2_o_fo` : the
  "small-carry"/reset regime macros (even/odd `d`, even/odd carry), where the carry
  runs out and is refilled to a large value.

* `stepA` / `stepB` : one reset (`Qr → Ql`) resp. one large-carry (`Ql → Qr`) step of the
  forward-invariant wedge; `nonhalt` : the final non-halting theorem.

The macros are assembled from the reusable phase lemmas `drain5` (the `R5` register
transfer), `grind`/`cde`/`cdo` (the base-`2` size drain), `round`/`edrain_even`/
`edrain_odd` (the base-`3` carry drain), `r3run` (the reset `R3` run) and `r4drain`
(the final `R4` carry refill), plus the short `entry`/`exit`/`trans` finishers.

Author: Claude Opus 4.8 (macro table), Claude Opus 4.8 (`stepA`/`stepB`/`nonhalt` wedge proof)
-/

namespace Sz23_694_unofficial_163

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+1, b, c, d+1, e⟩
  | ⟨a+1, b+1, c, d, e+1⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+2, c, d+1, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b+1, c, d, e⟩
  | _ => none

/-- Register transfer (`R5` repeated): with `a = b = 0`, every unit of register `4`
is moved into register `3`. -/
theorem drain5 : ∀ d c f, (⟨0, 0, c, d, f⟩ : Q) [fm]⊢* ⟨0, 0, c+d, 0, f⟩ := by
  intro d; induction d with
  | zero => intro c f; rw [show c+0 = c from by ring]; finish
  | succ d ih =>
    intro c f
    step fm
    apply stepStar_trans (ih (c+1) f)
    rw [show (c+1)+d = c+(d+1) from by ring]; finish

/-- Size-drain super-round (`R3,R1,R1`): with `b = 0`, every round removes two units
of `c`, adds one to `a` and three to register `4`. -/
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
    rw [show a+1+1+p = a+1+(p+1) from by ring, show (d+3)+3*p = d+3*(p+1) from by ring]; finish

/-- Even size-drain: `(0,1,2t+2,0,f) ⊢* (t+1,1,0,3t+3,f)`. -/
theorem cde : ∀ t f, (⟨0, 1, 2*t+2, 0, f⟩ : Q) [fm]⊢* ⟨t+1, 1, 0, 3*t+3, f⟩ := by
  intro t f
  rw [show 2*t+2 = (2*t+1)+1 from by ring]
  step fm
  rw [show 2*t+1 = 1+2*t from by ring]
  apply stepStar_trans (grind t 0 1 1 f)
  rw [show (0:ℕ)+1+t = t+1 from by ring, show (1:ℕ)+3*t = 3*t+1 from by ring]
  step fm; step fm
  rw [show 3*t+1+1+1 = 3*t+3 from by ring]; finish

/-- Odd size-drain: `(0,1,2t+1,0,f) ⊢* (t+1,0,0,3t+1,f)`. -/
theorem cdo : ∀ t f, (⟨0, 1, 2*t+1, 0, f⟩ : Q) [fm]⊢* ⟨t+1, 0, 0, 3*t+1, f⟩ := by
  intro t f
  rw [show 2*t+1 = (2*t)+1 from by ring]
  step fm
  rw [show 2*t = 0+2*t from by ring]
  apply stepStar_trans (grind t 0 0 1 f)
  rw [show (0:ℕ)+1+t = t+1 from by ring, show (1:ℕ)+3*t = 3*t+1 from by ring]; finish

/-- Carry-drain super-round (`R2,R2,R3`): with `b = 2`, every round removes three
units of `a` and two of the carry `e`, adding one to register `4`. -/
theorem round : ∀ k a D e, (⟨a+3*k, 2, 0, D, e+2*k⟩ : Q) [fm]⊢* ⟨a, 2, 0, D+k, e⟩ := by
  intro k; induction k with
  | zero =>
    intro a D e
    rw [show a+3*0 = a from by ring, show D+0 = D from by ring, show e+2*0 = e from by ring]
    finish
  | succ k ih =>
    intro a D e
    rw [show a+3*(k+1) = (a+3*k)+2+1 from by ring, show e+2*(k+1) = (e+2*k)+1+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih a (D+1) e)
    rw [show (D+1)+k = D+(k+1) from by ring]; finish

/-- Reset `R3` run: with `e = 0`, every unit of `a` fires `R3`, pumping `b` by two
and register `4` by one. -/
theorem r3run : ∀ a b D, (⟨a, b, 0, D, 0⟩ : Q) [fm]⊢* ⟨0, b+2*a, 0, D+a, 0⟩ := by
  intro a; induction a with
  | zero => intro b D; rw [show b+2*0 = b from by ring, show D+0 = D from by ring]; finish
  | succ a ih =>
    intro b D
    step fm
    apply stepStar_trans (ih (b+2) (D+1))
    rw [show (b+2)+2*a = b+2*(a+1) from by ring, show (D+1)+a = D+(a+1) from by ring]; finish

/-- Carry refill (`R4` repeated): with `a = 0`, every unit of `b` is moved into the
carry `e`. -/
theorem r4drain : ∀ b D e, (⟨0, b, 0, D, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, D, e+b⟩ := by
  intro b; induction b with
  | zero => intro D e; rw [show e+0 = e from by ring]; finish
  | succ b ih =>
    intro D e
    step fm
    apply stepStar_trans (ih D (e+1))
    rw [show (e+1)+b = e+(b+1) from by ring]; finish

/-- Even carry-drain to `0` (`R2,R3,R2` rounds, keeping `b = 1`). -/
theorem edrain_even : ∀ s a D, (⟨a+3*s, 1, 0, D, 2*s⟩ : Q) [fm]⊢* ⟨a, 1, 0, D+s, 0⟩ := by
  intro s; induction s with
  | zero =>
    intro a D
    rw [show a+3*0 = a from by ring, show D+0 = D from by ring, show 2*0 = 0 from by ring]
    finish
  | succ s ih =>
    intro a D
    rw [show a+3*(s+1) = (a+3*s)+2+1 from by ring, show 2*(s+1) = (2*s+1)+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih a (D+1))
    rw [show (D+1)+s = D+(s+1) from by ring]; finish

/-- Odd carry-drain to `0` (`R2,R3,R2` rounds then an `R2,R3` finish, ending `b = 2`). -/
theorem edrain_odd : ∀ s a D, (⟨a+3*s+2, 1, 0, D, 2*s+1⟩ : Q) [fm]⊢* ⟨a, 2, 0, D+s+1, 0⟩ := by
  intro s; induction s with
  | zero =>
    intro a D
    rw [show a+3*0+2 = (a+1)+1 from by ring, show 2*0+1 = 0+1 from by ring]
    step fm; step fm
    rw [show D+0+1 = D+1 from by ring]; finish
  | succ s ih =>
    intro a D
    rw [show a+3*(s+1)+2 = (a+3*s+2)+2+1 from by ring, show 2*(s+1)+1 = (2*s+1+1)+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih a (D+1))
    rw [show (D+1)+s+1 = D+(s+1)+1 from by ring]; finish

/-- Even carry entry (`R2,R3`). -/
theorem entry_even : ∀ a D e, (⟨a+2, 1, 0, D, e+1⟩ : Q) [fm]⊢* ⟨a, 2, 0, D+1, e⟩ := by
  intro a D e
  rw [show a+2 = (a+1)+1 from by ring]
  step fm; step fm; finish

/-- Odd carry entry (`R3`). -/
theorem entry_odd : ∀ a D e, (⟨a+1, 0, 0, D, e⟩ : Q) [fm]⊢* ⟨a, 2, 0, D+1, e⟩ := by
  intro a D e; step fm; finish

/-- Carry-drain exit, residue `0` (`R4,R4`). -/
theorem exit0 : ∀ D e, (⟨0, 2, 0, D, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, D, e+2⟩ := by
  intro D e; step fm; step fm; rw [show e+1+1 = e+2 from by ring]; finish

/-- Carry-drain exit, residue `1` (`R2,R4`). -/
theorem exit1 : ∀ D e, (⟨1, 2, 0, D, e+1⟩ : Q) [fm]⊢* ⟨0, 0, 0, D, e+1⟩ := by
  intro D e; step fm; step fm; finish

/-- Carry-drain exit, residue `2` (`R2,R2`). -/
theorem exit2 : ∀ D e, (⟨2, 2, 0, D, e+2⟩ : Q) [fm]⊢* ⟨0, 0, 0, D, e⟩ := by
  intro D e; rw [show e+2 = (e+1)+1 from by ring]; step fm; step fm; finish

/-- Odd-carry reset transition (`R2,R3`): from `e = 1` to `e = 0`, `b = 3`. -/
theorem trans_o : ∀ a D, (⟨a+2, 2, 0, D, 1⟩ : Q) [fm]⊢* ⟨a, 3, 0, D+1, 0⟩ := by
  intro a D; rw [show a+2 = (a+1)+1 from by ring]; step fm; step fm; finish

/-- Large-carry macro, `d ≡ 0 (mod 6)`: `(0,0,0,6n+6,2n+3+g) ⊢⁺ (0,0,0,10n+10,g+1)`. -/
theorem macro_r1_0 : ∀ n g,
    (⟨0, 0, 0, 6*n+6, 2*n+3+g⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 10*n+10, g+1⟩ := by
  intro n g
  apply stepStar_stepPlus_stepPlus (drain5 (6*n+6) 0 (2*n+3+g))
  rw [show (0:ℕ)+(6*n+6) = 6*n+6 from by ring, show 2*n+3+g = (2*n+2+g)+1 from by ring]
  step fm
  rw [show 6*n+6 = 2*(3*n+2)+2 from by ring]
  apply stepStar_trans (cde (3*n+2) (2*n+2+g))
  rw [show 3*(3*n+2)+3 = 9*n+9 from by ring, show (3*n+2)+1 = (3*n+1)+2 from by ring,
      show 2*n+2+g = (2*n+1+g)+1 from by ring]
  apply stepStar_trans (entry_even (3*n+1) (9*n+9) (2*n+1+g))
  rw [show 9*n+9+1 = 9*n+10 from by ring, show 3*n+1 = 1+3*n from by ring,
      show 2*n+1+g = (g+1)+2*n from by ring]
  apply stepStar_trans (round n 1 (9*n+10) (g+1))
  rw [show 9*n+10+n = 10*n+10 from by ring]
  exact exit1 (10*n+10) g

/-- Large-carry macro, `d ≡ 1 (mod 6)`: `(0,0,0,6j+1,2j+1+g) ⊢⁺ (0,0,0,10j+2,g+2)`. -/
theorem macro_r1_1 : ∀ j g,
    (⟨0, 0, 0, 6*j+1, 2*j+1+g⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 10*j+2, g+2⟩ := by
  intro j g
  apply stepStar_stepPlus_stepPlus (drain5 (6*j+1) 0 (2*j+1+g))
  rw [show (0:ℕ)+(6*j+1) = 6*j+1 from by ring, show 2*j+1+g = (2*j+g)+1 from by ring]
  step fm
  rw [show 6*j+1 = 2*(3*j)+1 from by ring]
  apply stepStar_trans (cdo (3*j) (2*j+g))
  rw [show 3*(3*j)+1 = 9*j+1 from by ring]
  apply stepStar_trans (entry_odd (3*j) (9*j+1) (2*j+g))
  rw [show 9*j+1+1 = 9*j+2 from by ring, show 3*j = 0+3*j from by ring,
      show 2*j+g = g+2*j from by ring]
  apply stepStar_trans (round j 0 (9*j+2) g)
  rw [show 9*j+2+j = 10*j+2 from by ring]
  exact exit0 (10*j+2) g

/-- Large-carry macro, `d ≡ 2 (mod 6)`: `(0,0,0,6n+8,2n+5+g) ⊢⁺ (0,0,0,10n+13,g+1)`. -/
theorem macro_r1_2 : ∀ n g,
    (⟨0, 0, 0, 6*n+8, 2*n+5+g⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 10*n+13, g+1⟩ := by
  intro n g
  apply stepStar_stepPlus_stepPlus (drain5 (6*n+8) 0 (2*n+5+g))
  rw [show (0:ℕ)+(6*n+8) = 6*n+8 from by ring, show 2*n+5+g = (2*n+4+g)+1 from by ring]
  step fm
  rw [show 6*n+8 = 2*(3*n+3)+2 from by ring]
  apply stepStar_trans (cde (3*n+3) (2*n+4+g))
  rw [show 3*(3*n+3)+3 = 9*n+12 from by ring, show (3*n+3)+1 = (3*n+2)+2 from by ring,
      show 2*n+4+g = (2*n+3+g)+1 from by ring]
  apply stepStar_trans (entry_even (3*n+2) (9*n+12) (2*n+3+g))
  rw [show 9*n+12+1 = 9*n+13 from by ring, show 3*n+2 = 2+3*n from by ring,
      show 2*n+3+g = (g+3)+2*n from by ring]
  apply stepStar_trans (round n 2 (9*n+13) (g+3))
  rw [show 9*n+13+n = 10*n+13 from by ring, show g+3 = (g+1)+2 from by ring]
  exact exit2 (10*n+13) (g+1)

/-- Large-carry macro, `d ≡ 3 (mod 6)`: `(0,0,0,6j+3,2j+2+g) ⊢⁺ (0,0,0,10j+5,g+1)`. -/
theorem macro_r1_3 : ∀ j g,
    (⟨0, 0, 0, 6*j+3, 2*j+2+g⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 10*j+5, g+1⟩ := by
  intro j g
  apply stepStar_stepPlus_stepPlus (drain5 (6*j+3) 0 (2*j+2+g))
  rw [show (0:ℕ)+(6*j+3) = 6*j+3 from by ring, show 2*j+2+g = (2*j+1+g)+1 from by ring]
  step fm
  rw [show 6*j+3 = 2*(3*j+1)+1 from by ring]
  apply stepStar_trans (cdo (3*j+1) (2*j+1+g))
  rw [show 3*(3*j+1)+1 = 9*j+4 from by ring]
  apply stepStar_trans (entry_odd (3*j+1) (9*j+4) (2*j+1+g))
  rw [show 9*j+4+1 = 9*j+5 from by ring, show 3*j+1 = 1+3*j from by ring,
      show 2*j+1+g = (g+1)+2*j from by ring]
  apply stepStar_trans (round j 1 (9*j+5) (g+1))
  rw [show 9*j+5+j = 10*j+5 from by ring]
  exact exit1 (10*j+5) g

/-- Large-carry macro, `d ≡ 4 (mod 6)`: `(0,0,0,6n+10,2n+4+g) ⊢⁺ (0,0,0,10n+17,g+2)`. -/
theorem macro_r1_4 : ∀ n g,
    (⟨0, 0, 0, 6*n+10, 2*n+4+g⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 10*n+17, g+2⟩ := by
  intro n g
  apply stepStar_stepPlus_stepPlus (drain5 (6*n+10) 0 (2*n+4+g))
  rw [show (0:ℕ)+(6*n+10) = 6*n+10 from by ring, show 2*n+4+g = (2*n+3+g)+1 from by ring]
  step fm
  rw [show 6*n+10 = 2*(3*n+4)+2 from by ring]
  apply stepStar_trans (cde (3*n+4) (2*n+3+g))
  rw [show 3*(3*n+4)+3 = 9*n+15 from by ring, show (3*n+4)+1 = (3*n+3)+2 from by ring,
      show 2*n+3+g = (2*n+2+g)+1 from by ring]
  apply stepStar_trans (entry_even (3*n+3) (9*n+15) (2*n+2+g))
  rw [show 9*n+15+1 = 9*n+16 from by ring, show 3*n+3 = 0+3*(n+1) from by ring,
      show 2*n+2+g = g+2*(n+1) from by ring]
  apply stepStar_trans (round (n+1) 0 (9*n+16) g)
  rw [show 9*n+16+(n+1) = 10*n+17 from by ring]
  exact exit0 (10*n+17) g

/-- Large-carry macro, `d ≡ 5 (mod 6)`: `(0,0,0,6j+5,2j+4+g) ⊢⁺ (0,0,0,10j+8,g+1)`. -/
theorem macro_r1_5 : ∀ j g,
    (⟨0, 0, 0, 6*j+5, 2*j+4+g⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 10*j+8, g+1⟩ := by
  intro j g
  apply stepStar_stepPlus_stepPlus (drain5 (6*j+5) 0 (2*j+4+g))
  rw [show (0:ℕ)+(6*j+5) = 6*j+5 from by ring, show 2*j+4+g = (2*j+3+g)+1 from by ring]
  step fm
  rw [show 6*j+5 = 2*(3*j+2)+1 from by ring]
  apply stepStar_trans (cdo (3*j+2) (2*j+3+g))
  rw [show 3*(3*j+2)+1 = 9*j+7 from by ring]
  apply stepStar_trans (entry_odd (3*j+2) (9*j+7) (2*j+3+g))
  rw [show 9*j+7+1 = 9*j+8 from by ring, show 3*j+2 = 2+3*j from by ring,
      show 2*j+3+g = (g+3)+2*j from by ring]
  apply stepStar_trans (round j 2 (9*j+8) (g+3))
  rw [show 9*j+8+j = 10*j+8 from by ring, show g+3 = (g+1)+2 from by ring]
  exact exit2 (10*j+8) (g+1)

/-- Small-carry (reset) macro, even `d`, even carry:
`(0,0,0,6s+2m+2,2s+1) ⊢⁺ (0,0,0,10s+4m+4,2m+3)`. -/
theorem macro_r2_e_fe : ∀ s m,
    (⟨0, 0, 0, 6*s+2*m+2, 2*s+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 10*s+4*m+4, 2*m+3⟩ := by
  intro s m
  apply stepStar_stepPlus_stepPlus (drain5 (6*s+2*m+2) 0 (2*s+1))
  rw [show (0:ℕ)+(6*s+2*m+2) = 6*s+2*m+2 from by ring, show 2*s+1 = (2*s)+1 from by ring]
  step fm
  rw [show 6*s+2*m+2 = 2*(3*s+m)+2 from by ring]
  apply stepStar_trans (cde (3*s+m) (2*s))
  rw [show 3*(3*s+m)+3 = 9*s+3*m+3 from by ring, show (3*s+m)+1 = (m+1)+3*s from by ring]
  apply stepStar_trans (edrain_even s (m+1) (9*s+3*m+3))
  rw [show 9*s+3*m+3+s = 10*s+3*m+3 from by ring]
  apply stepStar_trans (r3run (m+1) 1 (10*s+3*m+3))
  rw [show 1+2*(m+1) = 2*m+3 from by ring, show (10*s+3*m+3)+(m+1) = 10*s+4*m+4 from by ring]
  apply stepStar_trans (r4drain (2*m+3) (10*s+4*m+4) 0)
  rw [show 0+(2*m+3) = 2*m+3 from by ring]; finish

/-- Small-carry (reset) macro, even `d`, odd carry:
`(0,0,0,6s+2m+4,2s+2) ⊢⁺ (0,0,0,10s+4m+7,2m+2)`. -/
theorem macro_r2_e_fo : ∀ s m,
    (⟨0, 0, 0, 6*s+2*m+4, 2*s+2⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 10*s+4*m+7, 2*m+2⟩ := by
  intro s m
  apply stepStar_stepPlus_stepPlus (drain5 (6*s+2*m+4) 0 (2*s+2))
  rw [show (0:ℕ)+(6*s+2*m+4) = 6*s+2*m+4 from by ring, show 2*s+2 = (2*s+1)+1 from by ring]
  step fm
  rw [show 6*s+2*m+4 = 2*(3*s+m+1)+2 from by ring]
  apply stepStar_trans (cde (3*s+m+1) (2*s+1))
  rw [show 3*(3*s+m+1)+3 = 9*s+3*m+6 from by ring, show (3*s+m+1)+1 = m+3*s+2 from by ring]
  apply stepStar_trans (edrain_odd s m (9*s+3*m+6))
  rw [show 9*s+3*m+6+s+1 = 10*s+3*m+7 from by ring]
  apply stepStar_trans (r3run m 2 (10*s+3*m+7))
  rw [show 2+2*m = 2*m+2 from by ring, show (10*s+3*m+7)+m = 10*s+4*m+7 from by ring]
  apply stepStar_trans (r4drain (2*m+2) (10*s+4*m+7) 0)
  rw [show 0+(2*m+2) = 2*m+2 from by ring]; finish

/-- Small-carry (reset) macro, odd `d`, even carry:
`(0,0,0,6s+2m+1,2s+1) ⊢⁺ (0,0,0,10s+4m+2,2m+2)`. -/
theorem macro_r2_o_fe : ∀ s m,
    (⟨0, 0, 0, 6*s+2*m+1, 2*s+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 10*s+4*m+2, 2*m+2⟩ := by
  intro s m
  apply stepStar_stepPlus_stepPlus (drain5 (6*s+2*m+1) 0 (2*s+1))
  rw [show (0:ℕ)+(6*s+2*m+1) = 6*s+2*m+1 from by ring, show 2*s+1 = (2*s)+1 from by ring]
  step fm
  rw [show 6*s+2*m+1 = 2*(3*s+m)+1 from by ring]
  apply stepStar_trans (cdo (3*s+m) (2*s))
  rw [show 3*(3*s+m)+1 = 9*s+3*m+1 from by ring]
  apply stepStar_trans (entry_odd (3*s+m) (9*s+3*m+1) (2*s))
  rw [show 9*s+3*m+1+1 = 9*s+3*m+2 from by ring, show 3*s+m = m+3*s from by ring,
      show 2*s = 0+2*s from by ring]
  apply stepStar_trans (round s m (9*s+3*m+2) 0)
  rw [show 9*s+3*m+2+s = 10*s+3*m+2 from by ring]
  apply stepStar_trans (r3run m 2 (10*s+3*m+2))
  rw [show 2+2*m = 2*m+2 from by ring, show (10*s+3*m+2)+m = 10*s+4*m+2 from by ring]
  apply stepStar_trans (r4drain (2*m+2) (10*s+4*m+2) 0)
  rw [show 0+(2*m+2) = 2*m+2 from by ring]; finish

/-- Small-carry (reset) macro, odd `d`, odd carry:
`(0,0,0,6s+2m+5,2s+2) ⊢⁺ (0,0,0,10s+4m+9,2m+3)`. -/
theorem macro_r2_o_fo : ∀ s m,
    (⟨0, 0, 0, 6*s+2*m+5, 2*s+2⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 10*s+4*m+9, 2*m+3⟩ := by
  intro s m
  apply stepStar_stepPlus_stepPlus (drain5 (6*s+2*m+5) 0 (2*s+2))
  rw [show (0:ℕ)+(6*s+2*m+5) = 6*s+2*m+5 from by ring, show 2*s+2 = (2*s+1)+1 from by ring]
  step fm
  rw [show 6*s+2*m+5 = 2*(3*s+m+2)+1 from by ring]
  apply stepStar_trans (cdo (3*s+m+2) (2*s+1))
  rw [show 3*(3*s+m+2)+1 = 9*s+3*m+7 from by ring]
  apply stepStar_trans (entry_odd (3*s+m+2) (9*s+3*m+7) (2*s+1))
  rw [show 9*s+3*m+7+1 = 9*s+3*m+8 from by ring, show 3*s+m+2 = (m+2)+3*s from by ring,
      show 2*s+1 = 1+2*s from by ring]
  apply stepStar_trans (round s (m+2) (9*s+3*m+8) 1)
  rw [show 9*s+3*m+8+s = 10*s+3*m+8 from by ring]
  apply stepStar_trans (trans_o m (10*s+3*m+8))
  rw [show 10*s+3*m+8+1 = 10*s+3*m+9 from by ring]
  apply stepStar_trans (r3run m 3 (10*s+3*m+9))
  rw [show 3+2*m = 2*m+3 from by ring, show (10*s+3*m+9)+m = 10*s+4*m+9 from by ring]
  apply stepStar_trans (r4drain (2*m+3) (10*s+4*m+9) 0)
  rw [show 0+(2*m+3) = 2*m+3 from by ring]; finish

/-- Opening: `c₀` reaches the canonical family at `(0,0,0,3,1)`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 0, 3, 1⟩ : Q) := by
  execute fm 16

/-!
## Non-halting proof

Despite the docstring above calling the global positivity invariant unproven, it **is**
provable by an attracting-wedge argument (the same idea that settled the `R1…R6` race
groups). Track the orbit through its two strictly-alternating phases — reset (`R`, the
`macro_r2_*`) and large-carry (`L`, the `macro_r1_*`) — with a phase-dependent invariant:

* reset states satisfy `Qr(d,e) := 8·e ≤ d+6 ∧ 100 ≤ d ∧ 1 ≤ e`;
* large-carry states satisfy `Ql(D,E) := D+5 ≤ 3·E ∧ 2·E ≤ D+2 ∧ 100 ≤ D`.

`Qr` is a one-sided bound on the counter/size ratio (`ρ = e/d ≲ 1/8`); the halt line
`d = 3e-4` needs `ρ → 1/3`, so `Qr` excludes it (`d = 3e-4` fails `8e ≤ d+6` for `e ≥ 1`).
`stepA` shows a reset step carries `Qr` to `Ql`, `stepB` shows a large-carry step carries
`Ql` back to `Qr`, so the wedge is forward-invariant; the orbit enters it at `(0,0,0,103,5)`
after a six-macro bootstrap.
-/

/-- A reset (`R`) step carries a `Qr` state to a `Ql` state (one `macro_r2_*` subcase). -/
theorem stepA (d e : ℕ) (h1 : 8 * e ≤ d + 6) (h2 : 100 ≤ d) (h3 : 1 ≤ e) :
    ∃ D E, (D + 5 ≤ 3 * E ∧ 2 * E ≤ D + 2 ∧ 100 ≤ D) ∧
      (⟨0, 0, 0, d, e⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, D, E⟩ := by
  rcases Nat.even_or_odd d with ⟨a, ha⟩ | ⟨a, ha⟩ <;>
    rcases Nat.even_or_odd e with ⟨b, hb⟩ | ⟨b, hb⟩ <;> subst ha <;> subst hb
  · -- d even, e even : e_fo,  s = b-1, m = a-3b+1
    refine ⟨10 * (b - 1) + 4 * (a - 3 * b + 1) + 7, 2 * (a - 3 * b + 1) + 2,
      ⟨by omega, by omega, by omega⟩, ?_⟩
    rw [show a + a = 6 * (b - 1) + 2 * (a - 3 * b + 1) + 4 from by omega,
        show b + b = 2 * (b - 1) + 2 from by omega]
    exact macro_r2_e_fo (b - 1) (a - 3 * b + 1)
  · -- d even, e odd : e_fe,  s = b, m = a-3b-1
    refine ⟨10 * b + 4 * (a - 3 * b - 1) + 4, 2 * (a - 3 * b - 1) + 3,
      ⟨by omega, by omega, by omega⟩, ?_⟩
    rw [show a + a = 6 * b + 2 * (a - 3 * b - 1) + 2 from by omega]
    exact macro_r2_e_fe b (a - 3 * b - 1)
  · -- d odd, e even : o_fo,  s = b-1, m = a-3b+1
    refine ⟨10 * (b - 1) + 4 * (a - 3 * b + 1) + 9, 2 * (a - 3 * b + 1) + 3,
      ⟨by omega, by omega, by omega⟩, ?_⟩
    rw [show 2 * a + 1 = 6 * (b - 1) + 2 * (a - 3 * b + 1) + 5 from by omega,
        show b + b = 2 * (b - 1) + 2 from by omega]
    exact macro_r2_o_fo (b - 1) (a - 3 * b + 1)
  · -- d odd, e odd : o_fe,  s = b, m = a-3b
    refine ⟨10 * b + 4 * (a - 3 * b) + 2, 2 * (a - 3 * b) + 2,
      ⟨by omega, by omega, by omega⟩, ?_⟩
    rw [show 2 * a + 1 = 6 * b + 2 * (a - 3 * b) + 1 from by omega]
    exact macro_r2_o_fe b (a - 3 * b)

/-- A large-carry (`L`) step carries a `Ql` state back to a `Qr` state (dispatch on
`D mod 6`, one `macro_r1_*` subcase each). -/
theorem stepB (D E : ℕ) (h1 : D + 5 ≤ 3 * E) (h2 : 2 * E ≤ D + 2) (h3 : 100 ≤ D) :
    ∃ d' e', (8 * e' ≤ d' + 6 ∧ 100 ≤ d' ∧ 1 ≤ e') ∧
      (⟨0, 0, 0, D, E⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, d', e'⟩ := by
  rcases (by omega : D % 6 = 0 ∨ D % 6 = 1 ∨ D % 6 = 2 ∨ D % 6 = 3 ∨ D % 6 = 4 ∨ D % 6 = 5)
    with h | h | h | h | h | h
  · obtain ⟨n, rfl⟩ : ∃ n, D = 6 * n + 6 := ⟨D / 6 - 1, by omega⟩
    obtain ⟨g, rfl⟩ : ∃ g, E = 2 * n + 3 + g := ⟨E - 2 * n - 3, by omega⟩
    exact ⟨10 * n + 10, g + 1, ⟨by omega, by omega, by omega⟩, macro_r1_0 n g⟩
  · obtain ⟨j, rfl⟩ : ∃ j, D = 6 * j + 1 := ⟨D / 6, by omega⟩
    obtain ⟨g, rfl⟩ : ∃ g, E = 2 * j + 1 + g := ⟨E - 2 * j - 1, by omega⟩
    exact ⟨10 * j + 2, g + 2, ⟨by omega, by omega, by omega⟩, macro_r1_1 j g⟩
  · obtain ⟨n, rfl⟩ : ∃ n, D = 6 * n + 8 := ⟨D / 6 - 1, by omega⟩
    obtain ⟨g, rfl⟩ : ∃ g, E = 2 * n + 5 + g := ⟨E - 2 * n - 5, by omega⟩
    exact ⟨10 * n + 13, g + 1, ⟨by omega, by omega, by omega⟩, macro_r1_2 n g⟩
  · obtain ⟨j, rfl⟩ : ∃ j, D = 6 * j + 3 := ⟨D / 6, by omega⟩
    obtain ⟨g, rfl⟩ : ∃ g, E = 2 * j + 2 + g := ⟨E - 2 * j - 2, by omega⟩
    exact ⟨10 * j + 5, g + 1, ⟨by omega, by omega, by omega⟩, macro_r1_3 j g⟩
  · obtain ⟨n, rfl⟩ : ∃ n, D = 6 * n + 10 := ⟨D / 6 - 1, by omega⟩
    obtain ⟨g, rfl⟩ : ∃ g, E = 2 * n + 4 + g := ⟨E - 2 * n - 4, by omega⟩
    exact ⟨10 * n + 17, g + 2, ⟨by omega, by omega, by omega⟩, macro_r1_4 n g⟩
  · obtain ⟨j, rfl⟩ : ∃ j, D = 6 * j + 5 := ⟨D / 6, by omega⟩
    obtain ⟨g, rfl⟩ : ∃ g, E = 2 * j + 4 + g := ⟨E - 2 * j - 4, by omega⟩
    exact ⟨10 * j + 8, g + 1, ⟨by omega, by omega, by omega⟩, macro_r1_5 j g⟩

/-- **#163 does not halt.**  The reachable orbit stays forever inside the forward-invariant
wedge `Qr / Ql` (see `stepA`, `stepB`), which excludes the halt line `d = 3e-4`. -/
theorem nonhalt : ¬ halts fm c₀ := by
  have boot : c₀ [fm]⊢* (⟨0, 0, 0, 103, 5⟩ : Q) := by
    refine stepStar_trans bootstrap ?_
    refine stepStar_trans (stepPlus_stepStar (macro_r2_o_fe 0 1)) ?_
    refine stepStar_trans (stepPlus_stepStar (macro_r1_0 0 1)) ?_
    refine stepStar_trans (stepPlus_stepStar (macro_r2_e_fo 0 3)) ?_
    refine stepStar_trans (stepPlus_stepStar (macro_r1_1 3 1)) ?_
    refine stepStar_trans (stepPlus_stepStar (macro_r2_e_fe 1 12)) ?_
    exact stepPlus_stepStar (macro_r1_2 9 4)
  apply stepStar_not_halts_not_halts boot
  apply progress_nonhalt
    (P := fun q ↦ (∃ d e, q = (⟨0, 0, 0, d, e⟩ : Q) ∧ 8 * e ≤ d + 6 ∧ 100 ≤ d ∧ 1 ≤ e) ∨
                  (∃ D E, q = (⟨0, 0, 0, D, E⟩ : Q) ∧ D + 5 ≤ 3 * E ∧ 2 * E ≤ D + 2 ∧ 100 ≤ D))
  · rintro c (⟨d, e, rfl, h1, h2, h3⟩ | ⟨D, E, rfl, h1, h2, h3⟩)
    · obtain ⟨D, E, hQl, hstep⟩ := stepA d e h1 h2 h3
      exact ⟨_, Or.inr ⟨D, E, rfl, hQl.1, hQl.2.1, hQl.2.2⟩, hstep⟩
    · obtain ⟨d', e', hQr, hstep⟩ := stepB D E h1 h2 h3
      exact ⟨_, Or.inl ⟨d', e', rfl, hQr.1, hQr.2.1, hQr.2.2⟩, hstep⟩
  · exact Or.inl ⟨103, 5, rfl, by omega, by omega, by omega⟩

end Sz23_694_unofficial_163
