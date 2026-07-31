import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #657: [9/35, 1/75, 275/3, 2/5, 7/11, 3/2]

Vector representation:
```
 0  2 -1 -1  0
 0 -1 -2  0  0
 0 -1  2  0  1
 1  0 -1  0  0
 0  0  0  1 -1
-1  1  0  0  0
```

This Fractran program may be a Cryptid.

## Orbit structure

This machine differs from the accepted Cryptid #656 only by the priority swap of the
two `{1,-1}`-type rules `R3` (`b → c+2, e+1`) and `R4` (`c → a+1`). That priority flip
reshapes the *internal* step sequences, but the induced high-level dynamics are
*identical* to #656 (verified by direct simulation of the canonical orbit). The orbit
runs through a single canonical family `(a, 0, 0, 0, e)` carrying a slowly-moving
counter `a` and an exponentially growing "size" `e`. Every canonical state with `a ≥ 1`
maps to the next canonical state by a clean macro-step whose behaviour depends only on
`e mod 4` (writing `e = 4m + r`):

* `r = 0` : `(a+1,0,0,0,4m)   ⊢⁺ (a+2,0,0,0,5m+1)`  (`e ↦ 5m+1`, `a += 1`)
* `r = 1` : `(a+1,0,0,0,4m+1) ⊢⁺ (a+1,0,0,0,5m+2)`  (`e ↦ 5m+2`, `a += 0`)
* `r = 2` : `(a+1,0,0,0,4m+2) ⊢⁺ (a,  0,0,0,5m+3)`  (`e ↦ 5m+3`, `a -= 1`)
* `r = 3` : `(a+1,0,0,0,4m+3) ⊢⁺ (a+3,0,0,0,5m+5)`  (`e ↦ 5m+5`, `a += 2`)

So `e` is transformed by a "multiply-by-5/4 base-4 odometer" and grows like `(5/4)ⁿ`,
while the counter `a` accumulates increments `+1 / +0 / -1 / +2` selected by the current
base-4 digit of `e`. The `e`-recurrence is autonomous (independent of `a`); `a` is a
pure accumulator over the digit sequence of the `e`-orbit. The machine HALTS iff it ever
reaches a canonical state `(0,0,0,0,e)`, i.e. iff the counter `a` ever hits `0` (then no
rule fires).

## Why it is a Cryptid

Whether `a` ever reaches `0` is governed by the base-4 digit sequence of an
exponentially growing orbit, a Collatz-like statement with no elementary invariant: the
obvious lower-bound induction on `a` fails exactly at the `e ≡ 2 (mod 4)` digits (where
`a` decreases), and any finite-state potential is defeated because the digit at step
`n+1` depends on `e mod 4ⁿ`, so the residues are not eventually periodic. Empirically `a`
has positive average drift (`≈ +0.5` per macro-step); simulating the raw orbit for
`6·10⁶` steps (during which `e` grows past `2·10⁵`) the counter `a` stays positive
throughout, touching `1` only and never once hitting `0`. The program therefore most
likely does NOT halt, but a rigorous non-halting proof would require controlling the
base-4 digit distribution of the orbit, which is intractable, so it is treated as a
Cryptid.

## What is proven (essentially complete high-level rules)

The lemmas below cover EVERY canonical state (all four residue classes), so they
simulate the machine canonical-to-canonical for arbitrarily long; the only thing left
unproven is that the counter `a` stays positive forever.

* `bootstrap` : `c₀ ⊢* (2,0,0,0,1)`, the first canonical state.
* `macro0` / `macro1` / `macro2` / `macro3` : the canonical → next-canonical macro-steps
  for `e ≡ 0, 1, 2, 3 (mod 4)` respectively — the complete table.

The macro-steps are assembled from the reusable phase lemmas `edrain` (the `R5`
register-transfer `e → d`), `grow` (the `R3,R1,R1` growth super-round that consumes `d`
in pairs) and the four drain super-rounds `drain_even` / `drain_odd` (a `c = 0` entry,
`R3,R2` rounds) and `drain1_even` / `drain1_odd` (a `c = 1` entry, `R3,R2` rounds),
distinguished by the parity of the register being drained.

Author: Claude
Tokens used: 99596
-/

namespace Sz23_694_unofficial_657

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b+1, c+2, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c+2, d, e+1⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+1, b, c, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d, e⟩
  | _ => none

/-- Opening: `c₀ = (1,0,0,0,0)` reaches the first canonical state `(2,0,0,0,1)`
(counter `a = 2`, size `e = 1`) via `R6,R3,R4,R4`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨2, 0, 0, 0, 1⟩ : Q) := by
  execute fm 4

/-- Register-transfer drain (`R5` repeated): move the size register `e` into `d`. -/
theorem edrain : ∀ e d a, (⟨a, 0, 0, d, e⟩ : Q) [fm]⊢* ⟨a, 0, 0, d+e, 0⟩ := by
  intro e; induction e with
  | zero => intro d a; rw [show d+0 = d from by ring]; finish
  | succ e ih =>
    intro d a
    step fm
    apply stepStar_trans (ih (d+1) a)
    rw [show (d+1)+e = d+(e+1) from by ring]; finish

/-- Growth super-round (`R3, R1, R1`): from a `c = 0` entry with `b ≥ 1`, each pair of
units of `d` is consumed, adding `3` to `b`, `1` to `e`, and restoring `c = 0`. -/
theorem grow : ∀ k a b D x, (⟨a, b+1, 0, D+2*k, x⟩ : Q) [fm]⊢* ⟨a, b+1+3*k, 0, D, x+k⟩ := by
  intro k; induction k with
  | zero =>
    intro a b D x
    rw [show D+2*0 = D from by ring, show b+1+3*0 = b+1 from by ring, show x+0 = x from by ring]
    finish
  | succ k ih =>
    intro a b D x
    rw [show D+2*(k+1) = (D+2*k)+2 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih a (b+3) D (x+1))
    rw [show (b+3)+1+3*k = b+1+3*(k+1) from by ring, show (x+1)+k = x+(k+1) from by ring]
    finish

/-- Drain super-round from a `c = 0` entry with even `b` (`R3, R2` rounds): drains `b`,
keeps `a`, adds `k` to `e`. -/
theorem drain_even : ∀ k a x, (⟨a, 2*k, 0, 0, x⟩ : Q) [fm]⊢* ⟨a, 0, 0, 0, x+k⟩ := by
  intro k; induction k with
  | zero => intro a x; rw [show 2*0 = 0 from by ring, show x+0 = x from by ring]; finish
  | succ k ih =>
    intro a x
    rw [show 2*(k+1) = 2*k+2 from by ring]
    step fm; step fm
    apply stepStar_trans (ih a (x+1))
    rw [show (x+1)+k = x+(k+1) from by ring]; finish

/-- Drain super-round from a `c = 0` entry with odd `b` (`R3, R2` rounds, closing with
`R3, R4, R4`): drains `b`, adds `2` to `a`, adds `k+1` to `e`. -/
theorem drain_odd : ∀ k a x, (⟨a, 2*k+1, 0, 0, x⟩ : Q) [fm]⊢* ⟨a+2, 0, 0, 0, x+k+1⟩ := by
  intro k; induction k with
  | zero => intro a x; step fm; step fm; step fm; rw [show x+0+1 = x+1 from by ring]; finish
  | succ k ih =>
    intro a x
    rw [show 2*(k+1)+1 = (2*k+1)+2 from by ring]
    step fm; step fm
    apply stepStar_trans (ih a (x+1))
    rw [show (x+1)+k+1 = x+(k+1)+1 from by ring]; finish

/-- Drain super-round from a `c = 1` entry with even `b` (`R3, R2` rounds, closing with
`R4`): drains `b`, adds `1` to `a`, adds `k` to `e`. -/
theorem drain1_even : ∀ k a x, (⟨a, 2*k, 1, 0, x⟩ : Q) [fm]⊢* ⟨a+1, 0, 0, 0, x+k⟩ := by
  intro k; induction k with
  | zero => intro a x; step fm; rw [show x+0 = x from by ring]; finish
  | succ k ih =>
    intro a x
    rw [show 2*(k+1) = 2*k+2 from by ring]
    step fm; step fm
    apply stepStar_trans (ih a (x+1))
    rw [show (x+1)+k = x+(k+1) from by ring]; finish

/-- Drain super-round from a `c = 1` entry with odd `b` (`R3, R2` rounds, closing with
`R3, R4, R4, R4`): drains `b`, adds `3` to `a`, adds `k+1` to `e`. -/
theorem drain1_odd : ∀ k a x, (⟨a, 2*k+1, 1, 0, x⟩ : Q) [fm]⊢* ⟨a+3, 0, 0, 0, x+k+1⟩ := by
  intro k; induction k with
  | zero =>
    intro a x; step fm; step fm; step fm; step fm
    rw [show x+0+1 = x+1 from by ring]; finish
  | succ k ih =>
    intro a x
    rw [show 2*(k+1)+1 = (2*k+1)+2 from by ring]
    step fm; step fm
    apply stepStar_trans (ih a (x+1))
    rw [show (x+1)+k+1 = x+(k+1)+1 from by ring]; finish

/-- Macro-step for `e ≡ 0 (mod 4)`: `(a+1, 0, 0, 0, 4m) ⊢⁺ (a+2, 0, 0, 0, 5m+1)`. -/
theorem macro0 : ∀ a m, (⟨a+1, 0, 0, 0, 4*m⟩ : Q) [fm]⊢⁺ ⟨a+2, 0, 0, 0, 5*m+1⟩ := by
  intro a m
  have he := edrain (4*m) 0 (a+1)
  rw [show (0:ℕ)+4*m = 4*m from by ring] at he
  apply stepStar_stepPlus_stepPlus he
  step fm
  have hg := grow (2*m) a 0 0 0
  rw [show (0:ℕ)+2*(2*m) = 4*m from by ring, show (0:ℕ)+1+3*(2*m) = 6*m+1 from by ring,
      show (0:ℕ)+2*m = 2*m from by ring] at hg
  apply stepStar_trans hg
  have hdr := drain_odd (3*m) a (2*m)
  rw [show 2*(3*m)+1 = 6*m+1 from by ring, show 2*m+3*m+1 = 5*m+1 from by ring] at hdr
  apply stepStar_trans hdr; finish

/-- Macro-step for `e ≡ 1 (mod 4)`: `(a+1, 0, 0, 0, 4m+1) ⊢⁺ (a+1, 0, 0, 0, 5m+2)`. -/
theorem macro1 : ∀ a m, (⟨a+1, 0, 0, 0, 4*m+1⟩ : Q) [fm]⊢⁺ ⟨a+1, 0, 0, 0, 5*m+2⟩ := by
  intro a m
  have he := edrain (4*m+1) 0 (a+1)
  rw [show (0:ℕ)+(4*m+1) = 4*m+1 from by ring] at he
  apply stepStar_stepPlus_stepPlus he
  step fm
  have hg := grow (2*m) a 0 1 0
  rw [show (1:ℕ)+2*(2*m) = 4*m+1 from by ring, show (0:ℕ)+1+3*(2*m) = 6*m+1 from by ring,
      show (0:ℕ)+2*m = 2*m from by ring] at hg
  apply stepStar_trans hg
  step fm; step fm
  have hdr := drain1_even (3*m+1) a (2*m+1)
  rw [show 2*(3*m+1) = 6*m+2 from by ring, show (2*m+1)+(3*m+1) = 5*m+2 from by ring] at hdr
  apply stepStar_trans hdr; finish

/-- Macro-step for `e ≡ 2 (mod 4)`: `(a+1, 0, 0, 0, 4m+2) ⊢⁺ (a, 0, 0, 0, 5m+3)`. -/
theorem macro2 : ∀ a m, (⟨a+1, 0, 0, 0, 4*m+2⟩ : Q) [fm]⊢⁺ ⟨a, 0, 0, 0, 5*m+3⟩ := by
  intro a m
  have he := edrain (4*m+2) 0 (a+1)
  rw [show (0:ℕ)+(4*m+2) = 4*m+2 from by ring] at he
  apply stepStar_stepPlus_stepPlus he
  step fm
  have hg := grow (2*m+1) a 0 0 0
  rw [show (0:ℕ)+2*(2*m+1) = 4*m+2 from by ring, show (0:ℕ)+1+3*(2*m+1) = 6*m+4 from by ring,
      show (0:ℕ)+(2*m+1) = 2*m+1 from by ring] at hg
  apply stepStar_trans hg
  have hdr := drain_even (3*m+2) a (2*m+1)
  rw [show 2*(3*m+2) = 6*m+4 from by ring, show (2*m+1)+(3*m+2) = 5*m+3 from by ring] at hdr
  apply stepStar_trans hdr; finish

/-- Macro-step for `e ≡ 3 (mod 4)`: `(a+1, 0, 0, 0, 4m+3) ⊢⁺ (a+3, 0, 0, 0, 5m+5)`. -/
theorem macro3 : ∀ a m, (⟨a+1, 0, 0, 0, 4*m+3⟩ : Q) [fm]⊢⁺ ⟨a+3, 0, 0, 0, 5*m+5⟩ := by
  intro a m
  have he := edrain (4*m+3) 0 (a+1)
  rw [show (0:ℕ)+(4*m+3) = 4*m+3 from by ring] at he
  apply stepStar_stepPlus_stepPlus he
  step fm
  have hg := grow (2*m+1) a 0 1 0
  rw [show (1:ℕ)+2*(2*m+1) = 4*m+3 from by ring, show (0:ℕ)+1+3*(2*m+1) = 6*m+4 from by ring,
      show (0:ℕ)+(2*m+1) = 2*m+1 from by ring] at hg
  apply stepStar_trans hg
  step fm; step fm
  have hdr := drain1_odd (3*m+2) a (2*m+2)
  rw [show 2*(3*m+2)+1 = 6*m+5 from by ring, show (2*m+2)+(3*m+2)+1 = 5*m+5 from by ring] at hdr
  apply stepStar_trans hdr; finish

end Sz23_694_unofficial_657
