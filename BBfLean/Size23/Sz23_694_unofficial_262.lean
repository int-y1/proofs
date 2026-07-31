import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #262: [28/15, 9/242, 35/2, 11/7, 6/5]

Vector representation:
```
 2 -1 -1  1  0
-1  2  0  0 -2
-1  0  1  1  0
 0  0  0 -1  1
 1  1 -1  0  0
```

This Fractran program does NOT halt.

## Orbit structure

The registers `(a,b,c,d,e)` track the primes `(2,3,5,7,11)`. The reachable orbit
runs through the canonical family `(0, 0, c, 0, e)` (registers `a, b, d` empty),
and the machine can only halt in a state with `a = b = d = 0` and `c = 0`. On the
canonical family the machine advances by a clean affine macro that depends only on
`e mod 2`:

* `c' = c + 1 + ⌊e/2⌋`
* `e' = 4 + 5·⌊e/2⌋ + (e mod 2)`

so `4·c' - e' = 4·c - ⌈e/2⌉`. Hence the region `4·c ≥ e + 3` (together with
`e ≥ c`) is closed under the macro, the size register `c` grows by a factor `≈ 5/2`
on every step, and `c` never reaches `0`: the machine runs forever.

This machine is *matrix-similar* to holdout #236 under the register permutation
`a→c, b→e, c→b, d→a, e→d`, but the rule priorities are permuted, so the micro
trajectory differs and the phase decomposition below is derived directly from #262.

## Proof structure

Each canonical macro-step `(0,0,c,0,e) ⊢⁺ (0,0,c',0,e')` decomposes into reusable
phase lemmas:

* **`openA`** (`R5,R1`): `(0,0,c+2,0,e) ⊢⁺ (3,0,c,1,e)`.
* **`ddrain`** (`R2,R1,R1` super-rounds): drains `c` and `e` together by `2` each.
* **`cone`** (`R2,R1`): clears a leftover `c = 1` (odd size only).
* **`edrain`** (`R2` repeated): drains `e` into `b`.
* **`bdrain0/1`** (`R3,R1` super-rounds): drains `b` into `a`.
* **`cdrain0/1`** (`R3` repeated): drains `a` into `c`.
* **`fdrain`** (`R4` repeated): drains `d` into `e`.

`macroE0/E1/O0/O1` assemble these into the canonical advance for each parity of
`(c, e)`, `advance` dispatches on those parities, and `progress_nonhalt` turns the
covered transition table into `¬halts`.

Author: Claude Opus 4.8
Tokens used: 184619
-/

namespace Sz23_694_unofficial_262

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+2, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e+2⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+1, d+1, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+1, b+1, c, d, e⟩
  | _ => none

/-- Opening (`R5` then `R1`): `(0,0,c+2,0,e) ⊢⁺ (3,0,c,1,e)`. -/
theorem openA (c e : ℕ) : (⟨0, 0, c+2, 0, e⟩ : Q) [fm]⊢⁺ ⟨3, 0, c, 1, e⟩ := by
  step fm; step fm; finish

/-- Double-drain super-round chain (`R2,R1,R1` repeated): each round removes two
units of `c` and two units of `e`, spending nothing net on `b`. -/
theorem ddrain : ∀ k a c d e,
    (⟨a+1, 0, c+2*k, d, e+2*k⟩ : Q) [fm]⊢* ⟨a+1+3*k, 0, c, d+2*k, e⟩ := by
  intro k; induction k with
  | zero =>
    intro a c d e
    rw [show c+2*0 = c from by ring, show a+1+3*0 = a+1 from by ring,
      show d+2*0 = d from by ring, show e+2*0 = e from by ring]; finish
  | succ k ih =>
    intro a c d e
    rw [show c+2*(k+1) = (c+2*k)+2 from by ring, show e+2*(k+1) = (e+2*k)+2 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (a+3) c (d+2) e)
    rw [show a+1+3*(k+1) = a+3+1+3*k from by ring,
      show d+2*(k+1) = d+2+2*k from by ring]; finish

/-- Clear a leftover `c = 1` (`R2` then `R1`): `(a+1,0,1,d,e+2) ⊢* (a+2,1,0,d+1,e)`. -/
theorem cone (a d e : ℕ) : (⟨a+1, 0, 1, d, e+2⟩ : Q) [fm]⊢* ⟨a+2, 1, 0, d+1, e⟩ := by
  step fm; step fm; finish

/-- Drain `e` into `b` (`R2` repeated): `(a+k,b,0,d,e+2k) ⊢* (a,b+2k,0,d,e)`. -/
theorem edrain : ∀ k a b d e,
    (⟨a+k, b, 0, d, e+2*k⟩ : Q) [fm]⊢* ⟨a, b+2*k, 0, d, e⟩ := by
  intro k; induction k with
  | zero =>
    intro a b d e
    rw [show a+0 = a from by ring, show b+2*0 = b from by ring,
      show e+2*0 = e from by ring]; finish
  | succ k ih =>
    intro a b d e
    rw [show a+(k+1) = (a+k)+1 from by ring, show e+2*(k+1) = (e+2*k)+2 from by ring]
    step fm
    apply stepStar_trans (ih a (b+2) d e)
    rw [show b+2*(k+1) = b+2+2*k from by ring]; finish

/-- Drain `b` into `a` (`R3,R1` super-rounds), residual `e = 0`:
`(a+1,b+k,0,d,0) ⊢* (a+1+k,b,0,d+2k,0)`. -/
theorem bdrain0 : ∀ k a b d,
    (⟨a+1, b+k, 0, d, 0⟩ : Q) [fm]⊢* ⟨a+1+k, b, 0, d+2*k, 0⟩ := by
  intro k; induction k with
  | zero =>
    intro a b d
    rw [show b+0 = b from by ring, show a+1+0 = a+1 from by ring,
      show d+2*0 = d from by ring]; finish
  | succ k ih =>
    intro a b d
    rw [show b+(k+1) = (b+k)+1 from by ring]
    step fm; step fm
    apply stepStar_trans (ih (a+1) b (d+2))
    rw [show a+1+(k+1) = a+1+1+k from by ring, show d+2*(k+1) = d+2+2*k from by ring]; finish

/-- Drain `b` into `a` (`R3,R1` super-rounds), residual `e = 1`. -/
theorem bdrain1 : ∀ k a b d,
    (⟨a+1, b+k, 0, d, 1⟩ : Q) [fm]⊢* ⟨a+1+k, b, 0, d+2*k, 1⟩ := by
  intro k; induction k with
  | zero =>
    intro a b d
    rw [show b+0 = b from by ring, show a+1+0 = a+1 from by ring,
      show d+2*0 = d from by ring]; finish
  | succ k ih =>
    intro a b d
    rw [show b+(k+1) = (b+k)+1 from by ring]
    step fm; step fm
    apply stepStar_trans (ih (a+1) b (d+2))
    rw [show a+1+(k+1) = a+1+1+k from by ring, show d+2*(k+1) = d+2+2*k from by ring]; finish

/-- Drain `a` into `c` and `d` (`R3` repeated), residual `e = 0`:
`(a,0,c,d,0) ⊢* (0,0,c+a,d+a,0)`. -/
theorem cdrain0 : ∀ a c d,
    (⟨a, 0, c, d, 0⟩ : Q) [fm]⊢* ⟨0, 0, c+a, d+a, 0⟩ := by
  intro a; induction a with
  | zero =>
    intro c d
    rw [show c+0 = c from by ring, show d+0 = d from by ring]; finish
  | succ a ih =>
    intro c d
    step fm
    apply stepStar_trans (ih (c+1) (d+1))
    rw [show c+1+a = c+(a+1) from by ring, show d+1+a = d+(a+1) from by ring]; finish

/-- Drain `a` into `c` and `d` (`R3` repeated), residual `e = 1`. -/
theorem cdrain1 : ∀ a c d,
    (⟨a, 0, c, d, 1⟩ : Q) [fm]⊢* ⟨0, 0, c+a, d+a, 1⟩ := by
  intro a; induction a with
  | zero =>
    intro c d
    rw [show c+0 = c from by ring, show d+0 = d from by ring]; finish
  | succ a ih =>
    intro c d
    step fm
    apply stepStar_trans (ih (c+1) (d+1))
    rw [show c+1+a = c+(a+1) from by ring, show d+1+a = d+(a+1) from by ring]; finish

/-- Drain `d` into `e` (`R4` repeated): `(0,0,c,d,e) ⊢* (0,0,c,0,e+d)`. -/
theorem fdrain : ∀ d c e,
    (⟨0, 0, c, d, e⟩ : Q) [fm]⊢* ⟨0, 0, c, 0, e+d⟩ := by
  intro d; induction d with
  | zero =>
    intro c e
    rw [show e+0 = e from by ring]; finish
  | succ d ih =>
    intro c e
    step fm
    apply stepStar_trans (ih c (e+1))
    rw [show e+1+d = e+(d+1) from by ring]; finish

/-- Canonical advance for `c` even, `e` even:
`(0,0,2p+2,0,2p+2g) ⊢⁺ (0,0,3+3p+g,0,4+5p+5g)`. -/
theorem macroE0 (p g : ℕ) (hg : g ≤ 3*p+2) :
    (⟨0, 0, 2*p+2, 0, 2*p+2*g⟩ : Q) [fm]⊢⁺ ⟨0, 0, 3+3*p+g, 0, 4+5*p+5*g⟩ := by
  obtain ⟨B, hB⟩ : ∃ B, 3+3*p = B+1+g := ⟨3+3*p-1-g, by omega⟩
  apply stepPlus_stepStar_stepPlus (openA (2*p) (2*p+2*g))
  rw [show (⟨3, 0, 2*p, 1, 2*p+2*g⟩ : Q) = ⟨2+1, 0, 0+2*p, 1, 2*g+2*p⟩ from by
    simp only [Prod.mk.injEq]; and_intros <;> first | trivial | omega]
  apply stepStar_trans (ddrain p 2 0 1 (2*g))
  rw [show (⟨2+1+3*p, 0, 0, 1+2*p, 2*g⟩ : Q) = ⟨B+1+g, 0, 0, 1+2*p, 0+2*g⟩ from by
    simp only [Prod.mk.injEq]; and_intros <;> first | trivial | omega]
  apply stepStar_trans (edrain g (B+1) 0 (1+2*p) 0)
  apply stepStar_trans (bdrain0 (2*g) B 0 (1+2*p))
  apply stepStar_trans (cdrain0 (B+1+2*g) 0 ((1+2*p)+2*(2*g)))
  apply stepStar_trans (fdrain ((1+2*p)+2*(2*g)+(B+1+2*g)) (0+(B+1+2*g)) 0)
  rw [show (⟨0, 0, 0+(B+1+2*g), 0, 0+((1+2*p)+2*(2*g)+(B+1+2*g))⟩ : Q)
      = ⟨0, 0, 3+3*p+g, 0, 4+5*p+5*g⟩ from by simp only [Prod.mk.injEq]; and_intros <;> first | trivial | omega]; finish

/-- Canonical advance for `c` even, `e` odd:
`(0,0,2p+2,0,2p+2g+1) ⊢⁺ (0,0,3+3p+g,0,5+5p+5g)`. -/
theorem macroE1 (p g : ℕ) (hg : g ≤ 3*p+2) :
    (⟨0, 0, 2*p+2, 0, 2*p+2*g+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 3+3*p+g, 0, 5+5*p+5*g⟩ := by
  obtain ⟨B, hB⟩ : ∃ B, 3+3*p = B+1+g := ⟨3+3*p-1-g, by omega⟩
  apply stepPlus_stepStar_stepPlus (openA (2*p) (2*p+2*g+1))
  rw [show (⟨3, 0, 2*p, 1, 2*p+2*g+1⟩ : Q) = ⟨2+1, 0, 0+2*p, 1, (2*g+1)+2*p⟩ from by
    simp only [Prod.mk.injEq]; and_intros <;> first | trivial | omega]
  apply stepStar_trans (ddrain p 2 0 1 (2*g+1))
  rw [show (⟨2+1+3*p, 0, 0, 1+2*p, 2*g+1⟩ : Q) = ⟨B+1+g, 0, 0, 1+2*p, 1+2*g⟩ from by
    simp only [Prod.mk.injEq]; and_intros <;> first | trivial | omega]
  apply stepStar_trans (edrain g (B+1) 0 (1+2*p) 1)
  apply stepStar_trans (bdrain1 (2*g) B 0 (1+2*p))
  apply stepStar_trans (cdrain1 (B+1+2*g) 0 ((1+2*p)+2*(2*g)))
  apply stepStar_trans (fdrain ((1+2*p)+2*(2*g)+(B+1+2*g)) (0+(B+1+2*g)) 1)
  rw [show (⟨0, 0, 0+(B+1+2*g), 0, 1+((1+2*p)+2*(2*g)+(B+1+2*g))⟩ : Q)
      = ⟨0, 0, 3+3*p+g, 0, 5+5*p+5*g⟩ from by simp only [Prod.mk.injEq]; and_intros <;> first | trivial | omega]; finish

/-- Canonical advance for `c` odd, `e` even:
`(0,0,2p+3,0,2p+2g) ⊢⁺ (0,0,4+3p+g,0,4+5p+5g)`, `g ≥ 1`. -/
theorem macroO0 (p g : ℕ) (hg1 : 1 ≤ g) (hg : g ≤ 3*p+4) :
    (⟨0, 0, 2*p+3, 0, 2*p+2*g⟩ : Q) [fm]⊢⁺ ⟨0, 0, 4+3*p+g, 0, 4+5*p+5*g⟩ := by
  obtain ⟨g', rfl⟩ : ∃ g', g = g'+1 := ⟨g-1, by omega⟩
  obtain ⟨B, hB⟩ : ∃ B, 4+3*p = B+1+g' := ⟨4+3*p-1-g', by omega⟩
  apply stepPlus_stepStar_stepPlus (openA (2*p+1) (2*p+2*(g'+1)))
  rw [show (⟨3, 0, 2*p+1, 1, 2*p+2*(g'+1)⟩ : Q) = ⟨2+1, 0, 1+2*p, 1, (2*g'+2)+2*p⟩ from by
    simp only [Prod.mk.injEq]; and_intros <;> first | trivial | omega]
  apply stepStar_trans (ddrain p 2 1 1 (2*g'+2))
  rw [show (⟨2+1+3*p, 0, 1, 1+2*p, 2*g'+2⟩ : Q) = ⟨(2+3*p)+1, 0, 1, 1+2*p, 2*g'+2⟩ from by
    simp only [Prod.mk.injEq]; and_intros <;> first | trivial | omega]
  apply stepStar_trans (cone (2+3*p) (1+2*p) (2*g'))
  rw [show (⟨2+3*p+2, 1, 0, 1+2*p+1, 2*g'⟩ : Q) = ⟨B+1+g', 1, 0, 2+2*p, 0+2*g'⟩ from by
    simp only [Prod.mk.injEq]; and_intros <;> first | trivial | omega]
  apply stepStar_trans (edrain g' (B+1) 1 (2+2*p) 0)
  rw [show (⟨B+1, 1+2*g', 0, 2+2*p, 0⟩ : Q) = ⟨B+1, 0+(1+2*g'), 0, 2+2*p, 0⟩ from by
    simp only [Prod.mk.injEq]; and_intros <;> first | trivial | omega]
  apply stepStar_trans (bdrain0 (1+2*g') B 0 (2+2*p))
  apply stepStar_trans (cdrain0 (B+1+(1+2*g')) 0 ((2+2*p)+2*(1+2*g')))
  apply stepStar_trans (fdrain ((2+2*p)+2*(1+2*g')+(B+1+(1+2*g'))) (0+(B+1+(1+2*g'))) 0)
  rw [show (⟨0, 0, 0+(B+1+(1+2*g')), 0, 0+((2+2*p)+2*(1+2*g')+(B+1+(1+2*g')))⟩ : Q)
      = ⟨0, 0, 4+3*p+(g'+1), 0, 4+5*p+5*(g'+1)⟩ from by
    simp only [Prod.mk.injEq]; and_intros <;> first | trivial | omega]; finish

/-- Canonical advance for `c` odd, `e` odd:
`(0,0,2p+3,0,2p+2g+1) ⊢⁺ (0,0,4+3p+g,0,5+5p+5g)`, `g ≥ 1`. -/
theorem macroO1 (p g : ℕ) (hg1 : 1 ≤ g) (hg : g ≤ 3*p+4) :
    (⟨0, 0, 2*p+3, 0, 2*p+2*g+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 4+3*p+g, 0, 5+5*p+5*g⟩ := by
  obtain ⟨g', rfl⟩ : ∃ g', g = g'+1 := ⟨g-1, by omega⟩
  obtain ⟨B, hB⟩ : ∃ B, 4+3*p = B+1+g' := ⟨4+3*p-1-g', by omega⟩
  apply stepPlus_stepStar_stepPlus (openA (2*p+1) (2*p+2*(g'+1)+1))
  rw [show (⟨3, 0, 2*p+1, 1, 2*p+2*(g'+1)+1⟩ : Q) = ⟨2+1, 0, 1+2*p, 1, (2*g'+3)+2*p⟩ from by
    simp only [Prod.mk.injEq]; and_intros <;> first | trivial | omega]
  apply stepStar_trans (ddrain p 2 1 1 (2*g'+3))
  rw [show (⟨2+1+3*p, 0, 1, 1+2*p, 2*g'+3⟩ : Q) = ⟨(2+3*p)+1, 0, 1, 1+2*p, (2*g'+1)+2⟩ from by
    simp only [Prod.mk.injEq]; and_intros <;> first | trivial | omega]
  apply stepStar_trans (cone (2+3*p) (1+2*p) (2*g'+1))
  rw [show (⟨2+3*p+2, 1, 0, 1+2*p+1, 2*g'+1⟩ : Q) = ⟨B+1+g', 1, 0, 2+2*p, 1+2*g'⟩ from by
    simp only [Prod.mk.injEq]; and_intros <;> first | trivial | omega]
  apply stepStar_trans (edrain g' (B+1) 1 (2+2*p) 1)
  rw [show (⟨B+1, 1+2*g', 0, 2+2*p, 1⟩ : Q) = ⟨B+1, 0+(1+2*g'), 0, 2+2*p, 1⟩ from by
    simp only [Prod.mk.injEq]; and_intros <;> first | trivial | omega]
  apply stepStar_trans (bdrain1 (1+2*g') B 0 (2+2*p))
  apply stepStar_trans (cdrain1 (B+1+(1+2*g')) 0 ((2+2*p)+2*(1+2*g')))
  apply stepStar_trans (fdrain ((2+2*p)+2*(1+2*g')+(B+1+(1+2*g'))) (0+(B+1+(1+2*g'))) 1)
  rw [show (⟨0, 0, 0+(B+1+(1+2*g')), 0, 1+((2+2*p)+2*(1+2*g')+(B+1+(1+2*g')))⟩ : Q)
      = ⟨0, 0, 4+3*p+(g'+1), 0, 5+5*p+5*(g'+1)⟩ from by
    simp only [Prod.mk.injEq]; and_intros <;> first | trivial | omega]; finish

/-- Every canonical state `(0,0,C,0,E)` with `2 ≤ C`, `C ≤ E` and `4C ≥ E+3`
advances to another such canonical state. -/
theorem advance (C E : ℕ) (h2 : 2 ≤ C) (hEC : C ≤ E) (h4 : 4*C ≥ E+3) :
    ∃ C' E', 2 ≤ C' ∧ C' ≤ E' ∧ 4*C' ≥ E'+3 ∧
      (⟨0, 0, C, 0, E⟩ : Q) [fm]⊢⁺ ⟨0, 0, C', 0, E'⟩ := by
  obtain ⟨p, hp | hp⟩ := Nat.even_or_odd' C <;>
    obtain ⟨h, hr | hr⟩ := Nat.even_or_odd' E
  · -- C even, E even
    obtain ⟨p, rfl⟩ : ∃ p', p = p'+1 := ⟨p-1, by omega⟩
    obtain ⟨g, rfl⟩ : ∃ g, h = p+g := ⟨h-p, by omega⟩
    refine ⟨3+3*p+g, 4+5*p+5*g, by omega, by omega, by omega, ?_⟩
    rw [show C = 2*p+2 from by omega, show E = 2*p+2*g from by omega]
    exact macroE0 p g (by omega)
  · -- C even, E odd
    obtain ⟨p, rfl⟩ : ∃ p', p = p'+1 := ⟨p-1, by omega⟩
    obtain ⟨g, rfl⟩ : ∃ g, h = p+g := ⟨h-p, by omega⟩
    refine ⟨3+3*p+g, 5+5*p+5*g, by omega, by omega, by omega, ?_⟩
    rw [show C = 2*p+2 from by omega, show E = 2*p+2*g+1 from by omega]
    exact macroE1 p g (by omega)
  · -- C odd, E even
    obtain ⟨p, rfl⟩ : ∃ p', p = p'+1 := ⟨p-1, by omega⟩
    obtain ⟨g, rfl⟩ : ∃ g, h = p+g := ⟨h-p, by omega⟩
    refine ⟨4+3*p+g, 4+5*p+5*g, by omega, by omega, by omega, ?_⟩
    rw [show C = 2*p+3 from by omega, show E = 2*p+2*g from by omega]
    exact macroO0 p g (by omega) (by omega)
  · -- C odd, E odd
    obtain ⟨p, rfl⟩ : ∃ p', p = p'+1 := ⟨p-1, by omega⟩
    obtain ⟨g, rfl⟩ : ∃ g, h = p+g := ⟨h-p, by omega⟩
    refine ⟨4+3*p+g, 5+5*p+5*g, by omega, by omega, by omega, ?_⟩
    rw [show C = 2*p+3 from by omega, show E = 2*p+2*g+1 from by omega]
    exact macroO1 p g (by omega) (by omega)

/-- Opening: `c₀` reaches the first canonical state `(0,0,2,0,5)`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 2, 0, 5⟩ : Q) := by
  execute fm 11

/-- The machine does not halt. -/
theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts bootstrap
  apply progress_nonhalt (fun q => ∃ C E, 2 ≤ C ∧ C ≤ E ∧ 4*C ≥ E+3 ∧ q = (⟨0, 0, C, 0, E⟩ : Q))
  · rintro q ⟨C, E, h2, hEC, h4, rfl⟩
    obtain ⟨C', E', h2', hEC', h4', htr⟩ := advance C E h2 hEC h4
    exact ⟨⟨0, 0, C', 0, E'⟩, ⟨C', E', h2', hEC', h4', rfl⟩, htr⟩
  · exact ⟨2, 5, by omega, by omega, by omega, rfl⟩

end Sz23_694_unofficial_262
