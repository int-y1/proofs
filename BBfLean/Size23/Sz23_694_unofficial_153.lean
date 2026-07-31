import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #153: [14/15, 1/12, 63/2, 11/3, 5/7, 2/11]

Vector representation:
```
 1 -1 -1  1  0
-2 -1  0  0  0
-1  2  0  1  0
 0 -1  0  0  1
 0  0  1 -1  0
 1  0  0  0 -1
```

This Fractran program may be a Cryptid. It most likely does NOT halt.

## Orbit structure

The orbit runs through a single canonical family `(0, 0, 0, D, E)` carrying an
exponentially growing "size" register `D` (register `4`) and a slowly-growing
carry/counter `E` (register `5`). Every canonical state maps to the next by a
clean macro-step whose result depends only on `D mod 5` (the proof path also
splits on `D mod 2`). Writing `D' , E'` for the next canonical state:

* `D ≡ 0 (mod 5)` : `D' = ⌈8D/5⌉`, `E += 1`
* `D ≡ 1 (mod 5)` : `E += 2`
* `D ≡ 2 (mod 5)` : `E += 3`
* `D ≡ 3 (mod 5)` : `E -= 1`   (the sole `E`-decreasing branch)
* `D ≡ 4 (mod 5)` : `E += 0`

So `D` is transformed by a "multiply-by-8/5" odometer and grows by a factor of
about `8/5 ≈ 1.6` at every macro-step, while the carry `E` accumulates the
increments `+1 / +2 / +3 / -1 / 0` selected by `D mod 5`. The machine HALTS iff it
ever reaches a canonical state with `E = 0`, because then the kick-off rule `R6`
(which needs `e ≥ 1` to drain the size register into the working registers) cannot
fire and the orbit gets stuck at `(0,0,D,0,0)`.

## Why it is a Cryptid

Because `D` grows by a factor `8/5` at every step, `D → ∞` and the orbit almost
certainly never halts; the only halting route is for the carry `E` to hit `0` on a
`D ≡ 3 (mod 5)` step, the sole step that decreases `E`. Which residue class the
current `D` falls into is governed by the base-`5` digits produced by an `8/5`-map
orbit — number-theoretically as unpredictable as a Collatz orbit, with no
elementary invariant. Empirically the residues `D mod 5` equidistribute (each
`≈ 0.20` over `2·10⁵` macro-steps), so `E` has a positive average drift of about
`+1` per macro-step; simulating `2·10⁵` macro-steps (during which `D` grows past
`4·10⁴` decimal digits) `E` climbs steadily to about `2·10⁵` and never drops below
its initial value `2`. The program therefore most likely does NOT halt, but a
rigorous non-halting proof would require controlling the residue distribution of
an `8/5`-map orbit, which is intractable, so it is treated as a Cryptid.

## What is proven (essentially complete high-level rules)

The lemmas below cover EVERY canonical state (all ten classes of `D mod 10`, hence
all five residue classes of `D mod 5`), so they simulate the machine
canonical-to-canonical for arbitrarily long; the only thing left unproven is that
the carry `E` stays positive on `D ≡ 3 (mod 5)` steps forever.

* `bootstrap` : `c₀ ⊢* (0,0,0,1,2)`, the first canonical state covered by the macros.
* `macro0 … macro9` : the canonical → next-canonical macro-steps for
  `D ≡ 0 … 9 (mod 10)` respectively — the complete transition table.

The macro-steps are assembled from the reusable phase lemmas `drain5` (the `R5`
register-transfer draining `D` into `c`), `super` (the `R3,R1,R1` super-round that
consumes `c` in pairs while rebuilding `a` and `d`), `blockB0` / `blockB1` (the
`R3,R2,R2` / `R2,R3,R2` carry-drain super-rounds that consume `a` five at a time)
and `drain4` (the `R4` drain moving the residual `b` into `e`).

Author: Claude Opus 4.8
Tokens used: 157897
-/

namespace Sz23_694_unofficial_153

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+1, b, c, d+1, e⟩
  | ⟨a+2, b+1, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+2, c, d+1, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a+1, b, c, d, e⟩
  | _ => none

/-- Register-transfer drain (`R5` repeated): with `a = b = 0`, every unit of `d` is
moved into `c`. -/
theorem drain5 : ∀ D c e, (⟨0, 0, c, D, e⟩ : Q) [fm]⊢* ⟨0, 0, c+D, 0, e⟩ := by
  intro D; induction D with
  | zero => intro c e; rw [show c+0 = c from by ring]; finish
  | succ D ih =>
    intro c e
    step fm
    apply stepStar_trans (ih (c+1) e)
    rw [show (c+1)+D = c+(D+1) from by ring]; finish

/-- Super-round (`R3,R1,R1` repeated): with `b = 0`, every two units of `c` add one
to `a` and three to `d`; the leftover `r` of `c` is preserved. -/
theorem super : ∀ k a r d e, (⟨a+1, 0, 2*k+r, d, e⟩ : Q) [fm]⊢* ⟨a+1+k, 0, r, d+3*k, e⟩ := by
  intro k; induction k with
  | zero =>
    intro a r d e
    rw [show 2*0+r = r from by ring, show a+1+0 = a+1 from by ring, show d+3*0 = d from by ring]
    finish
  | succ k ih =>
    intro a r d e
    rw [show 2*(k+1)+r = (2*k+r)+1+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (a+1) r (d+3) e)
    rw [show a+1+1+k = a+1+(k+1) from by ring, show (d+3)+3*k = d+3*(k+1) from by ring]; finish

/-- Carry-drain super-round with `b = 0` (`R3,R2,R2` repeated): every five units of
`a` add one to `d`. -/
theorem blockB0 : ∀ g a d e, (⟨5*g+a, 0, 0, d, e⟩ : Q) [fm]⊢* ⟨a, 0, 0, d+g, e⟩ := by
  intro g; induction g with
  | zero => intro a d e; rw [show 5*0+a = a from by ring, show d+0 = d from by ring]; finish
  | succ g ih =>
    intro a d e
    rw [show 5*(g+1)+a = ((5*g+a)+2+2)+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih a (d+1) e)
    rw [show (d+1)+g = d+(g+1) from by ring]; finish

/-- Carry-drain super-round with `b = 1` (`R2,R3,R2` repeated): every five units of
`a` add one to `d`, preserving the single unit of `b`. -/
theorem blockB1 : ∀ g a d e, (⟨5*g+a, 1, 0, d, e⟩ : Q) [fm]⊢* ⟨a, 1, 0, d+g, e⟩ := by
  intro g; induction g with
  | zero => intro a d e; rw [show 5*0+a = a from by ring, show d+0 = d from by ring]; finish
  | succ g ih =>
    intro a d e
    rw [show 5*(g+1)+a = ((5*g+a)+2+1)+2 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih a (d+1) e)
    rw [show (d+1)+g = d+(g+1) from by ring]; finish

/-- Register-transfer drain (`R4` repeated): with `a = c = 0`, every unit of `b` is
moved into `e`. -/
theorem drain4 : ∀ b d e, (⟨0, b, 0, d, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, d, e+b⟩ := by
  intro b; induction b with
  | zero => intro d e; rw [show e+0 = e from by ring]; finish
  | succ b ih =>
    intro d e
    step fm
    apply stepStar_trans (ih d (e+1))
    rw [show (e+1)+b = e+(b+1) from by ring]; finish

/-- `D ≡ 0 (mod 10)`: `(0,0,0,10j,f+1) ⊢⁺ (0,0,0,16j+1,f+2)`. -/
theorem macro0 : ∀ j f, (⟨0, 0, 0, 10*j, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 16*j+1, f+2⟩ := by
  intro j f
  apply stepStar_stepPlus_stepPlus (drain5 (10*j) 0 (f+1))
  simp only [Nat.zero_add]
  step fm
  rw [show 10*j = 2*(5*j) from by ring]
  apply stepStar_trans (super (5*j) 0 0 0 f)
  simp only [Nat.zero_add]
  rw [show 1+5*j = 5*j+1 from by ring]
  apply stepStar_trans (blockB0 j 1 (3*(5*j)) f)
  step fm
  apply stepStar_trans (drain4 2 (3*(5*j)+j+1) f)
  rw [show 3*(5*j)+j+1 = 16*j+1 from by ring]; finish

/-- `D ≡ 1 (mod 10)`: `(0,0,0,10j+1,f+1) ⊢⁺ (0,0,0,16j+3,f+3)`. -/
theorem macro1 : ∀ j f, (⟨0, 0, 0, 10*j+1, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 16*j+3, f+3⟩ := by
  intro j f
  apply stepStar_stepPlus_stepPlus (drain5 (10*j+1) 0 (f+1))
  simp only [Nat.zero_add]
  step fm
  rw [show 10*j+1 = 2*(5*j)+1 from by ring]
  apply stepStar_trans (super (5*j) 0 1 0 f)
  simp only [Nat.zero_add]
  rw [show 1+5*j = 5*j+1 from by ring]
  step fm; step fm
  apply stepStar_trans (blockB1 j 1 (3*(5*j)+2) f)
  step fm
  apply stepStar_trans (drain4 3 (3*(5*j)+2+j+1) f)
  rw [show 3*(5*j)+2+j+1 = 16*j+3 from by ring]; finish

/-- `D ≡ 2 (mod 10)`: `(0,0,0,10j+2,f+1) ⊢⁺ (0,0,0,16j+5,f+4)`. -/
theorem macro2 : ∀ j f, (⟨0, 0, 0, 10*j+2, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 16*j+5, f+4⟩ := by
  intro j f
  apply stepStar_stepPlus_stepPlus (drain5 (10*j+2) 0 (f+1))
  simp only [Nat.zero_add]
  step fm
  rw [show 10*j+2 = 2*(5*j+1) from by ring]
  apply stepStar_trans (super (5*j+1) 0 0 0 f)
  simp only [Nat.zero_add]
  rw [show 1+(5*j+1) = 5*j+2 from by ring]
  apply stepStar_trans (blockB0 j 2 (3*(5*j+1)) f)
  step fm; step fm
  apply stepStar_trans (drain4 4 (3*(5*j+1)+j+2) f)
  rw [show 3*(5*j+1)+j+2 = 16*j+5 from by ring]; finish

/-- `D ≡ 3 (mod 10)`: `(0,0,0,10j+3,f+1) ⊢⁺ (0,0,0,16j+5,f)`. -/
theorem macro3 : ∀ j f, (⟨0, 0, 0, 10*j+3, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 16*j+5, f⟩ := by
  intro j f
  apply stepStar_stepPlus_stepPlus (drain5 (10*j+3) 0 (f+1))
  simp only [Nat.zero_add]
  step fm
  rw [show 10*j+3 = 2*(5*j+1)+1 from by ring]
  apply stepStar_trans (super (5*j+1) 0 1 0 f)
  simp only [Nat.zero_add]
  rw [show 1+(5*j+1) = 5*j+2 from by ring]
  step fm; step fm
  apply stepStar_trans (blockB1 j 2 (3*(5*j+1)+2) f)
  step fm
  rw [show 3*(5*j+1)+2+j = 16*j+5 from by ring]; finish

/-- `D ≡ 4 (mod 10)`: `(0,0,0,10j+4,f+1) ⊢⁺ (0,0,0,16j+7,f+1)`. -/
theorem macro4 : ∀ j f, (⟨0, 0, 0, 10*j+4, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 16*j+7, f+1⟩ := by
  intro j f
  apply stepStar_stepPlus_stepPlus (drain5 (10*j+4) 0 (f+1))
  simp only [Nat.zero_add]
  step fm
  rw [show 10*j+4 = 2*(5*j+2) from by ring]
  apply stepStar_trans (super (5*j+2) 0 0 0 f)
  simp only [Nat.zero_add]
  rw [show 1+(5*j+2) = 5*j+3 from by ring]
  apply stepStar_trans (blockB0 j 3 (3*(5*j+2)) f)
  step fm; step fm
  apply stepStar_trans (drain4 1 (3*(5*j+2)+j+1) f)
  rw [show 3*(5*j+2)+j+1 = 16*j+7 from by ring]; finish

/-- `D ≡ 5 (mod 10)`: `(0,0,0,10j+5,f+1) ⊢⁺ (0,0,0,16j+9,f+2)`. -/
theorem macro5 : ∀ j f, (⟨0, 0, 0, 10*j+5, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 16*j+9, f+2⟩ := by
  intro j f
  apply stepStar_stepPlus_stepPlus (drain5 (10*j+5) 0 (f+1))
  simp only [Nat.zero_add]
  step fm
  rw [show 10*j+5 = 2*(5*j+2)+1 from by ring]
  apply stepStar_trans (super (5*j+2) 0 1 0 f)
  simp only [Nat.zero_add]
  rw [show 1+(5*j+2) = 5*j+3 from by ring]
  step fm; step fm
  apply stepStar_trans (blockB1 j 3 (3*(5*j+2)+2) f)
  step fm; step fm
  apply stepStar_trans (drain4 2 (3*(5*j+2)+2+j+1) f)
  rw [show 3*(5*j+2)+2+j+1 = 16*j+9 from by ring]; finish

/-- `D ≡ 6 (mod 10)`: `(0,0,0,10j+6,f+1) ⊢⁺ (0,0,0,16j+11,f+3)`. -/
theorem macro6 : ∀ j f, (⟨0, 0, 0, 10*j+6, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 16*j+11, f+3⟩ := by
  intro j f
  apply stepStar_stepPlus_stepPlus (drain5 (10*j+6) 0 (f+1))
  simp only [Nat.zero_add]
  step fm
  rw [show 10*j+6 = 2*(5*j+3) from by ring]
  apply stepStar_trans (super (5*j+3) 0 0 0 f)
  simp only [Nat.zero_add]
  rw [show 1+(5*j+3) = 5*j+4 from by ring]
  apply stepStar_trans (blockB0 j 4 (3*(5*j+3)) f)
  step fm; step fm; step fm
  apply stepStar_trans (drain4 3 (3*(5*j+3)+j+2) f)
  rw [show 3*(5*j+3)+j+2 = 16*j+11 from by ring]; finish

/-- `D ≡ 7 (mod 10)`: `(0,0,0,10j+7,f+1) ⊢⁺ (0,0,0,16j+13,f+4)`. -/
theorem macro7 : ∀ j f, (⟨0, 0, 0, 10*j+7, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 16*j+13, f+4⟩ := by
  intro j f
  apply stepStar_stepPlus_stepPlus (drain5 (10*j+7) 0 (f+1))
  simp only [Nat.zero_add]
  step fm
  rw [show 10*j+7 = 2*(5*j+3)+1 from by ring]
  apply stepStar_trans (super (5*j+3) 0 1 0 f)
  simp only [Nat.zero_add]
  rw [show 1+(5*j+3) = 5*j+4 from by ring]
  step fm; step fm
  apply stepStar_trans (blockB1 j 4 (3*(5*j+3)+2) f)
  step fm; step fm; step fm
  apply stepStar_trans (drain4 4 (3*(5*j+3)+2+j+2) f)
  rw [show 3*(5*j+3)+2+j+2 = 16*j+13 from by ring]; finish

/-- `D ≡ 8 (mod 10)`: `(0,0,0,10j+8,f+1) ⊢⁺ (0,0,0,16j+13,f)`. -/
theorem macro8 : ∀ j f, (⟨0, 0, 0, 10*j+8, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 16*j+13, f⟩ := by
  intro j f
  apply stepStar_stepPlus_stepPlus (drain5 (10*j+8) 0 (f+1))
  simp only [Nat.zero_add]
  step fm
  rw [show 10*j+8 = 2*(5*j+4) from by ring]
  apply stepStar_trans (super (5*j+4) 0 0 0 f)
  simp only [Nat.zero_add]
  rw [show 1+(5*j+4) = 5*(j+1) from by ring]
  apply stepStar_trans (blockB0 (j+1) 0 (3*(5*j+4)) f)
  rw [show 3*(5*j+4)+(j+1) = 16*j+13 from by ring]; finish

/-- `D ≡ 9 (mod 10)`: `(0,0,0,10j+9,f+1) ⊢⁺ (0,0,0,16j+15,f+1)`. -/
theorem macro9 : ∀ j f, (⟨0, 0, 0, 10*j+9, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 16*j+15, f+1⟩ := by
  intro j f
  apply stepStar_stepPlus_stepPlus (drain5 (10*j+9) 0 (f+1))
  simp only [Nat.zero_add]
  step fm
  rw [show 10*j+9 = 2*(5*j+4)+1 from by ring]
  apply stepStar_trans (super (5*j+4) 0 1 0 f)
  simp only [Nat.zero_add]
  rw [show 1+(5*j+4) = 5*j+5 from by ring]
  step fm; step fm
  rw [show 5*j+5 = 5*(j+1) from by ring]
  apply stepStar_trans (blockB1 (j+1) 0 (3*(5*j+4)+2) f)
  apply stepStar_trans (drain4 1 (3*(5*j+4)+2+(j+1)) f)
  rw [show 3*(5*j+4)+2+(j+1) = 16*j+15 from by ring]; finish

/-- Opening: `c₀` reaches the first canonical state `(0,0,0,1,2)`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 0, 1, 2⟩ : Q) := by
  execute fm 3

end Sz23_694_unofficial_153
