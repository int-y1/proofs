import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #26: [1/15, 49/3, 81/77, 10/49, 33/2]

Vector representation:
```
 0 -1 -1  0  0
 0 -1  0  2  0
 0  4  0 -1 -1
 1  0  1 -2  0
-1  1  0  0  1
```

This Fractran program may be a Cryptid.

## Orbit structure

The orbit runs through a single canonical family `(a, 0, c, 0, 0)` carrying a
counter `c` (register `3`) and its "gap" `g = a - c ≥ 1` above `c`. Writing a
canonical state as `(g+c, 0, c, 0, 0)`, every canonical state maps to the next by
a clean macro-step whose branch depends only on the parity of `c`:

* `c` odd  (`c = 2n+1`) : `(g+c,0,c,0,0) ⊢⁺ ((g-1)+c',0,c',0,0)`  (`c ↦ (7c+9)/2`, `g -= 1`)
* `c` even (`c = 2m+2`) : `(g+c,0,c,0,0) ⊢⁺ ((g+3)+c',0,c',0,0)`  (`c ↦ (7c-2)/2`, `g += 3`)

So `c` is transformed by a "multiply-by-7/2" Collatz-like map and grows by a
factor of about `7/2` every macro-step, while the gap `g` accumulates the
increments `-1 / +3` selected by the parity of the current `c`. The machine HALTS
iff it ever reaches a canonical state with `g = 1` and `c` odd, since then the
odd macro-step lands on a gap-`0` state `(c',0,c',0,0)`, whose `R5`/`R1` drain
empties both registers simultaneously and the orbit gets stuck at `(0,0,0,0,e)`.

## Why it is a Cryptid

Because `c` grows by a factor `7/2` at every step, `c → ∞` and the orbit almost
certainly never halts; the only halting route is for the gap `g` to hit `1`
exactly on an odd-`c` step. `g` decreases (by one) precisely on odd-`c` steps and
increases (by three) on even-`c` steps, so a maximal run of consecutive decreases
has length equal to the number of leading odd steps, governed by the `2`-adic
structure of a `7/2`-Collatz orbit — number-theoretically unpredictable, with no
elementary invariant. Empirically the parities of `c` equidistribute, so `g` has
average drift `+1` per macro-step; simulating `2·10⁵` macro-steps (during which
`c` grows past `3.6·10⁵` bits) `g` climbs steadily to about `2·10⁵`, the longest
run of consecutive odd steps is `15`, and after the first ten steps `g` never
returns near the trap. The program therefore most likely does NOT halt, but a
rigorous non-halting proof would require controlling the parity distribution of a
`7/2`-Collatz orbit, which is intractable, so it is treated as a Cryptid.

## What is proven (essentially complete high-level rules)

The lemmas below cover EVERY canonical state (both parity classes of `c` and every
gap `g ≥ 1`), so they simulate the machine canonical-to-canonical for arbitrarily
long; the only thing left unproven is that the gap `g` stays `≥ 2` on odd-`c`
steps forever.

* `bootstrap` : `c₀ ⊢* (4,0,1,0,0)`, the first canonical state covered by the macros.
* `oddmacro` / `evenmacro` : the canonical → next-canonical macro-steps for odd and
  even `c` respectively — the complete transition table.

The macro-steps are assembled from the reusable phase lemmas `r4drain` (the `R4`
register-transfer draining `d` into `a` and `c`), `gather` (the `R5,R1` drain
moving `c` into `e`), `r2drain` (the `R2` drain moving `b` into `d`), `r1drain`
(the `R1` drain of `b` against `c`) and `edrain` (the `R3,R2,R2,R2,R2` super-round
pumping `e` into `d`).

Author: Claude Opus 4.8
Tokens used: 102779
-/

namespace Sz23_694_unofficial_26

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d+2, e⟩
  | ⟨a, b, c, d+1, e+1⟩ => some ⟨a, b+4, c, d, e⟩
  | ⟨a, b, c, d+2, e⟩ => some ⟨a+1, b, c+1, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d, e+1⟩
  | _ => none

/-- Register-transfer drain (`R4` repeated): with `b = e = 0`, every two units of
`d` are moved, adding one to `a` and one to `c`. -/
theorem r4drain : ∀ k a c d, (⟨a, 0, c, d+2*k, 0⟩ : Q) [fm]⊢* ⟨a+k, 0, c+k, d, 0⟩ := by
  intro k; induction k with
  | zero => intro a c d; rw [show d+2*0 = d from by ring, show a+0 = a from by ring,
      show c+0 = c from by ring]; finish
  | succ k ih =>
    intro a c d
    rw [show d+2*(k+1) = (d+2*k)+2 from by ring]
    step fm
    apply stepStar_trans (ih (a+1) (c+1) d)
    rw [show (a+1)+k = a+(k+1) from by ring, show (c+1)+k = c+(k+1) from by ring]; finish

/-- Register-transfer drain (`R5,R1` repeated): with `b = d = 0`, every unit of `c`
is moved into `e`, decrementing `a`. -/
theorem gather : ∀ k a e, (⟨a+k, 0, k, 0, e⟩ : Q) [fm]⊢* ⟨a, 0, 0, 0, e+k⟩ := by
  intro k; induction k with
  | zero => intro a e; rw [show a+0 = a from by ring, show e+0 = e from by ring]; finish
  | succ k ih =>
    intro a e
    step fm; step fm
    apply stepStar_trans (ih a (e+1))
    rw [show (e+1)+k = e+(k+1) from by ring]; finish

/-- Drain (`R2` repeated): with `c = 0`, every unit of `b` is moved into `d`,
adding two to `d`. -/
theorem r2drain : ∀ b a d e, (⟨a, b, 0, d, e⟩ : Q) [fm]⊢* ⟨a, 0, 0, d+2*b, e⟩ := by
  intro b; induction b with
  | zero => intro a d e; rw [show d+2*0 = d from by ring]; finish
  | succ b ih =>
    intro a d e
    step fm
    apply stepStar_trans (ih a (d+2) e)
    rw [show (d+2)+2*b = d+2*(b+1) from by ring]; finish

/-- Drain (`R1` repeated): with matching `b` and `c`, every unit of `b` cancels one
unit of `c`. -/
theorem r1drain : ∀ b a c d e, (⟨a, b, c+b, d, e⟩ : Q) [fm]⊢* ⟨a, 0, c, d, e⟩ := by
  intro b; induction b with
  | zero => intro a c d e; rw [show c+0 = c from by ring]; finish
  | succ b ih =>
    intro a c d e
    rw [show c+(b+1) = (c+b)+1 from by ring]
    step fm
    apply stepStar_trans (ih a c d e); finish

/-- Super-round (`R3` then four `R2`): with `b = c = 0`, every unit of `e` moves
into `d` with a net gain of seven (`R3` adds two to `b` per... `+4`, four `R2`
convert to `+8`, at the cost of one `d` and one `e`). -/
theorem edrain : ∀ e A d, (⟨A, 0, 0, d+1, e⟩ : Q) [fm]⊢* ⟨A, 0, 0, d+1+7*e, 0⟩ := by
  intro e; induction e with
  | zero => intro A d; rw [show d+1+7*0 = d+1 from by ring]; finish
  | succ k ih =>
    intro A d
    step fm
    apply stepStar_trans (r2drain 4 A d k)
    rw [show d+2*4 = (d+7)+1 from by ring]
    apply stepStar_trans (ih A (d+7))
    rw [show (d+7)+1+7*k = d+1+7*(k+1) from by ring]; finish

/-- Macro-step for `c` odd (`c = 2n+1`):
`((g+1)+(2n+1),0,2n+1,0,0) ⊢⁺ (g+(7n+8),0,7n+8,0,0)`. -/
theorem oddmacro : ∀ G n,
    (⟨(G+1)+(2*n+1), 0, 2*n+1, 0, 0⟩ : Q) [fm]⊢⁺ ⟨G+(7*n+8), 0, 7*n+8, 0, 0⟩ := by
  intro G n
  apply stepStar_stepPlus_stepPlus (gather (2*n+1) (G+1) 0)
  rw [show (0:ℕ)+(2*n+1) = 2*n+1 from by ring]
  step fm; step fm
  apply stepStar_trans (edrain (2*n+2) G 1)
  rw [show (1:ℕ)+1+7*(2*n+2) = 0+2*(7*n+8) from by ring]
  apply stepStar_trans (r4drain (7*n+8) G 0 0)
  rw [show (0:ℕ)+(7*n+8) = 7*n+8 from by ring]; finish

/-- Macro-step for `c` even (`c = 2m+2`):
`((g+1)+(2m+2),0,2m+2,0,0) ⊢⁺ ((g+4)+(7m+6),0,7m+6,0,0)`. -/
theorem evenmacro : ∀ G m,
    (⟨(G+1)+(2*m+2), 0, 2*m+2, 0, 0⟩ : Q) [fm]⊢⁺ ⟨(G+4)+(7*m+6), 0, 7*m+6, 0, 0⟩ := by
  intro G m
  apply stepStar_stepPlus_stepPlus (gather (2*m+2) (G+1) 0)
  rw [show (0:ℕ)+(2*m+2) = 2*m+2 from by ring]
  step fm; step fm
  apply stepStar_trans (edrain (2*m+3) G 1)
  rw [show (1:ℕ)+1+7*(2*m+3) = 1+2*(7*m+11) from by ring]
  apply stepStar_trans (r4drain (7*m+11) G 0 1)
  rw [show G+(7*m+11) = (G+7*m+10)+1 from by ring,
    show (0:ℕ)+(7*m+11) = (7*m+10)+1 from by ring]
  step fm; step fm; step fm
  rw [show 7*m+10 = (7*m+6)+4 from by ring]
  apply stepStar_trans (r1drain 4 (G+7*m+10) (7*m+6) 0 0)
  rw [show (G+4)+(7*m+6) = G+7*m+10 from by ring]; finish

/-- Opening: `c₀` reaches the first canonical state `(4,0,1,0,0)`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨4, 0, 1, 0, 0⟩ : Q) := by
  execute fm 19

end Sz23_694_unofficial_26
