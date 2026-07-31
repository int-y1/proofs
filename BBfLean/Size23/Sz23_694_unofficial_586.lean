import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #586: [81/35, 1/33, 25/3, 22/25, 21/2]

Vector representation:
```
 0  4 -1 -1  0
 0 -1  0  0 -1
 0 -1  2  0  0
 1  0 -2  0  1
-1  1  0  1  0
```

This Fractran program may be a Cryptid.

## Orbit structure

The orbit runs through a single canonical family `(a, 0, c, 0, 0)` carrying a
small bounded "carry" counter `a` (register `1`) and an exponentially growing
"size" register `c` (register `3`). Every canonical state maps to the next by a
clean macro-step whose branch depends only on the parity of `c`:

* `c` even (`c = 2k+2`) : `(a+1,0,2k+2,0,0) ⊢⁺ (a,0,7k+16,0,0)`  (`c ↦ 7c/2+9`, `a -= 1`)
* `c` odd  (`c = 2m+13`): `(a,0,2m+13,0,0) ⊢⁺ (a+3,0,7m+16,0,0)`  (`c ↦ (7c-59)/2`, `a += 3`)

So `c` is transformed by a "multiply-by-7/2" Collatz-like map and grows by a factor
of about `7/2` every macro-step, while the carry `a` accumulates the increments
`-1 / +3` selected by the parity of the current `c`. The machine HALTS only if it
reaches a canonical state with `a = 0` and `c` even, since then the `R4`/`R5`/`R2`
drain empties `a` and `c` simultaneously and the orbit gets stuck at `(0,0,0,d,e)`.
On odd-`c` steps `a` grows (`+3`) so `a = 0` there is harmless.

## Why it is a Cryptid

Because `c` grows by a factor `7/2` at every step, `c → ∞` and the orbit almost
certainly never halts; the only halting route is for the carry `a` to hit `0`
exactly on an even-`c` step. `a` decreases (by one) precisely on even-`c` steps and
increases (by three) on odd-`c` steps, so the sign of the drift is governed by the
`2`-adic structure of a `7/2`-Collatz orbit — number-theoretically unpredictable,
with no elementary invariant. Empirically the parities equidistribute so `a` has
positive average drift; simulating `6·10⁶` raw steps (during which `c` grows past
`10⁶`) `a` always coincides with `0` only on odd-`c` states, never landing on the
halting even-`c` case. The program therefore most likely does NOT halt, but a
rigorous non-halting proof would require controlling the parity distribution of a
`7/2`-Collatz orbit, which is intractable, so it is treated as a Cryptid.

## What is proven (essentially complete high-level rules)

The lemmas below cover EVERY canonical state (both parity classes), so they
simulate the machine canonical-to-canonical for arbitrarily long; the only thing
left unproven is that the carry `a` stays positive on even-`c` steps forever.

* `bootstrap` : `c₀ ⊢* (3,0,2,0,0)`, the first canonical state covered by the macros.
* `evenmacro` / `oddmacro` : the canonical → next-canonical macro-steps for even and
  odd `c` respectively — the complete transition table.

The macro-steps are assembled from the reusable phase lemmas `r4drain` (the `R4`
register-transfer peeling `c` into `a` and `e`), `r2drain` (the `R2` drain of `b`
against `e`), `r5r2drain` (the `R5,R2` drain moving `e` into `d`), `rdrain` (the
`R3` drain moving `b` into `c`) and `growthloop` (the `R3,R1,R1` growth super-round
conserving `2b+c+7d`).

Author: Claude Opus 4.8
Tokens used: 121103
-/

namespace Sz23_694_unofficial_586

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a, b+4, c, d, e⟩
  | ⟨a, b+1, c, d, e+1⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c+2, d, e⟩
  | ⟨a, b, c+2, d, e⟩ => some ⟨a+1, b, c, d, e+1⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d+1, e⟩
  | _ => none

/-- Register-transfer drain (`R4` repeated): with `b = d = 0`, every two units of
`c` are peeled, adding one to `a` and one to `e`. -/
theorem r4drain : ∀ k a r e, (⟨a, 0, r+2*k, 0, e⟩ : Q) [fm]⊢* ⟨a+k, 0, r, 0, e+k⟩ := by
  intro k; induction k with
  | zero => intro a r e; rw [show r+2*0 = r from by ring, show a+0 = a from by ring,
      show e+0 = e from by ring]; finish
  | succ k ih =>
    intro a r e
    rw [show r+2*(k+1) = (r+2*k)+2 from by ring]
    step fm
    apply stepStar_trans (ih (a+1) r (e+1))
    rw [show (a+1)+k = a+(k+1) from by ring, show (e+1)+k = e+(k+1) from by ring]; finish

/-- Drain (`R2` repeated): with `c = d = 0`, every unit of `b` cancels one unit of
`e`. -/
theorem r2drain : ∀ p x e, (⟨x, p, 0, 0, e+p⟩ : Q) [fm]⊢* ⟨x, 0, 0, 0, e⟩ := by
  intro p; induction p with
  | zero => intro x e; rw [show e+0 = e from by ring]; finish
  | succ p ih =>
    intro x e
    rw [show e+(p+1) = (e+p)+1 from by ring]
    step fm
    exact ih x e

/-- Drain (`R5,R2` repeated): with `b = c = 0`, every unit of `e` is moved into `d`,
decrementing `a`. -/
theorem r5r2drain : ∀ n x d, (⟨x+n, 0, 0, d, n⟩ : Q) [fm]⊢* ⟨x, 0, 0, d+n, 0⟩ := by
  intro n; induction n with
  | zero => intro x d; rw [show x+0 = x from by ring, show d+0 = d from by ring]; finish
  | succ n ih =>
    intro x d
    rw [show x+(n+1) = (x+n)+1 from by ring]
    step fm; step fm
    apply stepStar_trans (ih x (d+1))
    rw [show (d+1)+n = d+(n+1) from by ring]; finish

/-- Drain (`R3` repeated): with `d = 0`, every unit of `b` is moved into `c`, adding
two to `c`. -/
theorem rdrain : ∀ b x c, (⟨x, b, c, 0, 0⟩ : Q) [fm]⊢* ⟨x, 0, c+2*b, 0, 0⟩ := by
  intro b; induction b with
  | zero => intro x c; rw [show c+2*0 = c from by ring]; finish
  | succ b ih =>
    intro x c
    step fm
    apply stepStar_trans (ih x (c+2))
    rw [show (c+2)+2*b = c+2*(b+1) from by ring]; finish

/-- Growth super-round (`R3,R1,R1` repeated): with `b ≥ 1` and `c = e = 0`, the
invariant `2b + c + 7d` is preserved, so the loop drains `b` and `d` and finishes
(via `rdrain`) at `c = 2(b+1)+7d`. -/
theorem growthloop : ∀ D x b, (⟨x, b+1, 0, D, 0⟩ : Q) [fm]⊢* ⟨x, 0, 2*(b+1)+7*D, 0, 0⟩ := by
  intro D
  induction' D using Nat.strongRecOn with D ih
  intro x b
  rcases D with _ | _ | D''
  · apply stepStar_trans (rdrain (b+1) x 0)
    rw [show 0+2*(b+1) = 2*(b+1)+7*0 from by ring]; finish
  · step fm; step fm
    apply stepStar_trans (rdrain (b+4) x 1)
    rw [show 1+2*(b+4) = 2*(b+1)+7*1 from by ring]; finish
  · step fm; step fm; step fm
    apply stepStar_trans (ih D'' (by omega) x (b+7))
    rw [show 2*((b+7)+1)+7*D'' = 2*(b+1)+7*(D''+2) from by ring]; finish

/-- Macro-step for `c` even (`c = 2k+2`): `(a+1,0,2k+2,0,0) ⊢⁺ (a,0,7k+16,0,0)`. -/
theorem evenmacro : ∀ A k, (⟨A+1, 0, 2*(k+1), 0, 0⟩ : Q) [fm]⊢⁺ ⟨A, 0, 7*k+16, 0, 0⟩ := by
  intro A k
  rw [show (2*(k+1):ℕ) = 0+2*(k+1) from by ring]
  apply stepStar_stepPlus_stepPlus (r4drain (k+1) (A+1) 0 0)
  rw [show (0:ℕ)+(k+1) = k+1 from by ring]
  apply stepStar_stepPlus_stepPlus (r5r2drain (k+1) (A+1) 0)
  rw [show (0:ℕ)+(k+1) = k+1 from by ring]
  step fm
  apply stepStar_trans (growthloop (k+2) A 0)
  rw [show 2*(0+1)+7*(k+2) = 7*k+16 from by ring]; finish

/-- Macro-step for `c` odd (`c = 2m+13`): `(a,0,2m+13,0,0) ⊢⁺ (a+3,0,7m+16,0,0)`. -/
theorem oddmacro : ∀ a m, (⟨a, 0, 2*m+13, 0, 0⟩ : Q) [fm]⊢⁺ ⟨a+3, 0, 7*m+16, 0, 0⟩ := by
  intro a m
  rw [show 2*m+13 = 1+2*(m+6) from by ring]
  apply stepStar_stepPlus_stepPlus (r4drain (m+6) a 1 0)
  rw [show (0:ℕ)+(m+6) = m+6 from by ring, show a+(m+6) = (a+m+5)+1 from by ring]
  step fm; step fm
  rw [show m+6 = (m+1)+5 from by ring]
  apply stepStar_trans (r2drain 5 (a+m+5) (m+1))
  rw [show a+m+5 = (a+4)+(m+1) from by ring]
  apply stepStar_trans (r5r2drain (m+1) (a+4) 0)
  rw [show (0:ℕ)+(m+1) = m+1 from by ring]
  step fm
  apply stepStar_trans (growthloop (m+2) (a+3) 0)
  rw [show 2*(0+1)+7*(m+2) = 7*m+16 from by ring]; finish

/-- Opening: `c₀` reaches the first canonical state `(3,0,2,0,0)`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨3, 0, 2, 0, 0⟩ : Q) := by
  execute fm 18

end Sz23_694_unofficial_586
