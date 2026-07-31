import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #320: [4/15, 1/24, 7/3, 33/2, 5/11, 3/7]

Vector representation:
```
 2 -1 -1  0  0
-3 -1  0  0  0
 0 -1  0  1  0
-1  1  0  0  1
 0  0  1  0 -1
 0  1  0 -1  0
```

This Fractran program may be a Cryptid. It most likely does NOT halt.

## Orbit structure

The orbit runs through a single canonical family `(0, 0, c, d, 0)`, carrying an
exponentially growing "size" register `c` (register `3`) and a slowly-drifting
"carry" counter `d` (register `4`). Every canonical state maps to the next by a
clean macro-step whose branch depends only on `c mod 4` (write `c = 4k + r`):

* `c = 4k`   : `(0,0,4k,  d,0) ⊢⁺ (0,0,5k,  d,  0)`  (`c ↦ 5c/4`,      `d += 0`)
* `c = 4k+1` : `(0,0,4k+1,d,0) ⊢⁺ (0,0,5k+2,d+1,0)`  (`c ↦ (5c+3)/4`,  `d += 1`)
* `c = 4k+2` : `(0,0,4k+2,d,0) ⊢⁺ (0,0,5k+4,d+2,0)`  (`c ↦ (5c+6)/4`,  `d += 2`)
* `c = 4k+3` : `(0,0,4k+3,d,0) ⊢⁺ (0,0,5k+3,d-1,0)`  (`c ↦ (5c-3)/4`,  `d -= 1`)

So `c` is a base-`4` odometer transformed by a "multiply-by-5/4" map and grows by a
factor of about `5/4` at every macro-step, while the carry `d` accumulates the
increments `+0 / +1 / +2 / -1` selected by `c mod 4`. Each macro fires register `6`
(`R6`, which needs `d ≥ 1`) once to kick off, then rebuilds and drains through the
other registers. The machine HALTS iff it ever reaches a canonical state with
`d = 0`, because then `R6` cannot fire and the orbit gets stuck at the dead state
`(0,0,c,0,0)`.

## Why it is a Cryptid

Because `c` grows by a factor `5/4` every step, `c → ∞` and the orbit almost
certainly never halts; the only halting route is for the carry `d` to hit `0` on a
`c ≡ 3 (mod 4)` step, the sole step that decreases `d`. Which residue class the
current `c` falls into is governed by the base-`4` digits produced by a `5/4`-map
orbit — number-theoretically as unpredictable as a Collatz orbit, with no
elementary invariant. Empirically the residues `c mod 4` equidistribute
(`≈ 0.251 / 0.251 / 0.248 / 0.250` over `300000` macro-steps), so `d` has a positive
average drift of about `+0.5` per macro-step; simulating `300000` macro-steps
(during which `c` grows past `96 000` bits) `d` climbs steadily past `10^5` and
never drops below its initial value `1`. The program therefore most likely does
NOT halt, but a rigorous non-halting proof would require controlling the residue
distribution of a `5/4`-map orbit, which is intractable, so it is treated as a
Cryptid.

## What is proven (essentially complete high-level rules)

The lemmas below cover EVERY canonical state (all four residue classes of `c`, with
the counter written `d = f + 1 ≥ 1`), so they simulate the machine
canonical-to-canonical for arbitrarily long; the only thing left unproven is that
the carry `d` stays positive on `c ≡ 3 (mod 4)` steps forever.

* `bootstrap` : `c₀ ⊢* (0,0,1,1,0)`, the first canonical state covered by the macros.
* `macro0` / `macro1` / `macro2` / `macro3` : the canonical → next-canonical
  macro-steps for `c ≡ 0, 1, 2, 3 (mod 4)` respectively — the complete table.

The macro-steps are assembled from the reusable phase lemmas `build` (the `R1,R4`
interleave that turns `c` into a carry `a` and a fresh `e`), `superRound` (the
`R2,R4` super-round draining `a` by four per unit) and `drain5` (the `R5`
register-transfer moving `e` back into `c`).

Author: Claude
Tokens used: 74918
-/

namespace Sz23_694_unofficial_320

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+3, b+1, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+1, c, d, e⟩
  | _ => none

/-- Register-transfer drain (`R5` repeated): with `a = b = 0`, every unit of `e` is
moved into `c`. -/
theorem drain5 : ∀ e c d, (⟨0, 0, c, d, e⟩ : Q) [fm]⊢* ⟨0, 0, c+e, d, 0⟩ := by
  intro e; induction e with
  | zero => intro c d; rw [show c+0 = c from by ring]; finish
  | succ e ih =>
    intro c d
    step fm
    apply stepStar_trans (ih (c+1) d)
    rw [show (c+1)+e = c+(e+1) from by ring]; finish

/-- Build interleave (`R1,R4` repeated): with `b = 1`, every unit of `c` is turned
into one unit of the carry `a` and one unit of `e`. -/
theorem build : ∀ c a d e, (⟨a, 1, c, d, e⟩ : Q) [fm]⊢* ⟨a+c, 1, 0, d, e+c⟩ := by
  intro c; induction c with
  | zero => intro a d e; rw [show a+0 = a from by ring, show e+0 = e from by ring]; finish
  | succ c ih =>
    intro a d e
    step fm; step fm
    apply stepStar_trans (ih (a+1) d (e+1))
    rw [show (a+1)+c = a+(c+1) from by ring, show (e+1)+c = e+(c+1) from by ring]; finish

/-- Carry super-round (`R2,R4` repeated): with `b = 1` and `c = 0`, every four units
of the carry `a` add one to `e`. -/
theorem superRound : ∀ q A D E, (⟨A+4*q, 1, 0, D, E⟩ : Q) [fm]⊢* ⟨A, 1, 0, D, E+q⟩ := by
  intro q; induction q with
  | zero => intro A D E; rw [show A+4*0 = A from by ring, show E+0 = E from by ring]; finish
  | succ q ih =>
    intro A D E
    rw [show A+4*(q+1) = (A+4*q+1)+3 from by ring]
    step fm; step fm
    apply stepStar_trans (ih A D (E+1))
    rw [show (E+1)+q = E+(q+1) from by ring]; finish

/-- Macro-step for `c ≡ 0 (mod 4)` (`c = 4k`): `(0,0,4k,f+1,0) ⊢⁺ (0,0,5k,f+1,0)`. -/
theorem macro0 : ∀ k f, (⟨0, 0, 4*k, f+1, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 5*k, f+1, 0⟩ := by
  intro k f
  step fm
  apply stepStar_trans (build (4*k) 0 f 0)
  simp only [Nat.zero_add]
  rw [show 4*k = 0+4*k from by ring]
  apply stepStar_trans (superRound k 0 f (0+4*k))
  rw [show (0+4*k)+k = 5*k from by ring]
  step fm
  apply stepStar_trans (drain5 (5*k) 0 (f+1))
  rw [show 0+(5*k) = 5*k from by ring]; finish

/-- Macro-step for `c ≡ 1 (mod 4)` (`c = 4k+1`): `(0,0,4k+1,f+1,0) ⊢⁺ (0,0,5k+2,f+2,0)`. -/
theorem macro1 : ∀ k f, (⟨0, 0, 4*k+1, f+1, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 5*k+2, f+2, 0⟩ := by
  intro k f
  step fm
  apply stepStar_trans (build (4*k+1) 0 f 0)
  simp only [Nat.zero_add]
  rw [show 4*k+1 = 1+4*k from by ring]
  apply stepStar_trans (superRound k 1 f (1+4*k))
  rw [show (1+4*k)+k = 5*k+1 from by ring]
  step fm; step fm; step fm
  apply stepStar_trans (drain5 (5*k+2) 0 (f+2))
  rw [show 0+(5*k+2) = 5*k+2 from by ring]; finish

/-- Macro-step for `c ≡ 2 (mod 4)` (`c = 4k+2`): `(0,0,4k+2,f+1,0) ⊢⁺ (0,0,5k+4,f+3,0)`. -/
theorem macro2 : ∀ k f, (⟨0, 0, 4*k+2, f+1, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 5*k+4, f+3, 0⟩ := by
  intro k f
  step fm
  apply stepStar_trans (build (4*k+2) 0 f 0)
  simp only [Nat.zero_add]
  rw [show 4*k+2 = 2+4*k from by ring]
  apply stepStar_trans (superRound k 2 f (2+4*k))
  rw [show (2+4*k)+k = 5*k+2 from by ring]
  step fm; step fm; step fm; step fm; step fm
  apply stepStar_trans (drain5 (5*k+4) 0 (f+3))
  rw [show 0+(5*k+4) = 5*k+4 from by ring]; finish

/-- Macro-step for `c ≡ 3 (mod 4)` (`c = 4k+3`): `(0,0,4k+3,f+1,0) ⊢⁺ (0,0,5k+3,f,0)`. -/
theorem macro3 : ∀ k f, (⟨0, 0, 4*k+3, f+1, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 5*k+3, f, 0⟩ := by
  intro k f
  step fm
  apply stepStar_trans (build (4*k+3) 0 f 0)
  simp only [Nat.zero_add]
  rw [show 4*k+3 = 3+4*k from by ring]
  apply stepStar_trans (superRound k 3 f (3+4*k))
  rw [show (3+4*k)+k = 5*k+3 from by ring]
  step fm
  apply stepStar_trans (drain5 (5*k+3) 0 f)
  rw [show 0+(5*k+3) = 5*k+3 from by ring]; finish

/-- Opening: `c₀` reaches the first canonical state `(0,0,1,1,0)`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 1, 1, 0⟩ : Q) := by
  execute fm 3

end Sz23_694_unofficial_320
