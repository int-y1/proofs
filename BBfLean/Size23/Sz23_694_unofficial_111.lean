import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #111: [1/6, 4/35, 55/2, 3/5, 12005/33]

Vector representation:
```
-1 -1  0  0  0
 2  0 -1 -1  0
-1  0  1  0  1
 0  1 -1  0  0
 0 -1  1  4 -1
```

This Fractran program doesn't halt.

## Orbit structure

The orbit settles into a single canonical family `(0, 0, c, 0, e)` carrying a
linearly growing "size" register `c` (always coprime to `3`) and a quadratically
growing counter `e`. Writing `c = 3k + r`, every canonical state with `e ≥ k + 1`
maps to the next canonical state by a clean deterministic macro whose behaviour
depends only on `r = c mod 3`:

* `r = 1` : `(0,0,3k+1,0,e) ⊢⁺ (0,0,3k+5,0,e+5k+7)`  (`c ↦ c+4`, `r : 1 → 2`)
* `r = 2` : `(0,0,3k+2,0,e) ⊢⁺ (0,0,3k+4,0,e+5k+6)`  (`c ↦ c+2`, `r : 2 → 1`)

Starting from `(0,0,1,0,1)` the residue `r` strictly alternates `1,2,1,2,…`, so
`k` increases by `1` at every macro-step and `c` walks through the odd numbers not
divisible by `3`. The threshold `e ≥ k + 1` is preserved because each macro adds at
least `5k + 6 ≥ 1` to `e` while `k` only grows by `1`; parameterizing `e = (k+1)+g`
with a free slack `g` makes both macros hold with no side conditions. Hence the
machine runs forever.

## What is proven

The canonical family is `Cf`, parameterized by `Bool × ℕ × ℕ` (the residue flag,
`k`, and slack `g`). Both macro-steps (`macro_false` for `r = 1`, `macro_true` for
`r = 2`) are proven for all `k` and `g`, so `progress_nonhalt_simple` closes the
non-halting proof outright — this is a complete rigorous proof, not a Cryptid. The
macros are assembled from four reusable phase lemmas: `phase1` (the `R4`
`c → b` transfer), `phase2` (the `R5,R2,R1,R1` super-round draining `b` into `d`),
`phase3` (the `R3,R2` chain draining `d` into `a`) and `phase4` (the `R3`
`a → c` transfer).

Author: Claude Opus 4.8
Tokens used: 127265
-/

namespace Sz23_694_unofficial_111

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+1, d, e+1⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a, b+1, c, d, e+1⟩ => some ⟨a, b, c+1, d+4, e⟩
  | _ => none

/-- Phase 1 (`R4` repeated): with `a = 0` and `d = 0`, move register `c` into `b`. -/
theorem phase1 : ∀ N b e, (⟨0, b, N, 0, e⟩ : Q) [fm]⊢* ⟨0, b+N, 0, 0, e⟩ := by
  intro N; induction N with
  | zero => intro b e; rw [show b+0 = b from by ring]; finish
  | succ N ih =>
    intro b e
    step fm
    apply stepStar_trans (ih (b+1) e)
    rw [show (b+1)+N = b+(N+1) from by ring]; finish

/-- Phase 2 (`R5,R2,R1,R1` super-round repeated): each round removes `3` from `b`,
adds `3` to `d`, and consumes one unit of `e`. -/
theorem phase2 : ∀ q b D E, (⟨0, 3*q+b, 0, D, E+q⟩ : Q) [fm]⊢* ⟨0, b, 0, D+3*q, E⟩ := by
  intro q; induction q with
  | zero =>
    intro b D E
    rw [show 3*0+b = b from by ring, show E+0 = E from by ring, show D+3*0 = D from by ring]
    finish
  | succ q ih =>
    intro b D E
    rw [show 3*(q+1)+b = 3*q+b+3 from by ring, show E+(q+1) = (E+q)+1 from by ring]
    step fm; step fm; step fm; step fm
    apply stepStar_trans (ih b (D+3) E)
    rw [show (D+3)+3*q = D+3*(q+1) from by ring]; finish

/-- Phase 3 (`R3,R2` chain): with `b = c = 0`, drain register `d` into `a`, each unit
also incrementing `e`. -/
theorem phase3 : ∀ D a e, (⟨a+1, 0, 0, D, e⟩ : Q) [fm]⊢* ⟨a+1+D, 0, 0, 0, e+D⟩ := by
  intro D; induction D with
  | zero => intro a e; rw [show a+1+0 = a+1 from by ring, show e+0 = e from by ring]; finish
  | succ D ih =>
    intro a e
    step fm; step fm
    apply stepStar_trans (ih (a+1) (e+1))
    rw [show (a+1)+1+D = a+1+(D+1) from by ring, show (e+1)+D = e+(D+1) from by ring]; finish

/-- Phase 4 (`R3` repeated): with `b = d = 0`, move register `a` into `c`, each unit
also incrementing `e`. -/
theorem phase4 : ∀ a c e, (⟨a, 0, c, 0, e⟩ : Q) [fm]⊢* ⟨0, 0, c+a, 0, e+a⟩ := by
  intro a; induction a with
  | zero => intro c e; rw [show c+0 = c from by ring, show e+0 = e from by ring]; finish
  | succ a ih =>
    intro c e
    step fm
    apply stepStar_trans (ih (c+1) (e+1))
    rw [show (c+1)+a = c+(a+1) from by ring, show (e+1)+a = e+(a+1) from by ring]; finish

/-- Canonical family: `false` = residue `c ≡ 1 (mod 3)`, `true` = residue
`c ≡ 2 (mod 3)`; `k` is `c div 3` and `g` is slack above the threshold `e ≥ k+1`. -/
def Cf : Bool × ℕ × ℕ → Q
  | (false, k, g) => ⟨0, 0, 3*k+1, 0, k+1+g⟩
  | (true,  k, g) => ⟨0, 0, 3*k+2, 0, k+1+g⟩

/-- Macro-step for `c ≡ 1 (mod 3)`: `(0,0,3k+1,0,k+1+g) ⊢⁺ (0,0,3k+5,0,…)`. -/
theorem macro_false : ∀ k g,
    (⟨0, 0, 3*k+1, 0, k+1+g⟩ : Q) [fm]⊢⁺ ⟨0, 0, 3*(k+1)+2, 0, (k+1+1)+(g+5*k+6)⟩ := by
  intro k g
  rw [show 3*(k+1)+2 = 3*k+5 from by ring,
      show (k+1+1)+(g+5*k+6) = g+(6*k+8) from by ring]
  apply stepStar_stepPlus_stepPlus (phase1 (3*k+1) 0 (k+1+g))
  rw [show (0+(3*k+1) : ℕ) = 3*k+1 from by ring, show k+1+g = (g+1)+k from by ring]
  apply stepStar_stepPlus_stepPlus (phase2 k 1 0 (g+1))
  rw [show (0+3*k : ℕ) = 3*k from by ring]
  step fm; step fm
  apply stepStar_trans (phase3 (3*k+3) 1 g)
  apply stepStar_trans (phase4 (1+1+(3*k+3)) 0 (g+(3*k+3)))
  rw [show (0+(1+1+(3*k+3)) : ℕ) = 3*k+5 from by ring,
      show ((g+(3*k+3))+(1+1+(3*k+3)) : ℕ) = g+(6*k+8) from by ring]
  finish

/-- Macro-step for `c ≡ 2 (mod 3)`: `(0,0,3k+2,0,k+1+g) ⊢⁺ (0,0,3k+4,0,…)`. -/
theorem macro_true : ∀ k g,
    (⟨0, 0, 3*k+2, 0, k+1+g⟩ : Q) [fm]⊢⁺ ⟨0, 0, 3*(k+1)+1, 0, (k+1+1)+(g+5*k+5)⟩ := by
  intro k g
  rw [show 3*(k+1)+1 = 3*k+4 from by ring,
      show (k+1+1)+(g+5*k+5) = g+(6*k+7) from by ring]
  apply stepStar_stepPlus_stepPlus (phase1 (3*k+2) 0 (k+1+g))
  rw [show (0+(3*k+2) : ℕ) = 3*k+2 from by ring, show k+1+g = (g+1)+k from by ring]
  apply stepStar_stepPlus_stepPlus (phase2 k 2 0 (g+1))
  rw [show (0+3*k : ℕ) = 3*k from by ring]
  step fm; step fm; step fm; step fm; step fm
  apply stepStar_trans (phase3 (3*k+2) 1 (g+1))
  apply stepStar_trans (phase4 (1+1+(3*k+2)) 0 ((g+1)+(3*k+2)))
  rw [show (0+(1+1+(3*k+2)) : ℕ) = 3*k+4 from by ring,
      show (((g+1)+(3*k+2))+(1+1+(3*k+2)) : ℕ) = g+(6*k+7) from by ring]
  finish

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨0, 0, 1, 0, 1⟩ : Q)) (by execute fm 1)
  apply progress_nonhalt_simple (fm := fm) Cf (false, 0, 0)
  intro i
  rcases i with ⟨r, k, g⟩
  cases r
  · exact ⟨(true, k+1, g+5*k+6), macro_false k g⟩
  · exact ⟨(false, k+1, g+5*k+5), macro_true k g⟩

end Sz23_694_unofficial_111
