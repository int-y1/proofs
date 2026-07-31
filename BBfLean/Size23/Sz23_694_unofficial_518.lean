import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #518: [7/30, 121/3, 15/77, 2/11, 189/2]

Vector representation:
```
-1 -1 -1  1  0
 0 -1  0  0  2
 0  1  1 -1 -1
 1  0  0  0 -1
-1  3  0  1  0
```

This Fractran program does NOT halt.

## Orbit structure

The reachable orbit passes through the canonical family `(0, 0, c, 0, e)` (registers
`a`, `b`, `d` empty). Naively `c` grows quadratically and `e` alternates, so `c` alone
is Collatz-like. The family is clean once we read the implicit counter `q` off `e`
(`e = 4q+1`, type `A`, or `e = 4q+3`, type `B`) and carry the reserve `w = c - 3q`:
every canonical state advances by a uniform macro to another canonical state:

* type `A`: `(0,0,3q+w,0,4q+1) ⊢⁺ (0,0,4q+w+1,0,4q+7)` (lands on type `B`, `q ↦ q+1`),
* type `B`: `(0,0,3q+w,0,4q+3) ⊢⁺ (0,0,4q+w+1,0,4q+5)` (lands on type `A`, `q ↦ q+1`).

In both cases `q ↦ q+1` and the reserve becomes `w ↦ q+w-2`, which keeps `w ≥ 2` once
`q ≥ 2`, so the machine never reaches a stuck configuration and the size register grows
without bound. The orbit's single low-reserve exception (`q=3, w=1`) is passed during
the 199-step opening to the first invariant-satisfying canonical state `(0,0,14,0,17)`.

## Proof structure

Each macro decomposes into reusable phases: `phaseR4` (drain `e` into `a`), `superRound`
(the `R5,R1,R1,R1` super-block, `q` times, consuming `4` of `a` and `3` of `c` into `d`),
a short residue-specific leftover (`R5,R2,R2,R2` for `A`; `R5,R1,R1,R2` for `B`), and
`dDrain` (the `R3,R2` chain that empties `d` back into `c` and `e`). `macroA`/`macroB`
assemble these; `progress_nonhalt` turns the covered transition table into `¬halts`.

Author: Claude
Tokens used: 131549
-/

namespace Sz23_694_unofficial_518

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c+1, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d, e+2⟩
  | ⟨a, b, c, d+1, e+1⟩ => some ⟨a, b+1, c+1, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a+1, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+3, c, d+1, e⟩
  | _ => none

/-- `R4` repeated: all of `e` is moved into `a`. -/
theorem phaseR4 : ∀ e a c, (⟨a, 0, c, 0, e⟩ : Q) [fm]⊢* ⟨a + e, 0, c, 0, 0⟩ := by
  intro e
  induction e with
  | zero => intro a c; rw [show a + 0 = a from by ring]; finish
  | succ e ih =>
    intro a c
    step fm
    apply stepStar_trans (ih (a + 1) c)
    rw [show a + 1 + e = a + (e + 1) from by ring]; finish

/-- Drain super-block (`R5, R1, R1, R1`) repeated `q` times: each block moves 4 units of
`a` and 3 units of `c` into `d`. -/
theorem superRound : ∀ q a c d, (⟨a + 4*q, 0, c + 3*q, d, 0⟩ : Q) [fm]⊢* ⟨a, 0, c, d + 4*q, 0⟩ := by
  intro q
  induction q with
  | zero =>
    intro a c d
    rw [show a + 4*0 = a from by ring, show c + 3*0 = c from by ring,
        show d + 4*0 = d from by ring]; finish
  | succ q ih =>
    intro a c d
    rw [show a + 4*(q+1) = (a + 4*q) + 4 from by ring,
        show c + 3*(q+1) = (c + 3*q) + 3 from by ring]
    step fm; step fm; step fm; step fm
    apply stepStar_trans (ih a c (d + 4))
    rw [show d + 4 + 4*q = d + 4*(q+1) from by ring]; finish

/-- `d`-drain (`R3, R2` repeated): every unit of `d` becomes one unit of `c` and one unit
of `e`. -/
theorem dDrain : ∀ d c e, (⟨0, 0, c, d, e + 1⟩ : Q) [fm]⊢* ⟨0, 0, c + d, 0, e + 1 + d⟩ := by
  intro d
  induction d with
  | zero => intro c e; rw [show c + 0 = c from by ring, show e + 1 + 0 = e + 1 from by ring]; finish
  | succ d ih =>
    intro c e
    step fm; step fm
    apply stepStar_trans (ih (c + 1) (e + 1))
    rw [show (c + 1) + d = c + (d + 1) from by ring,
        show (e + 1) + 1 + d = e + 1 + (d + 1) from by ring]; finish

/-- `R5` fired from `b = e = 0`, generic in the symbolic `d` register (which rule `R3`
would otherwise try to discriminate, stalling `step`). -/
theorem stepR5 : ∀ a c d, (⟨a + 1, 0, c, d, 0⟩ : Q) [fm]⊢ ⟨a, 3, c, d + 1, 0⟩ := by
  intro a c d; rcases d with _ | d <;> rfl

/-- Type `A` macro: `(0,0,3q+w,0,4q+1) ⊢⁺ (0,0,4q+w+1,0,4q+7)`. -/
theorem macroA : ∀ q w, (⟨0, 0, 3*q + w, 0, 4*q + 1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 4*q + w + 1, 0, 4*q + 7⟩ := by
  intro q w
  apply stepStar_stepPlus_stepPlus (phaseR4 (4*q + 1) 0 (3*q + w))
  rw [show (0:ℕ) + (4*q + 1) = 1 + 4*q from by ring, show 3*q + w = w + 3*q from by ring]
  apply stepStar_stepPlus_stepPlus (superRound q 1 w 0)
  rw [show (0:ℕ) + 4*q = 4*q from by ring]
  apply step_stepStar_stepPlus (stepR5 0 w (4*q))
  step fm; step fm; step fm
  apply stepStar_trans (dDrain (4*q + 1) w 5)
  rw [show w + (4*q + 1) = 4*q + w + 1 from by ring, show 5 + 1 + (4*q + 1) = 4*q + 7 from by ring]
  finish

/-- Type `B` macro: `(0,0,3q+(t+2),0,4q+3) ⊢⁺ (0,0,4q+(t+2)+1,0,4q+5)`. -/
theorem macroB : ∀ q t, (⟨0, 0, 3*q + (t + 2), 0, 4*q + 3⟩ : Q) [fm]⊢⁺ ⟨0, 0, 4*q + (t + 2) + 1, 0, 4*q + 5⟩ := by
  intro q t
  apply stepStar_stepPlus_stepPlus (phaseR4 (4*q + 3) 0 (3*q + (t + 2)))
  rw [show (0:ℕ) + (4*q + 3) = 3 + 4*q from by ring, show 3*q + (t + 2) = (t + 2) + 3*q from by ring]
  apply stepStar_stepPlus_stepPlus (superRound q 3 (t + 2) 0)
  rw [show (0:ℕ) + 4*q = 4*q from by ring]
  apply step_stepStar_stepPlus (stepR5 2 (t + 2) (4*q))
  step fm; step fm; step fm
  apply stepStar_trans (dDrain (4*q + 3) t 1)
  rw [show t + (4*q + 3) = 4*q + (t + 2) + 1 from by ring, show 1 + 1 + (4*q + 3) = 4*q + 5 from by ring]
  finish

/-- Opening: `c₀` reaches the first invariant-satisfying canonical state `(0,0,14,0,17)`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 14, 0, 17⟩ : Q) := by
  execute fm 199

/-- The machine does not halt. -/
theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨0, 0, 14, 0, 17⟩ : Q)) bootstrap
  apply progress_nonhalt
    (fun st => ∃ c e, (∃ n w, 2 ≤ n ∧ 2 ≤ w ∧ c = 3*n + w ∧ (e = 4*n + 1 ∨ e = 4*n + 3)) ∧
      st = (⟨0, 0, c, 0, e⟩ : Q))
  · intro st hst
    obtain ⟨c, e, ⟨n, w, hn, hw, hc, he⟩, rfl⟩ := hst
    subst hc
    obtain ⟨t, rfl⟩ : ∃ t, w = t + 2 := ⟨w - 2, by omega⟩
    rcases he with he | he <;> subst he
    · exact ⟨⟨0, 0, 4*n + (t + 2) + 1, 0, 4*n + 7⟩,
        ⟨4*n + (t + 2) + 1, 4*n + 7,
          ⟨n + 1, n + t, by omega, by omega, by omega, Or.inr (by omega)⟩, rfl⟩,
        macroA n (t + 2)⟩
    · exact ⟨⟨0, 0, 4*n + (t + 2) + 1, 0, 4*n + 5⟩,
        ⟨4*n + (t + 2) + 1, 4*n + 5,
          ⟨n + 1, n + t, by omega, by omega, by omega, Or.inl (by omega)⟩, rfl⟩,
        macroB n t⟩
  · exact ⟨14, 17, ⟨4, 2, by omega, by omega, by omega, Or.inl (by omega)⟩, rfl⟩

end Sz23_694_unofficial_518
