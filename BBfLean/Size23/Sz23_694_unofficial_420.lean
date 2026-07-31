import BBfLean.FM
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# sz23_694_unofficial #420: [5/6, 77/2, 8/35, 3/7, 98/33]

Vector representation:
```
-1 -1  1  0  0
-1  0  0  1  1
 3  0 -1 -1  0
 0  1  0 -1  0
 1 -1  0  2 -1
```

This Fractran program does NOT halt.

## Orbit structure

The reachable orbit runs through the canonical family `(0, 0, 0, d, e)` (registers
`a`, `b`, `c` empty) with `d` odd. Restricting to that family alone gives a
Collatz-like index map (`d` grows by a factor `≈ 5/4` with irregular rounding), but
*widening* by the residue `d mod 8` makes it a clean piecewise-affine odometer.
Writing `d = 8·f + r` with `r ∈ {1,3,5,7}`, each canonical macro-step is:
`r=1: (8f+1, e) ↦ (10f+3, e+14f)`, `r=3: (8f+3, e) ↦ (10f+5, e+14f+4)`,
`r=5: (8f+5, e) ↦ (10f+7, e+14f+8)`, `r=7: (8f+7, e) ↦ (10f+9, e+14f+12)`.
Register `e` fuels the `R5` rule and is only ever decremented `f+1` times per
macro (then replenished by `R2`), so as long as `e ≥ f+1 = ⌊d/8⌋+1` the machine
keeps going; since `e` grows far faster than `⌊d/8⌋`, that fuel invariant is
preserved forever and the program never halts.

## Proof structure

Each macro `(0,0,0,d,e) ⊢⁺ (0,0,0,d',e')` decomposes into four reusable phases:
`drainD` (R4: move `d` into `b`), `fullCycles` (the 10-step R5/R1/R3 super-round,
consuming 8 of `b` and 1 of `e` while producing 5 of `c` per round), a short
residue-specific tail (`macro_r*`), and `cDrain` (R3,R2,R2,R2: move `c` back into
`d`/`e`). `advance` dispatches on `d mod 8`, and `progress_nonhalt` with the fuel
invariant `e ≥ d/8 + 1` turns the covered transition table into `¬halts`.

Author: Claude
Tokens used: 156756
-/

namespace Sz23_694_unofficial_420

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+1, e+1⟩
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a+3, b, c, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a, b+1, c, d, e+1⟩ => some ⟨a+1, b, c, d+2, e⟩
  | _ => none

/-- `d`-drain (`R4` repeated, with `a = c = 0`): all of `d` is moved into `b`. -/
theorem drainD : ∀ n b e, (⟨0, b, 0, n, e⟩ : Q) [fm]⊢* ⟨0, b + n, 0, 0, e⟩ := by
  intro n; induction n with
  | zero => intro b e; rw [show b + 0 = b from by ring]; finish
  | succ n ih =>
    intro b e
    step fm
    apply stepStar_trans (ih (b + 1) e)
    rw [show b + 1 + n = b + (n + 1) from by ring]; finish

/-- Full R5-cycle iterated: `f` rounds, each spending 8 of `b` and 1 of `e` to
produce 5 of `c`. -/
theorem fullCycles : ∀ f b c e, (⟨0, b + 8 * f, c, 0, e + f⟩ : Q) [fm]⊢* ⟨0, b, c + 5 * f, 0, e⟩ := by
  intro f; induction f with
  | zero =>
    intro b c e
    rw [show b + 8 * 0 = b from by ring, show e + 0 = e from by ring,
      show c + 5 * 0 = c from by ring]; finish
  | succ f ih =>
    intro b c e
    rw [show b + 8 * (f + 1) = (b + 8 * f) + 8 from by ring,
      show e + (f + 1) = (e + f) + 1 from by ring]
    step fm; step fm; step fm; step fm; step fm
    step fm; step fm; step fm; step fm; step fm
    apply stepStar_trans (ih b (c + 5) e)
    rw [show (c + 5) + 5 * f = c + 5 * (f + 1) from by ring]; finish

/-- `c`-drain (`R3, R2, R2, R2` repeated): each unit of `c` moves 2 into `d` and 3
into `e`. -/
theorem cDrain : ∀ C d E, (⟨0, 0, C, d + 1, E⟩ : Q) [fm]⊢* ⟨0, 0, 0, d + 1 + 2 * C, E + 3 * C⟩ := by
  intro C; induction C with
  | zero =>
    intro d E
    rw [show d + 1 + 2 * 0 = d + 1 from by ring, show E + 3 * 0 = E from by ring]; finish
  | succ C ih =>
    intro d E
    step fm; step fm; step fm; step fm
    apply stepStar_trans (ih (d + 2) (E + 3))
    rw [show d + 1 + 2 * (C + 1) = (d + 2) + 1 + 2 * C from by ring,
      show E + 3 * (C + 1) = (E + 3) + 3 * C from by ring]; finish

/-- Residue tail for `r = 1`: `R5, R2` then the `c`-drain (`c` kept as a free
variable so the matcher can fire `R5`). -/
theorem tail_r1 (C g : ℕ) :
    (⟨0, 1, C, 0, g + 1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, C * 2 + 3, C * 3 + g + 1⟩ := by
  step fm; step fm
  apply stepStar_trans (cDrain C 2 (g + 1))
  rw [show C * 2 + 3 = 2 + 1 + 2 * C from by ring,
    show C * 3 + g + 1 = (g + 1) + 3 * C from by ring]; finish

/-- Residue tail for `r = 3`. -/
theorem tail_r3 (C g : ℕ) :
    (⟨0, 3, C, 0, g + 1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, C * 2 + 5, C * 3 + g + 5⟩ := by
  step fm; step fm; step fm; step fm; step fm; step fm
  apply stepStar_trans (cDrain (C + 1) 2 (g + 2))
  rw [show C * 2 + 5 = 2 + 1 + 2 * (C + 1) from by ring,
    show C * 3 + g + 5 = (g + 2) + 3 * (C + 1) from by ring]; finish

/-- Residue tail for `r = 5`. -/
theorem tail_r5 (C g : ℕ) :
    (⟨0, 5, C, 0, g + 1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, C * 2 + 7, C * 3 + g + 9⟩ := by
  step fm; step fm; step fm; step fm; step fm; step fm
  apply stepStar_trans (cDrain (C + 3) 0 g)
  rw [show C * 2 + 7 = 0 + 1 + 2 * (C + 3) from by ring,
    show C * 3 + g + 9 = g + 3 * (C + 3) from by ring]; finish

/-- Residue tail for `r = 7`. -/
theorem tail_r7 (C g : ℕ) :
    (⟨0, 7, C, 0, g + 1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, C * 2 + 9, C * 3 + g + 13⟩ := by
  step fm; step fm; step fm; step fm; step fm
  step fm; step fm; step fm; step fm; step fm
  apply stepStar_trans (cDrain (C + 4) 0 (g + 1))
  rw [show C * 2 + 9 = 0 + 1 + 2 * (C + 4) from by ring,
    show C * 3 + g + 13 = (g + 1) + 3 * (C + 4) from by ring]; finish

/-- Canonical macro for `d = 8f+1`. -/
theorem macro_r1 (f g : ℕ) :
    (⟨0, 0, 0, 8 * f + 1, f + 1 + g⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 10 * f + 3, 15 * f + g + 1⟩ := by
  apply stepStar_stepPlus_stepPlus (drainD (8 * f + 1) 0 (f + 1 + g))
  rw [show (0 + (8 * f + 1) : ℕ) = 1 + 8 * f from by ring,
    show (f + 1 + g : ℕ) = (g + 1) + f from by ring]
  apply stepStar_stepPlus_stepPlus (fullCycles f 1 0 (g + 1))
  rw [show (0 + 5 * f : ℕ) = 5 * f from by ring,
    show (10 * f + 3 : ℕ) = (5 * f) * 2 + 3 from by ring,
    show (15 * f + g + 1 : ℕ) = (5 * f) * 3 + g + 1 from by ring]
  exact tail_r1 (5 * f) g

/-- Canonical macro for `d = 8f+3`. -/
theorem macro_r3 (f g : ℕ) :
    (⟨0, 0, 0, 8 * f + 3, f + 1 + g⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 10 * f + 5, 15 * f + g + 5⟩ := by
  apply stepStar_stepPlus_stepPlus (drainD (8 * f + 3) 0 (f + 1 + g))
  rw [show (0 + (8 * f + 3) : ℕ) = 3 + 8 * f from by ring,
    show (f + 1 + g : ℕ) = (g + 1) + f from by ring]
  apply stepStar_stepPlus_stepPlus (fullCycles f 3 0 (g + 1))
  rw [show (0 + 5 * f : ℕ) = 5 * f from by ring,
    show (10 * f + 5 : ℕ) = (5 * f) * 2 + 5 from by ring,
    show (15 * f + g + 5 : ℕ) = (5 * f) * 3 + g + 5 from by ring]
  exact tail_r3 (5 * f) g

/-- Canonical macro for `d = 8f+5`. -/
theorem macro_r5 (f g : ℕ) :
    (⟨0, 0, 0, 8 * f + 5, f + 1 + g⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 10 * f + 7, 15 * f + g + 9⟩ := by
  apply stepStar_stepPlus_stepPlus (drainD (8 * f + 5) 0 (f + 1 + g))
  rw [show (0 + (8 * f + 5) : ℕ) = 5 + 8 * f from by ring,
    show (f + 1 + g : ℕ) = (g + 1) + f from by ring]
  apply stepStar_stepPlus_stepPlus (fullCycles f 5 0 (g + 1))
  rw [show (0 + 5 * f : ℕ) = 5 * f from by ring,
    show (10 * f + 7 : ℕ) = (5 * f) * 2 + 7 from by ring,
    show (15 * f + g + 9 : ℕ) = (5 * f) * 3 + g + 9 from by ring]
  exact tail_r5 (5 * f) g

/-- Canonical macro for `d = 8f+7`. -/
theorem macro_r7 (f g : ℕ) :
    (⟨0, 0, 0, 8 * f + 7, f + 1 + g⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 10 * f + 9, 15 * f + g + 13⟩ := by
  apply stepStar_stepPlus_stepPlus (drainD (8 * f + 7) 0 (f + 1 + g))
  rw [show (0 + (8 * f + 7) : ℕ) = 7 + 8 * f from by ring,
    show (f + 1 + g : ℕ) = (g + 1) + f from by ring]
  apply stepStar_stepPlus_stepPlus (fullCycles f 7 0 (g + 1))
  rw [show (0 + 5 * f : ℕ) = 5 * f from by ring,
    show (10 * f + 9 : ℕ) = (5 * f) * 2 + 9 from by ring,
    show (15 * f + g + 13 : ℕ) = (5 * f) * 3 + g + 13 from by ring]
  exact tail_r7 (5 * f) g

/-- Every canonical state `(0,0,0,d,e)` with `d` odd and `e ≥ d/8 + 1` advances to
another such state. -/
theorem advance (d e : ℕ) (hodd : d % 2 = 1) (hfuel : e ≥ d / 8 + 1) :
    ∃ d' e', d' % 2 = 1 ∧ e' ≥ d' / 8 + 1 ∧ (⟨0, 0, 0, d, e⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, d', e'⟩ := by
  obtain ⟨f, r, hr, rfl⟩ : ∃ f r, r < 8 ∧ d = 8 * f + r :=
    ⟨d / 8, d % 8, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod d 8).symm⟩
  have hef : e ≥ f + 1 := by omega
  obtain ⟨g, rfl⟩ : ∃ g, e = f + 1 + g := ⟨e - (f + 1), by omega⟩
  interval_cases r
  · omega
  · exact ⟨10 * f + 3, 15 * f + g + 1, by omega, by omega, macro_r1 f g⟩
  · omega
  · exact ⟨10 * f + 5, 15 * f + g + 5, by omega, by omega, macro_r3 f g⟩
  · omega
  · exact ⟨10 * f + 7, 15 * f + g + 9, by omega, by omega, macro_r5 f g⟩
  · omega
  · exact ⟨10 * f + 9, 15 * f + g + 13, by omega, by omega, macro_r7 f g⟩

/-- The machine does not halt. -/
theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨0, 0, 0, 1, 1⟩ : Q)) (by execute fm 1)
  apply progress_nonhalt (fun q => ∃ d e, q = (⟨0, 0, 0, d, e⟩ : Q) ∧ d % 2 = 1 ∧ e ≥ d / 8 + 1)
  · rintro q ⟨d, e, rfl, hodd, hfuel⟩
    obtain ⟨d', e', hodd', hfuel', htr⟩ := advance d e hodd hfuel
    exact ⟨⟨0, 0, 0, d', e'⟩, ⟨d', e', rfl, hodd', hfuel'⟩, htr⟩
  · exact ⟨1, 1, rfl, by norm_num, by norm_num⟩

end Sz23_694_unofficial_420
