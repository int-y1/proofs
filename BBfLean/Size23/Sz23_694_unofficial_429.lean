import BBfLean.FM
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# sz23_694_unofficial #429: [5/6, 8/35, 77/2, 3/7, 98/33]

Vector representation:
```
-1 -1  1  0  0
 3  0 -1 -1  0
-1  0  0  1  1
 0  1  0 -1  0
 1 -1  0  2 -1
```

This Fractran program does NOT halt.

## Orbit structure

The reachable orbit runs through the canonical family `(0, 0, 0, d, e)` (registers
`a`, `b`, `c` empty) with `d` odd and `d ≥ 3`. Restricting to that family gives a
Collatz-like index map (`d` grows by a factor `≈ 5/4` with irregular rounding), but
*widening* by the residue `d mod 8` makes it a clean piecewise-affine odometer.
Writing `d = 8·k + r` with `r ∈ {1,3,5,7}`, each canonical macro-step is:
`r=1: (8k+1, e) ↦ (10k+3, e+14k)`, `r=3: (8k+3, e) ↦ (10k+5, e+14k+4)`,
`r=5: (8k+5, e) ↦ (10k+7, e+14k+8)`, `r=7: (8k+7, e) ↦ (10k+9, e+14k+12)`.
Register `e` fuels the `R5` rule and is only ever decremented `k+1 = ⌊d/8⌋+1` times
per macro (then replenished), so as long as `e ≥ ⌊d/8⌋+1` the machine keeps going;
since `e` grows far faster than `⌊d/8⌋`, that fuel invariant is preserved forever and
the program never halts. (This is the priority-swapped sibling of #420: the high-level
`(d,e)` map is identical, but the internal super-round differs — instead of draining
`c` straight into `d`/`e`, this machine pumps `c` into `a` via an `R3,R2` alternation
and then lets `a` descend into `d`/`e` via `R3`.)

## Proof structure

Each macro `(0,0,0,d,e) ⊢⁺ (0,0,0,d',e')` decomposes into: `drainD` (R4: move `d` into
`b`), `fullCycles` (the 10-step R5/R1/R2 super-round, consuming 8 of `b` and 1 of `e`
while producing 5 of `c` per round), a short residue-specific opener, then `pump`
(R3,R2 alternation moving `c` into `a`) and `descent` (R3 moving `a` into `d`/`e`).
`advance` dispatches on `d mod 8`, and `progress_nonhalt` with the fuel invariant
`e ≥ d/8 + 1` turns the covered transition table into `¬halts`.

Author: Claude
Tokens used: 113852
-/

namespace Sz23_694_unofficial_429

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a+3, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+1, e+1⟩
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

/-- Full super-round iterated: `f` rounds, each spending 8 of `b` and 1 of `e` to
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

/-- `c`-pump (`R3, R2` repeated): each unit of `c` adds 2 to `a` and 1 to `e`. -/
theorem pump : ∀ C A E, (⟨A + 1, 0, C, 0, E⟩ : Q) [fm]⊢* ⟨A + 1 + 2 * C, 0, 0, 0, E + C⟩ := by
  intro C; induction C with
  | zero =>
    intro A E
    rw [show A + 1 + 2 * 0 = A + 1 from by ring, show E + 0 = E from by ring]; finish
  | succ C ih =>
    intro A E
    step fm; step fm
    apply stepStar_trans (ih (A + 2) (E + 1))
    rw [show A + 2 + 1 + 2 * C = A + 1 + 2 * (C + 1) from by ring,
      show E + 1 + C = E + (C + 1) from by ring]; finish

/-- `a`-descent (`R3` repeated): all of `a` is moved into `d` and `e`. -/
theorem descent : ∀ A D E, (⟨A, 0, 0, D, E⟩ : Q) [fm]⊢* ⟨0, 0, 0, D + A, E + A⟩ := by
  intro A; induction A with
  | zero =>
    intro D E
    rw [show D + 0 = D from by ring, show E + 0 = E from by ring]; finish
  | succ A ih =>
    intro D E
    step fm
    apply stepStar_trans (ih (D + 1) (E + 1))
    rw [show D + 1 + A = D + (A + 1) from by ring, show E + 1 + A = E + (A + 1) from by ring]; finish

/-- Combined `pump` then `descent`: `c` and `a` end up wholly inside `d` and `e`. -/
theorem pumpDescent (A C E : ℕ) :
    (⟨A + 1, 0, C, 0, E⟩ : Q) [fm]⊢* ⟨0, 0, 0, A + 1 + 2 * C, E + A + 1 + 3 * C⟩ := by
  apply stepStar_trans (pump C A E)
  have h := descent (A + 1 + 2 * C) 0 (E + C)
  rw [show (0 : ℕ) + (A + 1 + 2 * C) = A + 1 + 2 * C from by ring,
    show (E + C) + (A + 1 + 2 * C) = E + A + 1 + 3 * C from by ring] at h
  exact h

/-- Residue opener for `r = 1` (`R5, R2, R2`), then the pump/descent. -/
theorem tail_r1 (C g : ℕ) :
    (⟨0, 1, C + 2, 0, g + 1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 2 * C + 7, 3 * C + g + 7⟩ := by
  step fm; step fm; step fm
  apply stepStar_trans (pumpDescent 6 C g)
  rw [show (6 : ℕ) + 1 + 2 * C = 2 * C + 7 from by ring,
    show g + 6 + 1 + 3 * C = 3 * C + g + 7 from by ring]; finish

/-- Residue opener for `r = 3`. -/
theorem tail_r3 (C g : ℕ) :
    (⟨0, 3, C, 0, g + 1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 2 * C + 5, 3 * C + g + 5⟩ := by
  step fm; step fm; step fm; step fm; step fm
  apply stepStar_trans (pumpDescent 4 C g)
  rw [show (4 : ℕ) + 1 + 2 * C = 2 * C + 5 from by ring,
    show g + 4 + 1 + 3 * C = 3 * C + g + 5 from by ring]; finish

/-- Residue opener for `r = 5`. -/
theorem tail_r5 (C g : ℕ) :
    (⟨0, 5, C, 0, g + 1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 2 * C + 7, 3 * C + g + 9⟩ := by
  step fm; step fm; step fm; step fm; step fm; step fm; step fm
  apply stepStar_trans (pumpDescent 2 (C + 2) g)
  rw [show (2 : ℕ) + 1 + 2 * (C + 2) = 2 * C + 7 from by ring,
    show g + 2 + 1 + 3 * (C + 2) = 3 * C + g + 9 from by ring]; finish

/-- Residue opener for `r = 7`. -/
theorem tail_r7 (C g : ℕ) :
    (⟨0, 7, C, 0, g + 1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 2 * C + 9, 3 * C + g + 13⟩ := by
  step fm; step fm; step fm; step fm; step fm
  step fm; step fm; step fm; step fm
  apply stepStar_trans (pumpDescent 0 (C + 4) g)
  rw [show (0 : ℕ) + 1 + 2 * (C + 4) = 2 * C + 9 from by ring,
    show g + 0 + 1 + 3 * (C + 4) = 3 * C + g + 13 from by ring]; finish

/-- Canonical macro for `d = 8k+1` (needs `k ≥ 1`, i.e. `d ≥ 9`). -/
theorem macro_r1 (k g : ℕ) (hk : 1 ≤ k) :
    (⟨0, 0, 0, 8 * k + 1, k + 1 + g⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 10 * k + 3, 15 * k + g + 1⟩ := by
  obtain ⟨f, rfl⟩ : ∃ f, k = f + 1 := ⟨k - 1, by omega⟩
  apply stepStar_stepPlus_stepPlus (drainD (8 * (f + 1) + 1) 0 ((f + 1) + 1 + g))
  rw [show (0 + (8 * (f + 1) + 1) : ℕ) = 1 + 8 * (f + 1) from by ring,
    show ((f + 1) + 1 + g : ℕ) = (g + 1) + (f + 1) from by ring]
  apply stepStar_stepPlus_stepPlus (fullCycles (f + 1) 1 0 (g + 1))
  rw [show (0 + 5 * (f + 1) : ℕ) = (5 * f + 3) + 2 from by ring,
    show (10 * (f + 1) + 3 : ℕ) = 2 * (5 * f + 3) + 7 from by ring,
    show (15 * (f + 1) + g + 1 : ℕ) = 3 * (5 * f + 3) + g + 7 from by ring]
  exact tail_r1 (5 * f + 3) g

/-- Canonical macro for `d = 8k+3`. -/
theorem macro_r3 (k g : ℕ) :
    (⟨0, 0, 0, 8 * k + 3, k + 1 + g⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 10 * k + 5, 15 * k + g + 5⟩ := by
  apply stepStar_stepPlus_stepPlus (drainD (8 * k + 3) 0 (k + 1 + g))
  rw [show (0 + (8 * k + 3) : ℕ) = 3 + 8 * k from by ring,
    show (k + 1 + g : ℕ) = (g + 1) + k from by ring]
  apply stepStar_stepPlus_stepPlus (fullCycles k 3 0 (g + 1))
  rw [show (0 + 5 * k : ℕ) = 5 * k from by ring,
    show (10 * k + 5 : ℕ) = 2 * (5 * k) + 5 from by ring,
    show (15 * k + g + 5 : ℕ) = 3 * (5 * k) + g + 5 from by ring]
  exact tail_r3 (5 * k) g

/-- Canonical macro for `d = 8k+5`. -/
theorem macro_r5 (k g : ℕ) :
    (⟨0, 0, 0, 8 * k + 5, k + 1 + g⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 10 * k + 7, 15 * k + g + 9⟩ := by
  apply stepStar_stepPlus_stepPlus (drainD (8 * k + 5) 0 (k + 1 + g))
  rw [show (0 + (8 * k + 5) : ℕ) = 5 + 8 * k from by ring,
    show (k + 1 + g : ℕ) = (g + 1) + k from by ring]
  apply stepStar_stepPlus_stepPlus (fullCycles k 5 0 (g + 1))
  rw [show (0 + 5 * k : ℕ) = 5 * k from by ring,
    show (10 * k + 7 : ℕ) = 2 * (5 * k) + 7 from by ring,
    show (15 * k + g + 9 : ℕ) = 3 * (5 * k) + g + 9 from by ring]
  exact tail_r5 (5 * k) g

/-- Canonical macro for `d = 8k+7`. -/
theorem macro_r7 (k g : ℕ) :
    (⟨0, 0, 0, 8 * k + 7, k + 1 + g⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 10 * k + 9, 15 * k + g + 13⟩ := by
  apply stepStar_stepPlus_stepPlus (drainD (8 * k + 7) 0 (k + 1 + g))
  rw [show (0 + (8 * k + 7) : ℕ) = 7 + 8 * k from by ring,
    show (k + 1 + g : ℕ) = (g + 1) + k from by ring]
  apply stepStar_stepPlus_stepPlus (fullCycles k 7 0 (g + 1))
  rw [show (0 + 5 * k : ℕ) = 5 * k from by ring,
    show (10 * k + 9 : ℕ) = 2 * (5 * k) + 9 from by ring,
    show (15 * k + g + 13 : ℕ) = 3 * (5 * k) + g + 13 from by ring]
  exact tail_r7 (5 * k) g

/-- Every canonical state `(0,0,0,d,e)` with `d` odd, `d ≥ 3` and `e ≥ d/8 + 1`
advances to another such state. -/
theorem advance (d e : ℕ) (hodd : d % 2 = 1) (hd3 : 3 ≤ d) (hfuel : e ≥ d / 8 + 1) :
    ∃ d' e', d' % 2 = 1 ∧ 3 ≤ d' ∧ e' ≥ d' / 8 + 1 ∧
      (⟨0, 0, 0, d, e⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, d', e'⟩ := by
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 8 ∧ d = 8 * k + r :=
    ⟨d / 8, d % 8, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod d 8).symm⟩
  have hek : e ≥ k + 1 := by omega
  obtain ⟨g, rfl⟩ : ∃ g, e = k + 1 + g := ⟨e - (k + 1), by omega⟩
  interval_cases r
  · omega
  · exact ⟨10 * k + 3, 15 * k + g + 1, by omega, by omega, by omega, macro_r1 k g (by omega)⟩
  · omega
  · exact ⟨10 * k + 5, 15 * k + g + 5, by omega, by omega, by omega, macro_r3 k g⟩
  · omega
  · exact ⟨10 * k + 7, 15 * k + g + 9, by omega, by omega, by omega, macro_r5 k g⟩
  · omega
  · exact ⟨10 * k + 9, 15 * k + g + 13, by omega, by omega, by omega, macro_r7 k g⟩

/-- The machine does not halt. -/
theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨0, 0, 0, 3, 1⟩ : Q)) (by execute fm 4)
  apply progress_nonhalt
    (fun q => ∃ d e, q = (⟨0, 0, 0, d, e⟩ : Q) ∧ d % 2 = 1 ∧ 3 ≤ d ∧ e ≥ d / 8 + 1)
  · rintro q ⟨d, e, rfl, hodd, hd3, hfuel⟩
    obtain ⟨d', e', hodd', hd3', hfuel', htr⟩ := advance d e hodd hd3 hfuel
    exact ⟨⟨0, 0, 0, d', e'⟩, ⟨d', e', rfl, hodd', hd3', hfuel'⟩, htr⟩
  · exact ⟨3, 1, rfl, by norm_num, by norm_num, by norm_num⟩

end Sz23_694_unofficial_429
