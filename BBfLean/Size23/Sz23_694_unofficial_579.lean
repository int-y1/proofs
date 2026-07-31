import BBfLean.FM
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# sz23_694_unofficial #579: [8/15, 3/14, 55/2, 7/5, 50/77]

Vector representation:
```
 3 -1 -1  0  0
-1  1  0 -1  0
-1  0  1  0  1
 0  0 -1  1  0
 1  0  2 -1 -1
```

This Fractran program does NOT halt.

## Orbit structure

This machine is the register-relabel of the proven cluster member #420 under the
permutation `σ : (a,b,c,d,e) ↦ (a,c,d,b,e)`; the two are conjugate on their reachable
orbit but not as total functions, because the fraction order flips rule priority.
Consequently the macro table ports but the internal phase lemmas had to be
re-derived. The reachable orbit runs through the canonical family `(0,0,C,0,e)`
(registers `a`, `b`, `d` empty) with `C` odd. Restricting to that family alone gives
a Collatz-like index map (`C` grows by a factor `≈ 5/4` with irregular rounding), but
*widening* by the residue `C mod 8` makes it a clean piecewise-affine odometer.
Writing `C = 8·f + r` with `r ∈ {1,3,5,7}`, each canonical macro-step maps
`(8f+r, e) ↦ (10f+r+2, e+…)`. Register `e` fuels the `R5` rule and is decremented at
most `f+1` times per macro (then replenished), so as long as `e ≥ f+1 = ⌊C/8⌋+1` the
machine keeps going; since `e` grows far faster than `⌊C/8⌋`, that fuel invariant is
preserved forever and the program never halts.

## Proof structure

Each macro `(0,0,C,0,e) ⊢⁺ (0,0,C',0,e')` decomposes into: `drainD` (R4, move `c`
into `d`), `fullCycles` (repeat a `round` = one `R5` pulse then `convert'`, consuming
8 of `d` and 1 of `e` while producing 5 of `b`), and a residue-specific tail (one
`R5` then `masterDrain`). `convert'` (R1/R2 only) and `masterDrain` (R1/R2/R3) are the
two engines, both proven by strong induction on a size measure; `masterDrain` needs
the parity invariant `(a+c+d)` odd to rule out the dead configurations that the tight
interdependent drain would otherwise reach. `advance` dispatches on `C mod 8`, and
`progress_nonhalt` with the fuel invariant `e ≥ C/8 + 1` finishes.

Author: Claude
Tokens used: 225221
-/

namespace Sz23_694_unofficial_579

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+3, b, c, d, e⟩
  | ⟨a+1, b, c, d+1, e⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+1, d, e+1⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b, c, d+1, e+1⟩ => some ⟨a+1, b, c+2, d, e⟩
  | _ => none

/-- `c`-drain (`R4` repeated, with `a = b = 0`): all of `c` is moved into `d`. -/
theorem drainD : ∀ n b e, (⟨0, 0, n, b, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, b + n, e⟩ := by
  intro n; induction n with
  | zero => intro b e; rw [show b + 0 = b from by ring]; finish
  | succ n ih =>
    intro b e
    step fm
    apply stepStar_trans (ih (b + 1) e)
    rw [show b + 1 + n = b + (n + 1) from by ring]; finish

/-- R1/R2 engine: drains `a` and `c` to zero (leaving `D0` in the `d` register),
converting them into `b`. Proven by strong induction on the measure `a + 4*c`. -/
theorem convert' : ∀ M a b c dd D0 e Bf, a + 4 * c = M → a + b ≥ 1 → dd = a + 3 * c + D0 →
    Bf = a + b + 2 * c → (⟨a, b, c, dd, e⟩ : Q) [fm]⊢* ⟨0, Bf, 0, D0, e⟩ := by
  intro M
  induction' M using Nat.strongRecOn with M ih
  intro a b c dd D0 e Bf hM hab hdd hBf
  rcases c with _ | c'
  · rcases a with _ | a'
    · obtain rfl : dd = D0 := by omega
      rw [show Bf = b from by omega]; finish
    · obtain ⟨dd', rfl⟩ : ∃ dd', dd = dd' + 1 := ⟨a' + D0, by omega⟩
      step fm
      exact ih a' (by omega) a' (b + 1) 0 dd' D0 e Bf (by omega) (by omega) (by omega) (by omega)
  · rcases b with _ | b'
    · rcases a with _ | a'
      · exfalso; omega
      · obtain ⟨dd', rfl⟩ : ∃ dd', dd = dd' + 1 := ⟨a' + 3 * (c' + 1) + D0, by omega⟩
        step fm
        exact ih (a' + 4 * (c' + 1)) (by omega) a' 1 (c' + 1) dd' D0 e Bf (by omega) (by omega)
          (by omega) (by omega)
    · step fm
      exact ih ((a + 3) + 4 * c') (by omega) (a + 3) b' c' dd D0 e Bf (by omega) (by omega)
        (by omega) (by omega)

/-- One super-round: consume 8 of `d` and 1 of `e`, producing 5 of `b`. -/
theorem round (B D E : ℕ) : (⟨0, B, 0, D + 8, E + 1⟩ : Q) [fm]⊢* ⟨0, B + 5, 0, D, E⟩ := by
  step fm
  exact convert' (1 + 4 * 2) 1 B 2 (D + 7) D E (B + 5) (by ring) (by omega) (by omega) (by omega)

/-- `f` super-rounds. -/
theorem fullCycles : ∀ f B D E, (⟨0, B, 0, D + 8 * f, E + f⟩ : Q) [fm]⊢* ⟨0, B + 5 * f, 0, D, E⟩ := by
  intro f; induction f with
  | zero =>
    intro B D E
    rw [show D + 8 * 0 = D from by ring, show E + 0 = E from by ring,
      show B + 5 * 0 = B from by ring]; finish
  | succ f ih =>
    intro B D E
    rw [show D + 8 * (f + 1) = (D + 8 * f) + 8 from by ring,
      show E + (f + 1) = (E + f) + 1 from by ring]
    apply stepStar_trans (round B (D + 8 * f) (E + f))
    rw [show B + 5 * (f + 1) = (B + 5) + 5 * f from by ring]
    exact ih (B + 5) D E

/-- R1/R2/R3 engine (the tight interdependent drain): drains `a`, `b`, `d` to zero,
accumulating into `c`/`e`. The parity hypothesis `(a+c+d)` odd rules out the dead
configurations the drain would otherwise reach. Strong induction on `a + 4*b + 4*d`. -/
theorem masterDrain : ∀ M a b c d e Cf Ef, a + 4 * b + 4 * d = M → a + 3 * c ≥ d →
    (a + b ≥ 1 ∨ d = 0) → (a + c + d) % 2 = 1 → Cf = a + 2 * b + c + d → Ef = e + a + 3 * b + 2 * d →
    (⟨a, b, c, d, e⟩ : Q) [fm]⊢* ⟨0, 0, Cf, 0, Ef⟩ := by
  intro M
  induction' M using Nat.strongRecOn with M ih
  intro a b c d e Cf Ef hM h1 h2 h3 hCf hEf
  rcases b with _ | b'
  · rcases c with _ | c'
    · rcases a with _ | a'
      · exfalso; omega
      · rcases d with _ | d'
        · step fm
          exact ih a' (by omega) a' 0 1 0 (e + 1) Cf Ef (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega)
        · step fm
          exact ih (a' + 4 * 1 + 4 * d') (by omega) a' 1 0 d' e Cf Ef (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega)
    · rcases a with _ | a'
      · obtain rfl : d = 0 := by omega
        rw [show Cf = c' + 1 from by omega, show Ef = e from by omega]; finish
      · rcases d with _ | d'
        · step fm
          exact ih a' (by omega) a' 0 (c' + 2) 0 (e + 1) Cf Ef (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega)
        · step fm
          exact ih (a' + 4 * 1 + 4 * d') (by omega) a' 1 (c' + 1) d' e Cf Ef (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega)
  · rcases c with _ | c'
    · rcases a with _ | a'
      · exfalso; omega
      · rcases d with _ | d'
        · step fm
          exact ih (a' + 4 * (b' + 1)) (by omega) a' (b' + 1) 1 0 (e + 1) Cf Ef (by omega)
            (by omega) (by omega) (by omega) (by omega) (by omega)
        · step fm
          exact ih (a' + 4 * (b' + 2) + 4 * d') (by omega) a' (b' + 2) 0 d' e Cf Ef (by omega)
            (by omega) (by omega) (by omega) (by omega) (by omega)
    · step fm
      exact ih ((a + 3) + 4 * b' + 4 * d) (by omega) (a + 3) b' c' d e Cf Ef (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)

/-- Residue tail for `r = 1`. -/
theorem tail_r1 (C g : ℕ) :
    (⟨0, C, 0, 1, g + 1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 2 * C + 3, 0, 3 * C + g + 1⟩ := by
  step fm
  exact masterDrain (1 + 4 * C) 1 C 2 0 g (2 * C + 3) (3 * C + g + 1) (by ring) (by omega)
    (by omega) (by omega) (by omega) (by omega)

/-- Residue tail for `r = 3`. -/
theorem tail_r3 (C g : ℕ) :
    (⟨0, C, 0, 3, g + 1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 2 * C + 5, 0, 3 * C + g + 5⟩ := by
  step fm
  exact masterDrain (1 + 4 * C + 4 * 2) 1 C 2 2 g (2 * C + 5) (3 * C + g + 5) (by ring) (by omega)
    (by omega) (by omega) (by omega) (by omega)

/-- Residue tail for `r = 5`. -/
theorem tail_r5 (C g : ℕ) :
    (⟨0, C, 0, 5, g + 1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 2 * C + 7, 0, 3 * C + g + 9⟩ := by
  step fm
  exact masterDrain (1 + 4 * C + 4 * 4) 1 C 2 4 g (2 * C + 7) (3 * C + g + 9) (by ring) (by omega)
    (by omega) (by omega) (by omega) (by omega)

/-- Residue tail for `r = 7`. -/
theorem tail_r7 (C g : ℕ) :
    (⟨0, C, 0, 7, g + 1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 2 * C + 9, 0, 3 * C + g + 13⟩ := by
  step fm
  exact masterDrain (1 + 4 * C + 4 * 6) 1 C 2 6 g (2 * C + 9) (3 * C + g + 13) (by ring) (by omega)
    (by omega) (by omega) (by omega) (by omega)

/-- Canonical macro for `C = 8f+1`. -/
theorem macro_r1 (f g : ℕ) :
    (⟨0, 0, 8 * f + 1, 0, f + 1 + g⟩ : Q) [fm]⊢⁺ ⟨0, 0, 10 * f + 3, 0, 15 * f + g + 1⟩ := by
  apply stepStar_stepPlus_stepPlus (drainD (8 * f + 1) 0 (f + 1 + g))
  rw [show (0 + (8 * f + 1) : ℕ) = 1 + 8 * f from by ring, show (f + 1 + g : ℕ) = (g + 1) + f from by ring]
  apply stepStar_stepPlus_stepPlus (fullCycles f 0 1 (g + 1))
  rw [show (0 + 5 * f : ℕ) = 5 * f from by ring, show (10 * f + 3 : ℕ) = 2 * (5 * f) + 3 from by ring,
    show (15 * f + g + 1 : ℕ) = 3 * (5 * f) + g + 1 from by ring]
  exact tail_r1 (5 * f) g

/-- Canonical macro for `C = 8f+3`. -/
theorem macro_r3 (f g : ℕ) :
    (⟨0, 0, 8 * f + 3, 0, f + 1 + g⟩ : Q) [fm]⊢⁺ ⟨0, 0, 10 * f + 5, 0, 15 * f + g + 5⟩ := by
  apply stepStar_stepPlus_stepPlus (drainD (8 * f + 3) 0 (f + 1 + g))
  rw [show (0 + (8 * f + 3) : ℕ) = 3 + 8 * f from by ring, show (f + 1 + g : ℕ) = (g + 1) + f from by ring]
  apply stepStar_stepPlus_stepPlus (fullCycles f 0 3 (g + 1))
  rw [show (0 + 5 * f : ℕ) = 5 * f from by ring, show (10 * f + 5 : ℕ) = 2 * (5 * f) + 5 from by ring,
    show (15 * f + g + 5 : ℕ) = 3 * (5 * f) + g + 5 from by ring]
  exact tail_r3 (5 * f) g

/-- Canonical macro for `C = 8f+5`. -/
theorem macro_r5 (f g : ℕ) :
    (⟨0, 0, 8 * f + 5, 0, f + 1 + g⟩ : Q) [fm]⊢⁺ ⟨0, 0, 10 * f + 7, 0, 15 * f + g + 9⟩ := by
  apply stepStar_stepPlus_stepPlus (drainD (8 * f + 5) 0 (f + 1 + g))
  rw [show (0 + (8 * f + 5) : ℕ) = 5 + 8 * f from by ring, show (f + 1 + g : ℕ) = (g + 1) + f from by ring]
  apply stepStar_stepPlus_stepPlus (fullCycles f 0 5 (g + 1))
  rw [show (0 + 5 * f : ℕ) = 5 * f from by ring, show (10 * f + 7 : ℕ) = 2 * (5 * f) + 7 from by ring,
    show (15 * f + g + 9 : ℕ) = 3 * (5 * f) + g + 9 from by ring]
  exact tail_r5 (5 * f) g

/-- Canonical macro for `C = 8f+7`. -/
theorem macro_r7 (f g : ℕ) :
    (⟨0, 0, 8 * f + 7, 0, f + 1 + g⟩ : Q) [fm]⊢⁺ ⟨0, 0, 10 * f + 9, 0, 15 * f + g + 13⟩ := by
  apply stepStar_stepPlus_stepPlus (drainD (8 * f + 7) 0 (f + 1 + g))
  rw [show (0 + (8 * f + 7) : ℕ) = 7 + 8 * f from by ring, show (f + 1 + g : ℕ) = (g + 1) + f from by ring]
  apply stepStar_stepPlus_stepPlus (fullCycles f 0 7 (g + 1))
  rw [show (0 + 5 * f : ℕ) = 5 * f from by ring, show (10 * f + 9 : ℕ) = 2 * (5 * f) + 9 from by ring,
    show (15 * f + g + 13 : ℕ) = 3 * (5 * f) + g + 13 from by ring]
  exact tail_r7 (5 * f) g

/-- Every canonical state `(0,0,C,0,e)` with `C` odd and `e ≥ C/8 + 1` advances to
another such state. -/
theorem advance (d e : ℕ) (hodd : d % 2 = 1) (hfuel : e ≥ d / 8 + 1) :
    ∃ d' e', d' % 2 = 1 ∧ e' ≥ d' / 8 + 1 ∧ (⟨0, 0, d, 0, e⟩ : Q) [fm]⊢⁺ ⟨0, 0, d', 0, e'⟩ := by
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
  apply stepStar_not_halts_not_halts (c₂ := (⟨0, 0, 1, 0, 1⟩ : Q)) (by execute fm 1)
  apply progress_nonhalt (fun q => ∃ d e, q = (⟨0, 0, d, 0, e⟩ : Q) ∧ d % 2 = 1 ∧ e ≥ d / 8 + 1)
  · rintro q ⟨d, e, rfl, hodd, hfuel⟩
    obtain ⟨d', e', hodd', hfuel', htr⟩ := advance d e hodd hfuel
    exact ⟨⟨0, 0, d', 0, e'⟩, ⟨d', e', rfl, hodd', hfuel'⟩, htr⟩
  · exact ⟨1, 1, rfl, by norm_num, by norm_num⟩

end Sz23_694_unofficial_579
