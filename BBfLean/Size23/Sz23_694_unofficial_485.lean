import BBfLean.FM
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# sz23_694_unofficial #485: [7/15, 27/77, 22/3, 5/11, 3993/2]

Vector representation:
```
 0 -1 -1  1  0
 0  3  0 -1 -1
 1 -1  0  0  1
 0  0  1  0 -1
-1  1  0  0  3
```

This Fractran program doesn't halt. The reachable orbit passes through canonical
states `(a,0,0,0,e)` and each reaches the next via a clean piecewise-affine macro
(a base-10 odometer): `a ↦ a + 2e` while `e ↦ e + 4 + 4⌊e/10⌋`. Writing
`e = 10(k+1)+r` with `r < 10`, the size register grows to `14k+r+18 ≥ 10`, so the
family is closed and `e` strictly increases without bound. The macro decomposes as:
drain `e` fully into `c`; run `⌊e/10⌋` "super-rounds" that each convert 10 units of
`c` into 7 units of `d` (spending 1 of `a`); then a residue-`r` finish that consumes
the leftover `c`, drains `d` back into `a`/`e`, and refills `e`. Since `10 ≤ e` and
`e ≤ a` are preserved and `e` grows without bound, no halting state is ever reached.
(This machine has the same fractions as the proven #482 but in a different order,
which flips the R2/R3 priority; the super-round and residue phases are re-derived
here, though the net canonical→canonical map is identical to #482.)

Author: Claude
Tokens used: 112882
-/

namespace Sz23_694_unofficial_485

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b, c, d+1, e+1⟩ => some ⟨a, b+3, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+1, b, c, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d, e+3⟩
  | _ => none

/-! ## Elementary register transfer -/

/-- Drain register `e` fully into `c` (rule R4 repeated). -/
theorem drainE : ∀ e a c, ((a,0,c,0,e):Q) [fm]⊢* (a,0,c+e,0,0) := by
  intro e; induction' e with e ih <;> intro a c
  · simp only [Nat.add_zero]; finish
  · step fm
    rw [show c+(e+1) = (c+1)+e from by ring]
    exact ih a (c+1)

/-! ## Super-round: converts 10 of `c` into 7 of `d`, spending 1 of `a` -/

/-- One super-round (14 steps: `R5`, `R1`, then `(R3,R1,R1,R1)` three times). -/
theorem superRound (A C D : ℕ) : ((A+1,0,C+10,D,0):Q) [fm]⊢⁺ (A,0,C,D+7,0) := by
  step fm; step fm; step fm; step fm; step fm; step fm; step fm
  step fm; step fm; step fm; step fm; step fm; step fm; step fm
  finish

/-- Iterate `k` super-rounds. -/
theorem rounds : ∀ k A c d, ((A+k, 0, c+10*k, d, 0):Q) [fm]⊢* (A, 0, c, d+7*k, 0) := by
  intro k; induction' k with k ih <;> intro A c d
  · simp only [Nat.mul_zero, Nat.add_zero]; finish
  · have step1 := superRound (A+k) (c+10*k) d
    have step2 := ih A c (d+7)
    rw [show A+(k+1) = (A+k)+1 from by ring, show c+10*(k+1) = (c+10*k)+10 from by ring,
        show d+7*(k+1) = (d+7)+7*k from by ring]
    exact stepStar_trans (stepPlus_stepStar step1) step2

/-! ## Draining `d` and then `b` back into `a` and `e` -/

/-- Drain `d` into `a` and `b` via `R2`,`R3` rounds (needs `b ≥ 1`). -/
theorem phaseT2 : ∀ D a b, ((a, b+1, 0, D, 0):Q) [fm]⊢* (a+D, b+1+2*D, 0, 0, 0) := by
  intro D; induction' D with D ih <;> intro a b
  · simp only [Nat.mul_zero, Nat.add_zero]; finish
  · step fm; step fm
    have h := ih (a+1) (b+2)
    rw [show a+(D+1) = (a+1)+D from by ring,
        show b+1+2*(D+1) = (b+2)+1+2*D from by ring]
    exact h

/-- Drain `b` into `a` and `e` (rule R2 repeated). -/
theorem drainB : ∀ B a e, ((a, B, 0, 0, e):Q) [fm]⊢* (a+B, 0, 0, 0, e+B) := by
  intro B; induction' B with B ih <;> intro a e
  · simp only [Nat.add_zero]; finish
  · step fm
    have h := ih (a+1) (e+1)
    rw [show a+(B+1) = (a+1)+B from by ring, show e+(B+1) = (e+1)+B from by ring]
    exact h

/-- Combined `d`-drain then `b`-drain, landing on the next canonical state. -/
theorem tailDrain (D a b : ℕ) :
    ((a, b+1, 0, D, 0):Q) [fm]⊢* (a+3*D+b+1, 0, 0, 0, 2*D+b+1) := by
  have h2 := phaseT2 D a b
  have h3 := drainB (b+1+2*D) (a+D) 0
  rw [show a+3*D+b+1 = (a+D)+(b+1+2*D) from by ring,
      show 2*D+b+1 = 0+(b+1+2*D) from by ring]
  exact stepStar_trans h2 h3

/-! ## Residue-`r` finish followed by the drain -/

/-- The residue finish (`r < 10`) plus the drain, landing on the next canonical
    state. `a ↦ a + 3d + 2r + 10`, `e ↦ 2d + r + 10`. -/
theorem tail (r g d : ℕ) (hr : r < 10) :
    ((g+1, 0, r, d+3, 0):Q) [fm]⊢⁺ (g+3*d+2*r+10, 0, 0, 0, 2*d+r+10) := by
  interval_cases r
  · step fm; step fm; step fm; step fm
    rw [show g+3*d+2*0+10 = g+3*d+9+1 from by ring,
        show 2*d+0+10 = 2*d+9+1 from by ring]
    exact tailDrain d g 9
  · step fm; step fm; step fm; step fm; step fm
    rw [show g+3*d+2*1+10 = g+3*(d+1)+8+1 from by ring,
        show 2*d+1+10 = 2*(d+1)+8+1 from by ring]
    exact tailDrain (d+1) g 8
  · step fm; step fm; step fm; step fm; step fm; step fm
    rw [show g+3*d+2*2+10 = g+3*(d+2)+7+1 from by ring,
        show 2*d+2+10 = 2*(d+2)+7+1 from by ring]
    exact tailDrain (d+2) g 7
  · step fm; step fm; step fm; step fm; step fm; step fm; step fm
    rw [show g+3*d+2*3+10 = g+3*(d+3)+6+1 from by ring,
        show 2*d+3+10 = 2*(d+3)+6+1 from by ring]
    exact tailDrain (d+3) g 6
  · step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm
    rw [show g+3*d+2*4+10 = g+3*(d+4)+5+1 from by ring,
        show 2*d+4+10 = 2*(d+4)+5+1 from by ring]
    exact tailDrain (d+4) g 5
  · step fm; step fm; step fm; step fm; step fm
    step fm; step fm; step fm; step fm
    rw [show g+3*d+2*5+10 = g+3*(d+5)+4+1 from by ring,
        show 2*d+5+10 = 2*(d+5)+4+1 from by ring]
    exact tailDrain (d+5) g 4
  · step fm; step fm; step fm; step fm; step fm
    step fm; step fm; step fm; step fm; step fm
    rw [show g+3*d+2*6+10 = g+3*(d+6)+3+1 from by ring,
        show 2*d+6+10 = 2*(d+6)+3+1 from by ring]
    exact tailDrain (d+6) g 3
  · step fm; step fm; step fm; step fm; step fm; step fm
    step fm; step fm; step fm; step fm; step fm
    rw [show g+3*d+2*7+10 = g+3*(d+7)+2+1 from by ring,
        show 2*d+7+10 = 2*(d+7)+2+1 from by ring]
    exact tailDrain (d+7) g 2
  · step fm; step fm; step fm; step fm; step fm; step fm
    step fm; step fm; step fm; step fm; step fm; step fm
    rw [show g+3*d+2*8+10 = g+3*(d+8)+1+1 from by ring,
        show 2*d+8+10 = 2*(d+8)+1+1 from by ring]
    exact tailDrain (d+8) g 1
  · step fm; step fm; step fm; step fm; step fm; step fm; step fm
    step fm; step fm; step fm; step fm; step fm; step fm
    rw [show g+3*d+2*9+10 = g+3*(d+9)+0+1 from by ring,
        show 2*d+9+10 = 2*(d+9)+0+1 from by ring]
    exact tailDrain (d+9) g 0

/-! ## Canonical → canonical macro -/

/-- `(k+2+g, 0, 0, 0, 10(k+1)+r) ⊢⁺ (g+21k+2r+22, 0, 0, 0, 14k+r+18)`. -/
theorem mainMacro (k r g : ℕ) (hr : r < 10) :
    ((k+2+g, 0, 0, 0, 10*(k+1)+r):Q) [fm]⊢⁺ (g+21*k+2*r+22, 0, 0, 0, 14*k+r+18) := by
  have h1 := drainE (10*(k+1)+r) (k+2+g) 0
  rw [show (0:ℕ)+(10*(k+1)+r) = 10*(k+1)+r from by ring] at h1
  have h2 := rounds (k+1) (g+1) r 0
  rw [show (g+1)+(k+1) = k+2+g from by ring, show r+10*(k+1) = 10*(k+1)+r from by ring,
      show (0:ℕ)+7*(k+1) = 7*(k+1) from by ring] at h2
  have h3 := tail r g (7*k+4) hr
  rw [show (7*k+4)+3 = 7*(k+1) from by ring,
      show g+3*(7*k+4)+2*r+10 = g+21*k+2*r+22 from by ring,
      show 2*(7*k+4)+r+10 = 14*k+r+18 from by ring] at h3
  exact stepStar_stepPlus_stepPlus (stepStar_trans h1 h2) h3

/-! ## Main theorem -/

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ((25,0,0,0,12):Q)) (by execute fm 66)
  apply progress_nonhalt (fm := fm)
    (P := fun q ↦ ∃ a d, q = ((a,0,0,0,d):Q) ∧ 10 ≤ d ∧ d ≤ a)
  · rintro q ⟨a, d, rfl, hd, hda⟩
    obtain ⟨k, hk⟩ : ∃ k, d/10 = k+1 := ⟨d/10 - 1, by omega⟩
    obtain ⟨g, hg⟩ : ∃ g, a = k+2+g := ⟨a - (k+2), by omega⟩
    obtain ⟨r, hr, hdeq⟩ : ∃ r, r < 10 ∧ d = 10*(k+1) + r :=
      ⟨d % 10, by omega, by omega⟩
    subst hg
    subst hdeq
    exact ⟨((g+21*k+2*r+22, 0, 0, 0, 14*k+r+18):Q),
      ⟨g+21*k+2*r+22, 14*k+r+18, rfl, by omega, by omega⟩, mainMacro k r g hr⟩
  · exact ⟨25, 12, rfl, by omega, by omega⟩

end Sz23_694_unofficial_485
