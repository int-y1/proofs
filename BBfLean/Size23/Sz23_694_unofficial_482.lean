import BBfLean.FM
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# sz23_694_unofficial #482: [7/15, 22/3, 27/77, 5/11, 3993/2]

Vector representation:
```
 0 -1 -1  1  0
 1 -1  0  0  1
 0  3  0 -1 -1
 0  0  1  0 -1
-1  1  0  0  3
```

This Fractran program doesn't halt. The reachable orbit passes through canonical
states `(a,0,0,0,e)` and each reaches the next canonical state via a clean
piecewise-affine macro (a base-10 odometer): `a ↦ a + 2e` while `e ↦ e + 4 + 4⌊e/10⌋`.
Writing `e = 10(k+1)+r` with `r < 10`, the size register grows to `14k+r+18`, which is
again `≥ 10`, so the family is closed and `e` strictly increases without bound. The
macro decomposes as: drain `e` into `c`; run `⌊e/10⌋` "super-rounds" that each convert
10 units of `c` into 7 units of `d` (spending 1 of `a`); then a residue-`r` finish that
drains the leftover `c` and then converts `d` back into `a` and `e`. Since `e ≥ 10` and
`e ≤ a` are preserved and `e` grows without bound, no halting state is ever reached.
(This machine is the register-conjugate of the proven #250 under the 3-cycle
`c → d → e → c`, but the swapped fraction order flips the Q1/Q3 priority, so the
super-round and residue phases are re-derived here.)

Author: Claude Code (Opus 4.8)
Tokens used: 132698
-/

namespace Sz23_694_unofficial_482

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+1, b, c, d, e+1⟩
  | ⟨a, b, c, d+1, e+1⟩ => some ⟨a, b+3, c, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d, e+3⟩
  | _ => none

/-! ## Elementary register transfer -/

/-- Drain register `e` fully into `c` (rule R4 repeated). -/
theorem drainD : ∀ d a e, ((a,0,e,0,d):Q) [fm]⊢* (a,0,e+d,0,0) := by
  intro d; induction' d with d ih <;> intro a e
  · simp only [Nat.add_zero]; finish
  · step fm
    rw [show e+(d+1) = (e+1)+d from by ring]
    exact ih a (e+1)

/-! ## Super-round: converts 10 of `c` into 7 of `d`, spending 1 of `a` -/

/-- One super-round (14 steps: `R5`, then interleaved `R1`/`R3`). -/
theorem superRound (A c d : ℕ) : ((A+1,0,c+10,d,0):Q) [fm]⊢⁺ (A,0,c,d+7,0) := by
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

/-! ## Draining `d` back into `a` and `e` (rounds of `R3`,`R2`,`R2`,`R2`) -/

/-- Convert the whole `d` register into `a` and `e` (needs `e ≥ 1`). -/
theorem phase3 : ∀ D a e, ((a,0,0,D,e+1):Q) [fm]⊢* (a+3*D, 0, 0, 0, e+1+2*D) := by
  intro D; induction' D with D ih <;> intro a e
  · simp only [Nat.mul_zero, Nat.add_zero]; finish
  · step fm; step fm; step fm; step fm
    have h := ih (a+3) (e+2)
    rw [show a+3*(D+1) = (a+3)+3*D from by ring,
        show e+1+2*(D+1) = (e+2)+1+2*D from by ring]
    exact h

/-! ## Residue-`r` finish followed by the `d`-drain -/

/-- The residue finish (`r < 10`) plus the `d`-drain, landing on the next canonical
    state. `a ↦ a + 3D + 2r`, `e ↦ 2D + r + 4` (with `a = g+1`, `D` the current `d`). -/
theorem tail (r g D : ℕ) (hr : r < 10) :
    ((g+1, 0, r, D, 0):Q) [fm]⊢⁺ (g+3*D+2*r+1, 0, 0, 0, 2*D+r+4) := by
  interval_cases r
  · step fm; step fm
    have h := phase3 D (g+1) 3
    rw [show g+3*D+2*0+1 = (g+1)+3*D from by ring, show 2*D+0+4 = 3+1+2*D from by ring]
    exact h
  · step fm; step fm
    have h := phase3 (D+1) g 2
    rw [show g+3*D+2*1+1 = g+3*(D+1) from by ring, show 2*D+1+4 = 2+1+2*(D+1) from by ring]
    exact h
  · step fm; step fm; step fm; step fm; step fm; step fm
    have h := phase3 (D+1) (g+2) 3
    rw [show g+3*D+2*2+1 = (g+2)+3*(D+1) from by ring, show 2*D+2+4 = 3+1+2*(D+1) from by ring]
    exact h
  · step fm; step fm; step fm; step fm; step fm; step fm
    have h := phase3 (D+2) (g+1) 2
    rw [show g+3*D+2*3+1 = (g+1)+3*(D+2) from by ring, show 2*D+3+4 = 2+1+2*(D+2) from by ring]
    exact h
  · step fm; step fm; step fm; step fm; step fm; step fm
    have h := phase3 (D+3) g 1
    rw [show g+3*D+2*4+1 = g+3*(D+3) from by ring, show 2*D+4+4 = 1+1+2*(D+3) from by ring]
    exact h
  · step fm; step fm; step fm; step fm; step fm
    step fm; step fm; step fm; step fm; step fm
    have h := phase3 (D+3) (g+2) 2
    rw [show g+3*D+2*5+1 = (g+2)+3*(D+3) from by ring, show 2*D+5+4 = 2+1+2*(D+3) from by ring]
    exact h
  · step fm; step fm; step fm; step fm; step fm
    step fm; step fm; step fm; step fm; step fm
    have h := phase3 (D+4) (g+1) 1
    rw [show g+3*D+2*6+1 = (g+1)+3*(D+4) from by ring, show 2*D+6+4 = 1+1+2*(D+4) from by ring]
    exact h
  · step fm; step fm; step fm; step fm; step fm
    step fm; step fm; step fm; step fm; step fm
    have h := phase3 (D+5) g 0
    rw [show g+3*D+2*7+1 = g+3*(D+5) from by ring, show 2*D+7+4 = 0+1+2*(D+5) from by ring]
    exact h
  · step fm; step fm; step fm; step fm; step fm; step fm; step fm
    step fm; step fm; step fm; step fm; step fm; step fm; step fm
    have h := phase3 (D+5) (g+2) 1
    rw [show g+3*D+2*8+1 = (g+2)+3*(D+5) from by ring, show 2*D+8+4 = 1+1+2*(D+5) from by ring]
    exact h
  · step fm; step fm; step fm; step fm; step fm; step fm; step fm
    step fm; step fm; step fm; step fm; step fm; step fm; step fm
    have h := phase3 (D+6) (g+1) 0
    rw [show g+3*D+2*9+1 = (g+1)+3*(D+6) from by ring, show 2*D+9+4 = 0+1+2*(D+6) from by ring]
    exact h

/-! ## Canonical → canonical macro -/

/-- `(k+2+g, 0, 0, 0, 10(k+1)+r) ⊢⁺ (g+21k+2r+22, 0, 0, 0, 14k+r+18)`. -/
theorem mainMacro (k r g : ℕ) (hr : r < 10) :
    ((k+2+g, 0, 0, 0, 10*(k+1)+r):Q) [fm]⊢⁺ (g+21*k+2*r+22, 0, 0, 0, 14*k+r+18) := by
  have h1 := drainD (10*(k+1)+r) (k+2+g) 0
  rw [show (0:ℕ)+(10*(k+1)+r) = 10*(k+1)+r from by ring] at h1
  have h2 := rounds (k+1) (g+1) r 0
  rw [show (g+1)+(k+1) = k+2+g from by ring, show r+10*(k+1) = 10*(k+1)+r from by ring,
      show (0:ℕ)+7*(k+1) = 7*(k+1) from by ring] at h2
  have h3 := tail r g (7*(k+1)) hr
  rw [show g+3*(7*(k+1))+2*r+1 = g+21*k+2*r+22 from by ring,
      show 2*(7*(k+1))+r+4 = 14*k+r+18 from by ring] at h3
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

end Sz23_694_unofficial_482
