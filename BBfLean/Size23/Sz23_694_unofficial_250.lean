import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #250: [27/35, 5/33, 14/3, 11/7, 1029/2]

Vector representation:
```
 0  3 -1 -1  0
 0 -1  1  0 -1
 1 -1  0  1  0
 0  0  0 -1  1
-1  1  0  3  0
```

This Fractran program doesn't halt. The reachable orbit passes through canonical
states `(a,0,0,d,0)` and each reaches the next canonical state via a clean
piecewise-affine macro (a base-10 odometer): `a ↦ a + 2d` while `d ↦ d + 4 + 4⌊d/10⌋`.
Writing `d = 10(k+1)+r` with `r < 10`, the size register grows to `14k+r+18`, which is
again `≥ 10`, so the family is closed and `d` strictly increases without bound. The
macro decomposes as: drain `d` into `e`; run `⌊d/10⌋` "super-rounds" that each convert
10 units of `e` into 7 units of `c` (spending 1 of `a`); then a residue-`r` finish that
drains `c` back into `d` while replenishing `a`. Since `d ≥ 10` is preserved and `d`
grows, no halting state is ever reached.

Author: Claude Code (Opus 4.8)
Tokens used: 183012
-/

namespace Sz23_694_unofficial_250

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a, b+3, c, d, e⟩
  | ⟨a, b+1, c, d, e+1⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+1, b, c, d+1, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d+3, e⟩
  | _ => none

/-! ## Elementary register-transfer chains -/

/-- Drain `d` fully into `e` (rule R4 repeated). -/
theorem drainD : ∀ d a e, ((a,0,0,d,e):Q) [fm]⊢* (a,0,0,0,e+d) := by
  intro d; induction' d with d ih <;> intro a e
  · simp only [Nat.add_zero]; finish
  · step fm
    rw [show e+(d+1) = (e+1)+d from by ring]
    exact ih a (e+1)

/-- Single R2 step, generic over the (possibly zero) symbolic register `c`. -/
theorem stepR2 (A b c e : ℕ) : ((A, b+1, c, 0, e+1):Q) [fm]⊢ (A, b, c+1, 0, e) := by
  rcases c with _|c <;> rfl

/-- Drain `e` fully into `c` via R2 (when `d = 0`, `b ≥ e`). -/
theorem R2drainE : ∀ t A b c, ((A,b+t,c,0,t):Q) [fm]⊢* (A,b,c+t,0,0) := by
  intro t; induction' t with t ih <;> intro A b c
  · simp only [Nat.add_zero]; finish
  · refine stepStar_trans (step_stepStar (stepR2 A (b+t) c t)) ?_
    rw [show c+(t+1) = (c+1)+t from by ring]
    exact ih A b (c+1)

/-- Drain `b` fully into `c` via R2 (when `d = 0`, `e ≥ b`). -/
theorem R2drainB : ∀ t A c e, ((A,t,c,0,e+t):Q) [fm]⊢* (A,0,c+t,0,e) := by
  intro t; induction' t with t ih <;> intro A c e
  · simp only [Nat.add_zero]; finish
  · refine stepStar_trans (step_stepStar (stepR2 A t c (e+t))) ?_
    rw [show c+(t+1) = (c+1)+t from by ring]
    exact ih A (c+1) e

/-- Drain `c` into `a` and `b` via alternating R3,R1 (needs `b ≥ 1`, `d = e = 0`). -/
theorem drainC : ∀ n A b, ((A,b+1,n,0,0):Q) [fm]⊢* (A+n, b+1+2*n, 0, 0, 0) := by
  intro n; induction' n with n ih <;> intro A b
  · simp only [Nat.add_zero, Nat.mul_zero]; finish
  · step fm; step fm
    rw [show A+(n+1) = (A+1)+n from by ring, show b+1+2*(n+1) = (b+2)+1+2*n from by ring,
        show b+3 = (b+2)+1 from by ring]
    exact ih (A+1) (b+2)

/-- Drain `b` into `a` and `d` via R3 (when `c = e = 0`). -/
theorem drainB : ∀ B A d, ((A,B,0,d,0):Q) [fm]⊢* (A+B, 0, 0, d+B, 0) := by
  intro B; induction' B with B ih <;> intro A d
  · simp only [Nat.add_zero]; finish
  · step fm
    rw [show A+(B+1) = (A+1)+B from by ring, show d+(B+1) = (d+1)+B from by ring]
    exact ih (A+1) (d+1)

/-- Combined `c`-drain then `b`-drain: final tail of the macro. -/
theorem tailDrain (n A b : ℕ) :
    ((A,b+1,n,0,0):Q) [fm]⊢* (A+n+(b+1+2*n), 0, 0, b+1+2*n, 0) := by
  have h1 := drainC n A b
  have h2 := drainB (b+1+2*n) (A+n) 0
  rw [Nat.zero_add] at h2
  exact stepStar_trans h1 h2

/-! ## Super-round (converts 10 of `e` into 7 of `c`, spending 1 of `a`) -/

/-- The first super-round, starting from `c = 0`. -/
theorem firstRound (A E : ℕ) : ((A+1,0,0,0,E+10):Q) [fm]⊢⁺ (A,0,7,0,E) := by
  step fm; step fm; step fm; step fm; step fm; step fm; step fm
  step fm; step fm; step fm; step fm; step fm; step fm; step fm
  finish

/-- A regular super-round, valid for any `c ≥ 3`. -/
theorem regularRound (A C E : ℕ) : ((A+1,0,C+3,0,E+10):Q) [fm]⊢⁺ (A,0,C+10,0,E) := by
  step fm; step fm; step fm; step fm
  exact R2drainB 10 A C E

/-- Iterate `k` regular super-rounds. -/
theorem rounds : ∀ k A c e, ((A+k, 0, c+3, 0, e+10*k):Q) [fm]⊢* (A, 0, c+3+7*k, 0, e) := by
  intro k; induction' k with k ih <;> intro A c e
  · simp only [Nat.add_zero, Nat.mul_zero]; finish
  · have step1 := regularRound (A+k) c (e+10*k)
    have step2 := ih A (c+7) e
    rw [show A+(k+1) = (A+k)+1 from by ring, show e+10*(k+1) = (e+10*k)+10 from by ring,
        show c+3+7*(k+1) = (c+7)+3+7*k from by ring]
    rw [show c+10 = (c+7)+3 from by ring] at step1
    exact stepStar_trans (stepPlus_stepStar step1) step2

/-! ## Residue-`r` finishing phase -/

/-- Finish from `(g+1, 0, C+3, 0, r)`: drain the residual `r` and then `c`. -/
theorem finalPhaseC (C r g : ℕ) (hr : r < 10) :
    ((g+1, 0, C+3, 0, r):Q) [fm]⊢⁺ (g+3*C+2*r+10, 0, 0, 2*C+r+10, 0) := by
  step fm; step fm; step fm; step fm
  have hdrain : ((g,10,C,0,r):Q) [fm]⊢* (g, 10-r, C+r, 0, 0) := by
    have h := R2drainE r g (10-r) C
    rwa [show (10-r)+r = 10 from by omega] at h
  have htail := tailDrain (C+r) g (9-r)
  rw [show (9-r)+1 = 10-r from by omega,
      show g+(C+r)+((10-r)+2*(C+r)) = g+3*C+2*r+10 from by omega,
      show (10-r)+2*(C+r) = 2*C+r+10 from by omega] at htail
  exact stepStar_trans hdrain htail

/-- Finishing phase specialized to `c = 7 + 7k`. -/
theorem finalPhase (k r g : ℕ) (hr : r < 10) :
    ((g+1, 0, 7+7*k, 0, r):Q) [fm]⊢⁺ (g+21*k+2*r+22, 0, 0, 14*k+r+18, 0) := by
  have h := finalPhaseC (4+7*k) r g hr
  rw [show (4+7*k)+3 = 7+7*k from by ring] at h
  rw [show g+3*(4+7*k)+2*r+10 = g+21*k+2*r+22 from by ring,
      show 2*(4+7*k)+r+10 = 14*k+r+18 from by ring] at h
  exact h

/-! ## Canonical → canonical macro -/

/-- `(k+2+g, 0, 0, 10(k+1)+r, 0) ⊢⁺ (g+21k+2r+22, 0, 0, 14k+r+18, 0)`. -/
theorem mainMacro (k r g : ℕ) (hr : r < 10) :
    ((k+2+g, 0, 0, 10*(k+1)+r, 0):Q) [fm]⊢⁺ (g+21*k+2*r+22, 0, 0, 14*k+r+18, 0) := by
  have h1 := drainD (10*(k+1)+r) (k+2+g) 0
  rw [Nat.zero_add] at h1
  have h2 := firstRound (k+1+g) (10*k+r)
  rw [show (k+1+g)+1 = k+2+g from by ring, show (10*k+r)+10 = 10*(k+1)+r from by ring] at h2
  have h3 := rounds k (1+g) 4 r
  rw [show (4:ℕ)+3+7*k = 7+7*k from by ring, show (4:ℕ)+3 = 7 from by norm_num,
      show (1+g)+k = k+1+g from by ring, show r+10*k = 10*k+r from by ring,
      show (1:ℕ)+g = g+1 from by ring] at h3
  have h4 := finalPhase k r g hr
  exact stepPlus_trans (stepPlus_stepStar_stepPlus (stepStar_stepPlus_stepPlus h1 h2) h3) h4

/-! ## Main theorem -/

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ((25,0,0,12,0):Q)) (by execute fm 66)
  apply progress_nonhalt (fm := fm)
    (P := fun q ↦ ∃ a d, q = ((a,0,0,d,0):Q) ∧ 10 ≤ d ∧ d ≤ a)
  · rintro q ⟨a, d, rfl, hd, hda⟩
    obtain ⟨k, hk⟩ : ∃ k, d/10 = k+1 := ⟨d/10 - 1, by omega⟩
    obtain ⟨g, hg⟩ : ∃ g, a = k+2+g := ⟨a - (k+2), by omega⟩
    obtain ⟨r, hr, hdeq⟩ : ∃ r, r < 10 ∧ d = 10*(k+1) + r :=
      ⟨d % 10, by omega, by omega⟩
    subst hg
    subst hdeq
    exact ⟨((g+21*k+2*r+22, 0, 0, 14*k+r+18, 0):Q),
      ⟨g+21*k+2*r+22, 14*k+r+18, rfl, by omega, by omega⟩, mainMacro k r g hr⟩
  · exact ⟨25, 12, rfl, by omega, by omega⟩

end Sz23_694_unofficial_250
