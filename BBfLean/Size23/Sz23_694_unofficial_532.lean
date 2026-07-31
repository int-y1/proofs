import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #532: [7/30, 45/77, 11/3, 4/11, 231/2]

Vector representation:
```
-1 -1 -1  1  0
 0  2  1 -1 -1
 0 -1  0  0  1
 2  0  0  0 -1
-1  1  0  1  1
```

This Fractran program doesn't halt.

The orbit visits canonical states `(0, 0, D, 0, A)` with `A = D + 1 + s` for some
slack `s ≥ 0`, where the "size" register `D = c` evolves by the deterministic,
strictly increasing recurrence `D ↦ ⌊3D/2⌋ + 1`. Each macro first drains `e` into `a`
(via `R4`, giving `a = 2A`), then repeatedly runs the super-round `R5,R1,R2,R1,R1`
which turns `(a+4, 0, c+2, d, 0)` into `(a, 0, c, d+3, 0)` — draining `c` by 2 and `a`
by 4 while growing `d` by 3 per round. A short parity-specific tail then drains the
remaining `a` (even `D` via an `R1,R3,R2` cycle, odd `D` via an `R2,R1,R3` cycle),
landing on `(0, b₀, 1, d₀, 0)`. The final grind `R3,R2` transfers `d` into `b` and `c`,
and an `R3` chain empties `b` into `e`, producing the next canonical state: even
`D = 2k ↦ (3k+1, 3k+3)`, odd `D = 2k+1 ↦ (3k+2, 3k+3)`. This machine shares the exact
`c ↦ ⌊3c/2⌋+1` index map with #513, but the rule priorities differ so the phases were
re-derived directly. Since every canonical state maps totally to a strictly larger
canonical state, the machine never halts.

Author: Claude (Opus 4.8)
Tokens used: 111012
-/

namespace Sz23_694_unofficial_532

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c+1, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b, c, d+1, e+1⟩ => some ⟨a, b+2, c+1, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d+1, e+1⟩
  | _ => none

/-! ## Atomic step lemmas -/

/-- `R4`: drain one unit of `e` into `a`. -/
theorem sR4 : ∀ a c e, (⟨a, 0, c, 0, e+1⟩ : Q) [fm]⊢ ⟨a+2, 0, c, 0, e⟩ := by
  intro a c e; rcases a with _ | a <;> rfl

/-- One super-round `R5,R1,R2,R1,R1`: `(a+4,0,c+2,d,0) ⊢* (a,0,c,d+3,0)`. -/
theorem sround : ∀ a c d, (⟨a+4, 0, c+2, d, 0⟩ : Q) [fm]⊢* ⟨a, 0, c, d+3, 0⟩ := by
  intro a c d; execute fm 5

/-- Even tail opening `R5,R2`: `(x+1,0,0,d,0) ⊢* (x,3,1,d,0)`. -/
theorem sEvenOpen : ∀ x d, (⟨x+1, 0, 0, d, 0⟩ : Q) [fm]⊢* ⟨x, 3, 1, d, 0⟩ := by
  intro x d; execute fm 2

/-- Even tail cycle `R1,R3,R2`: `(x+1,3,1,d,0) ⊢* (x,3,1,d,0)`. -/
theorem sEvenCycle : ∀ x d, (⟨x+1, 3, 1, d, 0⟩ : Q) [fm]⊢* ⟨x, 3, 1, d, 0⟩ := by
  intro x d; execute fm 3

/-- Odd tail opening `R5,R1`: `(x+2,0,1,d,0) ⊢* (x,0,0,d+2,1)`. -/
theorem sOddOpen : ∀ x d, (⟨x+2, 0, 1, d, 0⟩ : Q) [fm]⊢* ⟨x, 0, 0, d+2, 1⟩ := by
  intro x d; execute fm 2

/-- Odd tail cycle `R2,R1,R3`: `(x+1,0,0,d+1,1) ⊢* (x,0,0,d+1,1)`. -/
theorem sOddCycle : ∀ x d, (⟨x+1, 0, 0, d+1, 1⟩ : Q) [fm]⊢* ⟨x, 0, 0, d+1, 1⟩ := by
  intro x d; execute fm 3

/-- Odd tail closing `R2`: `(0,0,0,d+1,1) ⊢* (0,2,1,d,0)`. -/
theorem sOddClose : ∀ d, (⟨0, 0, 0, d+1, 1⟩ : Q) [fm]⊢* ⟨0, 2, 1, d, 0⟩ := by
  intro d; execute fm 1

/-- Final grind step `R3,R2`: `(0,b+1,c,d+1,0) ⊢* (0,b+2,c+1,d,0)`. -/
theorem sPhaseF : ∀ b c d, (⟨0, b+1, c, d+1, 0⟩ : Q) [fm]⊢* ⟨0, b+2, c+1, d, 0⟩ := by
  intro b c d; execute fm 2

/-- `R3` chain step: `(0,b+1,c,0,e) ⊢* (0,b,c,0,e+1)`. -/
theorem sR3 : ∀ b c e, (⟨0, b+1, c, 0, e⟩ : Q) [fm]⊢* ⟨0, b, c, 0, e+1⟩ := by
  intro b c e; execute fm 1

/-! ## Phase lemmas -/

/-- Phase 1: `R4` chain drains `e` into `a` (each unit adds 2 to `a`). -/
theorem phase1 : ∀ e a c, (⟨a, 0, c, 0, e⟩ : Q) [fm]⊢* ⟨a + 2*e, 0, c, 0, 0⟩ := by
  intro e
  induction' e with e ih <;> intro a c
  · finish
  · have h := sR4 a c e
    have ih2 := ih (a+2) c
    rw [show (a+2) + 2*e = a + 2*(e+1) from by ring] at ih2
    exact stepStar_trans (step_stepStar h) ih2

/-- Bulk of `j` super-rounds. -/
theorem bulk : ∀ j a c d, (⟨a + 4*j, 0, c + 2*j, d, 0⟩ : Q) [fm]⊢* ⟨a, 0, c, d + 3*j, 0⟩ := by
  intro j
  induction' j with j ih <;> intro a c d
  · finish
  · rw [show a + 4*(j+1) = (a + 4*j) + 4 from by ring,
        show c + 2*(j+1) = (c + 2*j) + 2 from by ring,
        show d + 3*(j+1) = (d+3) + 3*j from by ring]
    exact stepStar_trans (sround (a + 4*j) (c + 2*j) d) (ih a c (d+3))

/-- Even tail drain: `(x,3,1,d,0) ⊢* (0,3,1,d,0)`. -/
theorem evenDrain : ∀ x d, (⟨x, 3, 1, d, 0⟩ : Q) [fm]⊢* ⟨0, 3, 1, d, 0⟩ := by
  intro x
  induction' x with x ih <;> intro d
  · finish
  · exact stepStar_trans (sEvenCycle x d) (ih d)

/-- Even tail: `(x+1,0,0,d,0) ⊢* (0,3,1,d,0)`. -/
theorem evenTail : ∀ x d, (⟨x+1, 0, 0, d, 0⟩ : Q) [fm]⊢* ⟨0, 3, 1, d, 0⟩ := by
  intro x d
  exact stepStar_trans (sEvenOpen x d) (evenDrain x d)

/-- Odd tail drain: `(x,0,0,d+1,1) ⊢* (0,0,0,d+1,1)`. -/
theorem oddDrain : ∀ x d, (⟨x, 0, 0, d+1, 1⟩ : Q) [fm]⊢* ⟨0, 0, 0, d+1, 1⟩ := by
  intro x
  induction' x with x ih <;> intro d
  · finish
  · exact stepStar_trans (sOddCycle x d) (ih d)

/-- Odd tail: `(x+2,0,1,d,0) ⊢* (0,2,1,d+1,0)`. -/
theorem oddTail : ∀ x d, (⟨x+2, 0, 1, d, 0⟩ : Q) [fm]⊢* ⟨0, 2, 1, d+1, 0⟩ := by
  intro x d
  have h1 := sOddOpen x d
  rw [show d+2 = (d+1)+1 from by ring] at h1
  exact stepStar_trans h1 (stepStar_trans (oddDrain x (d+1)) (sOddClose (d+1)))

/-- Final grind: transfer `d` into `b` and `c` (`R3,R2` repeated). -/
theorem phaseF : ∀ d b c, (⟨0, b+1, c, d, 0⟩ : Q) [fm]⊢* ⟨0, b+1+d, c+d, 0, 0⟩ := by
  intro d
  induction' d with d ih <;> intro b c
  · finish
  · have h := sPhaseF b c d
    have ih2 := ih (b+1) (c+1)
    rw [show b+1 + (d+1) = (b+1)+1 + d from by ring,
        show c + (d+1) = (c+1) + d from by ring]
    exact stepStar_trans h ih2

/-- `R3` chain: transfer `b` into `e`. -/
theorem r3chain : ∀ b c e, (⟨0, b, c, 0, e⟩ : Q) [fm]⊢* ⟨0, 0, c, 0, e + b⟩ := by
  intro b
  induction' b with b ih <;> intro c e
  · finish
  · have h := sR3 b c e
    have ih2 := ih c (e+1)
    rw [show e + (b+1) = (e+1) + b from by ring]
    exact stepStar_trans h ih2

/-! ## Macros -/

/-- Even-`D` macro: `(0,0,2k,0,2k+1+s) ⊢* (0,0,3k+1,0,3k+3)`. -/
theorem evenMacro : ∀ k s, (⟨0, 0, 2*k, 0, 2*k+1+s⟩ : Q) [fm]⊢* ⟨0, 0, 3*k+1, 0, 3*k+3⟩ := by
  intro k s
  have h1 := phase1 (2*k+1+s) 0 (2*k)
  rw [show (0:ℕ) + 2*(2*k+1+s) = (2+2*s) + 4*k from by ring] at h1
  have h2 := bulk k (2+2*s) 0 0
  rw [show (0:ℕ) + 2*k = 2*k from by ring, show (0:ℕ) + 3*k = 3*k from by ring] at h2
  have h3 := evenTail (1+2*s) (3*k)
  rw [show (1+2*s) + 1 = 2+2*s from by ring] at h3
  have h4 := phaseF (3*k) 2 1
  have h5 := r3chain (3+3*k) (1+3*k) 0
  rw [show (3*k+1) = 1+3*k from by ring, show (3*k+3) = 0 + (3+3*k) from by ring]
  exact stepStar_trans h1 (stepStar_trans h2 (stepStar_trans h3 (stepStar_trans h4 h5)))

/-- Odd-`D` macro: `(0,0,2k+1,0,2k+2+s) ⊢* (0,0,3k+2,0,3k+3)`. -/
theorem oddMacro : ∀ k s, (⟨0, 0, 2*k+1, 0, 2*k+2+s⟩ : Q) [fm]⊢* ⟨0, 0, 3*k+2, 0, 3*k+3⟩ := by
  intro k s
  have h1 := phase1 (2*k+2+s) 0 (2*k+1)
  rw [show (0:ℕ) + 2*(2*k+2+s) = (4+2*s) + 4*k from by ring] at h1
  have h2 := bulk k (4+2*s) 1 0
  rw [show (1:ℕ) + 2*k = 2*k+1 from by ring, show (0:ℕ) + 3*k = 3*k from by ring] at h2
  have h3 := oddTail (2+2*s) (3*k)
  rw [show (2+2*s) + 2 = 4+2*s from by ring] at h3
  have h4 := phaseF (3*k+1) 1 1
  have h5 := r3chain (1+1+(3*k+1)) (1+(3*k+1)) 0
  rw [show (3*k+2) = 1+(3*k+1) from by ring, show (3*k+3) = 0 + (1+1+(3*k+1)) from by ring]
  exact stepStar_trans h1 (stepStar_trans h2 (stepStar_trans h3 (stepStar_trans h4 h5)))

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨0, 0, 1, 0, 3⟩) (by execute fm 5)
  apply progress_nonhalt (fun q => ∃ D s, 1 ≤ D ∧ q = (⟨0, 0, D, 0, D+1+s⟩ : Q))
  · rintro q ⟨D, s, hD, rfl⟩
    obtain ⟨k, hk | hk⟩ : ∃ k, D = 2*k ∨ D = 2*k + 1 := ⟨D/2, by omega⟩
    · subst hk
      refine ⟨⟨0, 0, 3*k+1, 0, 3*k+3⟩, ⟨3*k+1, 1, by omega, rfl⟩, ?_⟩
      exact stepStar_stepPlus (evenMacro k s) (by intro h; simp only [Prod.mk.injEq] at h; omega)
    · subst hk
      refine ⟨⟨0, 0, 3*k+2, 0, 3*k+3⟩, ⟨3*k+2, 0, by omega, rfl⟩, ?_⟩
      exact stepStar_stepPlus (oddMacro k s) (by intro h; simp only [Prod.mk.injEq] at h; omega)
  · exact ⟨1, 1, by omega, rfl⟩

end Sz23_694_unofficial_532
