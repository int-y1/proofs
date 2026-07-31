import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #299: [36/35, 25/22, 147/2, 11/3, 5/7]

Vector representation:
```
 2  2 -1 -1  0
-1  0  2  0 -1
-1  1  0  2  0
 0 -1  0  0  1
 0  0  1 -1  0
```

This Fractran program doesn't halt.

The reachable canonical states have the form `⟨a, b, 0, 0, 0⟩` with `1 ≤ a` and
`b + 3 ≤ 3*a`.  Each such state runs one deterministic macro: `R3` drains `a` into
`(b, d)` giving `⟨0, a+b, 0, 2a, 0⟩`, `R4` pours `b` into `e` giving
`⟨0, 0, 0, 2a, a+b⟩`, then an interleaved phase (`R5` then rounds of `R2,R1,R1`)
drains `d` to reach `⟨3a-1, 4a-2, 0, 0, b+1⟩`, `R2` drains `e` into `c` giving
`⟨3a-b-2, 4a-2, 2b+2, 0, 0⟩`, and finally rounds of `R3,R1,R1` drain `c` back into
`(a, b)`.  The net effect is the affine map `(a, b) ↦ (3a+2b+1, 4a+5b+3)`, which
keeps the invariant closed and grows without bound (dominant eigenvalue `7`), so
the machine never halts.

Author: Claude
Tokens used: 127157
-/

namespace Sz23_694_unofficial_299

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a+2, b+2, c, d, e⟩
  | ⟨a+1, b, c, d, e+1⟩ => some ⟨a, b, c+2, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d+2, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+1, d, e⟩
  | _ => none

/-!
## Phase primitives
-/

/-- Drain `a` into `(b, d)` via `R3`. -/
theorem drainA : ∀ a b d, (⟨a, b, 0, d, 0⟩ : Q) [fm]⊢* ⟨0, b+a, 0, d+2*a, 0⟩ := by
  intro a; induction' a with a ih <;> intro b d
  · rw [show b+0 = b from rfl, show d+2*0 = d from rfl]; exists 0
  · rw [show b+(a+1) = (b+1)+a from by ring, show d+2*(a+1) = (d+2)+2*a from by ring]
    step fm
    exact ih (b+1) (d+2)

/-- Pour `b` into `e` via `R4`. -/
theorem drainB : ∀ b d e, (⟨0, b, 0, d, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, d, e+b⟩ := by
  intro b; induction' b with b ih <;> intro d e
  · rw [show e+0 = e from rfl]; exists 0
  · rw [show e+(b+1) = (e+1)+b from by ring]
    step fm
    exact ih d (e+1)

/-- `R5` then the first `R1`, exposing the round loop. -/
theorem openR5R1 : ∀ A E, (⟨0, 0, 0, 2*A+2, E⟩ : Q) [fm]⊢⁺ ⟨2, 2, 0, 2*A, E⟩ := by
  intro A E
  step fm; step fm; finish

/-- Drain `d` in rounds of three (`R2,R1,R1`), pushing `(a, b)` up. -/
theorem roundD : ∀ k A B e, (⟨A+2, B, 0, 2*k, e+k⟩ : Q) [fm]⊢* ⟨A+2+3*k, B+4*k, 0, 0, e⟩ := by
  intro k; induction' k with k ih <;> intro A B e
  · rw [show 2*0 = 0 from rfl, show e+0 = e from rfl, show A+2+3*0 = A+2 from rfl,
        show B+4*0 = B from rfl]
    exists 0
  · rw [show 2*(k+1) = 2*k+2 from by ring, show e+(k+1) = e+k+1 from by ring,
        show A+2+3*(k+1) = A+3+2+3*k from by ring, show B+4*(k+1) = B+4+4*k from by ring]
    step fm; step fm; step fm
    exact ih (A+3) (B+4) e

/-- Drain `e` into `c` via `R2`. -/
theorem drainE : ∀ e A B c, (⟨A+e, B, c, 0, e⟩ : Q) [fm]⊢* ⟨A, B, c+2*e, 0, 0⟩ := by
  intro e; induction' e with e ih <;> intro A B c
  · rw [show A+0 = A from rfl, show c+2*0 = c from rfl]; exists 0
  · rw [show A+(e+1) = (A+e)+1 from by ring, show c+2*(e+1) = (c+2)+2*e from by ring]
    step fm
    exact ih A B (c+2)

/-- Drain `c` in rounds of three (`R3,R1,R1`), pushing `(a, b)` up. -/
theorem drainC : ∀ k A B c, (⟨A+1, B, c+2*k, 0, 0⟩ : Q) [fm]⊢* ⟨A+1+3*k, B+5*k, c, 0, 0⟩ := by
  intro k; induction' k with k ih <;> intro A B c
  · rw [show c+2*0 = c from rfl, show A+1+3*0 = A+1 from rfl, show B+5*0 = B from rfl]
    exists 0
  · rw [show c+2*(k+1) = (c+2*k)+2 from by ring, show A+1+3*(k+1) = A+3+1+3*k from by ring,
        show B+5*(k+1) = B+5+5*k from by ring]
    step fm; step fm; step fm
    exact ih (A+3) (B+5) c

/-!
## The canonical macro
-/

/-- The affine macro `(a, b) ↦ (3a+2b+1, 4a+5b+3)`, valid when `1 ≤ a` and `b + 3 ≤ 3*a`
(here `a = A₀+1` and `b + g = 3*A₀`). -/
theorem cycle (A₀ b g : ℕ) (hg : b + g = 3*A₀) :
    (⟨A₀+1, b, 0, 0, 0⟩ : Q) [fm]⊢⁺ ⟨3*(A₀+1)+2*b+1, 4*(A₀+1)+5*b+3, 0, 0, 0⟩ := by
  have h1 : (⟨A₀+1, b, 0, 0, 0⟩ : Q) [fm]⊢* ⟨0, b+1+A₀, 0, 2*A₀+2, 0⟩ := by
    have := drainA (A₀+1) b 0
    rwa [show b+(A₀+1) = b+1+A₀ from by ring, show (0:ℕ)+2*(A₀+1) = 2*A₀+2 from by ring] at this
  have h2 : (⟨0, b+1+A₀, 0, 2*A₀+2, 0⟩ : Q) [fm]⊢* ⟨0, 0, 0, 2*A₀+2, b+1+A₀⟩ := by
    have := drainB (b+1+A₀) (2*A₀+2) 0
    rwa [show (0:ℕ)+(b+1+A₀) = b+1+A₀ from by ring] at this
  have h3 : (⟨0, 0, 0, 2*A₀+2, b+1+A₀⟩ : Q) [fm]⊢⁺ ⟨2, 2, 0, 2*A₀, b+1+A₀⟩ :=
    openR5R1 A₀ (b+1+A₀)
  have h4 : (⟨2, 2, 0, 2*A₀, b+1+A₀⟩ : Q) [fm]⊢* ⟨(g+1)+(b+1), 4*A₀+2, 0, 0, b+1⟩ := by
    have := roundD A₀ 0 2 (b+1)
    rwa [show (0:ℕ)+2+3*A₀ = (g+1)+(b+1) from by omega, show 2+4*A₀ = 4*A₀+2 from by ring,
         show (0:ℕ)+2 = 2 from by ring] at this
  have h5 : (⟨(g+1)+(b+1), 4*A₀+2, 0, 0, b+1⟩ : Q) [fm]⊢* ⟨g+1, 4*A₀+2, 0+2*(b+1), 0, 0⟩ :=
    drainE (b+1) (g+1) (4*A₀+2) 0
  have h6 : (⟨g+1, 4*A₀+2, 0+2*(b+1), 0, 0⟩ : Q) [fm]⊢*
      ⟨3*(A₀+1)+2*b+1, 4*(A₀+1)+5*b+3, 0, 0, 0⟩ := by
    have := drainC (b+1) g (4*A₀+2) 0
    rwa [show g+1+3*(b+1) = 3*(A₀+1)+2*b+1 from by omega,
         show (4*A₀+2)+5*(b+1) = 4*(A₀+1)+5*b+3 from by ring] at this
  exact stepPlus_stepStar_stepPlus
    (stepStar_stepPlus_stepPlus (stepStar_trans h1 h2) h3)
    (stepStar_trans (stepStar_trans h4 h5) h6)

/-!
## Non-halting
-/

theorem nonhalt : ¬halts fm c₀ := by
  apply progress_nonhalt (fun q => ∃ a b, q = (⟨a, b, 0, 0, 0⟩ : Q) ∧ 1 ≤ a ∧ b + 3 ≤ 3*a)
  · rintro q ⟨a, b, rfl, ha, hb⟩
    obtain ⟨A₀, rfl⟩ : ∃ A₀, a = A₀+1 := ⟨a-1, by omega⟩
    obtain ⟨g, hg⟩ : ∃ g, b + g = 3*A₀ := ⟨3*A₀-b, by omega⟩
    exact ⟨⟨3*(A₀+1)+2*b+1, 4*(A₀+1)+5*b+3, 0, 0, 0⟩,
      ⟨3*(A₀+1)+2*b+1, 4*(A₀+1)+5*b+3, rfl, by omega, by omega⟩,
      cycle A₀ b g hg⟩
  · exact ⟨1, 0, rfl, by omega, by omega⟩

end Sz23_694_unofficial_299
