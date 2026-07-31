import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #280: [35/6, 121/15, 9/77, 2/11, 165/2]

Vector representation:
```
-1 -1  1  1  0
 0 -1 -1  0  2
 0  2  0 -1 -1
 1  0  0  0 -1
-1  1  1  0  1
```

This Fractran program doesn't halt.

The reachable canonical states have the form `⟨0, 0, 0, 0, E⟩` with `E` odd.
Each such state first pours `e` into `a` (`R4`), then runs a `a`-descent in units
of four (`R5,R1,R3,R1,R1`) building up `c` and `d`, and finally drains `c` and `d`
back into `e` in rounds of three (`R3,R2,R2`).  Writing `E = 4q+1` or `E = 4q+3`
the successor is `E = 4q+1 ↦ 6q+3` and `E = 4q+3 ↦ 6q+5`.  Both successors are
again odd, so the family is closed and `E` grows without bound (roughly `×3/2`
each macro step).  This is a Collatz-like map dispatched on `E mod 4`; the machine
would halt only if the orbit ever reached `E ≡ 0 (mod 4)`, but oddness is
preserved forever, so it never does.

Author: Claude
Tokens used: 105120
-/

namespace Sz23_694_unofficial_280

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c+1, d+1, e⟩
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a, b, c, d, e+2⟩
  | ⟨a, b, c, d+1, e+1⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a+1, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c+1, d, e+1⟩
  | _ => none

/-!
## Phase primitives
-/

/-- Pour `e` into `a` using `R4`. -/
theorem phaseE2A : ∀ E a, (⟨a, 0, 0, 0, E⟩ : Q) [fm]⊢* ⟨a+E, 0, 0, 0, 0⟩ := by
  intro E; induction' E with E ih <;> intro a
  · rw [show a+0 = a from by ring]; exists 0
  · step fm
    rw [show a+(E+1) = (a+1)+E from by ring]
    exact ih (a+1)

/-- The `a`-descent in units of four via `R5,R1,R3,R1,R1`. -/
theorem phase1 : ∀ q a0 c d, (⟨a0+4*q, 0, c, d, 0⟩ : Q) [fm]⊢* ⟨a0, 0, c+4*q, d+2*q, 0⟩ := by
  intro q; induction' q with q ih <;> intro a0 c d
  · rw [show a0+4*0 = a0 from by ring, show c+4*0 = c from by ring, show d+2*0 = d from by ring]
    exists 0
  · rw [show a0+4*(q+1) = (a0+4*q)+4 from by ring]
    step fm; step fm; step fm; step fm; step fm
    rw [show c+4*(q+1) = (c+4)+4*q from by ring, show d+2*(q+1) = (d+2)+2*q from by ring]
    exact ih a0 (c+4) (d+2)

/-- Tail for `E ≡ 1 (mod 4)` (remainder `a = 1`) via `R5,R2`. -/
theorem tailR1 : ∀ c d, (⟨1, 0, c, d, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, c, d, 3⟩ := by
  intro c d; step fm; step fm; finish

/-- Tail for `E ≡ 3 (mod 4)` (remainder `a = 3`) via `R5,R1,R3,R1,R2`. -/
theorem tailR3 : ∀ c d, (⟨3, 0, c, d, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, c+2, d+1, 2⟩ := by
  intro c d; step fm; step fm; step fm; step fm; step fm; finish

/-- Drain `c` and `d` back into `e` in rounds of three via `R3,R2,R2`. -/
theorem phase2 : ∀ D c e, (⟨0, 0, 2*D+c, D, e+1⟩ : Q) [fm]⊢* ⟨0, 0, c, 0, e+1+3*D⟩ := by
  intro D; induction' D with D ih <;> intro c e
  · rw [show 2*0+c = c from by ring, show e+1+3*0 = e+1 from by ring]; exists 0
  · rw [show 2*(D+1)+c = 2*D+c+2 from by ring]
    step fm; step fm; step fm
    rw [show e+1+3*(D+1) = (e+3)+1+3*D from by ring]
    exact ih c (e+3)

/-!
## Macro transitions between canonical states
-/

/-- `E = 4q+1 ↦ 6q+3`. -/
theorem macroM1 : ∀ q, (⟨0, 0, 0, 0, 4*q+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 0, 6*q+3⟩ := by
  intro q
  have h0 : (⟨0, 0, 0, 0, 4*q+1⟩ : Q) [fm]⊢* ⟨4*q+1, 0, 0, 0, 0⟩ := by
    have := phaseE2A (4*q+1) 0; rwa [show 0+(4*q+1) = 4*q+1 from by ring] at this
  have h1 : (⟨4*q+1, 0, 0, 0, 0⟩ : Q) [fm]⊢* ⟨1, 0, 4*q, 2*q, 0⟩ := by
    have := phase1 q 1 0 0
    rwa [show 1+4*q = 4*q+1 from by ring, show (0:ℕ)+4*q = 4*q from by ring,
      show (0:ℕ)+2*q = 2*q from by ring] at this
  have h2 : (⟨1, 0, 4*q, 2*q, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 4*q, 2*q, 3⟩ := tailR1 (4*q) (2*q)
  have h3 : (⟨0, 0, 4*q, 2*q, 3⟩ : Q) [fm]⊢* ⟨0, 0, 0, 0, 6*q+3⟩ := by
    have := phase2 (2*q) 0 2
    rwa [show 2*(2*q)+0 = 4*q from by ring, show 2+1+3*(2*q) = 6*q+3 from by ring] at this
  exact stepPlus_stepStar_stepPlus (stepStar_stepPlus_stepPlus (stepStar_trans h0 h1) h2) h3

/-- `E = 4q+3 ↦ 6q+5`. -/
theorem macroM3 : ∀ q, (⟨0, 0, 0, 0, 4*q+3⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 0, 6*q+5⟩ := by
  intro q
  have h0 : (⟨0, 0, 0, 0, 4*q+3⟩ : Q) [fm]⊢* ⟨4*q+3, 0, 0, 0, 0⟩ := by
    have := phaseE2A (4*q+3) 0; rwa [show 0+(4*q+3) = 4*q+3 from by ring] at this
  have h1 : (⟨4*q+3, 0, 0, 0, 0⟩ : Q) [fm]⊢* ⟨3, 0, 4*q, 2*q, 0⟩ := by
    have := phase1 q 3 0 0
    rwa [show 3+4*q = 4*q+3 from by ring, show (0:ℕ)+4*q = 4*q from by ring,
      show (0:ℕ)+2*q = 2*q from by ring] at this
  have h2 : (⟨3, 0, 4*q, 2*q, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 4*q+2, 2*q+1, 2⟩ := tailR3 (4*q) (2*q)
  have h3 : (⟨0, 0, 4*q+2, 2*q+1, 2⟩ : Q) [fm]⊢* ⟨0, 0, 0, 0, 6*q+5⟩ := by
    have := phase2 (2*q+1) 0 1
    rwa [show 2*(2*q+1)+0 = 4*q+2 from by ring, show 1+1+3*(2*q+1) = 6*q+5 from by ring] at this
  exact stepPlus_stepStar_stepPlus (stepStar_stepPlus_stepPlus (stepStar_trans h0 h1) h2) h3

/-!
## Non-halting
-/

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨0, 0, 0, 0, 3⟩ : Q)) (by unfold c₀; execute fm 2)
  apply progress_nonhalt (fun q => ∃ E, q = (⟨0, 0, 0, 0, E⟩ : Q) ∧ Odd E)
  · rintro q ⟨E, rfl, ⟨k, rfl⟩⟩
    rcases (by omega : k % 2 = 0 ∨ k % 2 = 1) with hk | hk
    · obtain ⟨m, rfl⟩ : ∃ m, k = 2*m := ⟨k/2, by omega⟩
      refine ⟨⟨0, 0, 0, 0, 6*m+3⟩, ⟨6*m+3, rfl, ⟨3*m+1, by ring⟩⟩, ?_⟩
      have h := macroM1 m
      rwa [show 2*(2*m)+1 = 4*m+1 from by ring]
    · obtain ⟨m, rfl⟩ : ∃ m, k = 2*m+1 := ⟨k/2, by omega⟩
      refine ⟨⟨0, 0, 0, 0, 6*m+5⟩, ⟨6*m+5, rfl, ⟨3*m+2, by ring⟩⟩, ?_⟩
      have h := macroM3 m
      rwa [show 2*(2*m+1)+1 = 4*m+3 from by ring]
  · exact ⟨3, rfl, ⟨1, by ring⟩⟩

end Sz23_694_unofficial_280
