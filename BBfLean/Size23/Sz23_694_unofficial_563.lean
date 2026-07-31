import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #563: [77/15, 4/21, 9/22, 5/2, 42/5]

Vector representation:
```
 0 -1 -1  1  1
 2 -1  0 -1  0
-1  2  0  0 -1
-1  0  1  0  0
 1  1 -1  1  0
```

This Fractran program doesn't halt.

The reachable canonical states have the form `⟨A, 0, 0, 0, 0⟩` with `A` odd (and
`c₀ = ⟨1, 0, 0, 0, 0⟩` is already the first one).  Each macro step first pours `a`
into `c` (`R4`), then runs an `c`-descent in units of four (`R5,R1,R3,R1,R1`)
building up `d` and `e`, and finally drains `d` and `e` back into `a` in rounds of
three (`R3,R2,R2`).  Writing `A = 4q+1` or `A = 4q+3` the successor is
`A = 4q+1 ↦ 6q+3` and `A = 4q+3 ↦ 6q+5`.  Both successors are again odd, so the
family is closed and `A` grows without bound (roughly `×3/2` each macro step).
This machine is a register-relabeling of #280 (conjugate under the permutation
`(A,B,C,D,E) ↦ (E,B,A,C,D)`); it is a Collatz-like map dispatched on `A mod 4`,
and would halt only if the orbit ever reached `A ≡ 0 (mod 4)`, but oddness is
preserved forever, so it never does.

Author: Claude
Tokens used: 53897
-/

namespace Sz23_694_unofficial_563

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a, b, c, d+1, e+1⟩
  | ⟨a, b+1, c, d+1, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d, e+1⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+1, b+1, c, d+1, e⟩
  | _ => none

/-!
## Phase primitives
-/

/-- Pour `a` into `c` using `R4`. -/
theorem phaseE2A : ∀ E a, (⟨E, 0, a, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, a+E, 0, 0⟩ := by
  intro E; induction' E with E ih <;> intro a
  · rw [show a+0 = a from by ring]; exists 0
  · step fm
    rw [show a+(E+1) = (a+1)+E from by ring]
    exact ih (a+1)

/-- The `c`-descent in units of four via `R5,R1,R3,R1,R1`. -/
theorem phase1 : ∀ q a0 c d, (⟨0, 0, a0+4*q, c, d⟩ : Q) [fm]⊢* ⟨0, 0, a0, c+4*q, d+2*q⟩ := by
  intro q; induction' q with q ih <;> intro a0 c d
  · rw [show a0+4*0 = a0 from by ring, show c+4*0 = c from by ring, show d+2*0 = d from by ring]
    exists 0
  · rw [show a0+4*(q+1) = (a0+4*q)+4 from by ring]
    step fm; step fm; step fm; step fm; step fm
    rw [show c+4*(q+1) = (c+4)+4*q from by ring, show d+2*(q+1) = (d+2)+2*q from by ring]
    exact ih a0 (c+4) (d+2)

/-- Tail for `A ≡ 1 (mod 4)` (remainder `c = 1`) via `R5,R2`. -/
theorem tailR1 : ∀ c d, (⟨0, 0, 1, c, d⟩ : Q) [fm]⊢⁺ ⟨3, 0, 0, c, d⟩ := by
  intro c d; step fm; step fm; finish

/-- Tail for `A ≡ 3 (mod 4)` (remainder `c = 3`) via `R5,R1,R3,R1,R2`. -/
theorem tailR3 : ∀ c d, (⟨0, 0, 3, c, d⟩ : Q) [fm]⊢⁺ ⟨2, 0, 0, c+2, d+1⟩ := by
  intro c d; step fm; step fm; step fm; step fm; step fm; finish

/-- Drain `d` and `e` back into `a` in rounds of three via `R3,R2,R2`. -/
theorem phase2 : ∀ D c e, (⟨e+1, 0, 0, 2*D+c, D⟩ : Q) [fm]⊢* ⟨e+1+3*D, 0, 0, c, 0⟩ := by
  intro D; induction' D with D ih <;> intro c e
  · rw [show 2*0+c = c from by ring, show e+1+3*0 = e+1 from by ring]; exists 0
  · rw [show 2*(D+1)+c = 2*D+c+2 from by ring]
    step fm; step fm; step fm
    rw [show e+1+3*(D+1) = (e+3)+1+3*D from by ring]
    exact ih c (e+3)

/-!
## Macro transitions between canonical states
-/

/-- `A = 4q+1 ↦ 6q+3`. -/
theorem macroM1 : ∀ q, (⟨4*q+1, 0, 0, 0, 0⟩ : Q) [fm]⊢⁺ ⟨6*q+3, 0, 0, 0, 0⟩ := by
  intro q
  have h0 : (⟨4*q+1, 0, 0, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, 4*q+1, 0, 0⟩ := by
    have := phaseE2A (4*q+1) 0; rwa [show 0+(4*q+1) = 4*q+1 from by ring] at this
  have h1 : (⟨0, 0, 4*q+1, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, 1, 4*q, 2*q⟩ := by
    have := phase1 q 1 0 0
    rwa [show 1+4*q = 4*q+1 from by ring, show (0:ℕ)+4*q = 4*q from by ring,
      show (0:ℕ)+2*q = 2*q from by ring] at this
  have h2 : (⟨0, 0, 1, 4*q, 2*q⟩ : Q) [fm]⊢⁺ ⟨3, 0, 0, 4*q, 2*q⟩ := tailR1 (4*q) (2*q)
  have h3 : (⟨3, 0, 0, 4*q, 2*q⟩ : Q) [fm]⊢* ⟨6*q+3, 0, 0, 0, 0⟩ := by
    have := phase2 (2*q) 0 2
    rwa [show 2*(2*q)+0 = 4*q from by ring, show 2+1+3*(2*q) = 6*q+3 from by ring] at this
  exact stepPlus_stepStar_stepPlus (stepStar_stepPlus_stepPlus (stepStar_trans h0 h1) h2) h3

/-- `A = 4q+3 ↦ 6q+5`. -/
theorem macroM3 : ∀ q, (⟨4*q+3, 0, 0, 0, 0⟩ : Q) [fm]⊢⁺ ⟨6*q+5, 0, 0, 0, 0⟩ := by
  intro q
  have h0 : (⟨4*q+3, 0, 0, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, 4*q+3, 0, 0⟩ := by
    have := phaseE2A (4*q+3) 0; rwa [show 0+(4*q+3) = 4*q+3 from by ring] at this
  have h1 : (⟨0, 0, 4*q+3, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, 3, 4*q, 2*q⟩ := by
    have := phase1 q 3 0 0
    rwa [show 3+4*q = 4*q+3 from by ring, show (0:ℕ)+4*q = 4*q from by ring,
      show (0:ℕ)+2*q = 2*q from by ring] at this
  have h2 : (⟨0, 0, 3, 4*q, 2*q⟩ : Q) [fm]⊢⁺ ⟨2, 0, 0, 4*q+2, 2*q+1⟩ := tailR3 (4*q) (2*q)
  have h3 : (⟨2, 0, 0, 4*q+2, 2*q+1⟩ : Q) [fm]⊢* ⟨6*q+5, 0, 0, 0, 0⟩ := by
    have := phase2 (2*q+1) 0 1
    rwa [show 2*(2*q+1)+0 = 4*q+2 from by ring, show 1+1+3*(2*q+1) = 6*q+5 from by ring] at this
  exact stepPlus_stepStar_stepPlus (stepStar_stepPlus_stepPlus (stepStar_trans h0 h1) h2) h3

/-!
## Non-halting
-/

theorem nonhalt : ¬halts fm c₀ := by
  apply progress_nonhalt (fun q => ∃ E, q = (⟨E, 0, 0, 0, 0⟩ : Q) ∧ Odd E)
  · rintro q ⟨E, rfl, ⟨k, rfl⟩⟩
    rcases (by omega : k % 2 = 0 ∨ k % 2 = 1) with hk | hk
    · obtain ⟨m, rfl⟩ : ∃ m, k = 2*m := ⟨k/2, by omega⟩
      refine ⟨⟨6*m+3, 0, 0, 0, 0⟩, ⟨6*m+3, rfl, ⟨3*m+1, by ring⟩⟩, ?_⟩
      have h := macroM1 m
      rwa [show 2*(2*m)+1 = 4*m+1 from by ring]
    · obtain ⟨m, rfl⟩ : ∃ m, k = 2*m+1 := ⟨k/2, by omega⟩
      refine ⟨⟨6*m+5, 0, 0, 0, 0⟩, ⟨6*m+5, rfl, ⟨3*m+2, by ring⟩⟩, ?_⟩
      have h := macroM3 m
      rwa [show 2*(2*m+1)+1 = 4*m+3 from by ring]
  · exact ⟨1, rfl, ⟨0, by ring⟩⟩

end Sz23_694_unofficial_563
