import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #394: [5/6, 4/77, 91/2, 15/7, 11/5, 7/13]

Vector representation:
```
-1 -1  1  0  0  0
 2  0  0 -1 -1  0
-1  0  0  1  0  1
 0  1  1 -1  0  0
 0  0 -1  0  1  0
 0  0  0  1  0 -1
```

This Fractran program doesn't halt.

The reachable orbit revisits "peak" states of the form `⟨0, B, 0, 0, E, f⟩` with
`1 ≤ B`, `1 ≤ E` and `B ≤ f`.  A single descent macro
`⟨0, B, 0, 0, E, f⟩ ⊢⁺ ⟨0, B-2, 0, 0, E+1, f-1⟩` (rules `R6,R2,R1,R1,R5,R5`) walks the
`b`-register down by two per step while carrying `E` up and spending one `f`.  When
`B` reaches `1` or `2` a reset macro fires: it escalates `E` into `a` (interleaved
`R3,R2`), drains `a` into `d` (`R3`), pours `d` into `b,c` (`R4`) and finally `c` into
`e` (`R5`), landing on a fresh, larger peak with `B' ≈ E` and `E' ≈ E`.  Restricting
to the narrow `⟨0,0,1,d,0,f⟩` subsequence makes the size register look Collatz-like
(1,2,7,11,17,26,61,92,…), but widening to the full `b`-peak family turns the growth
into a clean piecewise-affine odometer that always keeps `1 ≤ B ≤ f`.  The family is
closed and the peak size grows without bound, so the machine never halts.

Author: Claude
Tokens used: 122426
-/

namespace Sz23_694_unofficial_394

def Q := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e, f⟩ => some ⟨a, b, c+1, d, e, f⟩
  | ⟨a, b, c, d+1, e+1, f⟩ => some ⟨a+2, b, c, d, e, f⟩
  | ⟨a+1, b, c, d, e, f⟩ => some ⟨a, b, c, d+1, e, f+1⟩
  | ⟨a, b, c, d+1, e, f⟩ => some ⟨a, b+1, c+1, d, e, f⟩
  | ⟨a, b, c+1, d, e, f⟩ => some ⟨a, b, c, d, e+1, f⟩
  | ⟨a, b, c, d, e, f+1⟩ => some ⟨a, b, c, d+1, e, f⟩
  | _ => none

/-!
## Phase primitives
-/

/-- One escalator round (`R3,R2`): moves one unit of `e` into `a` and one into `f`. -/
theorem escStep : ∀ a c n f, (⟨a+1, 0, c, 0, n+1, f⟩ : Q) [fm]⊢* ⟨a+2, 0, c, 0, n, f+1⟩ := by
  intro a c n f
  have s1 : (⟨a+1, 0, c, 0, n+1, f⟩ : Q) [fm]⊢ ⟨a, 0, c, 1, n+1, f+1⟩ := rfl
  have s2 : (⟨a, 0, c, 1, n+1, f+1⟩ : Q) [fm]⊢ ⟨a+2, 0, c, 0, n, f+1⟩ := by
    rcases a with _ | a <;> rfl
  exact stepStar_trans (step_stepStar s1) (step_stepStar s2)

/-- Escalator: drain `e = n` into `a`, adding `n` to both `a` and `f`. -/
theorem esc : ∀ n a c f, (⟨a+1, 0, c, 0, n, f⟩ : Q) [fm]⊢* ⟨a+1+n, 0, c, 0, 0, f+n⟩ := by
  intro n; induction' n with n ih <;> intro a c f
  · rw [show a+1+0 = a+1 from by ring, show f+0 = f from by ring]; exists 0
  · apply stepStar_trans (escStep a c n f)
    rw [show a+1+(n+1) = (a+1)+1+n from by ring, show f+(n+1) = (f+1)+n from by ring]
    exact ih (a+1) c (f+1)

/-- Drain `a = A` into `d` via `R3`, adding `A` to both `d` and `f`. -/
theorem drainA : ∀ A c d f, (⟨A, 0, c, d, 0, f⟩ : Q) [fm]⊢* ⟨0, 0, c, d+A, 0, f+A⟩ := by
  intro A; induction' A with A ih <;> intro c d f
  · rw [show d+0 = d from by ring, show f+0 = f from by ring]; exists 0
  · have s1 : (⟨A+1, 0, c, d, 0, f⟩ : Q) [fm]⊢ ⟨A, 0, c, d+1, 0, f+1⟩ := by
      rcases d with _ | d <;> rfl
    apply stepStar_trans (step_stepStar s1)
    rw [show d+(A+1) = (d+1)+A from by ring, show f+(A+1) = (f+1)+A from by ring]
    exact ih c (d+1) (f+1)

/-- Pour `d = D` into `b` and `c` via `R4`. -/
theorem pourD : ∀ D b c f, (⟨0, b, c, D, 0, f⟩ : Q) [fm]⊢* ⟨0, b+D, c+D, 0, 0, f⟩ := by
  intro D; induction' D with D ih <;> intro b c f
  · rw [show b+0 = b from by ring, show c+0 = c from by ring]; exists 0
  · have s1 : (⟨0, b, c, D+1, 0, f⟩ : Q) [fm]⊢ ⟨0, b+1, c+1, D, 0, f⟩ := rfl
    apply stepStar_trans (step_stepStar s1)
    rw [show b+(D+1) = (b+1)+D from by ring, show c+(D+1) = (c+1)+D from by ring]
    exact ih (b+1) (c+1) f

/-- Pour `c = C` into `e` via `R5`. -/
theorem pourC : ∀ C b e f, (⟨0, b, C, 0, e, f⟩ : Q) [fm]⊢* ⟨0, b, 0, 0, e+C, f⟩ := by
  intro C; induction' C with C ih <;> intro b e f
  · rw [show e+0 = e from by ring]; exists 0
  · have s1 : (⟨0, b, C+1, 0, e, f⟩ : Q) [fm]⊢ ⟨0, b, C, 0, e+1, f⟩ := rfl
    apply stepStar_trans (step_stepStar s1)
    rw [show e+(C+1) = (e+1)+C from by ring]
    exact ih b (e+1) f

/-!
## Macro transitions between peak states
-/

/-- Descent: `⟨0,B+2,0,0,E+1,f+1⟩ ⊢⁺ ⟨0,B,0,0,E+2,f⟩` via `R6,R2,R1,R1,R5,R5`. -/
theorem descent : ∀ B E f, (⟨0, B+2, 0, 0, E+1, f+1⟩ : Q) [fm]⊢⁺ ⟨0, B, 0, 0, E+2, f⟩ := by
  intro B E f; execute fm 6

/-- Reset from `B = 1` (odd branch): lands on the fresh peak `B' = E+1`. -/
theorem macroReset1 : ∀ E f,
    (⟨0, 1, 0, 0, E+1, f+1⟩ : Q) [fm]⊢⁺ ⟨0, E+1, 0, 0, E+2, f+2*E+1⟩ := by
  intro E f
  have hopen : (⟨0, 1, 0, 0, E+1, f+1⟩ : Q) [fm]⊢⁺ ⟨1, 0, 1, 0, E, f⟩ := by
    step fm; step fm; step fm; finish
  refine stepPlus_stepStar_stepPlus hopen ?_
  have h1 : (⟨1, 0, 1, 0, E, f⟩ : Q) [fm]⊢* ⟨E+1, 0, 1, 0, 0, f+E⟩ := by
    have h := esc E 0 1 f
    rwa [show 0+1 = 1 from by ring, show 0+1+E = E+1 from by ring] at h
  have h2 : (⟨E+1, 0, 1, 0, 0, f+E⟩ : Q) [fm]⊢* ⟨0, 0, 1, E+1, 0, f+2*E+1⟩ := by
    have h := drainA (E+1) 1 0 (f+E)
    rwa [show 0+(E+1) = E+1 from by ring, show (f+E)+(E+1) = f+2*E+1 from by ring] at h
  have h3 : (⟨0, 0, 1, E+1, 0, f+2*E+1⟩ : Q) [fm]⊢* ⟨0, E+1, E+2, 0, 0, f+2*E+1⟩ := by
    have h := pourD (E+1) 0 1 (f+2*E+1)
    rwa [show 0+(E+1) = E+1 from by ring, show 1+(E+1) = E+2 from by ring] at h
  have h4 : (⟨0, E+1, E+2, 0, 0, f+2*E+1⟩ : Q) [fm]⊢* ⟨0, E+1, 0, 0, E+2, f+2*E+1⟩ := by
    have h := pourC (E+2) (E+1) 0 (f+2*E+1)
    rwa [show 0+(E+2) = E+2 from by ring] at h
  exact stepStar_trans (stepStar_trans (stepStar_trans h1 h2) h3) h4

/-- Reset from `B = 2` (even branch): a descent to `B = 0`, then the reset from `B = 0`,
landing on the fresh peak `B' = E+3`. -/
theorem macroReset2 : ∀ E f,
    (⟨0, 2, 0, 0, E+1, f+2⟩ : Q) [fm]⊢⁺ ⟨0, E+3, 0, 0, E+3, f+2*E+4⟩ := by
  intro E f
  have hd : (⟨0, 2, 0, 0, E+1, f+2⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 0, E+2, f+1⟩ := by
    have h := descent 0 E (f+1)
    rwa [show 0+2 = 2 from by ring, show (f+1)+1 = f+2 from by ring] at h
  refine stepPlus_stepStar_stepPlus hd ?_
  have hop : (⟨0, 0, 0, 0, E+2, f+1⟩ : Q) [fm]⊢* ⟨2, 0, 0, 0, E+1, f⟩ := by
    have s1 : (⟨0, 0, 0, 0, E+2, f+1⟩ : Q) [fm]⊢ ⟨0, 0, 0, 1, E+2, f⟩ := rfl
    have s2 : (⟨0, 0, 0, 1, E+2, f⟩ : Q) [fm]⊢ ⟨2, 0, 0, 0, E+1, f⟩ := rfl
    exact stepStar_trans (step_stepStar s1) (step_stepStar s2)
  have h1 : (⟨2, 0, 0, 0, E+1, f⟩ : Q) [fm]⊢* ⟨E+3, 0, 0, 0, 0, f+E+1⟩ := by
    have h := esc (E+1) 1 0 f
    rwa [show 1+1 = 2 from by ring, show 1+1+(E+1) = E+3 from by ring,
         show f+(E+1) = f+E+1 from by ring] at h
  have h2 : (⟨E+3, 0, 0, 0, 0, f+E+1⟩ : Q) [fm]⊢* ⟨0, 0, 0, E+3, 0, f+2*E+4⟩ := by
    have h := drainA (E+3) 0 0 (f+E+1)
    rwa [show 0+(E+3) = E+3 from by ring, show (f+E+1)+(E+3) = f+2*E+4 from by ring] at h
  have h3 : (⟨0, 0, 0, E+3, 0, f+2*E+4⟩ : Q) [fm]⊢* ⟨0, E+3, E+3, 0, 0, f+2*E+4⟩ := by
    have h := pourD (E+3) 0 0 (f+2*E+4)
    rwa [show 0+(E+3) = E+3 from by ring] at h
  have h4 : (⟨0, E+3, E+3, 0, 0, f+2*E+4⟩ : Q) [fm]⊢* ⟨0, E+3, 0, 0, E+3, f+2*E+4⟩ := by
    have h := pourC (E+3) (E+3) 0 (f+2*E+4)
    rwa [show 0+(E+3) = E+3 from by ring] at h
  exact stepStar_trans (stepStar_trans (stepStar_trans (stepStar_trans hop h1) h2) h3) h4

/-!
## Non-halting
-/

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨0, 1, 0, 0, 1, 1⟩ : Q)) (by unfold c₀; execute fm 3)
  apply progress_nonhalt (fun q => ∃ B E f, q = (⟨0, B, 0, 0, E, f⟩ : Q) ∧ 1 ≤ B ∧ 1 ≤ E ∧ B ≤ f)
  · rintro q ⟨B, E, f, rfl, hB, hE, hf⟩
    rcases B with _ | _ | _ | B
    · exact absurd hB (by omega)
    · obtain ⟨e0, rfl⟩ : ∃ e0, E = e0+1 := ⟨E-1, by omega⟩
      obtain ⟨f0, rfl⟩ : ∃ f0, f = f0+1 := ⟨f-1, by omega⟩
      exact ⟨⟨0, e0+1, 0, 0, e0+2, f0+2*e0+1⟩,
        ⟨e0+1, e0+2, f0+2*e0+1, rfl, by omega, by omega, by omega⟩, macroReset1 e0 f0⟩
    · obtain ⟨e0, rfl⟩ : ∃ e0, E = e0+1 := ⟨E-1, by omega⟩
      obtain ⟨f0, rfl⟩ : ∃ f0, f = f0+2 := ⟨f-2, by omega⟩
      exact ⟨⟨0, e0+3, 0, 0, e0+3, f0+2*e0+4⟩,
        ⟨e0+3, e0+3, f0+2*e0+4, rfl, by omega, by omega, by omega⟩, macroReset2 e0 f0⟩
    · obtain ⟨e0, rfl⟩ : ∃ e0, E = e0+1 := ⟨E-1, by omega⟩
      obtain ⟨f0, rfl⟩ : ∃ f0, f = f0+1 := ⟨f-1, by omega⟩
      exact ⟨⟨0, B+1, 0, 0, e0+2, f0⟩,
        ⟨B+1, e0+2, f0, rfl, by omega, by omega, by omega⟩, descent (B+1) e0 f0⟩
  · exact ⟨1, 1, 1, rfl, by omega, by omega, by omega⟩

end Sz23_694_unofficial_394
