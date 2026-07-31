import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #596: [9/10, 1/21, 4/3, 539/2, 45/77]

Vector representation:
```
-1  2 -1  0  0
 0 -1  0 -1  0
 2 -1  0  0  0
-1  0  0  2  1
 0  2  1 -1 -1
```

This Fractran program doesn't halt.

The reachable orbit is the canonical family `(a,0,0,0,e)`, where `a` cycles
through the residues `1, 2, 1, 2, …` modulo `3` (it never becomes `0`, which is
the only halting case) while roughly doubling each canonical step. This machine
is a register-relabel (`c ↔ d`) of the proven #20, but the fraction order flips
the rule priority so the internal path differs. Each macro step decomposes into:
`a` copies of R4 pump `d` up to `2a` while filling `e`; a chain of `R5,R2,R2`
rounds drains `d` in units of `3` while building `c` and consuming `e`; a short
opening converts the leftover `d` into a small `b`-seed; a chain of super-rounds
`R3,R1,R1` drains `c` in units of `2` while pumping `b`; and finally an `R3`
chain drains `b` back into `a`. The result is the next canonical state with the
same `a`-recurrence as #20 (`3m+1 ↦ 6m+5`, `3m+2 ↦ 6m+10`, `e ↦ e+m`), so the
machine runs forever.

Author: Claude (Opus 4.8)
Tokens used: 82656
-/

namespace Sz23_694_unofficial_596

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b, c+1, d, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b+1, c, d+1, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+2, e+1⟩
  | ⟨a, b, c, d+1, e+1⟩ => some ⟨a, b+2, c+1, d, e⟩
  | _ => none

/-- Phase 1: R4 repeated `a` times pumps `d` by `2a` and `e` by `a`. -/
theorem phase1 : ∀ a d e, ((a, 0, 0, d, e) : Q) [fm]⊢* (0, 0, 0, d + 2 * a, e + a) := by
  intro a; induction' a with a h <;> intro d e
  · exists 0
  step fm
  apply stepStar_trans (h (d + 2) (e + 1))
  ring_nf; finish

/-- Phase 2: `k` rounds of `R5,R2,R2` drain `d` by `3` each, filling `c` and draining `e`. -/
theorem phase2 : ∀ k c d e, ((0, 0, c, d + 3 * k, e + k) : Q) [fm]⊢* (0, 0, c + k, d, e) := by
  intro k; induction' k with k h <;> intro c d e
  · exists 0
  rw [show d + 3 * (k + 1) = (d + 3 * k + 1) + 1 + 1 from by ring,
      show e + (k + 1) = (e + k) + 1 from by ring]
  step fm; step fm; step fm
  apply stepStar_trans (h (c + 1) d e)
  ring_nf; finish

/-- Phase super: `n` super-rounds of `R3,R1,R1` drain `c` by `2` each, pumping `b` by `3`. -/
theorem phaseS : ∀ n b c e, ((0, b + 1, c + 2 * n, 0, e) : Q) [fm]⊢* (0, b + 1 + 3 * n, c, 0, e) := by
  intro n; induction' n with n h <;> intro b c e
  · exists 0
  rw [show c + 2 * (n + 1) = (c + 2 * n) + 1 + 1 from by ring]
  step fm; step fm; step fm
  apply stepStar_trans (h (b + 3) c e)
  ring_nf; finish

/-- Phase drain: `R3` repeated `B` times drains `b` into `a` (by `2` each). -/
theorem phaseD : ∀ B a e, ((a, B, 0, 0, e) : Q) [fm]⊢* (a + 2 * B, 0, 0, 0, e) := by
  intro B; induction' B with B h <;> intro a e
  · exists 0
  step fm
  apply stepStar_trans (h (a + 2) e)
  ring_nf; finish

/-- Macro step from a residue-`1` canonical state. -/
theorem macro1 (m e : ℕ) :
    ((3 * m + 1, 0, 0, 0, e) : Q) [fm]⊢⁺ (6 * m + 5, 0, 0, 0, e + m) := by
  have s1 : ((3 * m + 1, 0, 0, 0, e) : Q) [fm]⊢* (0, 0, 0, 6 * m + 2, e + 3 * m + 1) := by
    have h := phase1 (3 * m + 1) 0 e
    rw [show (0 : ℕ) + 2 * (3 * m + 1) = 6 * m + 2 from by ring,
        show e + (3 * m + 1) = e + 3 * m + 1 from by ring] at h
    exact h
  have s2 : ((0, 0, 0, 6 * m + 2, e + 3 * m + 1) : Q) [fm]⊢* (0, 0, 2 * m, 2, e + m + 1) := by
    have h := phase2 (2 * m) 0 2 (e + m + 1)
    rw [show 2 + 3 * (2 * m) = 6 * m + 2 from by ring,
        show e + m + 1 + 2 * m = e + 3 * m + 1 from by ring,
        show (0 : ℕ) + 2 * m = 2 * m from by ring] at h
    exact h
  have s3 : ((0, 0, 2 * m, 2, e + m + 1) : Q) [fm]⊢⁺ (0, 1, 2 * m + 1, 0, e + m) := by
    step fm; step fm; finish
  have s4 : ((0, 1, 2 * m + 1, 0, e + m) : Q) [fm]⊢* (0, 3 * m + 1, 1, 0, e + m) := by
    have h := phaseS m 0 1 (e + m)
    rw [show 1 + 2 * m = 2 * m + 1 from by ring,
        show (0 : ℕ) + 1 + 3 * m = 3 * m + 1 from by ring] at h
    exact h
  have s5 : ((0, 3 * m + 1, 1, 0, e + m) : Q) [fm]⊢⁺ (1, 3 * m + 2, 0, 0, e + m) := by
    step fm; step fm; finish
  have s6 : ((1, 3 * m + 2, 0, 0, e + m) : Q) [fm]⊢* (6 * m + 5, 0, 0, 0, e + m) := by
    have h := phaseD (3 * m + 2) 1 (e + m)
    rw [show 1 + 2 * (3 * m + 2) = 6 * m + 5 from by ring] at h
    exact h
  exact stepStar_stepPlus_stepPlus (stepStar_trans s1 s2)
    (stepPlus_trans s3 (stepStar_stepPlus_stepPlus s4
      (stepPlus_stepStar_stepPlus s5 s6)))

/-- Macro step from a residue-`2` canonical state. -/
theorem macro2 (m e : ℕ) :
    ((3 * m + 2, 0, 0, 0, e) : Q) [fm]⊢⁺ (6 * m + 10, 0, 0, 0, e + m) := by
  have s1 : ((3 * m + 2, 0, 0, 0, e) : Q) [fm]⊢* (0, 0, 0, 6 * m + 4, e + 3 * m + 2) := by
    have h := phase1 (3 * m + 2) 0 e
    rw [show (0 : ℕ) + 2 * (3 * m + 2) = 6 * m + 4 from by ring,
        show e + (3 * m + 2) = e + 3 * m + 2 from by ring] at h
    exact h
  have s2 : ((0, 0, 0, 6 * m + 4, e + 3 * m + 2) : Q) [fm]⊢* (0, 0, 2 * m + 1, 1, e + m + 1) := by
    have h := phase2 (2 * m + 1) 0 1 (e + m + 1)
    rw [show 1 + 3 * (2 * m + 1) = 6 * m + 4 from by ring,
        show e + m + 1 + (2 * m + 1) = e + 3 * m + 2 from by ring,
        show (0 : ℕ) + (2 * m + 1) = 2 * m + 1 from by ring] at h
    exact h
  have s3 : ((0, 0, 2 * m + 1, 1, e + m + 1) : Q) [fm]⊢⁺ (0, 2, 2 * m + 2, 0, e + m) := by
    step fm; finish
  have s4 : ((0, 2, 2 * m + 2, 0, e + m) : Q) [fm]⊢* (0, 3 * m + 5, 0, 0, e + m) := by
    have h := phaseS (m + 1) 1 0 (e + m)
    rw [show (0 : ℕ) + 2 * (m + 1) = 2 * m + 2 from by ring,
        show 1 + 1 + 3 * (m + 1) = 3 * m + 5 from by ring] at h
    exact h
  have s5 : ((0, 3 * m + 5, 0, 0, e + m) : Q) [fm]⊢* (6 * m + 10, 0, 0, 0, e + m) := by
    have h := phaseD (3 * m + 5) 0 (e + m)
    rw [show (0 : ℕ) + 2 * (3 * m + 5) = 6 * m + 10 from by ring] at h
    exact h
  exact stepStar_stepPlus_stepPlus (stepStar_trans s1 s2)
    (stepPlus_stepStar_stepPlus s3 (stepStar_trans s4 s5))

theorem nonhalt : ¬halts fm c₀ := by
  refine progress_nonhalt
    (fun q => (∃ m e, q = ((3 * m + 1, 0, 0, 0, e) : Q)) ∨
              (∃ m e, q = ((3 * m + 2, 0, 0, 0, e) : Q)))
    ?_ (Or.inl ⟨0, 0, rfl⟩)
  intro c hP
  rcases hP with ⟨m, e, rfl⟩ | ⟨m, e, rfl⟩
  · exact ⟨_, Or.inr ⟨2 * m + 1, e + m,
      by rw [show 3 * (2 * m + 1) + 2 = 6 * m + 5 from by ring]⟩, macro1 m e⟩
  · exact ⟨_, Or.inl ⟨2 * m + 3, e + m,
      by rw [show 3 * (2 * m + 3) + 1 = 6 * m + 10 from by ring]⟩, macro2 m e⟩

end Sz23_694_unofficial_596
