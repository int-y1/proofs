import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #20: [1/15, 4/3, 9/14, 275/2, 63/55]

Vector representation:
```
 0 -1 -1  0  0
 2 -1  0  0  0
-1  2  0 -1  0
-1  0  2  0  1
 0  2 -1  1 -1
```

This Fractran program doesn't halt.

The reachable orbit is the canonical family `(a,0,0,0,e)`, where `a` cycles
through the residues `1, 2, 1, 2, …` modulo `3` (it never becomes `0`, which is
the only halting case) while roughly doubling each canonical step. Each macro
step decomposes into four phases: `a` copies of rule R4 pump `c` up to `2a`; a
chain of `R5,R1,R1` rounds drains `c` in units of `3` while filling `d` and
consuming `e`; a short endgame converts the leftover into a small `a`-seed; and
finally `R3,R2,R2` rounds pump `a` back up while draining `d`. The result is the
next canonical state, so the machine runs forever.

Author: Claude (Opus 4.8)
Tokens used: 112319
-/

namespace Sz23_694_unofficial_20

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d+1, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+2, d, e+1⟩
  | ⟨a, b, c+1, d, e+1⟩ => some ⟨a, b+2, c, d+1, e⟩
  | _ => none

/-- Phase 1: R4 repeated `a` times pumps `c` by `2a` and `e` by `a`. -/
theorem phase1 : ∀ a c e, ((a, 0, c, 0, e) : Q) [fm]⊢* (0, 0, c + 2 * a, 0, e + a) := by
  intro a; induction' a with a h <;> intro c e
  · exists 0
  step fm
  apply stepStar_trans (h (c + 2) (e + 1))
  ring_nf; finish

/-- Phase 2: `k` rounds of `R5,R1,R1` drain `c` by `3` each, filling `d` and draining `e`. -/
theorem phase2 : ∀ k c d e, ((0, 0, c + 3 * k, d, e + k) : Q) [fm]⊢* (0, 0, c, d + k, e) := by
  intro k; induction' k with k h <;> intro c d e
  · exists 0
  rw [show c + 3 * (k + 1) = (c + 3 * k + 1) + 1 + 1 from by ring,
      show e + (k + 1) = (e + k) + 1 from by ring]
  step fm; step fm; step fm
  apply stepStar_trans (h c (d + 1) e)
  ring_nf; finish

/-- Phase 3: `D` rounds of `R3,R2,R2` pump `a` by `3` each while draining `d`. -/
theorem phase3 : ∀ D s e, ((s + 1, 0, 0, D, e) : Q) [fm]⊢* (s + 1 + 3 * D, 0, 0, 0, e) := by
  intro D; induction' D with D h <;> intro s e
  · exists 0
  step fm; step fm; step fm
  apply stepStar_trans (h (s + 3) e)
  ring_nf; finish

/-- Macro step from a residue-`1` canonical state. -/
theorem macro1 (m e : ℕ) :
    ((3 * m + 1, 0, 0, 0, e) : Q) [fm]⊢⁺ (6 * m + 5, 0, 0, 0, e + m) := by
  have s1 : ((3 * m + 1, 0, 0, 0, e) : Q) [fm]⊢* (0, 0, 6 * m + 2, 0, e + 3 * m + 1) := by
    have h := phase1 (3 * m + 1) 0 e
    rw [show (0 : ℕ) + 2 * (3 * m + 1) = 6 * m + 2 from by ring,
        show e + (3 * m + 1) = e + 3 * m + 1 from by ring] at h
    exact h
  have s2 : ((0, 0, 6 * m + 2, 0, e + 3 * m + 1) : Q) [fm]⊢* (0, 0, 2, 2 * m, e + m + 1) := by
    have h := phase2 (2 * m) 2 0 (e + m + 1)
    rw [show 2 + 3 * (2 * m) = 6 * m + 2 from by ring,
        show e + m + 1 + 2 * m = e + 3 * m + 1 from by ring,
        show (0 : ℕ) + 2 * m = 2 * m from by ring] at h
    exact h
  have s3 : ((0, 0, 2, 2 * m, e + m + 1) : Q) [fm]⊢⁺ (2, 0, 0, 2 * m + 1, e + m) := by
    step fm; step fm; step fm; finish
  have s4 : ((2, 0, 0, 2 * m + 1, e + m) : Q) [fm]⊢* (6 * m + 5, 0, 0, 0, e + m) := by
    have h := phase3 (2 * m + 1) 1 (e + m)
    rw [show (1 : ℕ) + 1 = 2 from rfl, show 2 + 3 * (2 * m + 1) = 6 * m + 5 from by ring] at h
    exact h
  exact stepStar_stepPlus_stepPlus (stepStar_trans s1 s2)
    (stepPlus_stepStar_stepPlus s3 s4)

/-- Macro step from a residue-`2` canonical state. -/
theorem macro2 (m e : ℕ) :
    ((3 * m + 2, 0, 0, 0, e) : Q) [fm]⊢⁺ (6 * m + 10, 0, 0, 0, e + m) := by
  have s1 : ((3 * m + 2, 0, 0, 0, e) : Q) [fm]⊢* (0, 0, 6 * m + 4, 0, e + 3 * m + 2) := by
    have h := phase1 (3 * m + 2) 0 e
    rw [show (0 : ℕ) + 2 * (3 * m + 2) = 6 * m + 4 from by ring,
        show e + (3 * m + 2) = e + 3 * m + 2 from by ring] at h
    exact h
  have s2 : ((0, 0, 6 * m + 4, 0, e + 3 * m + 2) : Q) [fm]⊢* (0, 0, 1, 2 * m + 1, e + m + 1) := by
    have h := phase2 (2 * m + 1) 1 0 (e + m + 1)
    rw [show 1 + 3 * (2 * m + 1) = 6 * m + 4 from by ring,
        show e + m + 1 + (2 * m + 1) = e + 3 * m + 2 from by ring,
        show (0 : ℕ) + (2 * m + 1) = 2 * m + 1 from by ring] at h
    exact h
  have s3 : ((0, 0, 1, 2 * m + 1, e + m + 1) : Q) [fm]⊢⁺ (4, 0, 0, 2 * m + 2, e + m) := by
    step fm; step fm; step fm; finish
  have s4 : ((4, 0, 0, 2 * m + 2, e + m) : Q) [fm]⊢* (6 * m + 10, 0, 0, 0, e + m) := by
    have h := phase3 (2 * m + 2) 3 (e + m)
    rw [show (3 : ℕ) + 1 = 4 from rfl, show 4 + 3 * (2 * m + 2) = 6 * m + 10 from by ring] at h
    exact h
  exact stepStar_stepPlus_stepPlus (stepStar_trans s1 s2)
    (stepPlus_stepStar_stepPlus s3 s4)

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

end Sz23_694_unofficial_20
