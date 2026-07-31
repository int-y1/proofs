import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #574: [8/15, 1/1078, 21/2, 77/3, 10/7]

Vector representation:
```
 3 -1 -1  0  0
-1  0  0 -2 -1
-1  1  0  1  0
 0 -1  0  1  1
 1  0  1 -1  0
```

This Fractran program doesn't halt.

## Orbit structure

The reachable orbit runs through the canonical family `(n, 0, 0, 0, 0)` (only register
`a` nonzero), starting at `c₀ = (1, 0, 0, 0, 0)`. The canonical index `n` advances as a
clean odometer through the numbers not divisible by `3`: `1, 2, 4, 5, 7, 8, 10, 11, …`.
Writing `n = 3k+1` or `n = 3k+2`, every canonical state steps to the next one —
`3k+1 ↦ 3k+2` and `3k+2 ↦ 3(k+1)+1` — so `n` grows without bound and the machine runs
forever. Each macro-step decomposes into an `S3` transfer chain
`(n,0,0,0,0) ⊢* (0,n,0,n,0)`, an `S4` chain `(0,n,0,n,0) ⊢* (0,0,0,2n,n)`, an
`S5,S2` "pair" drain, a short residue-specific prologue, and a shared `S3,S1,S3,S1,S2`
super-round escalator that rebuilds register `a`.

This machine shares the same rule multiset as #124 under a register permutation, but the
reordered fractions flip rule priority, so the orbit and the internal phase lemmas differ
(canonical form `(n,0,0,0,0)` here versus `(0,n,0,n,0)` there); only the top-level mod-3
odometer index map is identical.

Author: Claude Opus 4.8
Tokens used: 100515
-/

namespace Sz23_694_unofficial_574

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+3, b, c, d, e⟩
  | ⟨a+1, b, c, d+2, e+1⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d+1, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d+1, e+1⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a+1, b, c+1, d, e⟩
  | _ => none

/-- Transfer chain (`S3` repeated): with `c = e = 0`, all of `a` moves into `b` and `d`. -/
theorem phaseA : ∀ m b d, (⟨m, b, 0, d, 0⟩ : Q) [fm]⊢* ⟨0, b + m, 0, d + m, 0⟩ := by
  intro m
  induction m with
  | zero => intro b d; rw [show b + 0 = b from by ring, show d + 0 = d from by ring]; finish
  | succ m ih =>
    intro b d
    step fm
    apply stepStar_trans (ih (b + 1) (d + 1))
    rw [show b + (m + 1) = (b + 1) + m from by ring, show d + (m + 1) = (d + 1) + m from by ring]
    finish

/-- `S4` chain: with `a = c = 0`, all of `b` moves into `d` and `e`. -/
theorem phaseB : ∀ m d e, (⟨0, m, 0, d, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, d + m, e + m⟩ := by
  intro m
  induction m with
  | zero => intro d e; rw [show d + 0 = d from by ring, show e + 0 = e from by ring]; finish
  | succ m ih =>
    intro d e
    step fm
    apply stepStar_trans (ih (d + 1) (e + 1))
    rw [show d + (m + 1) = (d + 1) + m from by ring, show e + (m + 1) = (e + 1) + m from by ring]
    finish

/-- Pair drain (`S5,S2` repeated): each round moves `1` into `c`, drains `3` from `d`
and `1` from `e`. -/
theorem phaseC1 : ∀ j c d e, (⟨0, 0, c, d + 3 * j, e + j⟩ : Q) [fm]⊢* ⟨0, 0, c + j, d, e⟩ := by
  intro j
  induction j with
  | zero =>
    intro c d e
    rw [show d + 3 * 0 = d from by ring, show e + 0 = e from by ring, show c + 0 = c from by ring]
    finish
  | succ j ih =>
    intro c d e
    rw [show d + 3 * (j + 1) = (d + 3 * j) + 3 from by ring,
        show e + (j + 1) = (e + j) + 1 from by ring]
    step fm; step fm
    apply stepStar_trans (ih (c + 1) d e)
    rw [show c + (j + 1) = (c + 1) + j from by ring]
    finish

/-- Residue-`1` prologue (`S5,S3,S1,S2`). -/
theorem prologue1 : ∀ c e, (⟨0, 0, c, 2, e + 1⟩ : Q) [fm]⊢⁺ ⟨2, 0, c, 0, e⟩ := by
  intro c e
  step fm; step fm; step fm; step fm; finish

/-- Residue-`2` prologue (`S5,S3,S1,S3,S1,S2`). -/
theorem prologue2 : ∀ c e, (⟨0, 0, c + 1, 1, e + 1⟩ : Q) [fm]⊢⁺ ⟨4, 0, c, 0, e⟩ := by
  intro c e
  step fm; step fm; step fm; step fm; step fm; step fm; finish

/-- Super-round escalator (`S3,S1,S3,S1,S2` repeated): each round adds `3` to `a`,
removes `2` from `c`, removes `1` from `e`. -/
theorem phaseC3 : ∀ e a c, (⟨a + 1, 0, c + 2 * e, 0, e⟩ : Q) [fm]⊢* ⟨a + 1 + 3 * e, 0, c, 0, 0⟩ := by
  intro e
  induction e with
  | zero =>
    intro a c
    rw [show c + 2 * 0 = c from by ring, show a + 1 + 3 * 0 = a + 1 from by ring]
    finish
  | succ e ih =>
    intro a c
    rw [show c + 2 * (e + 1) = (c + 2 * e) + 2 from by ring]
    step fm; step fm; step fm; step fm; step fm
    apply stepStar_trans (ih (a + 3) c)
    rw [show a + 1 + 3 * (e + 1) = (a + 3) + 1 + 3 * e from by ring]
    finish

/-- Canonical advance for `n = 3k+1`: `(3k+1,0,0,0,0) ⊢⁺ (3k+2,0,0,0,0)`. -/
theorem macro1 (k : ℕ) :
    (⟨3 * k + 1, 0, 0, 0, 0⟩ : Q) [fm]⊢⁺ ⟨3 * k + 2, 0, 0, 0, 0⟩ := by
  have hA : (⟨3 * k + 1, 0, 0, 0, 0⟩ : Q) [fm]⊢* ⟨0, 3 * k + 1, 0, 3 * k + 1, 0⟩ := by
    have h := phaseA (3 * k + 1) 0 0
    rw [show (0 : ℕ) + (3 * k + 1) = 3 * k + 1 from by ring] at h
    exact h
  have hB : (⟨0, 3 * k + 1, 0, 3 * k + 1, 0⟩ : Q) [fm]⊢* ⟨0, 0, 0, 6 * k + 2, 3 * k + 1⟩ := by
    have h := phaseB (3 * k + 1) (3 * k + 1) 0
    rw [show (3 * k + 1) + (3 * k + 1) = 6 * k + 2 from by ring,
        show (0 : ℕ) + (3 * k + 1) = 3 * k + 1 from by ring] at h
    exact h
  have hC1 : (⟨0, 0, 0, 6 * k + 2, 3 * k + 1⟩ : Q) [fm]⊢* ⟨0, 0, 2 * k, 2, k + 1⟩ := by
    have h := phaseC1 (2 * k) 0 2 (k + 1)
    rw [show 2 + 3 * (2 * k) = 6 * k + 2 from by ring,
        show (k + 1) + 2 * k = 3 * k + 1 from by ring,
        show (0 : ℕ) + 2 * k = 2 * k from by ring] at h
    exact h
  have hP : (⟨0, 0, 2 * k, 2, k + 1⟩ : Q) [fm]⊢⁺ ⟨2, 0, 2 * k, 0, k⟩ := prologue1 (2 * k) k
  have hC3 : (⟨2, 0, 2 * k, 0, k⟩ : Q) [fm]⊢* ⟨3 * k + 2, 0, 0, 0, 0⟩ := by
    have h := phaseC3 k 1 0
    rw [show (1 : ℕ) + 1 = 2 from by ring, show (0 : ℕ) + 2 * k = 2 * k from by ring,
        show (1 : ℕ) + 1 + 3 * k = 3 * k + 2 from by ring] at h
    exact h
  exact stepStar_stepPlus_stepPlus (stepStar_trans hA (stepStar_trans hB hC1))
    (stepPlus_stepStar_stepPlus hP hC3)

/-- Canonical advance for `n = 3k+2`: `(3k+2,0,0,0,0) ⊢⁺ (3(k+1)+1,0,0,0,0)`. -/
theorem macro2 (k : ℕ) :
    (⟨3 * k + 2, 0, 0, 0, 0⟩ : Q) [fm]⊢⁺ ⟨3 * k + 4, 0, 0, 0, 0⟩ := by
  have hA : (⟨3 * k + 2, 0, 0, 0, 0⟩ : Q) [fm]⊢* ⟨0, 3 * k + 2, 0, 3 * k + 2, 0⟩ := by
    have h := phaseA (3 * k + 2) 0 0
    rw [show (0 : ℕ) + (3 * k + 2) = 3 * k + 2 from by ring] at h
    exact h
  have hB : (⟨0, 3 * k + 2, 0, 3 * k + 2, 0⟩ : Q) [fm]⊢* ⟨0, 0, 0, 6 * k + 4, 3 * k + 2⟩ := by
    have h := phaseB (3 * k + 2) (3 * k + 2) 0
    rw [show (3 * k + 2) + (3 * k + 2) = 6 * k + 4 from by ring,
        show (0 : ℕ) + (3 * k + 2) = 3 * k + 2 from by ring] at h
    exact h
  have hC1 : (⟨0, 0, 0, 6 * k + 4, 3 * k + 2⟩ : Q) [fm]⊢* ⟨0, 0, 2 * k + 1, 1, k + 1⟩ := by
    have h := phaseC1 (2 * k + 1) 0 1 (k + 1)
    rw [show 1 + 3 * (2 * k + 1) = 6 * k + 4 from by ring,
        show (k + 1) + (2 * k + 1) = 3 * k + 2 from by ring,
        show (0 : ℕ) + (2 * k + 1) = 2 * k + 1 from by ring] at h
    exact h
  have hP : (⟨0, 0, 2 * k + 1, 1, k + 1⟩ : Q) [fm]⊢⁺ ⟨4, 0, 2 * k, 0, k⟩ := prologue2 (2 * k) k
  have hC3 : (⟨4, 0, 2 * k, 0, k⟩ : Q) [fm]⊢* ⟨3 * k + 4, 0, 0, 0, 0⟩ := by
    have h := phaseC3 k 3 0
    rw [show (3 : ℕ) + 1 = 4 from by ring, show (0 : ℕ) + 2 * k = 2 * k from by ring,
        show (3 : ℕ) + 1 + 3 * k = 3 * k + 4 from by ring] at h
    exact h
  exact stepStar_stepPlus_stepPlus (stepStar_trans hA (stepStar_trans hB hC1))
    (stepPlus_stepStar_stepPlus hP hC3)

theorem nonhalt : ¬halts fm c₀ := by
  apply progress_nonhalt (P := fun q ↦
    (∃ k, q = (⟨3 * k + 1, 0, 0, 0, 0⟩ : Q)) ∨
    (∃ k, q = (⟨3 * k + 2, 0, 0, 0, 0⟩ : Q)))
  · rintro q (⟨k, rfl⟩ | ⟨k, rfl⟩)
    · exact ⟨⟨3 * k + 2, 0, 0, 0, 0⟩, Or.inr ⟨k, rfl⟩, macro1 k⟩
    · exact ⟨⟨3 * (k + 1) + 1, 0, 0, 0, 0⟩, Or.inl ⟨k + 1, rfl⟩, macro2 k⟩
  · exact Or.inl ⟨0, rfl⟩

end Sz23_694_unofficial_574
