import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #292: [35/6, 55/2, 8/77, 9/25, 7/5]

Vector representation:
```
-1 -1  1  1  0
-1  0  1  0  1
 3  0  0 -1 -1
 0  2 -2  0  0
 0  0 -1  1  0
```

This Fractran program doesn't halt.

The orbit funnels into the canonical family `(0,0,3^N,0,e_N)`, where `c` triples every
super-cycle: from `(0,0,2m+1,0,m+n+1)` the machine reaches `(0,0,6m+3,0,3m+n+3)`. Each
super-cycle unpacks the odd register `c` into `b` via R4, ships one unit into `d`/`a`
via R5/R3, drains `b` through interleaved `R1,R1,R1,R3` super-rounds (with a short
`mod 3` tail), then drains `d` through `R3,R2,R2,R2` super-rounds, landing on the next
canonical state with `c` tripled. Tracking `(m,n)` with `C (m,n) = (0,0,2m+1,0,m+n+1)`
and macro `(m,n) ↦ (3m+1,n+1)` gives a total canonical→canonical step, so it never halts.

Author: Claude Opus 4.8
Tokens used: 137076
-/

namespace Sz23_694_unofficial_292

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c+1, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+1, d, e+1⟩
  | ⟨a, b, c, d+1, e+1⟩ => some ⟨a+3, b, c, d, e⟩
  | ⟨a, b, c+2, d, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | _ => none

/-- One R4 step: `(0,b,c+2,0,e) ⊢* (0,b+2,c,0,e)`. -/
theorem roundA : ∀ b c e, (⟨0, b, c + 2, 0, e⟩ : Q) [fm]⊢* ⟨0, b + 2, c, 0, e⟩ := by
  intro b c e
  step fm
  finish

/-- Phase A: drain the odd register `c = 2k+1` into `b` via R4. -/
theorem iterA : ∀ k b e, (⟨0, b, 2 * k + 1, 0, e⟩ : Q) [fm]⊢* ⟨0, b + 2 * k, 1, 0, e⟩ := by
  intro k
  induction' k with k ih <;> intro b e
  · finish
  · have hround : (⟨0, b, 2 * (k + 1) + 1, 0, e⟩ : Q) [fm]⊢* ⟨0, b + 2, 2 * k + 1, 0, e⟩ := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 from by ring]
      exact roundA b (2 * k + 1) e
    refine stepStar_trans hround ?_
    have h := ih (b + 2) e
    rw [show b + 2 * (k + 1) = (b + 2) + 2 * k from by ring]
    exact h

/-- One `R1,R1,R1,R3` super-round of the `b`-drain: reduces `b` by 3, `e` by 1,
    grows `c` by 3 and `d` by 2. -/
theorem roundB : ∀ b c d e, (⟨3, b + 3, c, d, e + 1⟩ : Q) [fm]⊢* ⟨3, b, c + 3, d + 2, e⟩ := by
  intro b c d e
  step fm
  step fm
  step fm
  step fm
  finish

/-- Phase B: iterate the `b`-drain super-round `k` times. -/
theorem iterB : ∀ k b c d e,
    (⟨3, b + 3 * k, c, d, e + k⟩ : Q) [fm]⊢* ⟨3, b, c + 3 * k, d + 2 * k, e⟩ := by
  intro k
  induction' k with k ih <;> intro b c d e
  · finish
  · have hround : (⟨3, b + 3 * (k + 1), c, d, e + (k + 1)⟩ : Q) [fm]⊢*
        ⟨3, b + 3 * k, c + 3, d + 2, e + k⟩ := by
      rw [show b + 3 * (k + 1) = (b + 3 * k) + 3 from by ring,
        show e + (k + 1) = (e + k) + 1 from by ring]
      exact roundB (b + 3 * k) c d (e + k)
    refine stepStar_trans hround ?_
    have h := ih b (c + 3) (d + 2) e
    rw [show c + 3 * (k + 1) = (c + 3) + 3 * k from by ring,
      show d + 2 * (k + 1) = (d + 2) + 2 * k from by ring]
    exact h

/-- One `R3,R2,R2,R2` super-round of the `d`-drain: reduces `d` by 1, grows `c` by 3
    and `e` by 2. -/
theorem roundC : ∀ c d e, (⟨0, 0, c, d + 1, e + 1⟩ : Q) [fm]⊢* ⟨0, 0, c + 3, d, e + 3⟩ := by
  intro c d e
  step fm
  step fm
  step fm
  step fm
  finish

/-- Phase C: iterate the `d`-drain super-round `k` times. -/
theorem iterC : ∀ k c d e,
    (⟨0, 0, c, d + k, e + 1⟩ : Q) [fm]⊢* ⟨0, 0, c + 3 * k, d, e + 1 + 2 * k⟩ := by
  intro k
  induction' k with k ih <;> intro c d e
  · finish
  · have hround : (⟨0, 0, c, d + (k + 1), e + 1⟩ : Q) [fm]⊢* ⟨0, 0, c + 3, d + k, e + 3⟩ := by
      rw [show d + (k + 1) = (d + k) + 1 from by ring]
      exact roundC c (d + k) e
    refine stepStar_trans hround ?_
    have h := ih (c + 3) d (e + 2)
    rw [show c + 3 * (k + 1) = (c + 3) + 3 * k from by ring,
      show e + 1 + 2 * (k + 1) = (e + 2) + 1 + 2 * k from by ring]
    exact h

/-- The canonical macro: `(0,0,2m+1,0,m+n+1) ⊢⁺ (0,0,6m+3,0,3m+n+3)`. -/
theorem macroStep : ∀ m n,
    (⟨0, 0, 2 * m + 1, 0, m + n + 1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 6 * m + 3, 0, 3 * m + n + 3⟩ := by
  intro m n
  have hphase1 : (⟨0, 0, 2 * m + 1, 0, m + n + 1⟩ : Q) [fm]⊢* ⟨3, 2 * m, 0, 0, m + n⟩ := by
    have hA := iterA m 0 (m + n + 1)
    rw [Nat.zero_add] at hA
    refine stepStar_trans hA ?_
    step fm
    step fm
    finish
  apply stepStar_stepPlus_stepPlus hphase1
  have h3 : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases h3 with h | h | h
  · -- m = 3t, b drains to remainder 0
    obtain ⟨t, rfl⟩ : ∃ t, m = 3 * t := ⟨m / 3, by omega⟩
    rw [show 2 * (3 * t) = 6 * t from by ring, show 6 * (3 * t) + 3 = 18 * t + 3 from by ring,
      show 3 * (3 * t) + n + 3 = 9 * t + n + 3 from by ring]
    have hB : (⟨3, 6 * t, 0, 0, 3 * t + n⟩ : Q) [fm]⊢* ⟨3, 0, 6 * t, 4 * t, t + n⟩ := by
      have h := iterB (2 * t) 0 0 0 (t + n)
      simp only [Nat.zero_add] at h
      rw [show 3 * (2 * t) = 6 * t from by ring, show 2 * (2 * t) = 4 * t from by ring,
        show (t + n) + 2 * t = 3 * t + n from by ring] at h
      exact h
    have hRem : (⟨3, 0, 6 * t, 4 * t, t + n⟩ : Q) [fm]⊢⁺ ⟨0, 0, 6 * t + 3, 4 * t, t + n + 3⟩ := by
      step fm
      step fm
      step fm
      finish
    have hC : (⟨0, 0, 6 * t + 3, 4 * t, t + n + 3⟩ : Q) [fm]⊢* ⟨0, 0, 18 * t + 3, 0, 9 * t + n + 3⟩ := by
      have h := iterC (4 * t) (6 * t + 3) 0 (t + n + 2)
      simp only [Nat.zero_add] at h
      rw [show (t + n + 2) + 1 + 2 * (4 * t) = 9 * t + n + 3 from by ring,
        show (6 * t + 3) + 3 * (4 * t) = 18 * t + 3 from by ring,
        show (t + n + 2) + 1 = t + n + 3 from by ring] at h
      exact h
    exact stepStar_stepPlus_stepPlus hB (stepPlus_stepStar_stepPlus hRem hC)
  · -- m = 3t+1, b drains to remainder 2
    obtain ⟨t, rfl⟩ : ∃ t, m = 3 * t + 1 := ⟨m / 3, by omega⟩
    rw [show 2 * (3 * t + 1) = 6 * t + 2 from by ring,
      show 6 * (3 * t + 1) + 3 = 18 * t + 9 from by ring,
      show 3 * (3 * t + 1) + n + 3 = 9 * t + n + 6 from by ring]
    have hB : (⟨3, 6 * t + 2, 0, 0, 3 * t + 1 + n⟩ : Q) [fm]⊢* ⟨3, 2, 6 * t, 4 * t, t + 1 + n⟩ := by
      have h := iterB (2 * t) 2 0 0 (t + 1 + n)
      simp only [Nat.zero_add] at h
      rw [show 2 + 3 * (2 * t) = 6 * t + 2 from by ring, show 3 * (2 * t) = 6 * t from by ring,
        show 2 * (2 * t) = 4 * t from by ring,
        show (t + 1 + n) + 2 * t = 3 * t + 1 + n from by ring] at h
      exact h
    have hRem : (⟨3, 2, 6 * t, 4 * t, t + 1 + n⟩ : Q) [fm]⊢⁺
        ⟨0, 0, 6 * t + 3, 4 * t + 2, t + 1 + n + 1⟩ := by
      step fm
      step fm
      step fm
      finish
    have hC : (⟨0, 0, 6 * t + 3, 4 * t + 2, t + 1 + n + 1⟩ : Q) [fm]⊢*
        ⟨0, 0, 18 * t + 9, 0, 9 * t + n + 6⟩ := by
      have h := iterC (4 * t + 2) (6 * t + 3) 0 (t + 1 + n)
      simp only [Nat.zero_add] at h
      rw [show (t + 1 + n) + 1 + 2 * (4 * t + 2) = 9 * t + n + 6 from by ring,
        show (6 * t + 3) + 3 * (4 * t + 2) = 18 * t + 9 from by ring] at h
      exact h
    exact stepStar_stepPlus_stepPlus hB (stepPlus_stepStar_stepPlus hRem hC)
  · -- m = 3t+2, b drains to remainder 1
    obtain ⟨t, rfl⟩ : ∃ t, m = 3 * t + 2 := ⟨m / 3, by omega⟩
    rw [show 2 * (3 * t + 2) = 6 * t + 4 from by ring,
      show 6 * (3 * t + 2) + 3 = 18 * t + 15 from by ring,
      show 3 * (3 * t + 2) + n + 3 = 9 * t + n + 9 from by ring]
    have hB : (⟨3, 6 * t + 4, 0, 0, 3 * t + 2 + n⟩ : Q) [fm]⊢*
        ⟨3, 1, 6 * t + 3, 4 * t + 2, t + 1 + n⟩ := by
      have h := iterB (2 * t + 1) 1 0 0 (t + 1 + n)
      simp only [Nat.zero_add] at h
      rw [show 1 + 3 * (2 * t + 1) = 6 * t + 4 from by ring,
        show 3 * (2 * t + 1) = 6 * t + 3 from by ring,
        show 2 * (2 * t + 1) = 4 * t + 2 from by ring,
        show (t + 1 + n) + (2 * t + 1) = 3 * t + 2 + n from by ring] at h
      exact h
    have hRem : (⟨3, 1, 6 * t + 3, 4 * t + 2, t + 1 + n⟩ : Q) [fm]⊢⁺
        ⟨0, 0, 6 * t + 6, 4 * t + 3, t + 1 + n + 1 + 1⟩ := by
      step fm
      step fm
      step fm
      finish
    have hC : (⟨0, 0, 6 * t + 6, 4 * t + 3, t + 1 + n + 1 + 1⟩ : Q) [fm]⊢*
        ⟨0, 0, 18 * t + 15, 0, 9 * t + n + 9⟩ := by
      have h := iterC (4 * t + 3) (6 * t + 6) 0 (t + 1 + n + 1)
      simp only [Nat.zero_add] at h
      rw [show (t + 1 + n + 1) + 1 + 2 * (4 * t + 3) = 9 * t + n + 9 from by ring,
        show (6 * t + 6) + 3 * (4 * t + 3) = 18 * t + 15 from by ring] at h
      exact h
    exact stepStar_stepPlus_stepPlus hB (stepPlus_stepStar_stepPlus hRem hC)

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨0, 0, 1, 0, 1⟩) (by execute fm 1)
  apply progress_nonhalt_simple (fm := fm) (A := ℕ × ℕ)
    (fun x => (⟨0, 0, 2 * x.1 + 1, 0, x.1 + x.2 + 1⟩ : Q)) (0, 0)
  intro i
  obtain ⟨m, n⟩ := i
  refine ⟨(3 * m + 1, n + 1), ?_⟩
  show (⟨0, 0, 2 * m + 1, 0, m + n + 1⟩ : Q) [fm]⊢⁺
    ⟨0, 0, 2 * (3 * m + 1) + 1, 0, (3 * m + 1) + (n + 1) + 1⟩
  rw [show 2 * (3 * m + 1) + 1 = 6 * m + 3 from by ring,
    show (3 * m + 1) + (n + 1) + 1 = 3 * m + n + 3 from by ring]
  exact macroStep m n

end Sz23_694_unofficial_292
