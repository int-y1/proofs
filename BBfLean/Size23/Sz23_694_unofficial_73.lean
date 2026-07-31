import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #73: [1/45, 4/35, 25/22, 63/2, 55/3]

Vector representation:
```
 0 -2 -1  0  0
 2  0 -1 -1  0
-1  0  2  0 -1
-1  2  0  1  0
 0 -1  1  0  1
```

This Fractran program doesn't halt.

Author: Claude Opus 4.8
Tokens used: 201784
-/

namespace Sz23_694_unofficial_73

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+2, c+1, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d, e+1⟩ => some ⟨a, b, c+2, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+2, c, d+1, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e+1⟩
  | _ => none

/-- Phase A: `b`-drain via `R5,R1` rounds, building `e`. -/
theorem phaseA : ∀ k d e, (⟨0, 3*k+2, 0, d, e⟩ : Q) [fm]⊢* ⟨0, 2, 0, d, e+k⟩ := by
  intro k; induction' k with k ih <;> intro d e
  · ring_nf; finish
  · rw [show 3*(k+1)+2 = (3*k+2)+3 from by ring, show e+(k+1) = (e+1)+k from by ring]
    step fm; step fm
    apply stepStar_trans (ih d (e+1))
    ring_nf; finish

/-- Phase B rounds: `R3,R2,R2` each move `(d,e)` down by `(2,1)` and `a` up by `3`. -/
theorem roundB : ∀ t A D E, (⟨A+1, 1, 0, D+2*t, E+t⟩ : Q) [fm]⊢* ⟨A+1+3*t, 1, 0, D, E⟩ := by
  intro t; induction' t with t ih <;> intro A D E
  · ring_nf; finish
  · rw [show D+2*(t+1) = (D+2*t)+2 from by ring, show E+(t+1) = (E+t)+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (A+3) D E)
    ring_nf; finish

/-- Draining the remaining `e` via `R3` once `d = 0`. -/
theorem drainR3 : ∀ m A C, (⟨A+m, 1, C, 0, m⟩ : Q) [fm]⊢* ⟨A, 1, C+2*m, 0, 0⟩ := by
  intro m; induction' m with m ih <;> intro A C
  · ring_nf; finish
  · rw [show A+(m+1) = (A+m)+1 from by ring]
    step fm
    apply stepStar_trans (ih A (C+2))
    ring_nf; finish

/-- Phase C rounds: `R4,R1,R2` each move `c` down by `2` and `a` up by `1`. -/
theorem roundC : ∀ t A C, (⟨A+1, 1, C+2*t, 0, 0⟩ : Q) [fm]⊢* ⟨A+1+t, 1, C, 0, 0⟩ := by
  intro t; induction' t with t ih <;> intro A C
  · ring_nf; finish
  · rw [show C+2*(t+1) = (C+2*t)+2 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (A+1) C)
    ring_nf; finish

/-- Phase D: pure `R4` drain of `a` into `b` and `d`. -/
theorem drainD : ∀ n b d, (⟨n, b, 0, d, 0⟩ : Q) [fm]⊢* ⟨0, b+2*n, 0, d+n, 0⟩ := by
  intro n; induction' n with n ih <;> intro b d
  · ring_nf; finish
  · step fm
    apply stepStar_trans (ih (b+2) (d+1))
    ring_nf; finish

/-- Macro on the canonical family with even `d = 2p = 2P+2`. -/
theorem evenMacro (P m : ℕ) (hm : m ≤ 3*P+2) :
    (⟨0, 3*P+3*m+2, 0, 2*P+2, 0⟩ : Q) [fm]⊢⁺ ⟨0, 6*P+5, 0, 3*P+3, 0⟩ := by
  obtain ⟨r, hr⟩ : ∃ r, 3*P+2 = m + r := ⟨3*P+2-m, by omega⟩
  have hA := phaseA (P+m) (2*P+2) 0
  rw [show 3*(P+m)+2 = 3*P+3*m+2 from by ring, show 0+(P+m) = P+m from by ring] at hA
  apply stepStar_stepPlus_stepPlus (c₂ := ⟨0, 2, 0, 2*P+2, P+m⟩) hA
  apply step_stepStar_stepPlus (c₂ := ⟨0, 1, 1, 2*P+2, P+m+1⟩)
  · simp [fm]
  -- R2 opening
  step fm
  -- Phase B rounds
  apply stepStar_trans (c₂ := ⟨3*P+2, 1, 0, 1, m+1⟩)
  · have h := roundB P 1 1 (m+1)
    rw [show 1+2*P = 2*P+1 from by ring, show (m+1)+P = P+m+1 from by ring,
        show 1+1+3*P = 3*P+2 from by ring] at h
    exact h
  -- Phase B tail: R3, R2
  step fm; step fm
  -- drain remaining e
  apply stepStar_trans (c₂ := ⟨r+1, 1, 1+2*m, 0, 0⟩)
  · have h := drainR3 m (r+1) 1
    rw [show (r+1)+m = 3*P+3 from by omega] at h
    exact h
  -- Phase C rounds
  apply stepStar_trans (c₂ := ⟨3*P+3, 1, 1, 0, 0⟩)
  · have h := roundC m r 1
    rw [show r+1+m = 3*P+3 from by omega] at h
    exact h
  -- R4, R1 finishing the c-drain
  step fm; step fm
  -- Phase D
  · have h := drainD (3*P+2) 1 1
    rw [show 1+2*(3*P+2) = 6*P+5 from by ring, show 1+(3*P+2) = 3*P+3 from by ring] at h
    exact h

/-- Macro on the canonical family with odd `d = 2p+1 = 2P+3`. -/
theorem oddMacro (P m : ℕ) (hm : m ≤ 3*P+4) :
    (⟨0, 3*P+3*m+2, 0, 2*P+3, 0⟩ : Q) [fm]⊢⁺ ⟨0, 6*P+11, 0, 3*P+5, 0⟩ := by
  obtain ⟨r, hr⟩ : ∃ r, 3*P+4 = m + r := ⟨3*P+4-m, by omega⟩
  have hA := phaseA (P+m) (2*P+3) 0
  rw [show 3*(P+m)+2 = 3*P+3*m+2 from by ring, show 0+(P+m) = P+m from by ring] at hA
  apply stepStar_stepPlus_stepPlus (c₂ := ⟨0, 2, 0, 2*P+3, P+m⟩) hA
  apply step_stepStar_stepPlus (c₂ := ⟨0, 1, 1, 2*P+3, P+m+1⟩)
  · simp [fm]
  -- R2 opening
  step fm
  -- Phase B rounds (d reaches 0)
  apply stepStar_trans (c₂ := ⟨3*P+5, 1, 0, 0, m⟩)
  · have h := roundB (P+1) 1 0 m
    rw [show 0+2*(P+1) = 2*P+2 from by ring, show m+(P+1) = P+m+1 from by ring,
        show 1+1+3*(P+1) = 3*P+5 from by ring] at h
    exact h
  -- drain remaining e
  apply stepStar_trans (c₂ := ⟨r+1, 1, 2*m, 0, 0⟩)
  · have h := drainR3 m (r+1) 0
    rw [show (r+1)+m = 3*P+5 from by omega, show 0+2*m = 2*m from by ring] at h
    exact h
  -- Phase C rounds (c even, drains fully)
  apply stepStar_trans (c₂ := ⟨3*P+5, 1, 0, 0, 0⟩)
  · have h := roundC m r 0
    rw [show 0+2*m = 2*m from by ring, show r+1+m = 3*P+5 from by omega] at h
    exact h
  -- Phase D
  · have h := drainD (3*P+5) 1 0
    rw [show 1+2*(3*P+5) = 6*P+11 from by ring, show 0+(3*P+5) = 3*P+5 from by ring] at h
    exact h

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨0, 5, 0, 2, 0⟩) (by unfold c₀; execute fm 9)
  apply progress_nonhalt (fun q =>
    (∃ p m, m ≤ 3*p+2 ∧ q = (⟨0, 3*p+3*m+2, 0, 2*p+2, 0⟩ : Q)) ∨
    (∃ p m, m ≤ 3*p+4 ∧ q = (⟨0, 3*p+3*m+2, 0, 2*p+3, 0⟩ : Q)))
  · rintro q (⟨p, m, hm, rfl⟩ | ⟨p, m, hm, rfl⟩)
    · refine ⟨⟨0, 6*p+5, 0, 3*p+3, 0⟩, ?_, evenMacro p m hm⟩
      rcases Nat.even_or_odd p with ⟨s, rfl⟩ | ⟨s, rfl⟩
      · exact Or.inr ⟨3*s, s+1, by omega,
          by simp only [Prod.mk.injEq, true_and, and_true]; omega⟩
      · exact Or.inl ⟨3*s+2, s+1, by omega,
          by simp only [Prod.mk.injEq, true_and, and_true]; omega⟩
    · refine ⟨⟨0, 6*p+11, 0, 3*p+5, 0⟩, ?_, oddMacro p m hm⟩
      rcases Nat.even_or_odd p with ⟨s, rfl⟩ | ⟨s, rfl⟩
      · exact Or.inr ⟨3*s+1, s+2, by omega,
          by simp only [Prod.mk.injEq, true_and, and_true]; omega⟩
      · exact Or.inl ⟨3*s+3, s+2, by omega,
          by simp only [Prod.mk.injEq, true_and, and_true]; omega⟩
  · exact Or.inl ⟨0, 1, by omega, rfl⟩

end Sz23_694_unofficial_73
