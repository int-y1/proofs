import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #133: [11/105, 2/3, 45/22, 49/2, 66/7]

Vector representation:
```
 0 -1 -1 -1  1
 1 -1  0  0  0
-1  2  1  0 -1
-1  0  0  2  0
 1  1  0 -1  1
```

This Fractran program doesn't halt.

The orbit visits canonical states `(a, 0, c, 0, 0)`, and the "size" register `c`
evolves by the deterministic, strictly increasing recurrence `c ↦ ⌊3c/2⌋ + 1`
(i.e. `c ↦ 3c/2 + 1` when `c` is even and `c ↦ (3c+1)/2` when `c` is odd), while
the leading register stays at `a = c + 1` or `a = c + 2`. Widening the canonical
family to `(c + 1 + s, 0, c, 0, 0)` with a small slack `s ≥ 0` makes each macro
step a clean, total canonical→canonical transition, so the machine never halts.

Author: Claude (Opus 4.8)
Tokens used: 132378
-/

namespace Sz23_694_unofficial_133

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d+1, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+1, b, c, d, e⟩
  | ⟨a+1, b, c, d, e+1⟩ => some ⟨a, b+2, c+1, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+2, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a+1, b+1, c, d, e+1⟩
  | _ => none

/-- Phase 1: drain register `a` into `d` (each unit of `a` adds 2 to `d`). -/
theorem phase1 : ∀ a c d, (⟨a, 0, c, d, 0⟩ : Q) [fm]⊢* ⟨0, 0, c, d + 2*a, 0⟩ := by
  intro a
  induction' a with a ih <;> intro c d
  · finish
  · step fm
    apply stepStar_trans (ih c (d+2))
    rw [show d + 2*(a+1) = (d+2) + 2*a from by ring]
    finish

/-- One round of the `c`-drain: consumes 2 from `c`, 4 from `d`, adds 3 to `e`. -/
theorem round2 : ∀ c d e, (⟨0, 0, c+2, d+4, e⟩ : Q) [fm]⊢* ⟨0, 0, c, d, e+3⟩ := by
  intro c d e
  execute fm 5

/-- Phase 2 (even `c`): drain an even `c` fully to 0. -/
theorem phase2 : ∀ n d e, (⟨0, 0, 2*n, d + 4*n, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, d, e + 3*n⟩ := by
  intro n
  induction' n with n ih <;> intro d e
  · finish
  · rw [show 2*(n+1) = 2*n + 2 from by ring, show d + 4*(n+1) = (d + 4*n) + 4 from by ring,
      show e + 3*(n+1) = (e+3) + 3*n from by ring]
    exact stepStar_trans (round2 (2*n) (d + 4*n) e) (ih d (e+3))

/-- Phase 2 (odd `c`): drain an odd `c` down to 1. -/
theorem phase2odd : ∀ n d e, (⟨0, 0, 2*n+1, d + 4*n, e⟩ : Q) [fm]⊢* ⟨0, 0, 1, d, e + 3*n⟩ := by
  intro n
  induction' n with n ih <;> intro d e
  · finish
  · rw [show 2*(n+1)+1 = (2*n+1) + 2 from by ring, show d + 4*(n+1) = (d + 4*n) + 4 from by ring,
      show e + 3*(n+1) = (e+3) + 3*n from by ring]
    exact stepStar_trans (round2 (2*n+1) (d + 4*n) e) (ih d (e+3))

/-- Phase 3 entry (even branch): open the `d`-drain from `(0,0,0,d+1,e)`. -/
theorem phase3entry : ∀ d e, (⟨0, 0, 0, d+1, e⟩ : Q) [fm]⊢* ⟨2, 0, 0, d, e+1⟩ := by
  intro d e
  execute fm 2

/-- Drain register `d` to 0 while preserving `a` and `e`. -/
theorem drain3 : ∀ d a e, (⟨a+1, 0, 0, d, e+1⟩ : Q) [fm]⊢* ⟨a+1, 0, 0, 0, e+1⟩ := by
  intro d
  induction' d with d ih <;> intro a e
  · finish
  · step fm; step fm; step fm
    exact ih a e

/-- Odd-`c` tail: from `(0,0,1,d+3,e)` reach `(1,0,0,d,e+2)`. -/
theorem oddtail : ∀ d e, (⟨0, 0, 1, d+3, e⟩ : Q) [fm]⊢* ⟨1, 0, 0, d, e+2⟩ := by
  intro d e
  execute fm 5

/-- Phase 4: grow `a` and `c` by consuming `e` (each unit of `e` adds 1 to both). -/
theorem phase4 : ∀ e a c, (⟨a+1, 0, c, 0, e⟩ : Q) [fm]⊢* ⟨a+1+e, 0, c+e, 0, 0⟩ := by
  intro e
  induction' e with e ih <;> intro a c
  · finish
  · step fm; step fm; step fm
    rw [show a+1+(e+1) = (a+1+1) + e from by ring, show c+(e+1) = (c+1) + e from by ring]
    exact ih (a+1) (c+1)

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨3, 0, 1, 0, 0⟩) (by execute fm 9)
  apply progress_nonhalt (fun q => ∃ c s, 1 ≤ c ∧ q = (⟨c+1+s, 0, c, 0, 0⟩ : Q))
  · rintro q ⟨c, s, hc, rfl⟩
    obtain ⟨m, hm | hm⟩ : ∃ m, c = 2*m ∨ c = 2*m + 1 := ⟨c/2, by omega⟩
    · subst hm
      have cyc : (⟨2*m+1+s, 0, 2*m, 0, 0⟩ : Q) [fm]⊢* ⟨3*m+3, 0, 3*m+1, 0, 0⟩ := by
        refine stepStar_trans (phase1 (2*m+1+s) (2*m) 0) ?_
        rw [show (0:ℕ) + 2*(2*m+1+s) = (2+2*s) + 4*m from by ring]
        refine stepStar_trans (phase2 m (2+2*s) 0) ?_
        rw [show (2:ℕ)+2*s = (1+2*s) + 1 from by ring, show (0:ℕ) + 3*m = 3*m from by ring]
        refine stepStar_trans (phase3entry (1+2*s) (3*m)) ?_
        refine stepStar_trans (drain3 (1+2*s) 1 (3*m)) ?_
        have h4 := phase4 (3*m+1) 1 0
        rwa [show (1:ℕ)+1+(3*m+1) = 3*m+3 from by ring,
          show (0:ℕ)+(3*m+1) = 3*m+1 from by ring] at h4
      exact ⟨⟨3*m+3, 0, 3*m+1, 0, 0⟩, ⟨3*m+1, 1, by omega, rfl⟩,
        stepStar_stepPlus cyc (by intro h; simp only [Prod.mk.injEq] at h; omega)⟩
    · subst hm
      have cyc : (⟨2*m+2+s, 0, 2*m+1, 0, 0⟩ : Q) [fm]⊢* ⟨3*m+3, 0, 3*m+2, 0, 0⟩ := by
        refine stepStar_trans (phase1 (2*m+2+s) (2*m+1) 0) ?_
        rw [show (0:ℕ) + 2*(2*m+2+s) = (4+2*s) + 4*m from by ring]
        refine stepStar_trans (phase2odd m (4+2*s) 0) ?_
        rw [show (4:ℕ)+2*s = (1+2*s) + 3 from by ring, show (0:ℕ) + 3*m = 3*m from by ring]
        refine stepStar_trans (oddtail (1+2*s) (3*m)) ?_
        refine stepStar_trans (drain3 (1+2*s) 0 (3*m+1)) ?_
        have h4 := phase4 (3*m+2) 0 0
        rwa [show (0:ℕ)+1+(3*m+2) = 3*m+3 from by ring,
          show (0:ℕ)+(3*m+2) = 3*m+2 from by ring] at h4
      exact ⟨⟨3*m+3, 0, 3*m+2, 0, 0⟩, ⟨3*m+2, 0, by omega, rfl⟩,
        stepStar_stepPlus cyc (by intro h; simp only [Prod.mk.injEq] at h; omega)⟩
  · exact ⟨1, 1, by omega, rfl⟩

end Sz23_694_unofficial_133
