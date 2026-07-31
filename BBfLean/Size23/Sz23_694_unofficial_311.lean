import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #311: [4/15, 1/14, 9/2, 539/3, 20/77]

Vector representation:
```
 2 -1 -1  0  0
-1  0  0 -1  0
-1  2  0  0  0
 0 -1  0  2  1
 2  0  1 -1 -1
```

This Fractran program doesn't halt.

The reachable orbit is the canonical family `(a, 0, 0, 0, e)` with `a ≡ 2 (mod 3)`
(the bootstrap sends `(1,0,0,0,0)` to `(5,0,0,0,0)`, and `a ≡ 0` — the only halting
class — is never reached). Each canonical step maps `a ↦ 4a + 6` and `e ↦ e + 2a`,
which keeps `a ≡ 2 (mod 3)` forever, so the machine runs forever. The macro decomposes
into two internal passes; each pass pushes `a` into `b` via rule R3 (`a ↦ 2a` copies),
converts `b` into `d` via R4, drains `d` in units of three via `R5,R2,R2` while filling
`c`, and finally converts `c` back into `a` via `R3,R1,R1` rounds. Because the drained
lengths leave remainders 2 then 1 (mod 3), two passes are needed to return to a clean
canonical state, giving the overall `×4 + 6` growth.

Author: Claude (Opus 4.8)
Tokens used: 101852
-/

namespace Sz23_694_unofficial_311

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d+1, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d+2, e+1⟩
  | ⟨a, b, c, d+1, e+1⟩ => some ⟨a+2, b, c+1, d, e⟩
  | _ => none

/-- Phase R3: with `c = d = 0`, rule R3 fires `a` times, moving `a` into `b`. -/
theorem phaseR3 : ∀ a b e, ((a, b, 0, 0, e) : Q) [fm]⊢* (0, b + 2 * a, 0, 0, e) := by
  intro a; induction' a with a h <;> intro b e
  · exists 0
  step fm
  apply stepStar_trans (h (b + 2) e)
  ring_nf; finish

/-- Phase R4: with `a = c = 0`, rule R4 fires `b` times, moving `b` into `d` and `e`. -/
theorem phaseR4 : ∀ b d e, ((0, b, 0, d, e) : Q) [fm]⊢* (0, 0, 0, d + 2 * b, e + b) := by
  intro b; induction' b with b h <;> intro d e
  · exists 0
  step fm
  apply stepStar_trans (h (d + 2) (e + 1))
  ring_nf; finish

/-- Drain: `k` rounds of `R5,R2,R2` reduce `d` by `3` each, filling `c` and draining `e`. -/
theorem drain : ∀ k c d e, ((0, 0, c, d + 3 * k, e + k) : Q) [fm]⊢* (0, 0, c + k, d, e) := by
  intro k; induction' k with k h <;> intro c d e
  · exists 0
  rw [show d + 3 * (k + 1) = (d + 3 * k + 2) + 1 from by ring,
      show e + (k + 1) = (e + k) + 1 from by ring]
  step fm; step fm; step fm
  apply stepStar_trans (h (c + 1) d e)
  ring_nf; finish

/-- Convert: `k` rounds of `R3,R1,R1` add `3` to `a` while removing `2` from `c`. -/
theorem convertPhase :
    ∀ k A C F, ((A + 1, 0, C + 2 * k, 0, F) : Q) [fm]⊢* (A + 1 + 3 * k, 0, C, 0, F) := by
  intro k; induction' k with k h <;> intro A C F
  · exists 0
  rw [show C + 2 * (k + 1) = (C + 2 * k + 1) + 1 from by ring]
  step fm; step fm; step fm
  apply stepStar_trans (h (A + 3) C F)
  ring_nf; finish

/-- Canonical macro step: `(3m+2,0,0,0,e) ⊢⁺ (12m+14,0,0,0,e+6m+4)`. -/
theorem macroStep (m e : ℕ) :
    ((3 * m + 2, 0, 0, 0, e) : Q) [fm]⊢⁺ (12 * m + 14, 0, 0, 0, e + 6 * m + 4) := by
  -- Pass 1
  have p1a : ((3 * m + 2, 0, 0, 0, e) : Q) [fm]⊢* (0, 6 * m + 4, 0, 0, e) := by
    have h := phaseR3 (3 * m + 2) 0 e
    rw [show (0 : ℕ) + 2 * (3 * m + 2) = 6 * m + 4 from by ring] at h; exact h
  have p1b : ((0, 6 * m + 4, 0, 0, e) : Q) [fm]⊢* (0, 0, 0, 12 * m + 8, e + 6 * m + 4) := by
    have h := phaseR4 (6 * m + 4) 0 e
    rw [show (0 : ℕ) + 2 * (6 * m + 4) = 12 * m + 8 from by ring,
        show e + (6 * m + 4) = e + 6 * m + 4 from by ring] at h; exact h
  have p1c : ((0, 0, 0, 12 * m + 8, e + 6 * m + 4) : Q) [fm]⊢* (0, 0, 4 * m + 2, 2, e + 2 * m + 2) := by
    have h := drain (4 * m + 2) 0 2 (e + 2 * m + 2)
    rw [show (2 : ℕ) + 3 * (4 * m + 2) = 12 * m + 8 from by ring,
        show (e + 2 * m + 2) + (4 * m + 2) = e + 6 * m + 4 from by ring,
        show (0 : ℕ) + (4 * m + 2) = 4 * m + 2 from by ring] at h; exact h
  have p1d : ((0, 0, 4 * m + 2, 2, e + 2 * m + 2) : Q) [fm]⊢⁺ (4, 0, 4 * m + 1, 0, e + 2 * m + 1) := by
    step fm; step fm; step fm; step fm; step fm; finish
  have p1e : ((4, 0, 4 * m + 1, 0, e + 2 * m + 1) : Q) [fm]⊢* (6 * m + 4, 0, 1, 0, e + 2 * m + 1) := by
    have h := convertPhase (2 * m) 3 1 (e + 2 * m + 1)
    rw [show (1 : ℕ) + 2 * (2 * m) = 4 * m + 1 from by ring,
        show 3 + 1 + 3 * (2 * m) = 6 * m + 4 from by ring] at h
    exact h
  have p1f : ((6 * m + 4, 0, 1, 0, e + 2 * m + 1) : Q) [fm]⊢* (6 * m + 5, 1, 0, 0, e + 2 * m + 1) := by
    step fm; step fm; finish
  have s3s6 : ((0, 0, 4 * m + 2, 2, e + 2 * m + 2) : Q) [fm]⊢⁺ (6 * m + 5, 1, 0, 0, e + 2 * m + 1) :=
    stepPlus_stepStar_stepPlus (stepPlus_stepStar_stepPlus p1d p1e) p1f
  have pass1 : ((3 * m + 2, 0, 0, 0, e) : Q) [fm]⊢⁺ (6 * m + 5, 1, 0, 0, e + 2 * m + 1) :=
    stepStar_stepPlus_stepPlus (stepStar_trans (stepStar_trans p1a p1b) p1c) s3s6
  -- Pass 2
  have p2a : ((6 * m + 5, 1, 0, 0, e + 2 * m + 1) : Q) [fm]⊢* (0, 12 * m + 11, 0, 0, e + 2 * m + 1) := by
    have h := phaseR3 (6 * m + 5) 1 (e + 2 * m + 1)
    rw [show (1 : ℕ) + 2 * (6 * m + 5) = 12 * m + 11 from by ring] at h; exact h
  have p2b : ((0, 12 * m + 11, 0, 0, e + 2 * m + 1) : Q) [fm]⊢* (0, 0, 0, 24 * m + 22, e + 14 * m + 12) := by
    have h := phaseR4 (12 * m + 11) 0 (e + 2 * m + 1)
    rw [show (0 : ℕ) + 2 * (12 * m + 11) = 24 * m + 22 from by ring,
        show (e + 2 * m + 1) + (12 * m + 11) = e + 14 * m + 12 from by ring] at h; exact h
  have p2c : ((0, 0, 0, 24 * m + 22, e + 14 * m + 12) : Q) [fm]⊢* (0, 0, 8 * m + 7, 1, e + 6 * m + 5) := by
    have h := drain (8 * m + 7) 0 1 (e + 6 * m + 5)
    rw [show (1 : ℕ) + 3 * (8 * m + 7) = 24 * m + 22 from by ring,
        show (e + 6 * m + 5) + (8 * m + 7) = e + 14 * m + 12 from by ring,
        show (0 : ℕ) + (8 * m + 7) = 8 * m + 7 from by ring] at h; exact h
  have p2d : ((0, 0, 8 * m + 7, 1, e + 6 * m + 5) : Q) [fm]⊢* (5, 0, 8 * m + 6, 0, e + 6 * m + 4) := by
    step fm; step fm; step fm; step fm; finish
  have p2e : ((5, 0, 8 * m + 6, 0, e + 6 * m + 4) : Q) [fm]⊢* (12 * m + 14, 0, 0, 0, e + 6 * m + 4) := by
    have h := convertPhase (4 * m + 3) 4 0 (e + 6 * m + 4)
    rw [show (0 : ℕ) + 2 * (4 * m + 3) = 8 * m + 6 from by ring,
        show 4 + 1 + 3 * (4 * m + 3) = 12 * m + 14 from by ring] at h
    exact h
  have pass2 : ((6 * m + 5, 1, 0, 0, e + 2 * m + 1) : Q) [fm]⊢* (12 * m + 14, 0, 0, 0, e + 6 * m + 4) :=
    stepStar_trans (stepStar_trans (stepStar_trans (stepStar_trans p2a p2b) p2c) p2d) p2e
  exact stepPlus_stepStar_stepPlus pass1 pass2

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ((5, 0, 0, 0, 0) : Q)) (by execute fm 10)
  refine progress_nonhalt (fun q => ∃ m e, q = ((3 * m + 2, 0, 0, 0, e) : Q)) ?_ ⟨1, 0, rfl⟩
  intro c hP
  rcases hP with ⟨m, e, rfl⟩
  exact ⟨_, ⟨4 * m + 4, e + 6 * m + 4,
    by rw [show 3 * (4 * m + 4) + 2 = 12 * m + 14 from by ring]⟩, macroStep m e⟩

end Sz23_694_unofficial_311
