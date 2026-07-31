import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #300: [36/35, 25/22, 49/2, 121/3, 5/7]

Vector representation:
```
 2  2 -1 -1  0
-1  0  2  0 -1
-1  0  0  2  0
 0 -1  0  0  2
 0  0  1 -1  0
```

This Fractran program doesn't halt.

The reachable orbit is organized around the canonical family `(a, b, 0, 0, 0)`.
Starting from `(1, 0, 0, 0, 0)` each canonical state evolves, via a fixed sequence of
phases (drain `a` into `d`, drain `b` into `e`, then two interleaved growth/drain loops),
into the next canonical state under the clean affine macro `(a, b) ↦ (a + 4b + 1, 8b + 2)`.
This macro is valid on the cone `⌊a/2⌋ ≤ b ≤ 2a - 2`, which the map preserves and which
the initial state `(1,0)` inhabits, so the orbit never leaves the family and never halts.
(Both registers grow ~8× per macro-step; the quantity `7a - 4b` decreases by exactly 1
each round but the state stays in the cone forever.)

Author: Claude (Opus 4.8)
Tokens used: 141626
-/

namespace Sz23_694_unofficial_300

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a+2, b+2, c, d, e⟩
  | ⟨a+1, b, c, d, e+1⟩ => some ⟨a, b, c+2, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+2, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d, e+2⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+1, d, e⟩
  | _ => none

/-- Phase 1: drain `a` into `d` via R3 (`a ↦ a-1, d ↦ d+2`). -/
theorem phase1 : ∀ k b d, (⟨k, b, 0, d, 0⟩ : Q) [fm]⊢* ⟨0, b, 0, d + 2*k, 0⟩ := by
  intro k; induction' k with k ih <;> intro b d
  · finish
  · step fm
    apply stepStar_trans (ih b (d+2))
    ring_nf; finish

/-- Phase 2: drain `b` into `e` via R4 (`b ↦ b-1, e ↦ e+2`). -/
theorem phase2 : ∀ k d e, (⟨0, k, 0, d, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, d, e + 2*k⟩ := by
  intro k; induction' k with k ih <;> intro d e
  · finish
  · step fm
    apply stepStar_trans (ih d (e+2))
    ring_nf; finish

/-- Phase 3+4: R5 then R1, seeding `(a,b) = (2,2)`. -/
theorem phase34 : ∀ d e, (⟨0, 0, 0, d+2, e⟩ : Q) [fm]⊢* ⟨2, 2, 0, d, e⟩ := by
  intro d e
  step fm
  step fm
  finish

/-- Phase 5: interleaved `R2,R1,R1` super-round, draining `d` while `e` decreases. -/
theorem phase5 : ∀ k a b f, (⟨a+1, b, 0, k+k, f+k⟩ : Q) [fm]⊢* ⟨a+1+3*k, b+4*k, 0, 0, f⟩ := by
  intro k; induction' k with k ih <;> intro a b f
  · finish
  · rw [show (k+1)+(k+1) = (k+k)+1+1 from by ring, show f+(k+1) = (f+k)+1 from by ring]
    step fm
    step fm
    step fm
    apply stepStar_trans (ih (a+3) (b+4) f)
    ring_nf; finish

/-- Phase 6: drain `e` via R2 (`a ↦ a-1, c ↦ c+2, e ↦ e-1`). -/
theorem phase6 : ∀ k g b c, (⟨g+k, b, c, 0, k⟩ : Q) [fm]⊢* ⟨g, b, c + (k+k), 0, 0⟩ := by
  intro k; induction' k with k ih <;> intro g b c
  · finish
  · rw [show g+(k+1) = (g+k)+1 from by ring]
    step fm
    apply stepStar_trans (ih g b (c+2))
    ring_nf; finish

/-- Phase 7: interleaved `R3,R1,R1` super-round, draining `c` into `(a,b)`. -/
theorem phase7 : ∀ k a b, (⟨a+1, b, k+k, 0, 0⟩ : Q) [fm]⊢* ⟨a+1+3*k, b+4*k, 0, 0, 0⟩ := by
  intro k; induction' k with k ih <;> intro a b
  · finish
  · rw [show (k+1)+(k+1) = (k+k)+1+1 from by ring]
    step fm
    step fm
    step fm
    apply stepStar_trans (ih (a+3) (b+4))
    ring_nf; finish

/-- The canonical macro-step: `(m+1, B, 0, 0, 0) ⊢* (m+4B+2, 8B+2, 0, 0, 0)`. -/
theorem cycleStar (m B : ℕ) (hlo : m ≤ 2*B) (hhi : B ≤ 2*m) :
    (⟨m+1, B, 0, 0, 0⟩ : Q) [fm]⊢* ⟨m + 4*B + 2, 8*B + 2, 0, 0, 0⟩ := by
  obtain ⟨f, hf⟩ : ∃ f, 2*B = m + f := ⟨2*B - m, by omega⟩
  obtain ⟨g, hg⟩ : ∃ g, 3*m + 2 = f + g := ⟨3*m + 2 - f, by omega⟩
  obtain ⟨a, ha⟩ : ∃ a, g = a + 1 := ⟨g - 1, by omega⟩
  have h1 : (⟨m+1, B, 0, 0, 0⟩ : Q) [fm]⊢* ⟨0, B, 0, 2*m+2, 0⟩ := by
    have := phase1 (m+1) B 0
    rw [show (0:ℕ) + 2*(m+1) = 2*m+2 from by ring] at this
    exact this
  have h2 : (⟨0, B, 0, 2*m+2, 0⟩ : Q) [fm]⊢* ⟨0, 0, 0, 2*m+2, 2*B⟩ := by
    have := phase2 B (2*m+2) 0
    rw [show (0:ℕ) + 2*B = 2*B from by ring] at this
    exact this
  have h3 : (⟨0, 0, 0, 2*m+2, 2*B⟩ : Q) [fm]⊢* ⟨2, 2, 0, 2*m, 2*B⟩ := phase34 (2*m) (2*B)
  have h4 : (⟨2, 2, 0, 2*m, 2*B⟩ : Q) [fm]⊢* ⟨2+3*m, 2+4*m, 0, 0, f⟩ := by
    have := phase5 m 1 2 f
    rw [show m+m = 2*m from by ring, show f+m = 2*B from by omega] at this
    exact this
  have h5 : (⟨2+3*m, 2+4*m, 0, 0, f⟩ : Q) [fm]⊢* ⟨g, 2+4*m, 2*f, 0, 0⟩ := by
    have := phase6 f g (2+4*m) 0
    rw [show g+f = 2+3*m from by omega, show (0:ℕ) + (f+f) = 2*f from by ring] at this
    exact this
  have h6 : (⟨g, 2+4*m, 2*f, 0, 0⟩ : Q) [fm]⊢* ⟨m + 4*B + 2, 8*B + 2, 0, 0, 0⟩ := by
    rw [ha]
    have := phase7 f a (2+4*m)
    rw [show f+f = 2*f from by ring, show a+1+3*f = m + 4*B + 2 from by omega,
        show (2+4*m)+4*f = 8*B + 2 from by omega] at this
    exact this
  exact stepStar_trans h1 (stepStar_trans h2 (stepStar_trans h3
    (stepStar_trans h4 (stepStar_trans h5 h6))))

/-- The macro-step as a nonzero-length transition. -/
theorem cycle (m B : ℕ) (hlo : m ≤ 2*B) (hhi : B ≤ 2*m) :
    (⟨m+1, B, 0, 0, 0⟩ : Q) [fm]⊢⁺ ⟨m + 4*B + 2, 8*B + 2, 0, 0, 0⟩ := by
  apply stepStar_stepPlus (cycleStar m B hlo hhi)
  intro h
  simp only [Prod.mk.injEq] at h
  omega

theorem nonhalt : ¬halts fm c₀ := by
  apply progress_nonhalt (fun q => ∃ m B, q = (⟨m+1, B, 0, 0, 0⟩ : Q) ∧ m ≤ 2*B ∧ B ≤ 2*m)
  · rintro c ⟨m, B, rfl, hlo, hhi⟩
    exact ⟨⟨m + 4*B + 2, 8*B + 2, 0, 0, 0⟩,
      ⟨m + 4*B + 1, 8*B + 2, rfl, by omega, by omega⟩, cycle m B hlo hhi⟩
  · exact ⟨0, 0, rfl, by omega, by omega⟩

end Sz23_694_unofficial_300
