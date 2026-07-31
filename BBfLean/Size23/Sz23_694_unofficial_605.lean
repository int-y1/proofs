import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #605: [9/10, 196/33, 121/2, 25/7, 3/11]

Vector representation:
```
-1  2 -1  0  0
 2 -1  0  2 -1
-1  0  0  0  2
 0  0  2 -1  0
 0  1  0  0 -1
```

This Fractran program doesn't halt.

The reachable orbit is organized around the canonical family `(a, 0, 0, d, 0)`.
Starting from `(1, 0, 0, 0, 0)` each canonical state evolves, via a fixed sequence of
phases (drain `a` into `e`, drain `d` into `c`, seed with `R5,R2`, then an interleaved
`R1,R1,R2` loop draining `c`, an `R2` loop draining `e`, and finally an `R3,R2,R2` loop
draining `b`), into the next canonical state under the clean affine macro
`(a, d) ↦ (a + 4d + 1, 8d + 2)`. This macro is valid on the cone
`d + 2 ≤ 2a ≤ 4d + 2`, which the map preserves and which the initial state `(1,0)`
inhabits, so the orbit never leaves the family and never halts. (Register `d` grows
~8× per macro-step and `a` follows it; this machine is the priority-swapped cousin of
#300 — same affine macro under the register relabel `a,c,e,b,d`, but the swapped rule
priority forces an entirely different internal phase structure.)

Author: Claude (Opus 4.8)
Tokens used: 89726
-/

namespace Sz23_694_unofficial_605

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b, c+1, d, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b+1, c, d, e+1⟩ => some ⟨a+2, b, c, d+2, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d, e+2⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+2, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b+1, c, d, e⟩
  | _ => none

/-- Phase 1: drain `a` into `e` via R3 (`a ↦ a-1, e ↦ e+2`). -/
theorem phase1 : ∀ k d e, (⟨k, 0, 0, d, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, d, e + 2*k⟩ := by
  intro k; induction' k with k ih <;> intro d e
  · finish
  · step fm
    apply stepStar_trans (ih d (e+2))
    ring_nf; finish

/-- Phase 2: drain `d` into `c` via R4 (`d ↦ d-1, c ↦ c+2`). -/
theorem phase2 : ∀ k c e, (⟨0, 0, c, k, e⟩ : Q) [fm]⊢* ⟨0, 0, c + 2*k, 0, e⟩ := by
  intro k; induction' k with k ih <;> intro c e
  · finish
  · step fm
    apply stepStar_trans (ih (c+2) e)
    ring_nf; finish

/-- Phase 3: `R5` then `R2` seed the interleaved loop. -/
theorem phase3 : ∀ C E, (⟨0, 0, C, 0, E+2⟩ : Q) [fm]⊢* ⟨2, 0, C, 2, E⟩ := by
  intro C E
  step fm
  step fm
  finish

/-- Phase 4: interleaved `R1,R1,R2` super-round, draining `c` while `e` decreases. -/
theorem phase4 : ∀ k b d e, (⟨2, b, 2*k, d, e+k⟩ : Q) [fm]⊢* ⟨2, b+3*k, 0, d+2*k, e⟩ := by
  intro k; induction' k with k ih <;> intro b d e
  · finish
  · rw [show 2*(k+1) = 2*k+1+1 from by ring, show e+(k+1) = (e+k)+1 from by ring]
    step fm
    step fm
    step fm
    apply stepStar_trans (ih (b+3) (d+2) e)
    ring_nf; finish

/-- Phase 5: `R2` loop draining `e` (with `c = 0`). -/
theorem phase5 : ∀ k a b d, (⟨a, b+k, 0, d, k⟩ : Q) [fm]⊢* ⟨a+2*k, b, 0, d+2*k, 0⟩ := by
  intro k; induction' k with k ih <;> intro a b d
  · finish
  · rw [show b+(k+1) = (b+k)+1 from by ring]
    step fm
    apply stepStar_trans (ih (a+2) b (d+2))
    ring_nf; finish

/-- Phase 6: interleaved `R3,R2,R2` super-round, draining `b` into `(a,d)`. -/
theorem phase6 : ∀ k a d, (⟨a+1, 2*k, 0, d, 0⟩ : Q) [fm]⊢* ⟨a+1+3*k, 0, 0, d+4*k, 0⟩ := by
  intro k; induction' k with k ih <;> intro a d
  · finish
  · rw [show 2*(k+1) = 2*k+1+1 from by ring]
    step fm
    step fm
    step fm
    apply stepStar_trans (ih (a+3) (d+4))
    ring_nf; finish

/-- The canonical macro-step: `(A, 0, 0, D, 0) ⊢* (A+4D+1, 0, 0, 8D+2, 0)`. -/
theorem cycleStar (A D : ℕ) (hlo : D + 2 ≤ 2*A) (hhi : A ≤ 2*D + 1) :
    (⟨A, 0, 0, D, 0⟩ : Q) [fm]⊢* ⟨A + 4*D + 1, 0, 0, 8*D + 2, 0⟩ := by
  obtain ⟨g, hg⟩ : ∃ g, 2*A = g + D + 2 := ⟨2*A - D - 2, by omega⟩
  obtain ⟨p, hp⟩ : ∃ p, 3*D = 2*p + g := ⟨2*D + 1 - A, by omega⟩
  have h1 : (⟨A, 0, 0, D, 0⟩ : Q) [fm]⊢* ⟨0, 0, 0, D, g+D+2⟩ := by
    have := phase1 A D 0
    rw [show (0:ℕ) + 2*A = g+D+2 from by omega] at this
    exact this
  have h2 : (⟨0, 0, 0, D, g+D+2⟩ : Q) [fm]⊢* ⟨0, 0, 2*D, 0, g+D+2⟩ := by
    have := phase2 D 0 (g+D+2)
    rw [show (0:ℕ) + 2*D = 2*D from by ring] at this
    exact this
  have h3 : (⟨0, 0, 2*D, 0, g+D+2⟩ : Q) [fm]⊢* ⟨2, 0, 2*D, 2, g+D⟩ := by
    have := phase3 (2*D) (g+D)
    rw [show (g+D)+2 = g+D+2 from by ring] at this
    exact this
  have h4 : (⟨2, 0, 2*D, 2, g+D⟩ : Q) [fm]⊢* ⟨2, 3*D, 0, 2+2*D, g⟩ := by
    have := phase4 D 0 2 g
    rw [show (0:ℕ)+3*D = 3*D from by ring] at this
    exact this
  have h5 : (⟨2, 3*D, 0, 2+2*D, g⟩ : Q) [fm]⊢* ⟨2+2*g, 2*p, 0, (2+2*D)+2*g, 0⟩ := by
    have := phase5 g 2 (2*p) (2+2*D)
    rw [show (2*p)+g = 3*D from by omega] at this
    exact this
  have h6 : (⟨2+2*g, 2*p, 0, (2+2*D)+2*g, 0⟩ : Q) [fm]⊢*
      ⟨A + 4*D + 1, 0, 0, 8*D + 2, 0⟩ := by
    have := phase6 p (2*g+1) ((2+2*D)+2*g)
    rw [show (2*g+1)+1+3*p = A + 4*D + 1 from by omega,
        show ((2+2*D)+2*g)+4*p = 8*D + 2 from by omega,
        show (2*g+1)+1 = 2+2*g from by ring] at this
    exact this
  exact stepStar_trans h1 (stepStar_trans h2 (stepStar_trans h3
    (stepStar_trans h4 (stepStar_trans h5 h6))))

/-- The macro-step as a nonzero-length transition. -/
theorem cycle (A D : ℕ) (hlo : D + 2 ≤ 2*A) (hhi : A ≤ 2*D + 1) :
    (⟨A, 0, 0, D, 0⟩ : Q) [fm]⊢⁺ ⟨A + 4*D + 1, 0, 0, 8*D + 2, 0⟩ := by
  apply stepStar_stepPlus (cycleStar A D hlo hhi)
  intro h
  simp only [Prod.mk.injEq] at h
  omega

theorem nonhalt : ¬halts fm c₀ := by
  apply progress_nonhalt (fun q => ∃ A D, q = (⟨A, 0, 0, D, 0⟩ : Q) ∧ D + 2 ≤ 2*A ∧ A ≤ 2*D + 1)
  · rintro c ⟨A, D, rfl, hlo, hhi⟩
    exact ⟨⟨A + 4*D + 1, 0, 0, 8*D + 2, 0⟩,
      ⟨A + 4*D + 1, 8*D + 2, rfl, by omega, by omega⟩, cycle A D hlo hhi⟩
  · exact ⟨1, 0, rfl, by omega, by omega⟩

end Sz23_694_unofficial_605
