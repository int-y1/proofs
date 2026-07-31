import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #622: [9/10, 49/2, 484/21, 25/11, 3/7]

Vector representation:
```
-1  2 -1  0  0
-1  0  0  2  0
 2 -1  0 -1  2
 0  0  2  0 -1
 0  1  0 -1  0
```

This Fractran program doesn't halt.

The reachable orbit is organized around the canonical family `(0, 0, 0, d, e)`.
Starting from `(1, 0, 0, 0, 0)` the state reaches `(0, 0, 0, 2, 0)` in one step, and
each canonical state evolves through a fixed sequence of phases (drain `e` into `c` via
`R4`, one `R5`, an interleaved `R3,R1,R1` super-round draining `c` while `b` grows, one
`R3`, an interleaved `R2,R2,R3` super-round draining `b` while `d,e` grow, and finally an
`R2` pair draining `a`) into the next canonical state under the clean affine macro
`(d, e) ↦ (d + 8e + 2, 8e + 2)`. This macro is valid on the cone `e + 2 ≤ d`, which the
map preserves (`d' - e' = d ≥ 2`) and which the initial state `(2, 0)` inhabits, so the
orbit never leaves the family and never halts. (Register `e` grows ~8× per macro-step and
`d` follows it; this is the priority-swapped cousin of #605/#300 under the register
relabel `d ↔ e`, but the swapped rule priority forces an entirely different internal
phase structure and a distinct macro.)

Author: Claude (Opus 4.8)
Tokens used: 72525
-/

namespace Sz23_694_unofficial_622

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b, c+1, d, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+2, e⟩
  | ⟨a, b+1, c, d+1, e⟩ => some ⟨a+2, b, c, d, e+2⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+2, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+1, c, d, e⟩
  | _ => none

/-- Phase A: drain `e` into `c` via `R4` (`e ↦ e-1, c ↦ c+2`). -/
theorem phaseA : ∀ k c d, (⟨0, 0, c, d, k⟩ : Q) [fm]⊢* ⟨0, 0, c + 2*k, d, 0⟩ := by
  intro k; induction' k with k ih <;> intro c d
  · finish
  · step fm
    apply stepStar_trans (ih (c+2) d)
    ring_nf; finish

/-- Phase B: interleaved `R3,R1,R1` super-round, draining `c` while `b` grows. -/
theorem phaseB : ∀ k b e d, (⟨0, b+1, 2*k, d+k, e⟩ : Q) [fm]⊢* ⟨0, b+1+3*k, 0, d, e+2*k⟩ := by
  intro k; induction' k with k ih <;> intro b e d
  · finish
  · rw [show 2*(k+1) = 2*k+1+1 from by ring, show d+(k+1) = (d+k)+1 from by ring]
    step fm
    step fm
    step fm
    apply stepStar_trans (ih (b+3) (e+2) d)
    ring_nf; finish

/-- Phase C: interleaved `R2,R2,R3` super-round, draining `b` while `d,e` grow. -/
theorem phaseC : ∀ k d e, (⟨2, k, 0, d, e⟩ : Q) [fm]⊢* ⟨2, 0, 0, d+3*k, e+2*k⟩ := by
  intro k; induction' k with k ih <;> intro d e
  · finish
  · step fm
    step fm
    rw [show d+4 = (d+3)+1 from by ring]
    step fm
    apply stepStar_trans (ih (d+3) (e+2))
    ring_nf; finish

/-- The canonical macro-step: `(0,0,0,D,E) ⊢* (0,0,0,D+8E+2,8E+2)`. -/
theorem cycleStar (D E : ℕ) (h : E + 2 ≤ D) :
    (⟨0, 0, 0, D, E⟩ : Q) [fm]⊢* ⟨0, 0, 0, D + 8*E + 2, 8*E + 2⟩ := by
  obtain ⟨g, hg⟩ : ∃ g, D = E + 2 + g := ⟨D - E - 2, by omega⟩
  subst hg
  have h1 : (⟨0, 0, 0, E + 2 + g, E⟩ : Q) [fm]⊢* ⟨0, 0, 2*E, E + 2 + g, 0⟩ := by
    have := phaseA E 0 (E + 2 + g)
    rw [show (0:ℕ) + 2*E = 2*E from by ring] at this
    exact this
  have h2 : (⟨0, 0, 2*E, E + 2 + g, 0⟩ : Q) [fm]⊢* ⟨0, 1, 2*E, E + 1 + g, 0⟩ := by
    rw [show E + 2 + g = (E + 1 + g) + 1 from by ring]
    step fm; finish
  have h3 : (⟨0, 1, 2*E, E + 1 + g, 0⟩ : Q) [fm]⊢* ⟨0, 1 + 3*E, 0, 1 + g, 2*E⟩ := by
    have := phaseB E 0 0 (1 + g)
    rw [show (1+g) + E = E + 1 + g from by ring, show (0:ℕ) + 1 + 3*E = 1 + 3*E from by ring,
        show (0:ℕ) + 2*E = 2*E from by ring, show (0:ℕ)+1 = 1 from by ring] at this
    exact this
  have h4 : (⟨0, 1 + 3*E, 0, 1 + g, 2*E⟩ : Q) [fm]⊢* ⟨2, 3*E, 0, g, 2*E + 2⟩ := by
    rw [show 1 + 3*E = 3*E + 1 from by ring, show 1 + g = g + 1 from by ring]
    step fm; finish
  have h5 : (⟨2, 3*E, 0, g, 2*E + 2⟩ : Q) [fm]⊢* ⟨2, 0, 0, g + 9*E, 8*E + 2⟩ := by
    have := phaseC (3*E) g (2*E + 2)
    rw [show g + 3*(3*E) = g + 9*E from by ring,
        show (2*E + 2) + 2*(3*E) = 8*E + 2 from by ring] at this
    exact this
  have h6 : (⟨2, 0, 0, g + 9*E, 8*E + 2⟩ : Q) [fm]⊢* ⟨0, 0, 0, (E+2+g) + 8*E + 2, 8*E + 2⟩ := by
    step fm
    step fm
    rw [show g + 9*E + 2 + 2 = (E+2+g) + 8*E + 2 from by ring]
    finish
  exact stepStar_trans h1 (stepStar_trans h2 (stepStar_trans h3
    (stepStar_trans h4 (stepStar_trans h5 h6))))

/-- The macro-step as a nonzero-length transition. -/
theorem cycle (D E : ℕ) (h : E + 2 ≤ D) :
    (⟨0, 0, 0, D, E⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, D + 8*E + 2, 8*E + 2⟩ := by
  apply stepStar_stepPlus (cycleStar D E h)
  intro heq
  simp only [Prod.mk.injEq] at heq
  omega

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨0, 0, 0, 2, 0⟩ : Q)) (by execute fm 1)
  apply progress_nonhalt (fun q => ∃ D E, q = (⟨0, 0, 0, D, E⟩ : Q) ∧ E + 2 ≤ D)
  · rintro c ⟨D, E, rfl, h⟩
    exact ⟨⟨0, 0, 0, D + 8*E + 2, 8*E + 2⟩,
      ⟨D + 8*E + 2, 8*E + 2, rfl, by omega⟩, cycle D E h⟩
  · exact ⟨2, 0, rfl, by omega⟩

end Sz23_694_unofficial_622
