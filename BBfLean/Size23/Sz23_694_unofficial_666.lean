import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #666: [9/35, 121/5, 50/33, 343/2, 5/7]

Vector representation:
```
 0  2 -1 -1  0
 0  0 -1  0  2
 1 -1  2  0 -1
-1  0  0  3  0
 0  0  1 -1  0
```

This Fractran program doesn't halt. The reachable orbit funnels into the canonical
family `(2k+2, 0, 0, 0, 3k+3+f)` (register `a` is always even). One macro cycle first
drains `a` into `d` via `R4` (`a` copies of `d += 3`), then an interleaved `R5,R1,R1`/
`R3,R1,R1` sweep converts `d` into `a` and `b` while spending a little of the growing
register `e`, and finally an `R3,R2,R2` drain empties `b` back into `a` while pumping
`e` up by `3` per unit. The net effect is the affine map `a' = 6a-2`, `e' = e+12a-2`,
i.e. `(k,f) ↦ (6k+4, 9k+10+f)`; both `a` and `e` grow without bound, so the machine
never reaches a dead state.

Author: Claude
Tokens used: 99768
-/

namespace Sz23_694_unofficial_666

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b, c, d, e+2⟩
  | ⟨a, b+1, c, d, e+1⟩ => some ⟨a+1, b, c+2, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+3, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+1, d, e⟩
  | _ => none

/-- Phase A: rule `R4` drains all of register `a` into `d` (`+3` each). -/
theorem drainA : ∀ n D e, (⟨n, 0, 0, D, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, D + 3 * n, e⟩ := by
  intro n; induction n with
  | zero => intro D e; rw [show D + 3 * 0 = D from by ring]; exists 0
  | succ n ih =>
    intro D e
    step fm
    apply stepStar_trans (ih (D + 3) e)
    rw [show (D + 3) + 3 * n = D + 3 * (n + 1) from by ring]; finish

/-- Opener: `R5` then `R1` seed register `b` with `2` while removing `2` from `d`. -/
theorem opener : ∀ D e, (⟨0, 0, 0, D + 2, e⟩ : Q) [fm]⊢* ⟨0, 2, 0, D, e⟩ := by
  intro D e; step fm; step fm; finish

/-- One phase-B round (`R3,R1,R1`): `a += 1`, `b += 3`, `d -= 2`, `e -= 1`. -/
theorem roundStep : ∀ j B D e,
    (⟨j, B + 1, 0, D + 2, e + 1⟩ : Q) [fm]⊢* ⟨j + 1, B + 4, 0, D, e⟩ := by
  intro j B D e; step fm; step fm; step fm; finish

/-- Phase B: `n` iterated rounds drain `d` into `a` and `b`, spending `n` of `e`. -/
theorem roundsB : ∀ n j B D e,
    (⟨j, B + 1, 0, D + 2 * n, e + n⟩ : Q) [fm]⊢* ⟨j + n, B + 1 + 3 * n, 0, D, e⟩ := by
  intro n; induction n with
  | zero =>
    intro j B D e
    rw [show D + 2 * 0 = D from by ring, show e + 0 = e from by ring,
        show j + 0 = j from by ring, show B + 1 + 3 * 0 = B + 1 from by ring]; exists 0
  | succ n ih =>
    intro j B D e
    rw [show D + 2 * (n + 1) = (D + 2 * n) + 2 from by ring,
        show e + (n + 1) = (e + n) + 1 from by ring]
    apply stepStar_trans (roundStep j B (D + 2 * n) (e + n))
    apply stepStar_trans (ih (j + 1) (B + 3) D e)
    rw [show j + (n + 1) = (j + 1) + n from by ring,
        show B + 1 + 3 * (n + 1) = (B + 3) + 1 + 3 * n from by ring]; finish

/-- One phase-C round (`R3,R2,R2`): `a += 1`, `b -= 1`, `e += 3`. -/
theorem roundC : ∀ A B E,
    (⟨A, B + 1, 0, 0, E + 1⟩ : Q) [fm]⊢* ⟨A + 1, B, 0, 0, E + 4⟩ := by
  intro A B E; step fm; step fm; step fm; finish

/-- Phase C: `n` iterated rounds drain `b` into `a` while pumping `e` up by `3` each. -/
theorem drainC : ∀ n A B E,
    (⟨A, B + n, 0, 0, E + 1⟩ : Q) [fm]⊢* ⟨A + n, B, 0, 0, E + 1 + 3 * n⟩ := by
  intro n; induction n with
  | zero =>
    intro A B E
    rw [show B + 0 = B from by ring, show A + 0 = A from by ring,
        show E + 1 + 3 * 0 = E + 1 from by ring]; exists 0
  | succ n ih =>
    intro A B E
    rw [show B + (n + 1) = (B + n) + 1 from by ring]
    apply stepStar_trans (roundC A (B + n) E)
    apply stepStar_trans (ih (A + 1) B (E + 3))
    rw [show A + (n + 1) = (A + 1) + n from by ring,
        show E + 1 + 3 * (n + 1) = (E + 3) + 1 + 3 * n from by ring]; finish

/-- The canonical macro step: `C(k,f) ⊢⁺ C(6k+4, 9k+10+f)`. -/
theorem main_trans (k f : ℕ) :
    (⟨2 * k + 2, 0, 0, 0, 3 * k + 3 + f⟩ : Q) [fm]⊢⁺ ⟨12 * k + 10, 0, 0, 0, 27 * k + 25 + f⟩ := by
  have hstart : (⟨2 * k + 2, 0, 0, 0, 3 * k + 3 + f⟩ : Q) [fm]⊢⁺ ⟨2 * k + 1, 0, 0, 3, 3 * k + 3 + f⟩ := by
    step fm; finish
  have pA : (⟨2 * k + 1, 0, 0, 3, 3 * k + 3 + f⟩ : Q) [fm]⊢* ⟨0, 0, 0, 6 * k + 6, 3 * k + 3 + f⟩ := by
    have h := drainA (2 * k + 1) 3 (3 * k + 3 + f)
    rw [show 3 + 3 * (2 * k + 1) = 6 * k + 6 from by ring] at h
    exact h
  have pO : (⟨0, 0, 0, 6 * k + 6, 3 * k + 3 + f⟩ : Q) [fm]⊢* ⟨0, 2, 0, 6 * k + 4, 3 * k + 3 + f⟩ := by
    have h := opener (6 * k + 4) (3 * k + 3 + f)
    rw [show (6 * k + 4) + 2 = 6 * k + 6 from by ring] at h
    exact h
  have pB : (⟨0, 2, 0, 6 * k + 4, 3 * k + 3 + f⟩ : Q) [fm]⊢* ⟨3 * k + 2, 9 * k + 8, 0, 0, f + 1⟩ := by
    have h := roundsB (3 * k + 2) 0 1 0 (f + 1)
    rw [show (1 : ℕ) + 1 = 2 from by ring, show (0 : ℕ) + 2 * (3 * k + 2) = 6 * k + 4 from by ring,
        show (f + 1) + (3 * k + 2) = 3 * k + 3 + f from by ring,
        show 0 + (3 * k + 2) = 3 * k + 2 from by ring,
        show (1 : ℕ) + 1 + 3 * (3 * k + 2) = 9 * k + 8 from by ring] at h
    exact h
  have pC : (⟨3 * k + 2, 9 * k + 8, 0, 0, f + 1⟩ : Q) [fm]⊢* ⟨12 * k + 10, 0, 0, 0, 27 * k + 25 + f⟩ := by
    have h := drainC (9 * k + 8) (3 * k + 2) 0 f
    rw [show (0 : ℕ) + (9 * k + 8) = 9 * k + 8 from by ring,
        show (3 * k + 2) + (9 * k + 8) = 12 * k + 10 from by ring,
        show f + 1 + 3 * (9 * k + 8) = 27 * k + 25 + f from by ring] at h
    exact h
  exact stepPlus_stepStar_stepPlus hstart
    (stepStar_trans pA (stepStar_trans pO (stepStar_trans pB pC)))

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨2, 0, 0, 0, 8⟩) (by execute fm 11)
  apply progress_nonhalt_simple (fm := fm) (A := ℕ × ℕ)
    (fun ⟨k, f⟩ ↦ (⟨2 * k + 2, 0, 0, 0, 3 * k + 3 + f⟩ : Q)) ⟨0, 5⟩
  intro ⟨k, f⟩
  refine ⟨⟨6 * k + 4, 9 * k + 10 + f⟩, ?_⟩
  show (⟨2 * k + 2, 0, 0, 0, 3 * k + 3 + f⟩ : Q) [fm]⊢⁺
    ⟨2 * (6 * k + 4) + 2, 0, 0, 0, 3 * (6 * k + 4) + 3 + (9 * k + 10 + f)⟩
  rw [show 2 * (6 * k + 4) + 2 = 12 * k + 10 from by ring,
      show 3 * (6 * k + 4) + 3 + (9 * k + 10 + f) = 27 * k + 25 + f from by ring]
  exact main_trans k f

end Sz23_694_unofficial_666
