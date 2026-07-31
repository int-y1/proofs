import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #452: [63/10, 5/231, 2/3, 121/2, 30/11]

Vector representation:
```
-1  2 -1  1  0
 0 -1  1 -1 -1
 1 -1  0  0  0
-1  0  0  0  2
 1  1  1  0 -1
```

This Fractran program doesn't halt.

The orbit visits canonical states `(a, 0, 0, d, 0)` with `a = d + 1 + s` for some
slack `s ≥ 0`, and the "size" register `d` evolves by the deterministic, strictly
increasing recurrence `d ↦ ⌊3d/2⌋ + 1` (i.e. `d ↦ 3d/2 + 1` when `d` is even and
`d ↦ (3d+1)/2` when `d` is odd). Each macro step first drains `a` into `e` (via
`R4`, giving `e = 2a`), then repeatedly runs the super-round `R5,R1,R2,R2,R2`, which
turns `(0,0,c,δ,ε)` into `(0,0,c+3,δ-2,ε-4)`, growing `c` while draining `d` by 2
and `e` by 4 per round. A short residue-specific tail (different for even vs. odd
`d`) drains the remaining `e` and then transfers `c` back into `d` and `a`, landing
on the next canonical state. This machine is matrix-similar to #133 but with a
different rule priority, so the phases were re-derived directly. Since every
canonical state maps totally to a strictly larger canonical state, the machine
never halts.

Author: Claude (Opus 4.8)
Tokens used: 154240
-/

namespace Sz23_694_unofficial_452

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b, c+1, d, e⟩ => some ⟨a, b+2, c, d+1, e⟩
  | ⟨a, b+1, c, d+1, e+1⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+1, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d, e+2⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a+1, b+1, c+1, d, e⟩
  | _ => none

/-- Phase A: drain register `a` into `e` (each unit of `a` adds 2 to `e`). -/
theorem phaseA : ∀ a d e, (⟨a, 0, 0, d, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, d, e + 2*a⟩ := by
  intro a
  induction' a with a ih <;> intro d e
  · finish
  · step fm
    apply stepStar_trans (ih d (e+2))
    rw [show e + 2*(a+1) = (e+2) + 2*a from by ring]
    finish

/-- One super-round: `R5,R1,R2,R2,R2` turns `(0,0,c,d+2,e+4)` into `(0,0,c+3,d,e)`. -/
theorem round : ∀ c d e, (⟨0, 0, c, d+2, e+4⟩ : Q) [fm]⊢* ⟨0, 0, c+3, d, e⟩ := by
  intro c d e
  execute fm 5

/-- Bulk phase: `k` super-rounds. -/
theorem bulk : ∀ k c d e, (⟨0, 0, c, d + 2*k, e + 4*k⟩ : Q) [fm]⊢* ⟨0, 0, c + 3*k, d, e⟩ := by
  intro k
  induction' k with k ih <;> intro c d e
  · finish
  · rw [show d + 2*(k+1) = (d + 2*k) + 2 from by ring,
      show e + 4*(k+1) = (e + 4*k) + 4 from by ring]
    refine stepStar_trans (round c (d + 2*k) (e + 4*k)) ?_
    rw [show c + 3*(k+1) = (c+3) + 3*k from by ring]
    exact ih (c+3) d e

/-- Even-`d` tail e-drain loop: holds `(1,1,c+1,0,·)` while draining `e`. -/
theorem edrainE : ∀ e c, (⟨1, 1, c+1, 0, e⟩ : Q) [fm]⊢* ⟨1, 1, c+1, 0, 0⟩ := by
  intro e
  induction' e with e ih <;> intro c
  · finish
  · step fm
    step fm
    step fm
    exact ih c

/-- Odd-`d` tail e-drain loop: holds `(0,2,X,1,·)` while draining `e`. -/
theorem edrainO : ∀ m X, (⟨0, 2, X, 1, m⟩ : Q) [fm]⊢* ⟨0, 2, X, 1, 0⟩ := by
  intro m
  induction' m with m ih <;> intro X
  · finish
  · step fm
    step fm
    step fm
    exact ih X

/-- Generic `R3` step (moves one `b` into `a`), robust to a symbolic `a`/`d`. -/
theorem stepR3 : ∀ a b d, (⟨a, b+1, 0, d, 0⟩ : Q) [fm]⊢ ⟨a+1, b, 0, d, 0⟩ := by
  intro a b d
  rcases a with _ | a <;> rcases d with _ | d <;> rfl

/-- Generic `R3` step used in `Dgrow`, robust to a symbolic `d`. -/
theorem stepR3b : ∀ b c d, (⟨0, b+1, c+1, d, 0⟩ : Q) [fm]⊢ ⟨1, b, c+1, d, 0⟩ := by
  intro b c d
  rcases d with _ | d <;> rfl

/-- Generic `R1` step used in `Dgrow`, robust to a symbolic `d`. -/
theorem stepR1 : ∀ b c d, (⟨1, b, c+1, d, 0⟩ : Q) [fm]⊢ ⟨0, b+2, c, d+1, 0⟩ := by
  intro b c d
  rcases d with _ | d <;> rfl

/-- Final growth: transfer `c` into `b` and `d` (each unit adds 1 to both). -/
theorem Dgrow : ∀ c b d, (⟨0, b+1, c, d, 0⟩ : Q) [fm]⊢* ⟨0, b+1+c, 0, d+c, 0⟩ := by
  intro c
  induction' c with c ih <;> intro b d
  · finish
  · refine stepStar_trans (step_stepStar (stepR3b b c d)) ?_
    refine stepStar_trans (step_stepStar (stepR1 b c d)) ?_
    rw [show b+1+(c+1) = (b+1)+1+c from by ring, show d+(c+1) = (d+1)+c from by ring]
    exact ih (b+1) (d+1)

/-- Final drain: transfer register `b` into `a`. -/
theorem Ddrain : ∀ b a d, (⟨a, b, 0, d, 0⟩ : Q) [fm]⊢* ⟨a+b, 0, 0, d, 0⟩ := by
  intro b
  induction' b with b ih <;> intro a d
  · finish
  · refine stepStar_trans (step_stepStar (stepR3 a b d)) ?_
    rw [show a+(b+1) = (a+1)+b from by ring]
    exact ih (a+1) d

/-- Even-`d` macro: `(2k+1+s,0,0,2k,0) ⊢* (3k+3,0,0,3k+1,0)`. -/
theorem evenMacro : ∀ k s, (⟨2*k+1+s, 0, 0, 2*k, 0⟩ : Q) [fm]⊢* ⟨3*k+3, 0, 0, 3*k+1, 0⟩ := by
  intro k s
  have hA := phaseA (2*k+1+s) (2*k) 0
  rw [show (0:ℕ) + 2*(2*k+1+s) = (2*s+2) + 4*k from by ring] at hA
  have hB := bulk k 0 0 (2*s+2)
  simp only [Nat.zero_add] at hB
  have hC : (⟨0, 0, 3*k, 0, 2*s+2⟩ : Q) [fm]⊢* ⟨0, 3, 3*k, 1, 0⟩ := by
    step fm
    apply stepStar_trans (edrainE (2*s+1) (3*k))
    step fm
    finish
  have hD := Dgrow (3*k) 2 1
  have hE := Ddrain (2+1+3*k) 0 (1+3*k)
  have h := stepStar_trans hA (stepStar_trans hB (stepStar_trans hC (stepStar_trans hD hE)))
  rw [show (0:ℕ)+(2+1+3*k) = 3*k+3 from by ring, show (1:ℕ)+3*k = 3*k+1 from by ring] at h
  exact h

/-- Odd-`d` macro: `(2k+1+1+s,0,0,2k+1,0) ⊢* (3k+3,0,0,3k+2,0)`. -/
theorem oddMacro : ∀ k s, (⟨2*k+1+1+s, 0, 0, 2*k+1, 0⟩ : Q) [fm]⊢* ⟨3*k+3, 0, 0, 3*k+2, 0⟩ := by
  intro k s
  have hA := phaseA (2*k+1+1+s) (2*k+1) 0
  rw [show (0:ℕ) + 2*(2*k+1+1+s) = (2*s+4) + 4*k from by ring] at hA
  have hB := bulk k 0 1 (2*s+4)
  rw [show (1:ℕ) + 2*k = 2*k+1 from by ring, Nat.zero_add] at hB
  have hC : (⟨0, 0, 3*k, 1, 2*s+4⟩ : Q) [fm]⊢* ⟨0, 3, 3*k, 2, 0⟩ := by
    step fm
    step fm
    step fm
    apply stepStar_trans (edrainO (2*s+2) (3*k+1))
    step fm
    step fm
    finish
  have hD := Dgrow (3*k) 2 2
  have hE := Ddrain (2+1+3*k) 0 (2+3*k)
  have h := stepStar_trans hA (stepStar_trans hB (stepStar_trans hC (stepStar_trans hD hE)))
  rw [show (0:ℕ)+(2+1+3*k) = 3*k+3 from by ring, show (2:ℕ)+3*k = 3*k+2 from by ring] at h
  exact h

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨3, 0, 0, 1, 0⟩) (by execute fm 9)
  apply progress_nonhalt (fun q => ∃ d s, 1 ≤ d ∧ q = (⟨d+1+s, 0, 0, d, 0⟩ : Q))
  · rintro q ⟨d, s, hd, rfl⟩
    obtain ⟨k, hk | hk⟩ : ∃ k, d = 2*k ∨ d = 2*k + 1 := ⟨d/2, by omega⟩
    · subst hk
      refine ⟨⟨3*k+3, 0, 0, 3*k+1, 0⟩, ⟨3*k+1, 1, by omega, rfl⟩, ?_⟩
      exact stepStar_stepPlus (evenMacro k s) (by intro h; simp only [Prod.mk.injEq] at h; omega)
    · subst hk
      refine ⟨⟨3*k+3, 0, 0, 3*k+2, 0⟩, ⟨3*k+2, 0, by omega, rfl⟩, ?_⟩
      exact stepStar_stepPlus (oddMacro k s) (by intro h; simp only [Prod.mk.injEq] at h; omega)
  · exact ⟨1, 1, by omega, rfl⟩

end Sz23_694_unofficial_452
