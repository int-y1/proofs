import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #409: [5/6, 539/2, 4/35, 3/7, 98/33]

Vector representation:
```
-1 -1  1  0  0
-1  0  0  2  1
 2  0 -1 -1  0
 0  1  0 -1  0
 1 -1  0  2 -1
```

This Fractran program does NOT halt.

## Orbit structure

The reachable orbit runs through the canonical family `(0, 0, 0, D, E)` with the
"size" register `D ≡ 2 (mod 3)`. Tracking only `D` makes the induced map look
Collatz-like (`D ↦ (3D+1)/2` for `D ≡ 5 (mod 6)`, `D ↦ (3D+4)/2` for `D ≡ 2 (mod 6)`),
but widening to dispatch on `D mod 6` turns it into a clean affine odometer: writing
`D = 6q+2` gives `D' = 9q+5` and `D = 6q+5` gives `D' = 9q+8`, so `D` grows by the
factor `3/2` on every macro-step and never collapses. The counter `E` grows in
lockstep, and the linear invariant `2·D ≤ 5·E` is preserved by both macros and
supplies the positivity (`E ≥ q+1`) needed for each macro to complete, keeping the
orbit clear of the only halting boundary. Each macro decomposes into: an `R4`
transfer draining `d` into `b`, a chain of `R5`-triggered epochs each removing `6`
from `b` while adding `3` to `c` (net map dispatched by `D mod 6`), a short
residue-specific partial-epoch finisher, and a `c`-drain (`R3,R2,R2` rounds)
refilling `D`. This machine is the register-relabeled sibling of #332 (same abstract
`(D,E)` dynamics and invariant), but its distinct fraction order flips rule
priorities, so the phase lemmas are re-derived from scratch.

Author: Claude
Tokens used: 100555
-/

namespace Sz23_694_unofficial_409

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+2, e+1⟩
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a, b+1, c, d, e+1⟩ => some ⟨a+1, b, c, d+2, e⟩
  | _ => none

/-- Explicit `R5` step (needed when `c` is a symbolic variable and `d = 0`, where
`step fm` stalls on the match compiler's split on `c` in the `R3` arm). -/
theorem sR5 : ∀ b c e, ((0,b+1,c,0,e+1):Q) [fm]⊢ (1,b,c,2,e) := by
  intro b c e; rcases c with _ | c <;> rfl

/-- `R4` transfer: drain `d` into `b`. -/
theorem phaseA : ∀ d b e, ((0,b,0,d,e):Q) [fm]⊢* (0,b+d,0,0,e) := by
  intro d; induction' d with d ih <;> intro b e
  · simp only [Nat.add_zero]; finish
  · step fm
    apply stepStar_trans (ih (b+1) e)
    ring_nf; finish

/-- One epoch: `R5` then a settle removes `6` from `b`, adds `3` to `c`, spends one `e`. -/
theorem epoch : ∀ b K E, ((0,b+6,K,0,E+1):Q) [fm]⊢* (0,b,K+3,0,E) := by
  intro b K E
  apply stepStar_trans (step_stepStar (sR5 (b+5) K E))
  step fm; step fm; step fm; step fm; step fm; step fm; step fm
  finish

/-- `q` full epochs. -/
theorem epochsN : ∀ q b K E, ((0,6*q+b,K,0,E+q):Q) [fm]⊢* (0,b,K+3*q,0,E) := by
  intro q; induction' q with q ih <;> intro b K E
  · simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero]; finish
  · rw [show 6*(q+1)+b = (6*q+b)+6 from by ring, show E+(q+1) = (E+q)+1 from by ring]
    apply stepStar_trans (epoch (6*q+b) K (E+q))
    apply stepStar_trans (ih b (K+3) E)
    ring_nf; finish

/-- Partial epoch for the `b = 2` residue (`D ≡ 2 mod 6`). -/
theorem partial_r2 : ∀ C E, ((0,2,C,0,E+1):Q) [fm]⊢* (0,0,C,5,E+2) := by
  intro C E
  apply stepStar_trans (step_stepStar (sR5 1 C E))
  step fm; step fm; step fm; step fm
  finish

/-- Partial epoch for the `b = 5` residue (`D ≡ 5 mod 6`). -/
theorem partial_r5 : ∀ C E, ((0,5,C,0,E+1):Q) [fm]⊢* (0,0,C+2,2,E+1) := by
  intro C E
  apply stepStar_trans (step_stepStar (sR5 4 C E))
  step fm; step fm; step fm; step fm; step fm; step fm; step fm
  finish

/-- The `c`-drain: `R3,R2,R2` rounds refill `d` and empty `c`. -/
theorem phaseC : ∀ C d e, ((0,0,C,d+1,e):Q) [fm]⊢* (0,0,0,d+1+3*C,e+2*C) := by
  intro C; induction' C with C ih <;> intro d e
  · simp only [Nat.mul_zero, Nat.add_zero]; finish
  · step fm; step fm; step fm
    apply stepStar_trans (ih (d+3) (e+2))
    ring_nf; finish

/-- Canonical macro for `D = 6q+2` (i.e. `D ≡ 2 (mod 6)`). -/
theorem M0 : ∀ q g, ((0,0,0,6*q+2,q+1+g):Q) [fm]⊢⁺ (0,0,0,9*q+5,6*q+2+g) := by
  intro q g
  have hA : ((0,0,0,6*q+2,q+1+g):Q) [fm]⊢* (0,6*q+2,0,0,q+1+g) := by
    have h := phaseA (6*q+2) 0 (q+1+g)
    rw [show 0+(6*q+2) = 6*q+2 from by ring] at h
    exact h
  have hB : ((0,6*q+2,0,0,q+1+g):Q) [fm]⊢* (0,2,3*q,0,g+1) := by
    have h := epochsN q 2 0 (g+1)
    rw [show (g+1)+q = q+1+g from by ring, show 0+3*q = 3*q from by ring] at h
    exact h
  have hP : ((0,2,3*q,0,g+1):Q) [fm]⊢* (0,0,3*q,5,g+2) := partial_r2 (3*q) g
  have hC : ((0,0,3*q,5,g+2):Q) [fm]⊢* (0,0,0,9*q+5,6*q+2+g) := by
    have h := phaseC (3*q) 4 (g+2)
    rw [show 4+1+3*(3*q) = 9*q+5 from by ring, show (g+2)+2*(3*q) = 6*q+2+g from by ring] at h
    exact h
  have hstar := stepStar_trans (stepStar_trans (stepStar_trans hA hB) hP) hC
  exact stepStar_stepPlus hstar (by intro h; simp only [Prod.mk.injEq] at h; omega)

/-- Canonical macro for `D = 6q+5` (i.e. `D ≡ 5 (mod 6)`). -/
theorem M1 : ∀ q g, ((0,0,0,6*q+5,q+1+g):Q) [fm]⊢⁺ (0,0,0,9*q+8,6*q+5+g) := by
  intro q g
  have hA : ((0,0,0,6*q+5,q+1+g):Q) [fm]⊢* (0,6*q+5,0,0,q+1+g) := by
    have h := phaseA (6*q+5) 0 (q+1+g)
    rw [show 0+(6*q+5) = 6*q+5 from by ring] at h
    exact h
  have hB : ((0,6*q+5,0,0,q+1+g):Q) [fm]⊢* (0,5,3*q,0,g+1) := by
    have h := epochsN q 5 0 (g+1)
    rw [show (g+1)+q = q+1+g from by ring, show 0+3*q = 3*q from by ring] at h
    exact h
  have hP : ((0,5,3*q,0,g+1):Q) [fm]⊢* (0,0,3*q+2,2,g+1) := partial_r5 (3*q) g
  have hC : ((0,0,3*q+2,2,g+1):Q) [fm]⊢* (0,0,0,9*q+8,6*q+5+g) := by
    have h := phaseC (3*q+2) 1 (g+1)
    rw [show 1+1+3*(3*q+2) = 9*q+8 from by ring, show (g+1)+2*(3*q+2) = 6*q+5+g from by ring] at h
    exact h
  have hstar := stepStar_trans (stepStar_trans (stepStar_trans hA hB) hP) hC
  exact stepStar_stepPlus hstar (by intro h; simp only [Prod.mk.injEq] at h; omega)

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ((0,0,0,2,1):Q)) (by unfold c₀; execute fm 1)
  refine progress_nonhalt
    (P := fun q => ∃ D E, q = ((0,0,0,D,E):Q) ∧ D % 3 = 2 ∧ 2 ≤ D ∧ 2*D ≤ 5*E) ?_ ?_
  · rintro c ⟨D, E, rfl, hmod, hD2, hinv⟩
    rcases (show D % 6 = 2 ∨ D % 6 = 5 from by omega) with h6 | h6
    · obtain ⟨q, rfl⟩ : ∃ q, D = 6*q+2 := ⟨D/6, by omega⟩
      obtain ⟨g, rfl⟩ : ∃ g, E = q+1+g := ⟨E - (q+1), by omega⟩
      exact ⟨_, ⟨9*q+5, 6*q+2+g, rfl, by omega, by omega, by omega⟩, M0 q g⟩
    · obtain ⟨q, rfl⟩ : ∃ q, D = 6*q+5 := ⟨D/6, by omega⟩
      obtain ⟨g, rfl⟩ : ∃ g, E = q+1+g := ⟨E - (q+1), by omega⟩
      exact ⟨_, ⟨9*q+8, 6*q+5+g, rfl, by omega, by omega, by omega⟩, M1 q g⟩
  · exact ⟨2, 1, rfl, by omega, by omega, by omega⟩

end Sz23_694_unofficial_409
