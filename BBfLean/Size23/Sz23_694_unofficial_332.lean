import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #332: [4/15, 3/14, 275/2, 7/5, 50/77]

Vector representation:
```
 2 -1 -1  0  0
-1  1  0 -1  0
-1  0  2  0  1
 0  0 -1  1  0
 1  0  2 -1 -1
```

This Fractran program does NOT halt.

## Orbit structure

The reachable orbit runs through the canonical family `(0, 0, C, 0, E)` with the
"size" register `C ≡ 2 (mod 3)`. Restricting attention to that single register
makes the induced map look Collatz-like (`C ↦ (3C+1)/2` for odd `C`,
`C ↦ (3C+4)/2` for even `C`), but widening the family to carry the parity of `C`
turns it into a clean affine odometer on `C mod 6`: writing `C = 6q+2` gives
`C' = 9q+5` and `C = 6q+5` gives `C' = 9q+8`, so `C` grows by the factor `3/2` on
every macro-step and never collapses. The counter `E` grows in lockstep, and the
linear invariant `2·C ≤ 5·E` (preserved by both macros and implying the positivity
`6E > C` needed for the cycle to complete) keeps the orbit clear of the only
halting boundary. Each macro decomposes into: an `R4` transfer draining `c` into
`d`, a chain of `R5`-triggered epochs each removing `6` from `d` while adding `3`
to `b` (net map dispatched by `C mod 6`), a short partial-epoch finisher, and a
`b`-drain (`R3,R1,R1` rounds ending in a pure `R3` escalator) refilling `C`.

Author: Claude
Tokens used: 199826
-/

namespace Sz23_694_unofficial_332

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d+1, e⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+2, d, e+1⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b, c, d+1, e+1⟩ => some ⟨a+1, b, c+2, d, e⟩
  | _ => none

/-- Explicit `R2` step (needed when register `b` is a symbolic variable and `c = 0`,
where `step fm` stalls on the match compiler's split on `b`). -/
theorem sR2 : ∀ a b d e, ((a+1,b,0,d+1,e):Q) [fm]⊢ (a,b+1,0,d,e) := by
  intro a b d e; rcases b with _ | b <;> rfl

/-- Explicit `R5` step (needed when `b` is symbolic and `a = c = 0`). -/
theorem sR5 : ∀ b d e, ((0,b,0,d+1,e+1):Q) [fm]⊢ (1,b,2,d,e) := by
  intro b d e; rcases b with _ | b <;> rfl

/-- `R4` transfer: drain `c` into `d`. -/
theorem phaseA : ∀ c d e, ((0,0,c,d,e):Q) [fm]⊢* (0,0,0,c+d,e) := by
  intro c; induction' c with c ih <;> intro d e
  · simp only [Nat.zero_add]; exact ⟨0, rfl⟩
  · step fm
    apply stepStar_trans (ih (d+1) e)
    ring_nf; finish

/-- `R2` drain (with `c = 0`): move `a` into `b`. -/
theorem drainA : ∀ a b d e, ((a,b,0,d+a,e):Q) [fm]⊢* (0,b+a,0,d,e) := by
  intro a; induction' a with a ih <;> intro b d e
  · exact ⟨0, rfl⟩
  · apply stepStar_trans (step_stepStar (sR2 a b (d+a) e))
    apply stepStar_trans (ih (b+1) d e)
    ring_nf; finish

/-- Pure `R3` escalator: drain `a` into `c` (×2) and `e`. -/
theorem drainR3 : ∀ a c e, ((a,0,c,0,e):Q) [fm]⊢* (0,0,c+2*a,0,e+a) := by
  intro a; induction' a with a ih <;> intro c e
  · exact ⟨0, rfl⟩
  · step fm
    apply stepStar_trans (ih (c+2) (e+1))
    ring_nf; finish

/-- Settle after an `R5`: digest the injected `(a=1, c=2)` into `b` while draining `d`. -/
theorem settleS : ∀ B d e, ((1,B,2,d+5,e):Q) [fm]⊢* (0,B+3,0,d,e) := by
  intro B d e
  match B with
  | 0 =>
    step fm; step fm; step fm; step fm
    apply stepStar_trans (drainA 3 0 d e); ring_nf; finish
  | 1 =>
    step fm; step fm; step fm
    apply stepStar_trans (drainA 4 0 d e); ring_nf; finish
  | B+2 =>
    step fm; step fm
    apply stepStar_trans (drainA 5 B d e); ring_nf; finish

/-- One epoch: `R5` then settle removes `6` from `d`, adds `3` to `b`, spends one `e`. -/
theorem epoch : ∀ B d e, ((0,B,0,d+6,e+1):Q) [fm]⊢* (0,B+3,0,d,e) := by
  intro B d e
  apply stepStar_trans (step_stepStar (sR5 B (d+5) e))
  exact settleS B d e

/-- `q` full epochs. -/
theorem epochsN : ∀ q B r0 e, ((0,B,0,6*q+r0,e+q):Q) [fm]⊢* (0,B+3*q,0,r0,e) := by
  intro q; induction' q with q ih <;> intro B r0 e
  · simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add]; exact ⟨0, rfl⟩
  · rw [show 6*(q+1)+r0 = (6*q+r0)+6 from by ring, show e+(q+1) = (e+q)+1 from by ring]
    apply stepStar_trans (epoch B (6*q+r0) (e+q))
    apply stepStar_trans (ih (B+3) r0 e)
    ring_nf; finish

/-- Partial epoch for the `d = 2` residue. -/
theorem partial_r2 : ∀ B e, ((0,B+2,0,2,e+1):Q) [fm]⊢* (4,B+1,0,0,e) := by
  intro B e
  step fm; step fm; step fm
  exact step_stepStar (sR2 4 B 0 e)

/-- Partial epoch for the `d = 5` residue. -/
theorem partial_r5 : ∀ B e, ((0,B,0,5,e+1):Q) [fm]⊢* (1,B+2,0,0,e) := by
  intro B e
  match B with
  | 0 => step fm; step fm; step fm; step fm; step fm; step fm; step fm; finish
  | 1 => step fm; step fm; step fm; step fm; step fm; step fm; step fm; finish
  | B+2 =>
    step fm; step fm; step fm
    apply stepStar_trans (step_stepStar (sR2 4 B 3 e))
    apply stepStar_trans (step_stepStar (sR2 3 (B+1) 2 e))
    apply stepStar_trans (step_stepStar (sR2 2 (B+2) 1 e))
    exact step_stepStar (sR2 1 (B+3) 0 e)

/-- The `b`-drain: `(a+1,b,0,0,e) ⊢* (0,0,2(a+1)+3b,0,e+(a+1)+2b)`. -/
theorem phaseC : ∀ b a e, ((a+1,b,0,0,e):Q) [fm]⊢* (0,0,2*(a+1)+3*b,0,e+(a+1)+2*b) := by
  intro b
  induction' b using Nat.strongRecOn with b ih
  intro a e
  rcases b with _ | _ | b
  · apply stepStar_trans (drainR3 (a+1) 0 e); ring_nf; finish
  · step fm; step fm; step fm
    apply stepStar_trans (drainR3 (a+1) 3 (e+2)); ring_nf; finish
  · step fm; step fm; step fm
    apply stepStar_trans (ih b (by omega) (a+3) (e+1)); ring_nf; finish

/-- Canonical macro for `C = 6q+8` (i.e. `C ≡ 2 (mod 6)`, `q ≥ 0`). -/
theorem M0 : ∀ q g, ((0,0,6*q+8,0,q+2+g):Q) [fm]⊢⁺ (0,0,9*q+14,0,6*q+8+g) := by
  intro q g
  have hA : ((0,0,6*q+8,0,q+2+g):Q) [fm]⊢* (0,0,0,6*q+8,q+2+g) := phaseA (6*q+8) 0 (q+2+g)
  have hE : ((0,0,0,6*q+8,q+2+g):Q) [fm]⊢* (0,3*q+3,0,2,g+1) := by
    have h := epochsN (q+1) 0 2 (g+1)
    rw [show 6*(q+1)+2 = 6*q+8 from by ring, show (g+1)+(q+1) = q+2+g from by ring,
        show (0:ℕ)+3*(q+1) = 3*q+3 from by ring] at h
    exact h
  have hP : ((0,3*q+3,0,2,g+1):Q) [fm]⊢* (4,3*q+2,0,0,g) := by
    have h := partial_r2 (3*q+1) g
    rw [show (3*q+1)+2 = 3*q+3 from by ring, show (3*q+1)+1 = 3*q+2 from by ring] at h
    exact h
  have hC : ((4,3*q+2,0,0,g):Q) [fm]⊢* (0,0,9*q+14,0,6*q+8+g) := by
    have h := phaseC (3*q+2) 3 g
    rw [show 2*(3+1)+3*(3*q+2) = 9*q+14 from by ring,
        show g+(3+1)+2*(3*q+2) = 6*q+8+g from by ring] at h
    exact h
  have hstar := stepStar_trans (stepStar_trans (stepStar_trans hA hE) hP) hC
  exact stepStar_stepPlus hstar (by intro h; simp only [Prod.mk.injEq] at h; omega)

/-- Canonical macro for `C = 6q+5` (i.e. `C ≡ 5 (mod 6)`, `q ≥ 0`). -/
theorem M1 : ∀ q g, ((0,0,6*q+5,0,q+1+g):Q) [fm]⊢⁺ (0,0,9*q+8,0,6*q+5+g) := by
  intro q g
  have hA : ((0,0,6*q+5,0,q+1+g):Q) [fm]⊢* (0,0,0,6*q+5,q+1+g) := phaseA (6*q+5) 0 (q+1+g)
  have hE : ((0,0,0,6*q+5,q+1+g):Q) [fm]⊢* (0,3*q,0,5,g+1) := by
    have h := epochsN q 0 5 (g+1)
    rw [show (g+1)+q = q+1+g from by ring, show (0:ℕ)+3*q = 3*q from by ring] at h
    exact h
  have hP : ((0,3*q,0,5,g+1):Q) [fm]⊢* (1,3*q+2,0,0,g) := partial_r5 (3*q) g
  have hC : ((1,3*q+2,0,0,g):Q) [fm]⊢* (0,0,9*q+8,0,6*q+5+g) := by
    have h := phaseC (3*q+2) 0 g
    rw [show 2*(0+1)+3*(3*q+2) = 9*q+8 from by ring,
        show g+(0+1)+2*(3*q+2) = 6*q+5+g from by ring] at h
    exact h
  have hstar := stepStar_trans (stepStar_trans (stepStar_trans hA hE) hP) hC
  exact stepStar_stepPlus hstar (by intro h; simp only [Prod.mk.injEq] at h; omega)

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ((0,0,5,0,2):Q)) (by unfold c₀; execute fm 8)
  refine progress_nonhalt
    (P := fun q => ∃ C E, q = ((0,0,C,0,E):Q) ∧ C % 3 = 2 ∧ 5 ≤ C ∧ 2*C ≤ 5*E) ?_ ?_
  · rintro c ⟨C, E, rfl, hmod, hC5, hinv⟩
    rcases (show C % 6 = 2 ∨ C % 6 = 5 from by omega) with h6 | h6
    · obtain ⟨q, rfl⟩ : ∃ q, C = 6*q+8 := ⟨C/6 - 1, by omega⟩
      obtain ⟨g, rfl⟩ : ∃ g, E = q+2+g := ⟨E - (q+2), by omega⟩
      exact ⟨_, ⟨9*q+14, 6*q+8+g, rfl, by omega, by omega, by omega⟩, M0 q g⟩
    · obtain ⟨q, rfl⟩ : ∃ q, C = 6*q+5 := ⟨C/6, by omega⟩
      obtain ⟨g, rfl⟩ : ∃ g, E = q+1+g := ⟨E - (q+1), by omega⟩
      exact ⟨_, ⟨9*q+8, 6*q+5+g, rfl, by omega, by omega, by omega⟩, M1 q g⟩
  · exact ⟨5, 2, rfl, by omega, by omega, by omega⟩

end Sz23_694_unofficial_332
