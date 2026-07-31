import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #584: [8/15, 99/14, 275/2, 7/11, 3/7]

Vector representation:
```
 3 -1 -1  0  0
-1  2  0 -1  1
-1  0  2  0  1
 0  0  0  1 -1
 0  1  0 -1  0
```

This Fractran program doesn't halt. The reachable orbit passes through canonical
states `(0,0,C,0,E)` (only the primes for `c` and `e` loaded) obeying the clean
affine recurrence `E ↦ 6E-3`, `C ↦ C+8E-3`, starting from `(0,0,2,0,1)`. Each round
first drains `E` into register `d` (rule R4 moves one unit of `e` to one unit of
`d`, giving `d = E`), then opens with `R5,R1` and runs an interleaved excursion
whose conserved quantities `K = 2a+5b+c+8d` and `J = a+3b+6d+e` pin down the next
canonical state `(0,0,K,0,J)`. The excursion is a single strong-induction drain on
the measure `a+4b+8d` (which drops by exactly one per R1/R2/R3 step) over the closed
region `a+2c ≥ d+1` (equivalently `C ≥ E`), plus a structural guard `1 ≤ a ∨ 1 ≤ b ∨
d = 0` that keeps a firing rule available. This machine is identical to #344 except
rule R1 pumps register `a` by 3 instead of 2 (fraction 8/15 rather than 4/15), which
only rescales the conserved quantities and the drain measure. The recurrence region
`C ≥ E ≥ 1` is closed (`C' - E' = C + 2E ≥ 0`) and contains the initial state, so `C`
and `E` grow without bound and the machine loops forever.

Author: Claude (Opus 4.8)
Tokens used: 55164
-/

namespace Sz23_694_unofficial_584

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+3, b, c, d, e⟩
  | ⟨a+1, b, c, d+1, e⟩ => some ⟨a, b+2, c, d, e+1⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+2, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+1, c, d, e⟩
  | _ => none

/-- R1: `b,c ≥ 1`, pumps `a` by 3. -/
theorem R1step : ∀ a b c d e, ((a, b+1, c+1, d, e) : Q) [fm]⊢ (a+3, b, c, d, e) := by
  intro a b c d e; rfl

/-- R2 with `b = 0` (so R1 cannot fire). -/
theorem R2step_b0 : ∀ a c d e, ((a+1, 0, c, d+1, e) : Q) [fm]⊢ (a, 2, c, d, e+1) := by
  intro a c d e; rcases c <;> rfl

/-- R2 with `c = 0` (so R1 cannot fire regardless of `b`). -/
theorem R2step_c0 : ∀ a b d e, ((a+1, b, 0, d+1, e) : Q) [fm]⊢ (a, b+2, 0, d, e+1) := by
  intro a b d e; rcases b <;> rfl

/-- R3 with `b = 0`, `d = 0`, draining `a` into `c`. -/
theorem R3step_b0 : ∀ a c e, ((a+1, 0, c, 0, e) : Q) [fm]⊢ (a, 0, c+2, 0, e+1) := by
  intro a c e; rcases c <;> rfl

/-- R3 with `c = 0`, `d = 0`, refilling `c` from `a`. -/
theorem R3step_c0 : ∀ a b e, ((a+1, b, 0, 0, e) : Q) [fm]⊢ (a, b, 2, 0, e+1) := by
  intro a b e; rcases b <;> rfl

/-- R4 step: move one unit from `e` to `d` (used only when `a = b = 0`). -/
theorem R4step : ∀ c d e, ((0, 0, c, d, e+1) : Q) [fm]⊢ (0, 0, c, d+1, e) := by
  intro c d e; rcases d <;> rcases c <;> rfl

/-- R5 step: `d ≥ 1`, `e = 0`, move one unit from `d` to `b`. -/
theorem R5step : ∀ c d, ((0, 0, c, d+1, 0) : Q) [fm]⊢ (0, 1, c, d, 0) := by
  intro c d; rcases c <;> rfl

/-- Phase A: drain `e` into `d`. -/
theorem R4chain : ∀ n c d e, ((0, 0, c, d, e+n) : Q) [fm]⊢* (0, 0, c, d+n, e) := by
  intro n; induction' n with n ih <;> intro c d e
  · simp only [Nat.add_zero]; finish
  · rw [show e+(n+1) = (e+n)+1 from by ring]
    refine stepStar_trans (step_stepStar (R4step c d (e+n))) ?_
    rw [show d+(n+1) = (d+1)+n from by ring]
    exact ih c (d+1) e

/-- The interleaved excursion. Rules R1/R2/R3 preserve `K = 2a+5b+c+8d` and
`J = a+3b+6d+e`, and each drops the measure `a+4b+8d` by exactly one. Over the closed
region `a+2c ≥ d+1` (with the structural guard `1 ≤ a ∨ 1 ≤ b ∨ d = 0`) the orbit
lands on the canonical state `(0,0,K,0,J)`. -/
theorem drain : ∀ M a b c d e, a+4*b+8*d ≤ M → a+2*c ≥ d+1 → (1 ≤ a ∨ 1 ≤ b ∨ d = 0) →
    ((a, b, c, d, e) : Q) [fm]⊢* (0, 0, 2*a+5*b+c+8*d, 0, a+3*b+6*d+e) := by
  intro M
  induction M with
  | zero =>
    intro a b c d e hM _ _
    obtain ⟨ha, hb, hd⟩ : a = 0 ∧ b = 0 ∧ d = 0 := by omega
    subst ha; subst hb; subst hd
    rw [show 2*0+5*0+c+8*0 = c from by ring, show 0+3*0+6*0+e = e from by ring]; finish
  | succ M ih =>
    intro a b c d e hM hinv hstr
    by_cases hT : a = 0 ∧ b = 0 ∧ d = 0
    · obtain ⟨ha, hb, hd⟩ := hT; subst ha; subst hb; subst hd
      rw [show 2*0+5*0+c+8*0 = c from by ring, show 0+3*0+6*0+e = e from by ring]; finish
    · by_cases hbc : 1 ≤ b ∧ 1 ≤ c
      · obtain ⟨hb1, hc1⟩ := hbc
        obtain ⟨b', rfl⟩ : ∃ k, b = k+1 := ⟨b-1, by omega⟩
        obtain ⟨c', rfl⟩ : ∃ k, c = k+1 := ⟨c-1, by omega⟩
        refine stepStar_trans (step_stepStar (R1step a b' c' d e)) ?_
        rw [show 2*a+5*(b'+1)+(c'+1)+8*d = 2*(a+3)+5*b'+c'+8*d from by ring,
            show a+3*(b'+1)+6*d+e = (a+3)+3*b'+6*d+e from by ring]
        exact ih (a+3) b' c' d e (by omega) (by omega) (by omega)
      · have ha1 : 1 ≤ a := by
          by_contra h
          have ha0 : a = 0 := by omega
          subst ha0; omega
        obtain ⟨a', rfl⟩ : ∃ k, a = k+1 := ⟨a-1, by omega⟩
        by_cases hd : 1 ≤ d
        · obtain ⟨d', rfl⟩ : ∃ k, d = k+1 := ⟨d-1, by omega⟩
          rcases (by omega : b = 0 ∨ c = 0) with hb0 | hc0
          · subst hb0
            refine stepStar_trans (step_stepStar (R2step_b0 a' c d' e)) ?_
            rw [show 2*(a'+1)+5*0+c+8*(d'+1) = 2*a'+5*2+c+8*d' from by ring,
                show (a'+1)+3*0+6*(d'+1)+e = a'+3*2+6*d'+(e+1) from by ring]
            exact ih a' 2 c d' (e+1) (by omega) (by omega) (by omega)
          · subst hc0
            refine stepStar_trans (step_stepStar (R2step_c0 a' b d' e)) ?_
            rw [show 2*(a'+1)+5*b+0+8*(d'+1) = 2*a'+5*(b+2)+0+8*d' from by ring,
                show (a'+1)+3*b+6*(d'+1)+e = a'+3*(b+2)+6*d'+(e+1) from by ring]
            exact ih a' (b+2) 0 d' (e+1) (by omega) (by omega) (by omega)
        · have hd0 : d = 0 := by omega
          subst hd0
          rcases (by omega : b = 0 ∨ c = 0) with hb0 | hc0
          · subst hb0
            refine stepStar_trans (step_stepStar (R3step_b0 a' c e)) ?_
            rw [show 2*(a'+1)+5*0+c+8*0 = 2*a'+5*0+(c+2)+8*0 from by ring,
                show (a'+1)+3*0+6*0+e = a'+3*0+6*0+(e+1) from by ring]
            exact ih a' 0 (c+2) 0 (e+1) (by omega) (by omega) (by omega)
          · subst hc0
            refine stepStar_trans (step_stepStar (R3step_c0 a' b e)) ?_
            rw [show 2*(a'+1)+5*b+0+8*0 = 2*a'+5*b+2+8*0 from by ring,
                show (a'+1)+3*b+6*0+e = a'+3*b+6*0+(e+1) from by ring]
            exact ih a' b 2 0 (e+1) (by omega) (by omega) (by omega)

/-- One canonical macro-step for the recurrence `C ↦ C+8E-3`, `E ↦ 6E-3`, written
with `C = Ep+1+g` and `E = Ep+1` (so `C ≥ E ≥ 1` is automatic). -/
theorem macro_step : ∀ Ep g,
    ((0, 0, Ep+1+g, 0, Ep+1) : Q) [fm]⊢⁺ (0, 0, 9*Ep+g+6, 0, 6*Ep+3) := by
  intro Ep g
  have pA : ((0, 0, Ep+1+g, 0, Ep+1) : Q) [fm]⊢* (0, 0, Ep+1+g, Ep+1, 0) := by
    have := R4chain (Ep+1) (Ep+1+g) 0 0; simpa using this
  have pR5 : ((0, 0, Ep+1+g, Ep+1, 0) : Q) [fm]⊢ (0, 1, Ep+1+g, Ep, 0) := R5step (Ep+1+g) Ep
  have pR1 : ((0, 1, Ep+1+g, Ep, 0) : Q) [fm]⊢ (3, 0, Ep+g, Ep, 0) := by
    have h := R1step 0 0 (Ep+g) Ep 0
    rw [show (Ep+g)+1 = Ep+1+g from by ring] at h; simpa using h
  have pDrain : ((3, 0, Ep+g, Ep, 0) : Q) [fm]⊢* (0, 0, 9*Ep+g+6, 0, 6*Ep+3) := by
    have h := drain (3+4*0+8*Ep) 3 0 (Ep+g) Ep 0 (by omega) (by omega) (by omega)
    rw [show 2*3+5*0+(Ep+g)+8*Ep = 9*Ep+g+6 from by ring,
        show 3+3*0+6*Ep+0 = 6*Ep+3 from by ring] at h
    exact h
  exact stepStar_stepPlus_stepPlus pA
    (step_stepPlus_stepPlus pR5 (step_stepStar_stepPlus pR1 pDrain))

theorem nonhalt : ¬halts fm c₀ := by
  have hboot : c₀ [fm]⊢* ((0, 0, 2, 0, 1) : Q) := ⟨1, rfl⟩
  apply stepStar_not_halts_not_halts hboot
  apply progress_nonhalt_simple (C := fun p : ℕ × ℕ => ((0, 0, p.1+1+p.2, 0, p.1+1) : Q)) (0, 1)
  intro p
  obtain ⟨Ep, g⟩ := p
  refine ⟨(6*Ep+2, 3*Ep+g+3), ?_⟩
  show ((0, 0, Ep+1+g, 0, Ep+1) : Q) [fm]⊢⁺ (0, 0, (6*Ep+2)+1+(3*Ep+g+3), 0, (6*Ep+2)+1)
  rw [show (6*Ep+2)+1+(3*Ep+g+3) = 9*Ep+g+6 from by ring, show (6*Ep+2)+1 = 6*Ep+3 from by ring]
  exact macro_step Ep g

end Sz23_694_unofficial_584
