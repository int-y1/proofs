import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #336: [4/15, 441/22, 175/2, 11/7, 3/11]

Vector representation:
```
 2 -1 -1  0  0
-1  2  0  2 -1
-1  0  2  1  0
 0  0  0 -1  1
 0  1  0  0 -1
```

This Fractran program doesn't halt. The reachable orbit passes through canonical
states `(0,0,C,0,E)` (only the primes for `c` and `e` loaded) obeying the clean
affine recurrence `E ↦ 5E-3`, `C ↦ C+4E-1`, starting from `(0,0,2,0,1)`. Each round
opens with `R5,R1` and then runs an interleaved excursion using only rules
`R1,R2,R3`, which conserve the two quantities `I₁ = a+2b+d+5e` and
`I₂ = 2a+3b+c+4e`; those pin the excursion's landing state to `(0,0,I₂,I₁,0)`. The
excursion is discharged by a single strong-induction drain on the measure
`a+3b+6e` (which drops by exactly one per `R1/R2/R3` step) over the closed region
`a+c ≥ e+1 ∧ (a+b ≥ 1 ∨ e = 0)`, so no residue split is needed; a final `R4` chain
drains `d` back into `e`. The recurrence region `C ≥ E ≥ 1` is closed and contains
the initial state, so `C` and `E` grow without bound and the machine loops forever.

Author: Claude (Opus 4.8)
Tokens used: 152188
-/

namespace Sz23_694_unofficial_336

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d, e+1⟩ => some ⟨a, b+2, c, d+2, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+2, d+1, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b+1, c, d, e⟩
  | _ => none

/-- R1: `b,c ≥ 1`, pumps `a`. -/
theorem R1step : ∀ a b c d e, ((a, b+1, c+1, d, e) : Q) [fm]⊢ (a+2, b, c, d, e) := by
  intro a b c d e; rfl

/-- R2 with `b = 0` (so R1 cannot fire). -/
theorem R2step_b0 : ∀ a c d e, ((a+1, 0, c, d, e+1) : Q) [fm]⊢ (a, 2, c, d+2, e) := by
  intro a c d e; rcases c <;> rfl

/-- R2 with `c = 0` (so R1 cannot fire regardless of `b`). -/
theorem R2step_c0 : ∀ a b d e, ((a+1, b, 0, d, e+1) : Q) [fm]⊢ (a, b+2, 0, d+2, e) := by
  intro a b d e; rcases b <;> rfl

/-- R3 with `b = 0`, `e = 0`, draining `a` into `c`. -/
theorem R3step_b0 : ∀ a c d, ((a+1, 0, c, d, 0) : Q) [fm]⊢ (a, 0, c+2, d+1, 0) := by
  intro a c d; rcases c <;> rfl

/-- R3 with `c = 0`, `e = 0`, refilling `c` from `a`. -/
theorem R3step_c0 : ∀ a b d, ((a+1, b, 0, d, 0) : Q) [fm]⊢ (a, b, 2, d+1, 0) := by
  intro a b d; rcases b <;> rfl

/-- R4 step: move one unit from `d` to `e` (used only when `a = b = 0`). -/
theorem R4step : ∀ c d e, ((0, 0, c, d+1, e) : Q) [fm]⊢ (0, 0, c, d, e+1) := by
  intro c d e; rcases c <;> rcases e <;> rfl

/-- R5 step: `e ≥ 1`, `d = 0`, move one unit from `e` to `b`. -/
theorem R5step : ∀ c e, ((0, 0, c, 0, e+1) : Q) [fm]⊢ (0, 1, c, 0, e) := by
  intro c e; rcases c <;> rfl

/-- Phase C: drain `d` into `e`. -/
theorem R4chain : ∀ n c e, ((0, 0, c, n, e) : Q) [fm]⊢* (0, 0, c, 0, e+n) := by
  intro n; induction' n with n ih <;> intro c e
  · simp only [Nat.add_zero]; finish
  · refine stepStar_trans (step_stepStar (R4step c n e)) ?_
    rw [show e+(n+1) = (e+1)+n from by ring]
    exact ih c (e+1)

/-- The interleaved excursion. Rules R1/R2/R3 preserve `I₁ = a+2b+d+5e` and
`I₂ = 2a+3b+c+4e`, and each drops the measure `a+3b+6e` by exactly one, so from any
state in the closed region `a+c ≥ e+1 ∧ (a+b ≥ 1 ∨ e = 0)` the orbit lands on the
canonical state `(0,0,I₂,I₁,0)`. -/
theorem drain : ∀ M a b c d e, a+3*b+6*e ≤ M → a+c ≥ e+1 → (a+b ≥ 1 ∨ e = 0) →
    ((a, b, c, d, e) : Q) [fm]⊢* (0, 0, 2*a+3*b+c+4*e, a+2*b+d+5*e, 0) := by
  intro M
  induction M with
  | zero =>
    intro a b c d e hM _ _
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    have he : e = 0 := by omega
    subst ha; subst hb; subst he
    rw [show 2*0+3*0+c+4*0 = c from by ring, show 0+2*0+d+5*0 = d from by ring]; finish
  | succ M ih =>
    intro a b c d e hM hac hab
    by_cases hT : a = 0 ∧ b = 0 ∧ e = 0
    · obtain ⟨ha, hb, he⟩ := hT; subst ha; subst hb; subst he
      rw [show 2*0+3*0+c+4*0 = c from by ring, show 0+2*0+d+5*0 = d from by ring]; finish
    · by_cases hbc : 1 ≤ b ∧ 1 ≤ c
      · obtain ⟨hb1, hc1⟩ := hbc
        obtain ⟨b', rfl⟩ : ∃ k, b = k+1 := ⟨b-1, by omega⟩
        obtain ⟨c', rfl⟩ : ∃ k, c = k+1 := ⟨c-1, by omega⟩
        refine stepStar_trans (step_stepStar (R1step a b' c' d e)) ?_
        rw [show 2*a+3*(b'+1)+(c'+1)+4*e = 2*(a+2)+3*b'+c'+4*e from by ring,
            show a+2*(b'+1)+d+5*e = (a+2)+2*b'+d+5*e from by ring]
        exact ih (a+2) b' c' d e (by omega) (by omega) (Or.inl (by omega))
      · have ha1 : 1 ≤ a := by
          rcases Nat.eq_zero_or_pos a with h0 | h0
          · subst h0
            exfalso
            have hc : 1 ≤ c := by omega
            have hb0 : b = 0 := by by_contra hbne; exact hbc ⟨by omega, hc⟩
            have he0 : e = 0 := by rcases hab with h | h <;> omega
            exact hT ⟨rfl, hb0, he0⟩
          · exact h0
        obtain ⟨a', rfl⟩ : ∃ k, a = k+1 := ⟨a-1, by omega⟩
        by_cases he : 1 ≤ e
        · obtain ⟨e', rfl⟩ : ∃ k, e = k+1 := ⟨e-1, by omega⟩
          rcases (by omega : b = 0 ∨ c = 0) with hb0 | hc0
          · subst hb0
            refine stepStar_trans (step_stepStar (R2step_b0 a' c d e')) ?_
            rw [show 2*(a'+1)+3*0+c+4*(e'+1) = 2*a'+3*2+c+4*e' from by ring,
                show (a'+1)+2*0+d+5*(e'+1) = a'+2*2+(d+2)+5*e' from by ring]
            exact ih a' 2 c (d+2) e' (by omega) (by omega) (Or.inl (by omega))
          · subst hc0
            refine stepStar_trans (step_stepStar (R2step_c0 a' b d e')) ?_
            rw [show 2*(a'+1)+3*b+0+4*(e'+1) = 2*a'+3*(b+2)+0+4*e' from by ring,
                show (a'+1)+2*b+d+5*(e'+1) = a'+2*(b+2)+(d+2)+5*e' from by ring]
            exact ih a' (b+2) 0 (d+2) e' (by omega) (by omega) (Or.inl (by omega))
        · have he0 : e = 0 := by omega
          subst he0
          rcases (by omega : b = 0 ∨ c = 0) with hb0 | hc0
          · subst hb0
            refine stepStar_trans (step_stepStar (R3step_b0 a' c d)) ?_
            rw [show 2*(a'+1)+3*0+c+4*0 = 2*a'+3*0+(c+2)+4*0 from by ring,
                show (a'+1)+2*0+d+5*0 = a'+2*0+(d+1)+5*0 from by ring]
            exact ih a' 0 (c+2) (d+1) 0 (by omega) (by omega) (Or.inr rfl)
          · subst hc0
            refine stepStar_trans (step_stepStar (R3step_c0 a' b d)) ?_
            rw [show 2*(a'+1)+3*b+0+4*0 = 2*a'+3*b+2+4*0 from by ring,
                show (a'+1)+2*b+d+5*0 = a'+2*b+(d+1)+5*0 from by ring]
            exact ih a' b 2 (d+1) 0 (by omega) (by omega) (Or.inr rfl)

/-- One canonical macro-step for the recurrence `C ↦ C+4E-1`, `E ↦ 5E-3`, written
with `C = Em+1+g` and `E = Em+1` (so `C ≥ E ≥ 1` is automatic). -/
theorem macro_step : ∀ Em g,
    ((0, 0, Em+1+g, 0, Em+1) : Q) [fm]⊢⁺ (0, 0, 5*Em+g+4, 0, 5*Em+2) := by
  intro Em g
  have p5 : ((0, 0, Em+1+g, 0, Em+1) : Q) [fm]⊢ (0, 1, Em+1+g, 0, Em) := R5step (Em+1+g) Em
  have p1 : ((0, 1, Em+1+g, 0, Em) : Q) [fm]⊢ (2, 0, Em+g, 0, Em) := by
    have h := R1step 0 0 (Em+g) 0 Em
    rw [show (Em+g)+1 = Em+1+g from by ring] at h; simpa using h
  have pd : ((2, 0, Em+g, 0, Em) : Q) [fm]⊢* (0, 0, 5*Em+g+4, 5*Em+2, 0) := by
    have h := drain (2+3*0+6*Em) 2 0 (Em+g) 0 Em (by omega) (by omega) (Or.inl (by omega))
    rw [show 2*2+3*0+(Em+g)+4*Em = 5*Em+g+4 from by ring,
        show 2+2*0+0+5*Em = 5*Em+2 from by ring] at h
    exact h
  have p4 : ((0, 0, 5*Em+g+4, 5*Em+2, 0) : Q) [fm]⊢* (0, 0, 5*Em+g+4, 0, 5*Em+2) := by
    have h := R4chain (5*Em+2) (5*Em+g+4) 0
    rw [show (0:ℕ)+(5*Em+2) = 5*Em+2 from by ring] at h; exact h
  exact step_stepPlus_stepPlus p5 (step_stepStar_stepPlus p1 (stepStar_trans pd p4))

theorem nonhalt : ¬halts fm c₀ := by
  have hboot : c₀ [fm]⊢* ((0, 0, 2, 0, 1) : Q) := ⟨2, rfl⟩
  apply stepStar_not_halts_not_halts hboot
  apply progress_nonhalt_simple (C := fun p : ℕ × ℕ => ((0, 0, p.1+1+p.2, 0, p.1+1) : Q)) (0, 1)
  intro p
  obtain ⟨Em, g⟩ := p
  refine ⟨(5*Em+1, g+2), ?_⟩
  show ((0, 0, Em+1+g, 0, Em+1) : Q) [fm]⊢⁺ (0, 0, (5*Em+1)+1+(g+2), 0, (5*Em+1)+1)
  rw [show (5*Em+1)+1+(g+2) = 5*Em+g+4 from by ring, show (5*Em+1)+1 = 5*Em+2 from by ring]
  exact macro_step Em g

end Sz23_694_unofficial_336
