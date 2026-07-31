import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #354: [4/45, 55/14, 297/2, 7/11, 5/7]

Vector representation:
```
 2 -2 -1  0  0
-1  0  1 -1  1
-1  3  0  0  1
 0  0  0  1 -1
 0  0  1 -1  0
```

This Fractran program doesn't halt.

The orbit is recurrent on the canonical family `C(e,b) = (0, b, 0, 0, e)` with `e ≥ 2` and
`b ≥ e+1`. Each canonical state runs an `R4` chain moving `e` into `d`, one `R5` producing a
`c`, an interleaved `R1/R2` "rounds" block (each round removes `2` from `b` and one unit of
`d` while pushing an `a`), possibly a pure-`R2` tail once `b` is exhausted, and finally a
`d = 0` cleanup (`R1/R3` competition, measure `a+3c` decreasing by one per step) that ends
back on a canonical state. The induced map is the clean affine odometer `e ↦ 2e`,
`b ↦ b+e+3`: `e` doubles forever (and the gap `b-e` grows by `3`), so the machine never halts.

Author: Claude
Tokens used: 244754
-/

namespace Sz23_694_unofficial_354

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+2, c+1, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d+1, e⟩ => some ⟨a, b, c+1, d, e+1⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+3, c, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+1, d, e⟩
  | _ => none

/-! ## Single-step helper lemmas (robust against symbolic discriminating registers). -/

/-- `R1`: consume two `b` and one `c`, produce two `a`. -/
theorem r1_step : ∀ a b c d e, (⟨a, b+2, c+1, d, e⟩ : Q) [fm]⊢ ⟨a+2, b, c, d, e⟩ := by
  intro a b c d e; rfl

/-- `R2` with `c = 0` (used inside the rounds block). -/
theorem r2_c0 : ∀ a b d e, (⟨a+1, b, 0, d+1, e⟩ : Q) [fm]⊢ ⟨a, b, 1, d, e+1⟩ := by
  intro a b d e; rcases b with _ | _ | b <;> rfl

/-- `R2` with `b = 0` (pure-`R2` tail). -/
theorem pr2_0 : ∀ a c d e, (⟨a+1, 0, c, d+1, e⟩ : Q) [fm]⊢ ⟨a, 0, c+1, d, e+1⟩ := by
  intro a c d e; rfl

/-- `R2` with `b = 1` (pure-`R2` tail). -/
theorem pr2_1 : ∀ a c d e, (⟨a+1, 1, c, d+1, e⟩ : Q) [fm]⊢ ⟨a, 1, c+1, d, e+1⟩ := by
  intro a c d e; rfl

/-- `R3` with `c = 0`, `d = 0`. -/
theorem r3_c0 : ∀ a b e, (⟨a+1, b, 0, 0, e⟩ : Q) [fm]⊢ ⟨a, b+3, 0, 0, e+1⟩ := by
  intro a b e; rcases b with _ | _ | b <;> rfl

/-- `R3` with `b = 0`, `d = 0`. -/
theorem r3_b0 : ∀ a c e, (⟨a+1, 0, c, 0, e⟩ : Q) [fm]⊢ ⟨a, 3, c, 0, e+1⟩ := by
  intro a c e; rfl

/-- `R3` with `b = 1`, `d = 0`. -/
theorem r3_b1 : ∀ a c e, (⟨a+1, 1, c, 0, e⟩ : Q) [fm]⊢ ⟨a, 4, c, 0, e+1⟩ := by
  intro a c e; rfl

/-- `R4`: move one unit of `e` into `d` (only registers `d`,`e` nonzero-relevant). -/
theorem r4_step : ∀ b d e, (⟨0, b, 0, d, e+1⟩ : Q) [fm]⊢ ⟨0, b, 0, d+1, e⟩ := by
  intro b d e; rcases b with _ | _ | b <;> rcases d with _ | d <;> rfl

/-- `R5`: turn one unit of `d` into `c` (when `a=c=e=0`). -/
theorem r5_step : ∀ b d, (⟨0, b, 0, d+1, 0⟩ : Q) [fm]⊢ ⟨0, b, 1, d, 0⟩ := by
  intro b d; rcases b with _ | _ | b <;> rfl

/-! ## Phase lemmas. -/

/-- Phase A: the `R4` chain moving `e` into `d`. -/
theorem phaseA_chain : ∀ e b d, (⟨0, b, 0, d, e⟩ : Q) [fm]⊢* ⟨0, b, 0, d+e, 0⟩ := by
  intro e
  induction e with
  | zero => intro b d; exact ⟨0, rfl⟩
  | succ e ih =>
    intro b d
    apply stepStar_trans (step_stepStar (r4_step b d e))
    rw [show d+(e+1) = (d+1)+e from by ring]
    exact ih b (d+1)

/-- Rounds block: each `R1/R2` round removes `2` from `b`, one from `d`, adds one to `a`,`e`. -/
theorem roundsChain : ∀ k a b d eR,
    (⟨a, 2*k+b, 1, k+d, eR⟩ : Q) [fm]⊢* ⟨a+k, b, 1, d, eR+k⟩ := by
  intro k
  induction k with
  | zero => intro a b d eR; simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero]; exact ⟨0, rfl⟩
  | succ k ih =>
    intro a b d eR
    rw [show 2*(k+1)+b = (2*k+b)+2 from by ring, show (k+1)+d = (k+d)+1 from by ring]
    apply stepStar_trans (step_stepStar (r1_step a (2*k+b) 0 ((k+d)+1) eR))
    apply stepStar_trans (step_stepStar (r2_c0 (a+1) (2*k+b) (k+d) eR))
    rw [show a+(k+1) = (a+1)+k from by ring, show eR+(k+1) = (eR+1)+k from by ring]
    exact ih (a+1) b d (eR+1)

/-- Pure-`R2` tail with `b = 0`. -/
theorem pureR2Chain0 : ∀ j a c eR,
    (⟨j+a, 0, c, j, eR⟩ : Q) [fm]⊢* ⟨a, 0, c+j, 0, eR+j⟩ := by
  intro j
  induction j with
  | zero => intro a c eR; simp only [Nat.zero_add]; exact ⟨0, rfl⟩
  | succ j ih =>
    intro a c eR
    rw [show (j+1)+a = (j+a)+1 from by ring]
    apply stepStar_trans (step_stepStar (pr2_0 (j+a) c j eR))
    rw [show c+(j+1) = (c+1)+j from by ring, show eR+(j+1) = (eR+1)+j from by ring]
    exact ih a (c+1) (eR+1)

/-- Pure-`R2` tail with `b = 1`. -/
theorem pureR2Chain1 : ∀ j a c eR,
    (⟨j+a, 1, c, j, eR⟩ : Q) [fm]⊢* ⟨a, 1, c+j, 0, eR+j⟩ := by
  intro j
  induction j with
  | zero => intro a c eR; simp only [Nat.zero_add]; exact ⟨0, rfl⟩
  | succ j ih =>
    intro a c eR
    rw [show (j+1)+a = (j+a)+1 from by ring]
    apply stepStar_trans (step_stepStar (pr2_1 (j+a) c j eR))
    rw [show c+(j+1) = (c+1)+j from by ring, show eR+(j+1) = (eR+1)+j from by ring]
    exact ih a (c+1) (eR+1)

/-- The `d = 0` cleanup: `R1/R3` competition. Measure `a+3c` strictly decreases; the
disjunction guarantees a rule fires unless the state is already `(0,·,0,0,·)`. -/
theorem subdrain : ∀ n a b c eR, a + 3*c = n → (1 ≤ a ∨ c = 0 ∨ 2 ≤ b) →
    (⟨a, b, c, 0, eR⟩ : Q) [fm]⊢* ⟨0, b+3*a+4*c, 0, 0, eR+a+2*c⟩ := by
  intro n
  induction' n using Nat.strongRecOn with n ih
  intro a b c eR hn hQ
  by_cases hR1 : 2 ≤ b ∧ 1 ≤ c
  · obtain ⟨B, rfl⟩ : ∃ B, b = B+2 := ⟨b-2, by omega⟩
    obtain ⟨C, rfl⟩ : ∃ C, c = C+1 := ⟨c-1, by omega⟩
    apply stepStar_trans (step_stepStar (r1_step a B C 0 eR))
    have key := ih (a+2 + 3*C) (by omega) (a+2) B C eR rfl (by omega)
    rw [show (B+2)+3*a+4*(C+1) = B+3*(a+2)+4*C from by ring,
        show eR+a+2*(C+1) = eR+(a+2)+2*C from by ring]
    exact key
  · by_cases ha : 1 ≤ a
    · obtain ⟨A, rfl⟩ : ∃ A, a = A+1 := ⟨a-1, by omega⟩
      by_cases hc : c = 0
      · subst hc
        apply stepStar_trans (step_stepStar (r3_c0 A b eR))
        have key := ih (A + 3*0) (by omega) A (b+3) 0 (eR+1) rfl (by omega)
        rw [show b+3*(A+1)+4*0 = (b+3)+3*A+4*0 from by ring,
            show eR+(A+1)+2*0 = (eR+1)+A+2*0 from by ring]
        exact key
      · have hb2 : b = 0 ∨ b = 1 := by omega
        rcases hb2 with rfl | rfl
        · apply stepStar_trans (step_stepStar (r3_b0 A c eR))
          have key := ih (A + 3*c) (by omega) A 3 c (eR+1) rfl (by omega)
          rw [show (0:ℕ)+3*(A+1)+4*c = 3+3*A+4*c from by ring,
              show eR+(A+1)+2*c = (eR+1)+A+2*c from by ring]
          exact key
        · apply stepStar_trans (step_stepStar (r3_b1 A c eR))
          have key := ih (A + 3*c) (by omega) A 4 c (eR+1) rfl (by omega)
          rw [show (1:ℕ)+3*(A+1)+4*c = 4+3*A+4*c from by ring,
              show eR+(A+1)+2*c = (eR+1)+A+2*c from by ring]
          exact key
    · have ha0 : a = 0 := by omega
      subst ha0
      have hc0 : c = 0 := by omega
      subst hc0
      rw [show b+3*0+4*0 = b from by ring, show eR+0+2*0 = eR from by ring]
      exact ⟨0, rfl⟩

/-! ## The canonical macro and the non-halting theorem. -/

/-- One canonical macro step: `e ↦ 2e`, `b ↦ b+e+3`, valid for all `e ≥ 2`, `b ≥ e+1`. -/
theorem macroStep : ∀ e b0, 2 ≤ e → e+1 ≤ b0 →
    (⟨0, b0, 0, 0, e⟩ : Q) [fm]⊢⁺ ⟨0, b0+e+3, 0, 0, 2*e⟩ := by
  intro e b0 he hb
  obtain ⟨d0, rfl⟩ : ∃ d0, e = d0 + 1 := ⟨e-1, by omega⟩
  apply stepStar_stepPlus_stepPlus (phaseA_chain (d0+1) b0 0)
  rw [Nat.zero_add]
  apply step_stepStar_stepPlus (r5_step b0 d0)
  rcases Nat.lt_or_ge b0 (2*d0) with hcase | hcase
  · -- Case B: `b` runs out first.
    rcases Nat.even_or_odd' b0 with ⟨m, rfl | rfl⟩
    · obtain ⟨s, rfl⟩ : ∃ s, d0 = m + s := ⟨d0 - m, by omega⟩
      obtain ⟨p, rfl⟩ : ∃ p, m = s + p := ⟨m - s, by omega⟩
      apply stepStar_trans (roundsChain (s+p) 0 0 s 0)
      simp only [Nat.zero_add]
      apply stepStar_trans (pureR2Chain0 s p 1 (s+p))
      have key := subdrain (p + 3*(1+s)) p 0 (1+s) ((s+p)+s) rfl (Or.inl (by omega))
      rw [show (2*(s+p))+((s+p)+s+1)+3 = 0+3*p+4*(1+s) from by ring,
          show 2*((s+p)+s+1) = ((s+p)+s)+p+2*(1+s) from by ring]
      exact key
    · obtain ⟨s, rfl⟩ : ∃ s, d0 = m + s := ⟨d0 - m, by omega⟩
      obtain ⟨p, rfl⟩ : ∃ p, m = s + p := ⟨m - s, by omega⟩
      apply stepStar_trans (roundsChain (s+p) 0 1 s 0)
      simp only [Nat.zero_add]
      apply stepStar_trans (pureR2Chain1 s p 1 (s+p))
      have key := subdrain (p + 3*(1+s)) p 1 (1+s) ((s+p)+s) rfl (Or.inl (by omega))
      rw [show (2*(s+p)+1)+((s+p)+s+1)+3 = 1+3*p+4*(1+s) from by ring,
          show 2*((s+p)+s+1) = ((s+p)+s)+p+2*(1+s) from by ring]
      exact key
  · -- Case A: `d` runs out first.
    obtain ⟨r, rfl⟩ : ∃ r, b0 = 2*d0 + r := ⟨b0 - 2*d0, by omega⟩
    apply stepStar_trans (roundsChain d0 0 r 0 0)
    simp only [Nat.zero_add]
    have key := subdrain (d0 + 3*1) d0 r 1 d0 rfl (Or.inl (by omega))
    rw [show (2*d0+r)+(d0+1)+3 = r+3*d0+4*1 from by ring,
        show 2*(d0+1) = d0+d0+2*1 from by ring]
    exact key

/-- Canonical family: `(0, b, 0, 0, e)` with `e = E+2 ≥ 2` and `b = E+3+G ≥ e+1`. -/
def Cf : ℕ × ℕ → Q := fun p ↦ ⟨0, p.1+3+p.2, 0, 0, p.1+2⟩

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨0, 7, 0, 0, 2⟩ : Q)) (by execute fm 6)
  apply progress_nonhalt_simple (fm := fm) Cf (0, 4)
  intro i
  obtain ⟨E, G⟩ := i
  refine ⟨(2*E+2, G+3), ?_⟩
  show (⟨0, E+3+G, 0, 0, E+2⟩ : Q) [fm]⊢⁺ ⟨0, (2*E+2)+3+(G+3), 0, 0, (2*E+2)+2⟩
  have h := macroStep (E+2) (E+3+G) (by omega) (by omega)
  rw [show (2*E+2)+3+(G+3) = (E+3+G)+(E+2)+3 from by ring,
      show (2*E+2)+2 = 2*(E+2) from by ring]
  exact h

end Sz23_694_unofficial_354
