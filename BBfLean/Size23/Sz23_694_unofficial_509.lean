import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #509: [7/15, 99/14, 484/3, 5/11, 21/2]

Vector representation:
```
 0 -1 -1  1  0
-1  2  0 -1  1
 2 -1  0  0  2
 0  0  1  0 -1
-1  1  0  1  0
```

This Fractran program doesn't halt.

The canonical family is `(a,0,0,0,e)`. From such a state `R4` first empties `e` into
`c` giving `(a,0,e,0,0)`; an `R5,R1` opening plus a repeated `R2,R1,R1` super-round
drains `c` by `2` per round (a small parity tail handles the last unit); then the
`R2,R3,R1` "middle" region drains the remaining registers to zero. That middle region
preserves the two conserved quantities `I1 = 2d+3b+c` and `I2 = 2d+5b+e` (registers in
the permuted layout) while a measure strictly decreases, so a single strong induction
lands on the next canonical state. The net map is
`(a,0,0,0,e) ⊢⁺ (a+e+4,0,0,0,3e+7)`, valid precisely when `2a ≥ e+2`; since
`2*(a+e+4) ≥ (3e+7)+2` follows from `2a ≥ e+2`, the guard is preserved (indeed `2a-e`
increases by one each cycle), so the orbit runs forever. This machine is the register
relabelling `a→b→c→d→a` of machine #398, so its proof is a verbatim port.

Author: Claude
Tokens used: 63538
-/

namespace Sz23_694_unofficial_509

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a+1, b, c, d+1, e⟩ => some ⟨a, b+2, c, d, e+1⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+2, b, c, d, e+2⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d+1, e⟩
  | _ => none

/-- Phase A (`R4` repeated): with `a`-slot fixed and empty middle, drain `e` into `c`. -/
theorem phaseA : ∀ e b d, (⟨d, 0, b, 0, e⟩ : Q) [fm]⊢* ⟨d, 0, b+e, 0, 0⟩ := by
  intro e
  induction e with
  | zero => intro b d; rw [show b+0 = b from by ring]; finish
  | succ e ih =>
    intro b d
    step fm
    have h := ih (b+1) d
    rw [show (b+1)+e = b+(e+1) from by ring] at h
    exact h

/-- Phase B (`R5,R1`): open the drain. -/
theorem phaseB : ∀ e0 d0, (⟨d0+1, 0, e0+1, 0, 0⟩ : Q) [fm]⊢⁺ ⟨d0, 0, e0, 2, 0⟩ := by
  intro e0 d0
  step fm
  step fm
  finish

/-- Super-round chain (`R2,R1,R1` repeated). -/
theorem roundChain : ∀ k B C D E,
    (⟨D+k, 0, B+2*k, C+1, E⟩ : Q) [fm]⊢* ⟨D, 0, B, (C+1)+k, E+k⟩ := by
  intro k
  induction k with
  | zero =>
    intro B C D E
    rw [show B+2*0 = B from by ring, show D+0 = D from by ring,
        show (C+1)+0 = C+1 from by ring, show E+0 = E from by ring]
    finish
  | succ k ih =>
    intro B C D E
    rw [show B+2*(k+1) = (B+2*k)+2 from by ring, show D+(k+1) = (D+k)+1 from by ring]
    step fm
    step fm
    step fm
    have h := ih B (C+1) D (E+1)
    rw [show (C+1)+1 = C+2 from by ring, show ((C+1)+1)+k = (C+1)+(k+1) from by ring,
        show (E+1)+k = E+(k+1) from by ring] at h
    exact h

/-- Parity tail (`R2,R1`): drain the last unit. -/
theorem tail : ∀ C D E, (⟨D+1, 0, 1, C+1, E⟩ : Q) [fm]⊢* ⟨D, 1, 0, C+1, E+1⟩ := by
  intro C D E
  step fm
  step fm
  finish

/-- Middle drain (`R2,R3,R1`): the conserved quantities `2*a+3*c+d` and `2*a+5*c+e`
(register values, in the permuted layout) are folded into the canonical target, using
strong induction on the measure `3*a+7*c`. -/
theorem stage2 : ∀ N, ∀ a c d e, 3*a+7*c = N → (a = 0 → c = 0 ∨ d ≥ 1) →
    (⟨d, a, 0, c, e⟩ : Q) [fm]⊢* ⟨2*a+3*c+d, 0, 0, 0, 2*a+5*c+e⟩ := by
  intro N
  induction' N using Nat.strongRecOn with N ih
  intro a c d e hN hsafe
  rcases a with _ | a
  · rcases c with _ | c
    · rw [show 2*0+3*0+d = d from by ring, show 2*0+5*0+e = e from by ring]; finish
    · have hd : d ≥ 1 := by rcases hsafe rfl with h | h <;> omega
      rcases d with _ | d
      · omega
      · step fm
        have h := ih (3*2+7*c) (by omega) 2 c d (e+1) rfl (by intro h; omega)
        rw [show 2*2+3*c+d = 2*0+3*(c+1)+(d+1) from by ring,
            show 2*2+5*c+(e+1) = 2*0+5*(c+1)+e from by ring] at h
        exact h
  · rcases c with _ | c
    · step fm
      have h := ih (3*a+7*0) (by omega) a 0 (d+2) (e+2) rfl (by intro _; left; rfl)
      rw [show 2*a+3*0+(d+2) = 2*(a+1)+3*0+d from by ring,
          show 2*a+5*0+(e+2) = 2*(a+1)+5*0+e from by ring] at h
      exact h
    · rcases d with _ | d
      · step fm
        have h := ih (3*a+7*(c+1)) (by omega) a (c+1) 2 (e+2) rfl (by intro _; right; omega)
        rw [show 2*a+3*(c+1)+2 = 2*(a+1)+3*(c+1)+0 from by ring,
            show 2*a+5*(c+1)+(e+2) = 2*(a+1)+5*(c+1)+e from by ring] at h
        exact h
      · step fm
        have h := ih (3*(a+3)+7*c) (by omega) (a+3) c d (e+1) rfl (by intro h; omega)
        rw [show 2*(a+3)+3*c+d = 2*(a+1)+3*(c+1)+(d+1) from by ring,
            show 2*(a+3)+5*c+(e+1) = 2*(a+1)+5*(c+1)+e from by ring] at h
        exact h

/-- Macro for odd `e = 2K+1`. -/
theorem macroOdd : ∀ K M,
    (⟨K+M+2, 0, 0, 0, 2*K+1⟩ : Q) [fm]⊢⁺ ⟨3*K+M+7, 0, 0, 0, 6*K+10⟩ := by
  intro K M
  have hA := phaseA (2*K+1) 0 (K+M+2)
  rw [show (0:ℕ)+(2*K+1) = 2*K+1 from by ring] at hA
  have hB := phaseB (2*K) (K+M+1)
  rw [show (K+M+1)+1 = K+M+2 from by ring] at hB
  have hR := roundChain K 0 1 (M+1) 0
  rw [show (0:ℕ)+2*K = 2*K from by ring, show (1+1)+K = K+2 from by ring,
      show (1:ℕ)+1 = 2 from by ring, show (M+1)+K = K+M+1 from by ring,
      show (0:ℕ)+K = K from by ring] at hR
  have hS := stage2 (3*0+7*(K+2)) 0 (K+2) (M+1) K rfl (by intro _; right; omega)
  rw [show 2*0+3*(K+2)+(M+1) = 3*K+M+7 from by ring,
      show 2*0+5*(K+2)+K = 6*K+10 from by ring] at hS
  exact stepStar_stepPlus_stepPlus hA
    (stepPlus_stepStar_stepPlus hB (stepStar_trans hR hS))

/-- Macro for even `e = 2K+2`. -/
theorem macroEven : ∀ K M,
    (⟨K+M+2, 0, 0, 0, 2*K+2⟩ : Q) [fm]⊢⁺ ⟨3*K+M+8, 0, 0, 0, 6*K+13⟩ := by
  intro K M
  have hA := phaseA (2*K+2) 0 (K+M+2)
  rw [show (0:ℕ)+(2*K+2) = 2*K+2 from by ring] at hA
  have hB := phaseB (2*K+1) (K+M+1)
  rw [show (2*K+1)+1 = 2*K+2 from by ring, show (K+M+1)+1 = K+M+2 from by ring] at hB
  have hR := roundChain K 1 1 (M+1) 0
  rw [show (1:ℕ)+2*K = 2*K+1 from by ring, show (1+1)+K = K+2 from by ring,
      show (1:ℕ)+1 = 2 from by ring, show (M+1)+K = K+M+1 from by ring,
      show (0:ℕ)+K = K from by ring] at hR
  have hT := tail (K+1) M K
  rw [show (K+1)+1 = K+2 from by ring] at hT
  have hS := stage2 (3*1+7*(K+2)) 1 (K+2) M (K+1) rfl (by intro h; omega)
  rw [show 2*1+3*(K+2)+M = 3*K+M+8 from by ring,
      show 2*1+5*(K+2)+(K+1) = 6*K+13 from by ring] at hS
  exact stepStar_stepPlus_stepPlus hA
    (stepPlus_stepStar_stepPlus hB (stepStar_trans hR (stepStar_trans hT hS)))

/-- The canonical macro `(a,0,0,0,e) ⊢⁺ (a+e+4,0,0,0,3e+7)` when `2a ≥ e+2`, `e ≥ 1`. -/
theorem main_trans : ∀ d e, 2*d ≥ e+2 → 1 ≤ e →
    (⟨d, 0, 0, 0, e⟩ : Q) [fm]⊢⁺ ⟨d+e+4, 0, 0, 0, 3*e+7⟩ := by
  intro d e hde he
  rcases Nat.even_or_odd' e with ⟨K, hK | hK⟩
  · obtain ⟨K1, rfl⟩ : ∃ K1, K = K1+1 := ⟨K-1, by omega⟩
    obtain ⟨M, rfl⟩ : ∃ M, d = K1+M+2 := ⟨d-K1-2, by omega⟩
    have h := macroEven K1 M
    rw [show K1+M+2+e+4 = 3*K1+M+8 from by rw [hK]; ring,
        show 3*e+7 = 6*K1+13 from by rw [hK]; ring,
        show e = 2*K1+2 from by rw [hK]; ring]
    exact h
  · obtain ⟨M, rfl⟩ : ∃ M, d = K+M+2 := ⟨d-K-2, by omega⟩
    have h := macroOdd K M
    rw [show K+M+2+e+4 = 3*K+M+7 from by rw [hK]; ring,
        show 3*e+7 = 6*K+10 from by rw [hK]; ring,
        show e = 2*K+1 from by rw [hK]]
    exact h

/-- Invariant: canonical state `(a,0,0,0,e)` with `2a ≥ e+2` and `e ≥ 1`. -/
def P : Q → Prop := fun q ↦ ∃ d e, q = (⟨d, 0, 0, 0, e⟩ : Q) ∧ 2*d ≥ e+2 ∧ 1 ≤ e

theorem progress : ∀ q, P q → ∃ q', P q' ∧ q [fm]⊢⁺ q' := by
  intro q hq
  obtain ⟨d, e, rfl, hde, he⟩ := hq
  exact ⟨⟨d+e+4, 0, 0, 0, 3*e+7⟩, ⟨d+e+4, 3*e+7, rfl, by omega, by omega⟩,
    main_trans d e hde he⟩

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨5, 0, 0, 0, 7⟩ : Q)) (by execute fm 5)
  exact progress_nonhalt P progress ⟨5, 7, rfl, by omega, by omega⟩
