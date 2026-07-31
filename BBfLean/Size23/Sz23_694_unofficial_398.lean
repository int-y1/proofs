import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #398: [5/6, 44/35, 5929/2, 3/11, 10/7]

Vector representation:
```
-1 -1  1  0  0
 2  0 -1 -1  1
-1  0  0  2  2
 0  1  0  0 -1
 1  0  1 -1  0
```

This Fractran program doesn't halt.

The canonical family is `(0,0,0,d,e)`. From such a state `R4` first empties `e` into
`b` giving `(0,e,0,d,0)`; an `R5,R1` opening plus a repeated `R2,R1,R1` super-round
drains `b` by `2` per round (a small parity tail handles the last unit); then the
`R1,R2,R3` "middle" region drains the remaining registers to zero. That middle region
preserves the two conserved quantities `I1 = 2a+3c+d` and `I2 = 2a+5c+e` while the
measure `3a+7c` strictly decreases, so a single strong induction lands on the next
canonical state `(0,0,0,I1,I2)`. The net map is `(0,0,0,d,e) ⊢⁺ (0,0,0,d+e+4,3e+7)`,
which is valid precisely when `2d ≥ e+2`; since `2*(d+e+4) ≥ (3e+7)+2` follows from
`2d ≥ e+2`, the guard is preserved (indeed `2d-e` increases by one each cycle), so the
orbit runs forever.

Author: Claude
Tokens used: 186040
-/

namespace Sz23_694_unofficial_398

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a+2, b, c, d, e+1⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+2, e+2⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a+1, b, c+1, d, e⟩
  | _ => none

/-- Phase A (`R4` repeated): with `a = c = 0`, empty `e` into `b`. -/
theorem phaseA : ∀ e b d, (⟨0, b, 0, d, e⟩ : Q) [fm]⊢* ⟨0, b+e, 0, d, 0⟩ := by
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
theorem phaseB : ∀ e0 d0, (⟨0, e0+1, 0, d0+1, 0⟩ : Q) [fm]⊢⁺ ⟨0, e0, 2, d0, 0⟩ := by
  intro e0 d0
  step fm
  step fm
  finish

/-- Super-round chain (`R2,R1,R1` repeated): each round removes `2` from `b`, adds `1`
to `c`, removes `1` from `d`, adds `1` to `e`. -/
theorem roundChain : ∀ k B C D E,
    (⟨0, B+2*k, C+1, D+k, E⟩ : Q) [fm]⊢* ⟨0, B, (C+1)+k, D, E+k⟩ := by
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

/-- Parity tail (`R2,R1`): drain the last unit of `b`. -/
theorem tail : ∀ C D E, (⟨0, 1, C+1, D+1, E⟩ : Q) [fm]⊢* ⟨1, 0, C+1, D, E+1⟩ := by
  intro C D E
  step fm
  step fm
  finish

/-- Middle drain (`R1,R2,R3`): with `b = 0`, the conserved quantities `2a+3c+d` and
`2a+5c+e` are folded into `(d,e)`, using strong induction on the measure `3a+7c`. The
safety condition `a = 0 → c = 0 ∨ d ≥ 1` rules out the stuck configuration. -/
theorem stage2 : ∀ N, ∀ a c d e, 3*a+7*c = N → (a = 0 → c = 0 ∨ d ≥ 1) →
    (⟨a, 0, c, d, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, 2*a+3*c+d, 2*a+5*c+e⟩ := by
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
    (⟨0, 0, 0, K+M+2, 2*K+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 3*K+M+7, 6*K+10⟩ := by
  intro K M
  have hA := phaseA (2*K+1) 0 (K+M+2)
  rw [show (0:ℕ)+(2*K+1) = 2*K+1 from by ring] at hA
  -- hA : (0,0,0,K+M+2,2K+1) ⊢* (0,2K+1,0,K+M+2,0)
  have hB := phaseB (2*K) (K+M+1)
  rw [show (K+M+1)+1 = K+M+2 from by ring] at hB
  -- hB : (0,2K+1,0,K+M+2,0) ⊢⁺ (0,2K,2,K+M+1,0)
  have hR := roundChain K 0 1 (M+1) 0
  rw [show (0:ℕ)+2*K = 2*K from by ring, show (1+1)+K = K+2 from by ring,
      show (1:ℕ)+1 = 2 from by ring, show (M+1)+K = K+M+1 from by ring,
      show (0:ℕ)+K = K from by ring] at hR
  -- hR : (0,2K,2,K+M+1,0) ⊢* (0,0,K+2,M+1,K)
  have hS := stage2 (3*0+7*(K+2)) 0 (K+2) (M+1) K rfl (by intro _; right; omega)
  rw [show 2*0+3*(K+2)+(M+1) = 3*K+M+7 from by ring,
      show 2*0+5*(K+2)+K = 6*K+10 from by ring] at hS
  -- hS : (0,0,K+2,M+1,K) ⊢* (0,0,0,3K+M+7,6K+10)
  exact stepStar_stepPlus_stepPlus hA
    (stepPlus_stepStar_stepPlus hB (stepStar_trans hR hS))

/-- Macro for even `e = 2K+2`. -/
theorem macroEven : ∀ K M,
    (⟨0, 0, 0, K+M+2, 2*K+2⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 3*K+M+8, 6*K+13⟩ := by
  intro K M
  have hA := phaseA (2*K+2) 0 (K+M+2)
  rw [show (0:ℕ)+(2*K+2) = 2*K+2 from by ring] at hA
  -- hA : (0,0,0,K+M+2,2K+2) ⊢* (0,2K+2,0,K+M+2,0)
  have hB := phaseB (2*K+1) (K+M+1)
  rw [show (2*K+1)+1 = 2*K+2 from by ring, show (K+M+1)+1 = K+M+2 from by ring] at hB
  -- hB : (0,2K+2,0,K+M+2,0) ⊢⁺ (0,2K+1,2,K+M+1,0)
  have hR := roundChain K 1 1 (M+1) 0
  rw [show (1:ℕ)+2*K = 2*K+1 from by ring, show (1+1)+K = K+2 from by ring,
      show (1:ℕ)+1 = 2 from by ring, show (M+1)+K = K+M+1 from by ring,
      show (0:ℕ)+K = K from by ring] at hR
  -- hR : (0,2K+1,2,K+M+1,0) ⊢* (0,1,K+2,M+1,K)
  have hT := tail (K+1) M K
  rw [show (K+1)+1 = K+2 from by ring] at hT
  -- hT : (0,1,K+2,M+1,K) ⊢* (1,0,K+2,M,K+1)
  have hS := stage2 (3*1+7*(K+2)) 1 (K+2) M (K+1) rfl (by intro h; omega)
  rw [show 2*1+3*(K+2)+M = 3*K+M+8 from by ring,
      show 2*1+5*(K+2)+(K+1) = 6*K+13 from by ring] at hS
  -- hS : (1,0,K+2,M,K+1) ⊢* (0,0,0,3K+M+8,6K+13)
  exact stepStar_stepPlus_stepPlus hA
    (stepPlus_stepStar_stepPlus hB (stepStar_trans hR (stepStar_trans hT hS)))

/-- The canonical macro `(0,0,0,d,e) ⊢⁺ (0,0,0,d+e+4,3e+7)` when `2d ≥ e+2`, `e ≥ 1`. -/
theorem main_trans : ∀ d e, 2*d ≥ e+2 → 1 ≤ e →
    (⟨0, 0, 0, d, e⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, d+e+4, 3*e+7⟩ := by
  intro d e hde he
  rcases Nat.even_or_odd' e with ⟨K, hK | hK⟩
  · -- e = 2K, even, K ≥ 1
    obtain ⟨K1, rfl⟩ : ∃ K1, K = K1+1 := ⟨K-1, by omega⟩
    obtain ⟨M, rfl⟩ : ∃ M, d = K1+M+2 := ⟨d-K1-2, by omega⟩
    have h := macroEven K1 M
    rw [show K1+M+2+e+4 = 3*K1+M+8 from by rw [hK]; ring,
        show 3*e+7 = 6*K1+13 from by rw [hK]; ring,
        show e = 2*K1+2 from by rw [hK]; ring]
    exact h
  · -- e = 2K+1, odd
    obtain ⟨M, rfl⟩ : ∃ M, d = K+M+2 := ⟨d-K-2, by omega⟩
    have h := macroOdd K M
    rw [show K+M+2+e+4 = 3*K+M+7 from by rw [hK]; ring,
        show 3*e+7 = 6*K+10 from by rw [hK]; ring,
        show e = 2*K+1 from by rw [hK]]
    exact h

/-- Invariant: canonical state `(0,0,0,d,e)` with `2d ≥ e+2` and `e ≥ 1`. -/
def P : Q → Prop := fun q ↦ ∃ d e, q = (⟨0, 0, 0, d, e⟩ : Q) ∧ 2*d ≥ e+2 ∧ 1 ≤ e

theorem progress : ∀ q, P q → ∃ q', P q' ∧ q [fm]⊢⁺ q' := by
  intro q hq
  obtain ⟨d, e, rfl, hde, he⟩ := hq
  exact ⟨⟨0, 0, 0, d+e+4, 3*e+7⟩, ⟨d+e+4, 3*e+7, rfl, by omega, by omega⟩,
    main_trans d e hde he⟩

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨0, 0, 0, 2, 2⟩ : Q)) (by execute fm 1)
  exact progress_nonhalt P progress ⟨2, 2, rfl, by omega, by omega⟩
