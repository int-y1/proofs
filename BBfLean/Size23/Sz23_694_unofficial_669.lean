import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #669: [9/35, 22/5, 275/6, 7/121, 15/2]

Vector representation:
```
 0  2 -1 -1  0
 1  0 -1  0  1
-1 -1  2  0  1
 0  0  0  1 -2
-1  1  1  0  0
```

This Fractran program doesn't halt.

The canonical family is `(A,0,0,0,E)` (a size register `A` and a counter register `E`).
From such a state, `R4` first folds `E` into `d` (`e ↦ e-2, d ↦ d+1`), reaching
`(A,0,0,D,r)` with `D = E/2` and `r = E mod 2`. Then `R5` and `R1` seed a drain in which
the super-round `R3,R1,R1` removes `2` from `d` and `1` from `a` while pumping `b`, until
`d` runs out (with a short `R3,R1,R2` tail when `d` is odd). Finally the climbing round
`R3,R2,R2`, repeated once per unit of `b`, folds `b` back into `a` and `e`. The net
canonical→canonical map is the clean affine recurrence `A ↦ A+D+1`, `E ↦ 5D+4+r`, so `A`
grows by roughly `2.5×` each macro-step. The inequality `E+6 ≤ 4A` is an inductive
invariant that keeps `a` positive throughout the drain, so the two parity macros form a
complete transition table and the machine runs forever.

Author: Claude
Tokens used: 128924
-/

namespace Sz23_694_unofficial_669

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+1, b, c, d, e+1⟩
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c+2, d, e+1⟩
  | ⟨a, b, c, d, e+2⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c+1, d, e⟩
  | _ => none

/-- Phase R4: with `b = c = 0`, fold `2*D` units of `e` into `d`. -/
theorem r4drain : ∀ D a d e, (⟨a, 0, 0, d, e + 2*D⟩ : Q) [fm]⊢* ⟨a, 0, 0, d + D, e⟩ := by
  intro D; induction D with
  | zero => intro a d e; rw [show e + 2*0 = e from by ring, show d + 0 = d from by ring]; finish
  | succ D ih =>
    intro a d e
    rw [show e + 2*(D+1) = (e + 2*D) + 2 from by ring]
    step fm
    apply stepStar_trans (ih a (d+1) e)
    rw [show d + (D+1) = (d+1) + D from by ring]; finish

/-- Single `R5` step (valid whichever value the counter remainder `r ∈ {0,1}` has). -/
theorem r5step : ∀ a d r, r ≤ 1 → (⟨a+1, 0, 0, d, r⟩ : Q) [fm]⊢ ⟨a, 1, 1, d, r⟩ := by
  intro a d r hr
  rcases r with _ | _ | r
  · rfl
  · rfl
  · exact absurd hr (by omega)

/-- Drain super-rounds (`R3,R1,R1`) for an even amount of `d`: each round removes `2` from
`d` and `1` from `a`, adding `3` to `b` and `1` to `e`. -/
theorem drainEven : ∀ k a b e, (⟨a+k, b+1, 0, 2*k, e⟩ : Q) [fm]⊢* ⟨a, b+1+3*k, 0, 0, e+k⟩ := by
  intro k; induction k with
  | zero =>
    intro a b e
    rw [show a + 0 = a from by ring, show 2*0 = 0 from by ring,
        show b+1+3*0 = b+1 from by ring, show e+0 = e from by ring]; finish
  | succ k ih =>
    intro a b e
    rw [show a + (k+1) = (a+k) + 1 from by ring, show 2*(k+1) = 2*k + 2 from by ring]
    step fm
    step fm
    step fm
    apply stepStar_trans (ih a (b+3) (e+1))
    rw [show b+1+3*(k+1) = (b+3)+1+3*k from by ring, show e+(k+1) = (e+1)+k from by ring]; finish

/-- Drain for an odd amount of `d`: `k` full super-rounds then an `R3,R1,R2` tail. -/
theorem drainOdd : ∀ k a b e,
    (⟨a+1+k, b+1, 0, 2*k+1, e⟩ : Q) [fm]⊢* ⟨a+1, b+2+3*k, 0, 0, e+k+2⟩ := by
  intro k; induction k with
  | zero =>
    intro a b e
    rw [show a+1+0 = a+1 from by ring, show 2*0+1 = 1 from by ring]
    step fm
    step fm
    step fm
    rw [show b+2+3*0 = b+2 from by ring, show e+0+2 = e+2 from by ring]; finish
  | succ k ih =>
    intro a b e
    rw [show a+1+(k+1) = (a+1+k) + 1 from by ring, show 2*(k+1)+1 = 2*k+3 from by ring]
    step fm
    step fm
    step fm
    apply stepStar_trans (ih a (b+3) (e+1))
    rw [show b+2+3*(k+1) = (b+3)+2+3*k from by ring,
        show e+(k+1)+2 = (e+1)+k+2 from by ring]; finish

/-- Climbing rounds (`R3,R2,R2`): each round folds one unit of `b` back into `a` and adds
`3` to `e`. -/
theorem climb : ∀ b a e, (⟨a+1, b, 0, 0, e⟩ : Q) [fm]⊢* ⟨a+1+b, 0, 0, 0, e+3*b⟩ := by
  intro b; induction b with
  | zero => intro a e; rw [show a+1+0 = a+1 from by ring, show e+3*0 = e from by ring]; finish
  | succ b ih =>
    intro a e
    step fm
    step fm
    step fm
    apply stepStar_trans (ih (a+1) (e+3))
    rw [show a+1+(b+1) = (a+1)+1+b from by ring, show e+3*(b+1) = (e+3)+3*b from by ring]; finish

/-- Macro for `D = 2K+1` odd (counter remainder `r ≤ 1`). -/
theorem macro_odd : ∀ K P r, r ≤ 1 →
    (⟨P+K+2, 0, 0, 0, 4*K+2+r⟩ : Q) [fm]⊢⁺ ⟨P+3*K+4, 0, 0, 0, 10*K+9+r⟩ := by
  intro K P r hr
  have h1 : (⟨P+K+2, 0, 0, 0, 4*K+2+r⟩ : Q) [fm]⊢* ⟨P+K+2, 0, 0, 2*K+1, r⟩ := by
    have h := r4drain (2*K+1) (P+K+2) 0 r
    rw [show r + 2*(2*K+1) = 4*K+2+r from by ring, show (0:ℕ) + (2*K+1) = 2*K+1 from by ring] at h
    exact h
  have h3 : (⟨P+K+1, 1, 1, 2*K+1, r⟩ : Q) [fm]⊢* ⟨P+3*K+4, 0, 0, 0, 10*K+9+r⟩ := by
    have hR1 : (⟨P+K+1, 1, 1, 2*K+1, r⟩ : Q) [fm]⊢ ⟨P+K+1, 3, 0, 2*K, r⟩ := by rfl
    apply stepStar_trans (step_stepStar hR1)
    apply stepStar_trans (show (⟨P+K+1, 3, 0, 2*K, r⟩ : Q) [fm]⊢* ⟨P+1, 3*K+3, 0, 0, r+K⟩ from ?_)
    · have hc := climb (3*K+3) P (r+K)
      rw [show P+1+(3*K+3) = P+3*K+4 from by ring,
          show (r+K)+3*(3*K+3) = 10*K+9+r from by ring] at hc
      exact hc
    · rw [show P+K+1 = (P+1)+K from by ring, show (3:ℕ)*K+3 = (2+1)+3*K from by ring]
      exact drainEven K (P+1) 2 r
  exact stepStar_stepPlus_stepPlus h1
    (step_stepStar_stepPlus (r5step (P+K+1) (2*K+1) r hr) h3)

/-- Macro for `D = 2K+2` even (counter remainder `r ≤ 1`). -/
theorem macro_even : ∀ K P r, r ≤ 1 →
    (⟨P+K+2, 0, 0, 0, 4*K+4+r⟩ : Q) [fm]⊢⁺ ⟨P+3*K+5, 0, 0, 0, 10*K+14+r⟩ := by
  intro K P r hr
  have h1 : (⟨P+K+2, 0, 0, 0, 4*K+4+r⟩ : Q) [fm]⊢* ⟨P+K+2, 0, 0, 2*K+2, r⟩ := by
    have h := r4drain (2*K+2) (P+K+2) 0 r
    rw [show r + 2*(2*K+2) = 4*K+4+r from by ring, show (0:ℕ) + (2*K+2) = 2*K+2 from by ring] at h
    exact h
  have h3 : (⟨P+K+1, 1, 1, 2*K+2, r⟩ : Q) [fm]⊢* ⟨P+3*K+5, 0, 0, 0, 10*K+14+r⟩ := by
    have hR1 : (⟨P+K+1, 1, 1, 2*K+2, r⟩ : Q) [fm]⊢ ⟨P+K+1, 3, 0, 2*K+1, r⟩ := by rfl
    apply stepStar_trans (step_stepStar hR1)
    apply stepStar_trans (show (⟨P+K+1, 3, 0, 2*K+1, r⟩ : Q) [fm]⊢* ⟨P+1, 3*K+4, 0, 0, r+K+2⟩ from ?_)
    · have hc := climb (3*K+4) P (r+K+2)
      rw [show P+1+(3*K+4) = P+3*K+5 from by ring,
          show (r+K+2)+3*(3*K+4) = 10*K+14+r from by ring] at hc
      exact hc
    · rw [show P+K+1 = P+1+K from by ring, show (3:ℕ)*K+4 = (2+2)+3*K from by ring]
      exact drainOdd K P 2 r
  exact stepStar_stepPlus_stepPlus h1
    (step_stepStar_stepPlus (r5step (P+K+1) (2*K+2) r hr) h3)

/-- Invariant: a canonical state `(A,0,0,0,E)` with `E ≥ 2` and `E+6 ≤ 4A`. -/
def P : Q → Prop := fun q ↦ ∃ A E, q = (⟨A, 0, 0, 0, E⟩ : Q) ∧ 2 ≤ E ∧ E + 6 ≤ 4*A

/-- The two macros form a complete canonical→canonical transition table. -/
theorem progress : ∀ q, P q → ∃ q', P q' ∧ q [fm]⊢⁺ q' := by
  intro q hq
  obtain ⟨A, E, rfl, hE2, hEA⟩ := hq
  obtain ⟨D, hD⟩ := Nat.even_or_odd' E
  obtain ⟨K, hK⟩ := Nat.even_or_odd' D
  rcases hD with hD | hD <;> rcases hK with hK | hK
  · -- E = 2*D, D = 2*K  ⇒  E = 4*K (K ≥ 1), r = 0, macro_even with K' = K-1
    obtain ⟨K', hK'⟩ : ∃ K', K = K'+1 := ⟨K-1, by omega⟩
    obtain ⟨Pv, hP⟩ : ∃ Pv, A = Pv+K'+2 := ⟨A-(K'+2), by omega⟩
    refine ⟨⟨Pv+3*K'+5, 0, 0, 0, 10*K'+14+0⟩, ⟨_, _, rfl, by omega, by omega⟩, ?_⟩
    rw [show A = Pv+K'+2 from hP, show E = 4*K'+4+0 from by omega]
    exact macro_even K' Pv 0 (by omega)
  · -- E = 2*D, D = 2*K+1  ⇒  E = 4*K+2, r = 0, macro_odd
    obtain ⟨Pv, hP⟩ : ∃ Pv, A = Pv+K+2 := ⟨A-(K+2), by omega⟩
    refine ⟨⟨Pv+3*K+4, 0, 0, 0, 10*K+9+0⟩, ⟨_, _, rfl, by omega, by omega⟩, ?_⟩
    rw [show A = Pv+K+2 from hP, show E = 4*K+2+0 from by omega]
    exact macro_odd K Pv 0 (by omega)
  · -- E = 2*D+1, D = 2*K  ⇒  E = 4*K+1 (K ≥ 1), r = 1, macro_even with K' = K-1
    obtain ⟨K', hK'⟩ : ∃ K', K = K'+1 := ⟨K-1, by omega⟩
    obtain ⟨Pv, hP⟩ : ∃ Pv, A = Pv+K'+2 := ⟨A-(K'+2), by omega⟩
    refine ⟨⟨Pv+3*K'+5, 0, 0, 0, 10*K'+14+1⟩, ⟨_, _, rfl, by omega, by omega⟩, ?_⟩
    rw [show A = Pv+K'+2 from hP, show E = 4*K'+4+1 from by omega]
    exact macro_even K' Pv 1 (by omega)
  · -- E = 2*D+1, D = 2*K+1  ⇒  E = 4*K+3, r = 1, macro_odd
    obtain ⟨Pv, hP⟩ : ∃ Pv, A = Pv+K+2 := ⟨A-(K+2), by omega⟩
    refine ⟨⟨Pv+3*K+4, 0, 0, 0, 10*K+9+1⟩, ⟨_, _, rfl, by omega, by omega⟩, ?_⟩
    rw [show A = Pv+K+2 from hP, show E = 4*K+2+1 from by omega]
    exact macro_odd K Pv 1 (by omega)

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨5, 0, 0, 0, 14⟩ : Q)) (by execute fm 24)
  exact progress_nonhalt P progress ⟨5, 14, rfl, by omega, by omega⟩
