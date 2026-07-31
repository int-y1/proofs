import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #396: [5/6, 44/245, 3773/2, 3/11, 5/3]

Vector representation:
```
-1 -1  1  0  0
 2  0 -1 -2  1
-1  0  0  3  1
 0  1  0  0 -1
 0 -1  1  0  0
```

This Fractran program doesn't halt.

The orbit settles into the canonical family `C(f,k) = (0, 0, 0, f+3+2k, f+1)`,
i.e. states `(0,0,0,d,e)` with `d = e + 2 + 2k`. From such a state the machine
first drains `e` into `b` (`R4`), fires `R5` once to seed `c`, then runs an
interleaved engine (`R2`/`R1` super-rounds draining `b` in pairs, followed by an
`R2`/`R3` tail that refills `d`). The net effect on the two growing registers is
the clean deterministic map `(d,e) ↦ (d+e+3, 2e+1)`, which in the `(f,k)`
parameterization is the odometer `(f,k) ↦ (2f+2, k+1)`. Because `d` always stays
comfortably above `e`, every macro step is enabled and the size registers grow
without bound, so the machine never halts.

Author: Claude
Tokens used: 158756
-/

namespace Sz23_694_unofficial_396

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c+1, d+2, e⟩ => some ⟨a+2, b, c, d, e+1⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+3, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | _ => none

/-- Phase A: with `a=c=0`, `R4` drains all of `e` into `b`. -/
theorem R4drain : ∀ e b d, (⟨0, b, 0, d, e⟩ : Q) [fm]⊢* ⟨0, b + e, 0, d, 0⟩ := by
  intro e; induction e with
  | zero => intro b d; simp only [Nat.add_zero]; exists 0
  | succ e ih =>
    intro b d
    step fm
    apply stepStar_trans (ih (b + 1) d)
    rw [show (b + 1) + e = b + (e + 1) from by ring]; finish

/-- Super-round chain: each `R2,R1,R1` round removes a pair from `b`, moving one
unit each into `c` and `e` while consuming two of `d`. -/
theorem SR : ∀ m b c d e,
    (⟨0, b + 2*m, c+1, d + 2*m, e⟩ : Q) [fm]⊢* ⟨0, b, c+1+m, d, e+m⟩ := by
  intro m; induction m with
  | zero =>
    intro b c d e; simp only [Nat.mul_zero, Nat.add_zero]; exists 0
  | succ m ih =>
    intro b c d e
    rw [show 2*(m+1) = 2*m+2 from by ring]
    rw [show b + (2*m+2) = (b+2*m)+2 from by ring,
        show d + (2*m+2) = (d+2*m)+2 from by ring]
    step fm
    step fm
    step fm
    apply stepStar_trans (ih b (c+1) d (e+1))
    rw [show c+1+(m+1) = (c+1)+1+m from by ring,
        show e+(m+1) = (e+1)+m from by ring]; finish

/-- Tail engine (with `b = 0`): drains `c` via `R2` and `a` via `R3`, the latter
refilling `d`, reaching `(0,0,0, d+3a+4c, e+a+3c)`. Strong-decreasing on `a+3c`. -/
theorem TAIL : ∀ N a c d e, a + 3*c = N → (1 ≤ a ∨ c = 0 ∨ 2 ≤ d) →
    (⟨a, 0, c, d, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, d + 3*a + 4*c, e + a + 3*c⟩ := by
  intro N
  induction N with
  | zero =>
    intro a c d e hN _
    obtain ⟨rfl, rfl⟩ : a = 0 ∧ c = 0 := by omega
    simp only [Nat.mul_zero, Nat.add_zero]; exists 0
  | succ N ih =>
    intro a c d e hN hpre
    rcases a with _ | A
    · rcases c with _ | C
      · omega
      · obtain ⟨D, rfl⟩ : ∃ D, d = D + 2 := ⟨d - 2, by omega⟩
        step fm
        have h := ih 2 C D (e+1) (by omega) (by omega)
        rw [show (D+2) + 3*0 + 4*(C+1) = D + 3*2 + 4*C from by ring,
            show e + 0 + 3*(C+1) = (e+1) + 2 + 3*C from by ring]
        exact h
    · by_cases hcd : 1 ≤ c ∧ 2 ≤ d
      · obtain ⟨C, rfl⟩ : ∃ C, c = C + 1 := ⟨c - 1, by omega⟩
        obtain ⟨D, rfl⟩ : ∃ D, d = D + 2 := ⟨d - 2, by omega⟩
        step fm
        have h := ih (A+3) C D (e+1) (by omega) (by omega)
        rw [show (D+2) + 3*(A+1) + 4*(C+1) = D + 3*(A+3) + 4*C from by ring,
            show e + (A+1) + 3*(C+1) = (e+1) + (A+3) + 3*C from by ring]
        exact h
      · rcases c with _ | C
        · step fm
          have h := ih A 0 (d+3) (e+1) (by omega) (by omega)
          rw [show d + 3*(A+1) + 4*0 = (d+3) + 3*A + 4*0 from by ring,
              show e + (A+1) + 3*0 = (e+1) + A + 3*0 from by ring]
          exact h
        · rcases d with _ | _ | D
          · step fm
            have h := ih A (C+1) 3 (e+1) (by omega) (by omega)
            rw [show (0:ℕ) + 3*(A+1) + 4*(C+1) = 3 + 3*A + 4*(C+1) from by ring,
                show e + (A+1) + 3*(C+1) = (e+1) + A + 3*(C+1) from by ring]
            exact h
          · step fm
            have h := ih A (C+1) 4 (e+1) (by omega) (by omega)
            rw [show (1:ℕ) + 3*(A+1) + 4*(C+1) = 4 + 3*A + 4*(C+1) from by ring,
                show e + (A+1) + 3*(C+1) = (e+1) + A + 3*(C+1) from by ring]
            exact h
          · exact absurd ⟨by omega, by omega⟩ hcd

/-- Full canonical macro: `C(f,k) ⊢⁺ C(2f+2, k+1)`. -/
theorem main : ∀ f k,
    (⟨0, 0, 0, f+3+2*k, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 2*f+2*k+7, 2*f+3⟩ := by
  intro f k
  have hA := R4drain (f+1) 0 (f+3+2*k)
  rw [show (0:ℕ) + (f+1) = f+1 from by ring] at hA
  have hR5 : (⟨0, f+1, 0, f+3+2*k, 0⟩ : Q) [fm]⊢ ⟨0, f, 1, f+3+2*k, 0⟩ := by rfl
  have hEng : (⟨0, f, 1, f+3+2*k, 0⟩ : Q) [fm]⊢* ⟨0, 0, 0, 2*f+2*k+7, 2*f+3⟩ := by
    rcases Nat.even_or_odd' f with ⟨m, rfl | rfl⟩
    · have hSR := SR m 0 0 (3+2*k) 0
      simp only [Nat.zero_add] at hSR
      rw [show (3+2*k) + 2*m = 2*m+3+2*k from by ring] at hSR
      apply stepStar_trans hSR
      have hT := TAIL (3*(1+m)) 0 (1+m) (3+2*k) m (by ring) (by omega)
      rw [show 2*(2*m)+2*k+7 = (3+2*k) + 3*0 + 4*(1+m) from by ring,
          show 2*(2*m)+3 = m + 0 + 3*(1+m) from by ring]
      exact hT
    · have hSR := SR m 1 0 (4+2*k) 0
      simp only [Nat.zero_add] at hSR
      rw [show 1 + 2*m = 2*m+1 from by ring,
          show (4+2*k) + 2*m = 2*m+4+2*k from by ring] at hSR
      apply stepStar_trans hSR
      rw [show (1:ℕ)+m = m+1 from by ring, show 4+2*k = (2+2*k)+2 from by ring]
      step fm
      step fm
      have hT := TAIL (1 + 3*(m+1)) 1 (m+1) (2+2*k) (m+1) (by ring) (by omega)
      rw [show 2*(2*m+1)+2*k+7 = (2+2*k) + 3*1 + 4*(m+1) from by ring,
          show 2*(2*m+1)+3 = (m+1) + 1 + 3*(m+1) from by ring]
      exact hT
  exact stepStar_stepPlus_stepPlus hA (step_stepStar_stepPlus hR5 hEng)

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨0, 0, 0, 3, 1⟩) (by execute fm 1)
  apply progress_nonhalt_simple (fm := fm) (A := ℕ × ℕ)
    (fun p ↦ (⟨0, 0, 0, p.1+3+2*p.2, p.1+1⟩ : Q)) (0, 0)
  intro p
  refine ⟨(2*p.1+2, p.2+1), ?_⟩
  show (⟨0, 0, 0, p.1+3+2*p.2, p.1+1⟩ : Q) [fm]⊢⁺
    ⟨0, 0, 0, (2*p.1+2)+3+2*(p.2+1), (2*p.1+2)+1⟩
  rw [show (2*p.1+2)+3+2*(p.2+1) = 2*p.1+2*p.2+7 from by ring,
      show (2*p.1+2)+1 = 2*p.1+3 from by ring]
  exact main p.1 p.2

end Sz23_694_unofficial_396
