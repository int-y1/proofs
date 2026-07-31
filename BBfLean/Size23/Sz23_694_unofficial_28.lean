import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #28: [1/15, 49/3, 9/77, 2/7, 275/2, 7/5]

Vector representation:
```
 0 -1 -1  0  0
 0 -1  0  2  0
 0  2  0 -1 -1
 1  0  0 -1  0
-1  0  2  0  1
 0  0 -1  1  0
```

This Fractran program doesn't halt.

The reachable orbit visits canonical states `(n, 0, 0, 0, 0)` with `n` never a
multiple of 3 (the value `n` follows the pattern `1, 2, 4, 5, 7, 8, 10, …`).
Parameterizing the family as `(3k+1, 0, 0, 0, 0)`, one canonical macro-step
consists of two sub-macros: `(3k+1,…) ⊢⁺ (3k+2,…)` and `(3k+2,…) ⊢⁺ (3k+4,…)`.
Each sub-macro pumps register `a` into `c`/`e` (R5), drains `c` in rounds of
three (R6,R3,R1,R1), converts the remainder into `d` via `e` (R3,R2,R2), and
finally moves `d` back into `a` (R4). The state `(3,0,0,0,0)` would actually
halt, but it is never reached.

Author: Claude Opus 4.8
Tokens used: 89306
-/

namespace Sz23_694_unofficial_28

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d+2, e⟩
  | ⟨a, b, c, d+1, e+1⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a+1, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+2, d, e+1⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | _ => none

/-- Phase 1: `a` pumps into `c` (×2) and `e` (×1) via R5. -/
theorem r5_chain : ∀ n c e, (⟨n, 0, c, 0, e⟩ : Q) [fm]⊢* ⟨0, 0, c+2*n, 0, e+n⟩ := by
  intro n; induction n with
  | zero => intro c e; exists 0
  | succ n ih =>
    intro c e
    step fm
    apply stepStar_trans (ih (c+2) (e+1))
    rw [show c+2*(n+1) = (c+2)+2*n from by ring, show e+(n+1) = (e+1)+n from by ring]
    finish

/-- Phase 2a: drain `c` in rounds of three (R6,R3,R1,R1), each round costs one `e`. -/
theorem cdrain_chain : ∀ K c e, (⟨0, 0, c+3*K, 0, e+K⟩ : Q) [fm]⊢* ⟨0, 0, c, 0, e⟩ := by
  intro K; induction K with
  | zero => intro c e; exists 0
  | succ K ih =>
    intro c e
    rw [show c+3*(K+1) = (c+3*K)+3 from by ring, show e+(K+1) = (e+K)+1 from by ring]
    step fm; step fm; step fm; step fm
    exact ih c e

/-- Phase 2b (`c ≡ 2 mod 3` tail): `(0,0,2,0,E+1) → (0,0,0,2,E)`. -/
theorem term2 (E : ℕ) : (⟨0, 0, 2, 0, E+1⟩ : Q) [fm]⊢* ⟨0, 0, 0, 2, E⟩ := by
  step fm; step fm; step fm; step fm; finish

/-- Phase 2b (`c ≡ 1 mod 3` tail): `(0,0,1,0,E+1) → (0,0,0,4,E)`. -/
theorem term1 (E : ℕ) : (⟨0, 0, 1, 0, E+1⟩ : Q) [fm]⊢* ⟨0, 0, 0, 4, E⟩ := by
  step fm; step fm; step fm; step fm; finish

/-- Phase 3: drain `e` into `d` in rounds of three (R3,R2,R2). -/
theorem edrain_chain : ∀ E d, (⟨0, 0, 0, d+1, E⟩ : Q) [fm]⊢* ⟨0, 0, 0, d+1+3*E, 0⟩ := by
  intro E; induction E with
  | zero => intro d; exists 0
  | succ E ih =>
    intro d
    step fm; step fm; step fm
    apply stepStar_trans (ih (d+3))
    rw [show d+1+3*(E+1) = (d+3)+1+3*E from by ring]
    finish

/-- Phase 4: move `d` back into `a` via R4. -/
theorem r4_chain : ∀ D a, (⟨a, 0, 0, D, 0⟩ : Q) [fm]⊢* ⟨a+D, 0, 0, 0, 0⟩ := by
  intro D; induction D with
  | zero => intro a; exists 0
  | succ D ih =>
    intro a
    step fm
    apply stepStar_trans (ih (a+1))
    rw [show a+(D+1) = (a+1)+D from by ring]
    finish

/-- Phase 4 as a strictly-positive transition. -/
theorem r4_plus (D a : ℕ) : (⟨a, 0, 0, D+1, 0⟩ : Q) [fm]⊢⁺ ⟨a+(D+1), 0, 0, 0, 0⟩ := by
  step fm
  apply stepStar_trans (r4_chain D (a+1))
  rw [show a+(D+1) = (a+1)+D from by ring]
  finish

/-- Sub-macro for `n = 3k+1`: `(3k+1,…) ⊢⁺ (3k+2,…)`. -/
theorem macro1 (k : ℕ) :
    (⟨3*k+1, 0, 0, 0, 0⟩ : Q) [fm]⊢⁺ ⟨3*k+2, 0, 0, 0, 0⟩ := by
  have h1 : (⟨3*k+1, 0, 0, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, 6*k+2, 0, 3*k+1⟩ := by
    have h := r5_chain (3*k+1) 0 0
    rw [show (0:ℕ)+2*(3*k+1) = 6*k+2 from by ring, show (0:ℕ)+(3*k+1) = 3*k+1 from by ring] at h
    exact h
  have h2 : (⟨0, 0, 6*k+2, 0, 3*k+1⟩ : Q) [fm]⊢* ⟨0, 0, 2, 0, k+1⟩ := by
    have h := cdrain_chain (2*k) 2 (k+1)
    rw [show 2+3*(2*k) = 6*k+2 from by ring, show (k+1)+2*k = 3*k+1 from by ring] at h
    exact h
  have h3 : (⟨0, 0, 2, 0, k+1⟩ : Q) [fm]⊢* ⟨0, 0, 0, 2, k⟩ := term2 k
  have h4 : (⟨0, 0, 0, 2, k⟩ : Q) [fm]⊢* ⟨0, 0, 0, 3*k+2, 0⟩ := by
    have h := edrain_chain k 1
    rw [show 1+1+3*k = 3*k+2 from by ring] at h
    exact h
  have h5 : (⟨0, 0, 0, 3*k+2, 0⟩ : Q) [fm]⊢⁺ ⟨3*k+2, 0, 0, 0, 0⟩ := by
    have h := r4_plus (3*k+1) 0
    rw [show (3*k+1)+1 = 3*k+2 from by ring, show (0:ℕ)+(3*k+2) = 3*k+2 from by ring] at h
    exact h
  exact stepStar_stepPlus_stepPlus h1
    (stepStar_stepPlus_stepPlus h2
      (stepStar_stepPlus_stepPlus h3 (stepStar_stepPlus_stepPlus h4 h5)))

/-- Sub-macro for `n = 3k+2`: `(3k+2,…) ⊢⁺ (3k+4,…)`. -/
theorem macro2 (k : ℕ) :
    (⟨3*k+2, 0, 0, 0, 0⟩ : Q) [fm]⊢⁺ ⟨3*k+4, 0, 0, 0, 0⟩ := by
  have h1 : (⟨3*k+2, 0, 0, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, 6*k+4, 0, 3*k+2⟩ := by
    have h := r5_chain (3*k+2) 0 0
    rw [show (0:ℕ)+2*(3*k+2) = 6*k+4 from by ring, show (0:ℕ)+(3*k+2) = 3*k+2 from by ring] at h
    exact h
  have h2 : (⟨0, 0, 6*k+4, 0, 3*k+2⟩ : Q) [fm]⊢* ⟨0, 0, 1, 0, k+1⟩ := by
    have h := cdrain_chain (2*k+1) 1 (k+1)
    rw [show 1+3*(2*k+1) = 6*k+4 from by ring, show (k+1)+(2*k+1) = 3*k+2 from by ring] at h
    exact h
  have h3 : (⟨0, 0, 1, 0, k+1⟩ : Q) [fm]⊢* ⟨0, 0, 0, 4, k⟩ := term1 k
  have h4 : (⟨0, 0, 0, 4, k⟩ : Q) [fm]⊢* ⟨0, 0, 0, 3*k+4, 0⟩ := by
    have h := edrain_chain k 3
    rw [show 3+1+3*k = 3*k+4 from by ring] at h
    exact h
  have h5 : (⟨0, 0, 0, 3*k+4, 0⟩ : Q) [fm]⊢⁺ ⟨3*k+4, 0, 0, 0, 0⟩ := by
    have h := r4_plus (3*k+3) 0
    rw [show (3*k+3)+1 = 3*k+4 from by ring, show (0:ℕ)+(3*k+4) = 3*k+4 from by ring] at h
    exact h
  exact stepStar_stepPlus_stepPlus h1
    (stepStar_stepPlus_stepPlus h2
      (stepStar_stepPlus_stepPlus h3 (stepStar_stepPlus_stepPlus h4 h5)))

/-- The canonical macro-step maps `(3k+1,…)` to `(3(k+1)+1,…)`. -/
theorem main_trans (k : ℕ) :
    (⟨3*k+1, 0, 0, 0, 0⟩ : Q) [fm]⊢⁺ ⟨3*k+4, 0, 0, 0, 0⟩ :=
  stepPlus_trans (macro1 k) (macro2 k)

theorem nonhalt : ¬halts fm c₀ := by
  apply progress_nonhalt_simple (fm := fm) (A := ℕ)
    (fun k ↦ (⟨3*k+1, 0, 0, 0, 0⟩ : Q)) 0
  intro k
  refine ⟨k+1, ?_⟩
  show (⟨3*k+1, 0, 0, 0, 0⟩ : Q) [fm]⊢⁺ ⟨3*(k+1)+1, 0, 0, 0, 0⟩
  rw [show 3*(k+1)+1 = 3*k+4 from by ring]
  exact main_trans k

end Sz23_694_unofficial_28
