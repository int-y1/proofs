import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #63: [1/30, 7/2, 12/77, 5/7, 5324/5]

Vector representation:
```
-1 -1 -1  0  0
-1  0  0  1  0
 2  1  0 -1 -1
 0  0  1 -1  0
 2  0 -1  0  3
```

This Fractran program doesn't halt.

The orbit passes through a family of "peak" states `(0, b, c, 0, 0)`. Tracking the
index in pairs, the reachable peaks split into two families
`A k = (0, 2k²+4k, 6k+1, 0, 0)` and `B k = (0, 2k²+6k+3, 6k+5, 0, 0)`, and one
full sub-cycle sends `A k ⊢⁺ B k` and `B k ⊢⁺ A (k+1)`. Each sub-cycle is a
`c`-drain (repeated `R5 R1 R1` rounds plus a short terminal), followed by an
`R3 R2 R2` "ladder" that converts `e` into `b` and `d`, followed by an `R4`
transfer of `d` back into `c`. Both registers `b` and `c` grow without bound
(quadratically and linearly), so the machine never halts.

Author: Claude
Tokens used: 130453
-/

namespace Sz23_694_unofficial_63

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c+1, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b, c, d+1, e+1⟩ => some ⟨a+2, b+1, c, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+2, b, c, d, e+3⟩
  | _ => none

/-- A single `R2` step when `c = 0`. Needs `cases` on the symbolic `b` register so
the match reduces past the first arm. -/
theorem r2 (A B D e : ℕ) : (⟨A+1, B, 0, D, e⟩ : Q) [fm]⊢ ⟨A, B, 0, D+1, e⟩ := by
  cases B <;> rfl

/-- Full `c`-drain rounds: `R5 R1 R1` repeated `m` times removes `2m` from `b`,
`3m` from `c`, and adds `3m` to `e`. -/
theorem round_chain : ∀ m b c e,
    (⟨0, b+2*m, c+3*m, 0, e⟩ : Q) [fm]⊢* ⟨0, b, c, 0, e+3*m⟩ := by
  intro m; induction' m with m ih <;> intro b c e
  · finish
  · rw [show b+2*(m+1) = (b+2*m)+2 from by ring,
        show c+3*(m+1) = (c+3*m)+3 from by ring]
    step fm; step fm; step fm
    rw [show e+3*(m+1) = (e+3)+3*m from by ring]
    exact ih b c (e+3)

/-- Ladder phase: `R3 R2 R2` repeated `e` times converts `e` into `b` and `d`. -/
theorem ladder : ∀ e b d,
    (⟨0, b, 0, d+1, e⟩ : Q) [fm]⊢* ⟨0, b+e, 0, d+1+e, 0⟩ := by
  intro e; induction' e with e ih <;> intro b d
  · finish
  · step fm; step fm; step fm
    rw [show b+(e+1) = (b+1)+e from by ring,
        show d+1+(e+1) = (d+1)+1+e from by ring]
    exact ih (b+1) (d+1)

/-- Transfer phase: `R4` repeated `D` times moves `d` into `c`. -/
theorem transfer : ∀ D b c,
    (⟨0, b, c, D, 0⟩ : Q) [fm]⊢* ⟨0, b, c+D, 0, 0⟩ := by
  intro D; induction' D with D ih <;> intro b c
  · finish
  · step fm
    rw [show c+(D+1) = (c+1)+D from by ring]
    exact ih b (c+1)

/-- Sub-cycle `A k ⊢⁺ B k`. -/
theorem transA (k : ℕ) :
    (⟨0, 2*k*k+4*k, 6*k+1, 0, 0⟩ : Q) [fm]⊢⁺ ⟨0, 2*k*k+6*k+3, 6*k+5, 0, 0⟩ := by
  have s1 : (⟨0, 2*k*k+4*k, 6*k+1, 0, 0⟩ : Q) [fm]⊢* ⟨0, 2*k*k, 1, 0, 6*k⟩ := by
    rw [show (2*k*k+4*k : ℕ) = 2*k*k+2*(2*k) from by ring,
        show (6*k+1 : ℕ) = 1+3*(2*k) from by ring,
        show (6*k : ℕ) = 0+3*(2*k) from by ring]
    exact round_chain (2*k) (2*k*k) 1 0
  have s2 : (⟨0, 2*k*k, 1, 0, 6*k⟩ : Q) [fm]⊢⁺ ⟨0, 2*k*k, 0, 2, 6*k+3⟩ := by
    have a1 : (⟨0, 2*k*k, 1, 0, 6*k⟩ : Q) [fm]⊢ ⟨2, 2*k*k, 0, 0, 6*k+3⟩ := by rfl
    have a2 : (⟨2, 2*k*k, 0, 0, 6*k+3⟩ : Q) [fm]⊢ ⟨1, 2*k*k, 0, 1, 6*k+3⟩ := r2 1 (2*k*k) 0 (6*k+3)
    have a3 : (⟨1, 2*k*k, 0, 1, 6*k+3⟩ : Q) [fm]⊢ ⟨0, 2*k*k, 0, 2, 6*k+3⟩ := r2 0 (2*k*k) 1 (6*k+3)
    exact step_stepPlus_stepPlus a1 (step_stepPlus_stepPlus a2 (step_stepPlus a3))
  have s3 : (⟨0, 2*k*k, 0, 2, 6*k+3⟩ : Q) [fm]⊢* ⟨0, 2*k*k+6*k+3, 0, 6*k+5, 0⟩ := by
    rw [show (2*k*k+6*k+3 : ℕ) = 2*k*k+(6*k+3) from by ring,
        show (6*k+5 : ℕ) = 1+1+(6*k+3) from by ring]
    exact ladder (6*k+3) (2*k*k) 1
  have s4 : (⟨0, 2*k*k+6*k+3, 0, 6*k+5, 0⟩ : Q) [fm]⊢* ⟨0, 2*k*k+6*k+3, 6*k+5, 0, 0⟩ := by
    have h := transfer (6*k+5) (2*k*k+6*k+3) 0
    simp only [Nat.zero_add] at h
    exact h
  exact stepStar_stepPlus_stepPlus s1 (stepPlus_stepStar_stepPlus s2 (stepStar_trans s3 s4))

/-- Sub-cycle `B k ⊢⁺ A (k+1)`. -/
theorem transB (k : ℕ) :
    (⟨0, 2*k*k+6*k+3, 6*k+5, 0, 0⟩ : Q) [fm]⊢⁺
      ⟨0, 2*(k+1)*(k+1)+4*(k+1), 6*(k+1)+1, 0, 0⟩ := by
  rw [show (2*(k+1)*(k+1)+4*(k+1) : ℕ) = 2*k*k+8*k+6 from by ring,
      show (6*(k+1)+1 : ℕ) = 6*k+7 from by ring]
  have s1 : (⟨0, 2*k*k+6*k+3, 6*k+5, 0, 0⟩ : Q) [fm]⊢* ⟨0, 2*k*k+2*k+1, 2, 0, 6*k+3⟩ := by
    rw [show (2*k*k+6*k+3 : ℕ) = (2*k*k+2*k+1)+2*(2*k+1) from by ring,
        show (6*k+5 : ℕ) = 2+3*(2*k+1) from by ring,
        show (6*k+3 : ℕ) = 0+3*(2*k+1) from by ring]
    exact round_chain (2*k+1) (2*k*k+2*k+1) 2 0
  have s2 : (⟨0, 2*k*k+2*k+1, 2, 0, 6*k+3⟩ : Q) [fm]⊢⁺ ⟨0, 2*k*k+2*k, 0, 1, 6*k+6⟩ := by
    rw [show (6*k+6 : ℕ) = 6*k+3+3 from by ring]
    have b1 : (⟨0, 2*k*k+2*k+1, 2, 0, 6*k+3⟩ : Q) [fm]⊢ ⟨2, 2*k*k+2*k+1, 1, 0, 6*k+3+3⟩ := by rfl
    have b2 : (⟨2, 2*k*k+2*k+1, 1, 0, 6*k+3+3⟩ : Q) [fm]⊢ ⟨1, 2*k*k+2*k, 0, 0, 6*k+3+3⟩ := by rfl
    have b3 : (⟨1, 2*k*k+2*k, 0, 0, 6*k+3+3⟩ : Q) [fm]⊢ ⟨0, 2*k*k+2*k, 0, 1, 6*k+3+3⟩ :=
      r2 0 (2*k*k+2*k) 0 (6*k+3+3)
    exact step_stepPlus_stepPlus b1 (step_stepPlus_stepPlus b2 (step_stepPlus b3))
  have s3 : (⟨0, 2*k*k+2*k, 0, 1, 6*k+6⟩ : Q) [fm]⊢* ⟨0, 2*k*k+8*k+6, 0, 6*k+7, 0⟩ := by
    rw [show (2*k*k+8*k+6 : ℕ) = (2*k*k+2*k)+(6*k+6) from by ring,
        show (6*k+7 : ℕ) = 0+1+(6*k+6) from by ring]
    exact ladder (6*k+6) (2*k*k+2*k) 0
  have s4 : (⟨0, 2*k*k+8*k+6, 0, 6*k+7, 0⟩ : Q) [fm]⊢* ⟨0, 2*k*k+8*k+6, 6*k+7, 0, 0⟩ := by
    have h := transfer (6*k+7) (2*k*k+8*k+6) 0
    simp only [Nat.zero_add] at h
    exact h
  exact stepStar_stepPlus_stepPlus s1 (stepPlus_stepStar_stepPlus s2 (stepStar_trans s3 s4))

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨0, 0, 1, 0, 0⟩ : Q))
  · show (⟨1, 0, 0, 0, 0⟩ : Q) [fm]⊢* _
    execute fm 2
  · apply progress_nonhalt (fm := fm)
      (fun q ↦ (∃ k, q = (⟨0, 2*k*k+4*k, 6*k+1, 0, 0⟩ : Q)) ∨
               (∃ k, q = (⟨0, 2*k*k+6*k+3, 6*k+5, 0, 0⟩ : Q)))
    · rintro c (⟨k, rfl⟩ | ⟨k, rfl⟩)
      · exact ⟨_, Or.inr ⟨k, rfl⟩, transA k⟩
      · exact ⟨_, Or.inl ⟨k+1, rfl⟩, transB k⟩
    · exact Or.inl ⟨0, rfl⟩

end Sz23_694_unofficial_63
