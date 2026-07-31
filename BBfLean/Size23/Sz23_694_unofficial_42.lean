import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #42: [1/15, 98/3, 18/77, 25/49, 33/2]

Vector representation:
```
 0 -1 -1  0  0
 1 -1  0  2  0
 1  2  0 -1 -1
 0  0  2 -2  0
-1  1  0  0  1
```

This Fractran program doesn't halt.

The orbit visits two canonical families, `⟨1,0,0,0,2m⟩` (even `e`) and
`⟨3,0,0,0,2n+1⟩` (odd `e`). One macro-step maps `⟨1,0,0,0,2m⟩` to `⟨3,0,0,0,6m+1⟩`
and the next maps `⟨3,0,0,0,2n+1⟩` to `⟨1,0,0,0,6n+8⟩`, an affine growing
recurrence, so the machine runs forever.

Author: Claude
Tokens used: 122356
-/

namespace Sz23_694_unofficial_42

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+1, b, c, d+2, e⟩
  | ⟨a, b, c, d+1, e+1⟩ => some ⟨a+1, b+2, c, d, e⟩
  | ⟨a, b, c, d+2, e⟩ => some ⟨a, b, c+2, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d, e+1⟩
  | _ => none

/-- Climb phase: `R3,R2,R2` repeated, moving `E` out of `e` into `a` and `d`. -/
theorem chain_climb : ∀ E a d, (⟨a, 0, 0, d+1, E⟩ : Q) [fm]⊢* ⟨a+3*E, 0, 0, d+1+3*E, 0⟩ := by
  intro E
  induction' E with E ih <;> intro a d
  · finish
  · step fm; step fm; step fm
    rw [show a+3*(E+1) = (a+3)+3*E from by ring,
        show d+1+3*(E+1) = (d+3)+1+3*E from by ring]
    exact ih (a+3) (d+3)

/-- Drain phase: `R4` repeated, moving `2K` from `d` into `c`. -/
theorem drain_r4 : ∀ K a c d, (⟨a, 0, c, d+2*K, 0⟩ : Q) [fm]⊢* ⟨a, 0, c+2*K, d, 0⟩ := by
  intro K
  induction' K with K ih <;> intro a c d
  · finish
  · rw [show d+2*(K+1) = (d+2*K)+2 from by ring]
    step fm
    rw [show c+2*(K+1) = (c+2)+2*K from by ring]
    exact ih a (c+2) d

/-- Round phase: `R5,R1` repeated, draining `c` down to `0`, adding to `e`. -/
theorem drain0 : ∀ K a e, (⟨a+K, 0, K, 0, e⟩ : Q) [fm]⊢* ⟨a, 0, 0, 0, e+K⟩ := by
  intro K
  induction' K with K ih <;> intro a e
  · finish
  · rw [show a+(K+1) = (a+K)+1 from by ring]
    step fm; step fm
    rw [show e+(K+1) = (e+1)+K from by ring]
    exact ih a (e+1)

/-- Canonical family: `false` marks even-`e` states, `true` marks odd-`e` states. -/
def C_fn : Bool × ℕ → Q := fun x =>
  match x with
  | (false, m) => ⟨1, 0, 0, 0, 2*m⟩
  | (true, n) => ⟨3, 0, 0, 0, 2*n+1⟩

/-- Even-`e` state advances to the next odd-`e` state. -/
theorem transA (m : ℕ) : (C_fn (false, m)) [fm]⊢⁺ (C_fn (true, 3*m)) := by
  show (⟨1, 0, 0, 0, 2*m⟩ : Q) [fm]⊢⁺ ⟨3, 0, 0, 0, 2*(3*m)+1⟩
  rw [show 2*(3*m)+1 = 6*m+1 from by ring]
  step fm; step fm
  apply stepStar_trans (chain_climb (2*m+1) 1 1)
  rw [show 1+3*(2*m+1) = 6*m+4 from by ring,
      show 1+1+3*(2*m+1) = 1+2*(3*m+2) from by ring]
  apply stepStar_trans (drain_r4 (3*m+2) (6*m+4) 0 1)
  rw [show (0:ℕ)+2*(3*m+2) = 6*m+4 from by ring]
  step fm; step fm; step fm; step fm; step fm
  rw [show (6*m+4:ℕ) = 3+(6*m+1) from by ring]
  apply stepStar_trans (drain0 (6*m+1) 3 0)
  rw [show (0:ℕ)+(6*m+1) = 6*m+1 from by ring]
  finish

/-- Odd-`e` state advances to the next even-`e` state. -/
theorem transB (n : ℕ) : (C_fn (true, n)) [fm]⊢⁺ (C_fn (false, 3*n+4)) := by
  show (⟨3, 0, 0, 0, 2*n+1⟩ : Q) [fm]⊢⁺ ⟨1, 0, 0, 0, 2*(3*n+4)⟩
  rw [show 2*(3*n+4) = 6*n+8 from by ring]
  step fm; step fm
  apply stepStar_trans (chain_climb (2*n+2) 3 1)
  rw [show 3+3*(2*n+2) = 6*n+9 from by ring,
      show 1+1+3*(2*n+2) = 0+2*(3*n+4) from by ring]
  apply stepStar_trans (drain_r4 (3*n+4) (6*n+9) 0 0)
  rw [show 6*n+9 = 1+(6*n+8) from by ring,
      show (0:ℕ)+2*(3*n+4) = 6*n+8 from by ring]
  apply stepStar_trans (drain0 (6*n+8) 1 0)
  rw [show (0:ℕ)+(6*n+8) = 6*n+8 from by ring]
  finish

theorem nonhalt : ¬halts fm c₀ := by
  have h : c₀ = C_fn (false, 0) := rfl
  rw [h]
  refine progress_nonhalt_simple C_fn (false, 0) (fun i => ?_)
  obtain ⟨b, m⟩ := i
  cases b
  · exact ⟨(true, 3*m), transA m⟩
  · exact ⟨(false, 3*m+4), transB m⟩

end Sz23_694_unofficial_42
