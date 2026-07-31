import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #45: [1/18, 25/3, 9/35, 22/5, 7/11, 3/2]

Vector representation:
```
-1 -2  0  0  0
 0 -1  2  0  0
 0  2 -1 -1  0
 1  0 -1  0  1
 0  0  0  1 -1
-1  1  0  0  0
```

This Fractran program doesn't halt.

## Orbit structure

The orbit runs through the canonical family `(0, 0, c, 0, 0)`. From a canonical
state the machine first pumps register `c` into `a` and `e` (rule R4), giving
`(c, 0, 0, 0, c)`; then it shifts `e` into `d` (rule R5), giving `(c, 0, 0, c, 0)`;
finally it drains `a` and `d`, producing the next canonical value.

The drain repeats a 6-step round `(a+3, 0, 0, d+2, 0) ⊢* (a, 0, 0, d, 0)` until
`a < 3`. Because the canonical `c` is never divisible by 3, `a` never hits `0`
(which would be a halting state); it always stops at `a = 1` or `a = 2`, after
which a short tail plus a `d`-drain `(0,0,c,d,0) ⊢* (0,0,c+3d,0,0)` finishes the
step. Writing `c = 6k+2` or `c = 6k+4`, the induced map is a clean odometer:

* `(0,0,6k+2,0,0) ⊢⁺ (0,0,6k+4,0,0)`
* `(0,0,6k+4,0,0) ⊢⁺ (0,0,6k+8,0,0) = (0,0,6(k+1)+2,0,0)`

Composing the two gives a canonical→canonical macro `k ↦ k+1`, so the machine
never halts.

Author: Claude (Opus 4.8)
Tokens used: 100382
-/

namespace Sz23_694_unofficial_45

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+2, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c+2, d, e⟩
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+1, b, c, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d, e⟩
  | _ => none

/-- Build phase: pump `c` into `a` and `e` via rule R4. -/
theorem build : ∀ n a e, (⟨a, 0, n, 0, e⟩ : Q) [fm]⊢* ⟨a+n, 0, 0, 0, e+n⟩ := by
  intro n; induction' n with n h <;> intro a e
  · exists 0
  step fm
  apply stepStar_trans (h (a+1) (e+1)); ring_nf; finish

/-- Shift phase: move `e` into `d` via rule R5. -/
theorem shift : ∀ n a d, (⟨a, 0, 0, d, n⟩ : Q) [fm]⊢* ⟨a, 0, 0, d+n, 0⟩ := by
  intro n; induction' n with n h <;> intro a d
  · exists 0
  step fm
  apply stepStar_trans (h a (d+1)); ring_nf; finish

/-- Combined build + shift. -/
theorem phaseA : ∀ C, (⟨0, 0, C, 0, 0⟩ : Q) [fm]⊢* ⟨C, 0, 0, C, 0⟩ := by
  intro C
  have h1 := build C 0 0
  simp only [Nat.zero_add] at h1
  have h2 := shift C C 0
  simp only [Nat.zero_add] at h2
  exact stepStar_trans h1 h2

/-- One drain round: `a -= 3`, `d -= 2` in 6 steps. -/
theorem round : ∀ a d, (⟨a+3, 0, 0, d+2, 0⟩ : Q) [fm]⊢* ⟨a, 0, 0, d, 0⟩ := by
  intro a d
  step fm; step fm; step fm; step fm; step fm; step fm
  finish

/-- Iterated drain round, `r` times. -/
theorem rounds : ∀ r a d, (⟨a+3*r, 0, 0, d+2*r, 0⟩ : Q) [fm]⊢* ⟨a, 0, 0, d, 0⟩ := by
  intro r; induction' r with r h <;> intro a d
  · exists 0
  apply stepStar_trans (c₂ := ⟨a+3*r, 0, 0, d+2*r, 0⟩)
  · exact round (a+3*r) (d+2*r)
  · exact h a d

/-- Tail when the round phase stops at `a = 2`. -/
theorem tailA2 : ∀ D, (⟨2, 0, 0, D+1, 0⟩ : Q) [fm]⊢* ⟨0, 0, 1, D, 0⟩ := by
  intro D
  step fm; step fm; step fm; step fm
  finish

/-- Tail when the round phase stops at `a = 1`. -/
theorem tailA1 : ∀ D, (⟨1, 0, 0, D, 0⟩ : Q) [fm]⊢* ⟨0, 0, 2, D, 0⟩ := by
  intro D
  step fm; step fm
  finish

/-- Final drain: move `d` into `c` (each unit of `d` adds 3 to `c`). -/
theorem drain : ∀ d c, (⟨0, 0, c+1, d, 0⟩ : Q) [fm]⊢* ⟨0, 0, c+1+3*d, 0, 0⟩ := by
  intro d; induction' d with d h <;> intro c
  · exists 0
  step fm; step fm; step fm
  apply stepStar_trans (h (c+3)); ring_nf; finish

/-- Canonical step from `c = 6k+2`. -/
theorem transB_star : ∀ k, (⟨0, 0, 6*k+2, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, 6*k+4, 0, 0⟩ := by
  intro k
  have hround : (⟨6*k+2, 0, 0, 6*k+2, 0⟩ : Q) [fm]⊢* ⟨2, 0, 0, 2*k+2, 0⟩ := by
    have h := rounds (2*k) 2 (2*k+2)
    rw [show 2+3*(2*k) = 6*k+2 from by ring,
        show (2*k+2)+2*(2*k) = 6*k+2 from by ring] at h
    exact h
  apply stepStar_trans (phaseA (6*k+2))
  apply stepStar_trans hround
  apply stepStar_trans (tailA2 (2*k+1))
  have hd := drain (2*k+1) 0
  rw [show (0:ℕ)+1+3*(2*k+1) = 6*k+4 from by ring] at hd
  exact hd

/-- Canonical step from `c = 6k+4`. -/
theorem transC_star : ∀ k, (⟨0, 0, 6*k+4, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, 6*k+8, 0, 0⟩ := by
  intro k
  have hround : (⟨6*k+4, 0, 0, 6*k+4, 0⟩ : Q) [fm]⊢* ⟨1, 0, 0, 2*k+2, 0⟩ := by
    have h := rounds (2*k+1) 1 (2*k+2)
    rw [show 1+3*(2*k+1) = 6*k+4 from by ring,
        show (2*k+2)+2*(2*k+1) = 6*k+4 from by ring] at h
    exact h
  apply stepStar_trans (phaseA (6*k+4))
  apply stepStar_trans hround
  apply stepStar_trans (tailA1 (2*k+2))
  have hd := drain (2*k+2) 1
  rw [show (1:ℕ)+1+3*(2*k+2) = 6*k+8 from by ring] at hd
  exact hd

/-- Two canonical steps compose into `k ↦ k+1`. -/
theorem macro_step : ∀ k, (⟨0, 0, 6*k+2, 0, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 6*(k+1)+2, 0, 0⟩ := by
  intro k
  have hstar := stepStar_trans (transB_star k) (transC_star k)
  rw [show 6*k+8 = 6*(k+1)+2 from by ring] at hstar
  refine stepStar_stepPlus hstar ?_
  intro heq
  have h3 : (6*k+2 : ℕ) = 6*(k+1)+2 := congrArg (fun q : Q => q.2.2.1) heq
  omega

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨0, 0, 2, 0, 0⟩) (by execute fm 2)
  apply progress_nonhalt_simple (fm := fm) (A := ℕ) (fun k ↦ ⟨0, 0, 6*k+2, 0, 0⟩) 0
  intro k
  exact ⟨k+1, macro_step k⟩
