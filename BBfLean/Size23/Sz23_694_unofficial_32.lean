import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #32: [1/15, 9/14, 4/3, 11/2, 175/11, 2/5]

Vector representation:
```
 0 -1 -1  0  0
-1  2  0 -1  0
 2 -1  0  0  0
-1  0  0  0  1
 0  0  2  1 -1
 1  0 -1  0  0
```

This Fractran program doesn't halt.

The canonical states have the form `(a,0,0,0,0)`, and from such a state the machine
transfers `a` into `e`, then into `2a` copies split across `c` and `d`, then drains back
into `a`. The net effect is `a ↦ a+1` when `a ≡ 1 (mod 3)` and `a ↦ a+2` when
`a ≡ 2 (mod 3)`; states with `a ≡ 0 (mod 3)` halt but are never reached. Starting from
`a = 1` the reachable values are exactly the non-multiples of 3, strictly increasing, so
the machine runs forever. We package two canonical steps into `main_trans`, which sends
`(3k+1,0,0,0,0)` to `(3(k+1)+1,0,0,0,0)`.

Author: Claude Opus 4.8
Tokens used: 126472
-/

namespace Sz23_694_unofficial_32

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a+1, b, c, d+1, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+2, d+1, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+1, b, c, d, e⟩
  | _ => none

/-- Phase A: drain register `a` into `e` using rule R4. -/
theorem paA : ∀ n e, (⟨n, 0, 0, 0, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, 0, e+n⟩ := by
  intro n; induction n with
  | zero => intro e; exists 0
  | succ n ih =>
    intro e
    step fm
    apply stepStar_trans (ih (e+1))
    rw [show e+1+n = e+(n+1) from by ring]; finish

/-- Phase B: drain register `e` into `c` (×2) and `d` using rule R5. -/
theorem paB : ∀ e c d, (⟨0, 0, c, d, e⟩ : Q) [fm]⊢* ⟨0, 0, c+2*e, d+e, 0⟩ := by
  intro e; induction e with
  | zero => intro c d; exists 0
  | succ e ih =>
    intro c d
    step fm
    apply stepStar_trans (ih (c+2) (d+1))
    rw [show (c+2)+2*e = c+2*(e+1) from by ring, show (d+1)+e = d+(e+1) from by ring]; finish

/-- Phase C rounds: each round R6,R2,R1,R1 removes 3 from `c` and 1 from `d`. -/
theorem clean_rounds : ∀ j c d, (⟨0, 0, 3*j+c, j+d, 0⟩ : Q) [fm]⊢* ⟨0, 0, c, d, 0⟩ := by
  intro j; induction j with
  | zero => intro c d; rw [show 3*0+c = c from by ring, show 0+d = d from by ring]; exists 0
  | succ j ih =>
    intro c d
    rw [show 3*(j+1)+c = (3*j+c)+3 from by ring, show (j+1)+d = (j+d)+1 from by ring]
    step fm; step fm; step fm; step fm
    exact ih c d

/-- Drain register `b` into `a` using rule R3. -/
theorem bdrain : ∀ b a, (⟨a, b, 0, 0, 0⟩ : Q) [fm]⊢* ⟨a+2*b, 0, 0, 0, 0⟩ := by
  intro b; induction b with
  | zero => intro a; rw [show a+2*0 = a from by ring]; exists 0
  | succ b ih =>
    intro a
    step fm
    apply stepStar_trans (ih (a+2))
    rw [show (a+2)+2*b = a+2*(b+1) from by ring]; finish

/-- Combined drain: with `c = e = 0`, drain `d` and `b` back into `a`.
The invariant `a + 2b + 3d` is preserved and ends up entirely in `a`. -/
theorem ddrain : ∀ D A B, 1 ≤ A + B →
    (⟨A, B, 0, D, 0⟩ : Q) [fm]⊢* ⟨A+2*B+3*D, 0, 0, 0, 0⟩ := by
  intro D
  induction' D using Nat.strongRecOn with D ih
  intro A B hAB
  rcases D with _ | D
  · have h := bdrain B A
    rw [show A+2*B+3*0 = A+2*B from by ring]; exact h
  · rcases A with _ | A
    · rcases B with _ | B
      · exfalso; omega
      · step fm; step fm
        apply stepStar_trans (ih D (by omega) 1 (B+2) (by omega))
        rw [show 1+2*(B+2)+3*D = 0+2*(B+1)+3*(D+1) from by ring]; finish
    · step fm
      apply stepStar_trans (ih D (by omega) A (B+2) (by omega))
      rw [show A+2*(B+2)+3*D = (A+1)+2*B+3*(D+1) from by ring]; finish

/-- Tail for `a ≡ 1 (mod 3)`: from `(0,0,2,D+1,0)` drain to `(3D+2,0,0,0,0)`. -/
theorem tailA : ∀ D, (⟨0, 0, 2, D+1, 0⟩ : Q) [fm]⊢* ⟨3*D+2, 0, 0, 0, 0⟩ := by
  intro D
  step fm; step fm; step fm; step fm
  have h := ddrain D 2 0 (by omega)
  rw [show 2+2*0+3*D = 3*D+2 from by ring] at h
  exact h

/-- Tail for `a ≡ 2 (mod 3)`: from `(0,0,1,D+1,0)` drain to `(3D+4,0,0,0,0)`. -/
theorem tailB : ∀ D, (⟨0, 0, 1, D+1, 0⟩ : Q) [fm]⊢* ⟨3*D+4, 0, 0, 0, 0⟩ := by
  intro D
  step fm; step fm
  have h := ddrain D 0 2 (by omega)
  rw [show 0+2*2+3*D = 3*D+4 from by ring] at h
  exact h

/-- One canonical step from an `a ≡ 1 (mod 3)` state. -/
theorem transR1 (k : ℕ) :
    (⟨3*k+1, 0, 0, 0, 0⟩ : Q) [fm]⊢* ⟨3*k+2, 0, 0, 0, 0⟩ := by
  have p1 : (⟨3*k+1, 0, 0, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, 0, 0, 3*k+1⟩ := by
    have h := paA (3*k+1) 0
    rw [Nat.zero_add] at h; exact h
  have p2 : (⟨0, 0, 0, 0, 3*k+1⟩ : Q) [fm]⊢* ⟨0, 0, 6*k+2, 3*k+1, 0⟩ := by
    have h := paB (3*k+1) 0 0
    rw [show 0+2*(3*k+1) = 6*k+2 from by ring, show 0+(3*k+1) = 3*k+1 from by ring] at h
    exact h
  have p3 : (⟨0, 0, 6*k+2, 3*k+1, 0⟩ : Q) [fm]⊢* ⟨0, 0, 2, k+1, 0⟩ := by
    have h := clean_rounds (2*k) 2 (k+1)
    rw [show 3*(2*k)+2 = 6*k+2 from by ring, show (2*k)+(k+1) = 3*k+1 from by ring] at h
    exact h
  have p4 : (⟨0, 0, 2, k+1, 0⟩ : Q) [fm]⊢* ⟨3*k+2, 0, 0, 0, 0⟩ := tailA k
  exact stepStar_trans p1 (stepStar_trans p2 (stepStar_trans p3 p4))

/-- One canonical step from an `a ≡ 2 (mod 3)` state. -/
theorem transR2 (k : ℕ) :
    (⟨3*k+2, 0, 0, 0, 0⟩ : Q) [fm]⊢* ⟨3*k+4, 0, 0, 0, 0⟩ := by
  have p1 : (⟨3*k+2, 0, 0, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, 0, 0, 3*k+2⟩ := by
    have h := paA (3*k+2) 0
    rw [Nat.zero_add] at h; exact h
  have p2 : (⟨0, 0, 0, 0, 3*k+2⟩ : Q) [fm]⊢* ⟨0, 0, 6*k+4, 3*k+2, 0⟩ := by
    have h := paB (3*k+2) 0 0
    rw [show 0+2*(3*k+2) = 6*k+4 from by ring, show 0+(3*k+2) = 3*k+2 from by ring] at h
    exact h
  have p3 : (⟨0, 0, 6*k+4, 3*k+2, 0⟩ : Q) [fm]⊢* ⟨0, 0, 1, k+1, 0⟩ := by
    have h := clean_rounds (2*k+1) 1 (k+1)
    rw [show 3*(2*k+1)+1 = 6*k+4 from by ring, show (2*k+1)+(k+1) = 3*k+2 from by ring] at h
    exact h
  have p4 : (⟨0, 0, 1, k+1, 0⟩ : Q) [fm]⊢* ⟨3*k+4, 0, 0, 0, 0⟩ := tailB k
  exact stepStar_trans p1 (stepStar_trans p2 (stepStar_trans p3 p4))

/-- Two canonical steps map the canonical family to itself. -/
theorem main_trans (k : ℕ) :
    (⟨3*k+1, 0, 0, 0, 0⟩ : Q) [fm]⊢⁺ ⟨3*(k+1)+1, 0, 0, 0, 0⟩ := by
  have h : (⟨3*k+1, 0, 0, 0, 0⟩ : Q) [fm]⊢* ⟨3*(k+1)+1, 0, 0, 0, 0⟩ := by
    apply stepStar_trans (transR1 k)
    rw [show 3*(k+1)+1 = 3*k+4 from by ring]
    exact transR2 k
  apply stepStar_stepPlus h
  intro heq
  injection heq with h1 _
  omega

theorem nonhalt : ¬halts fm c₀ := by
  apply progress_nonhalt_simple (fm := fm) (A := ℕ)
    (fun k ↦ (⟨3*k+1, 0, 0, 0, 0⟩ : Q)) 0
  intro k
  exact ⟨k+1, main_trans k⟩

end Sz23_694_unofficial_32
