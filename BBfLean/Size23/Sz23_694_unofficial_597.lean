import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #597: [9/10, 1/21, 4/3, 539/2, 5/11, 2/7]

Vector representation:
```
-1  2 -1  0  0
 0 -1  0 -1  0
 2 -1  0  0  0
-1  0  0  2  1
 0  0  1  0 -1
 1  0  0 -1  0
```

This Fractran program doesn't halt.

The canonical states have the form `(a, 0, 0, 0, 0)`, where `a` ranges over the
positive integers that are not multiples of 3. Rule R4 drains `a` into `(d, e)`
as `(0,0,0,2a,a)`, R5 moves `e` into `c` giving `(0,0,a,2a,0)`, and an interleaved
super-round `(R6,R1,R2,R1... )` grinds `c` and `d` down. Because this machine is
the register relabel `σ = swap(c,d)` of #21 but with the top two fractions swapped,
the endgame chains rule R1 (draining `a` and `c` together into `b`) followed by R3
(draining `b` back into `a`); the linear invariant `a + 2b + 3c` is preserved there,
so the drain lands cleanly on the next canonical state. The net map is `a → a+1` when
`a ≡ 1 (mod 3)` and `a → a+2` when `a ≡ 2 (mod 3)`, so `a` grows without bound.
Composing the two residue transitions gives a macro `(3k+1,…) ⊢⁺ (3(k+1)+1,…)`,
proving non-halting.

Author: Claude Opus 4.8
Tokens used: 108150
-/

namespace Sz23_694_unofficial_597

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b, c+1, d, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b+1, c, d+1, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+2, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a+1, b, c, d, e⟩
  | _ => none

/-- Phase 1: repeatedly fire R4, draining `a` into `d` (×2) and `e`. -/
theorem drain_a : ∀ a d e, (⟨a, 0, 0, d, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, d+2*a, e+a⟩ := by
  intro a; induction a with
  | zero => intro d e; exists 0
  | succ a ih =>
    intro d e
    step fm
    apply stepStar_trans (ih (d+2) (e+1))
    rw [show d+2+2*a = d+2*(a+1) from by ring, show e+1+a = e+(a+1) from by ring]
    finish

/-- Phase 2: repeatedly fire R5, moving `e` into `c`. -/
theorem e_to_c : ∀ e c d, (⟨0, 0, c, d, e⟩ : Q) [fm]⊢* ⟨0, 0, c+e, d, 0⟩ := by
  intro e; induction e with
  | zero => intro c d; exists 0
  | succ e ih =>
    intro c d
    step fm
    apply stepStar_trans (ih (c+1) d)
    rw [show c+1+e = c+(e+1) from by ring]
    finish

/-- Phase 3 rounds: each round (R6,R1,R2,R2) removes 1 from `c` and 3 from `d`. -/
theorem rounds : ∀ n c d, (⟨0, 0, c+n, d+3*n, 0⟩ : Q) [fm]⊢* ⟨0, 0, c, d, 0⟩ := by
  intro n; induction n with
  | zero => intro c d; exists 0
  | succ n ih =>
    intro c d
    rw [show c+(n+1) = (c+n)+1 from by ring, show d+3*(n+1) = (d+3*n)+3 from by ring]
    step fm; step fm; step fm; step fm
    exact ih c d

/-- Drain of `b` into `a` via R3, when `c = d = e = 0`. -/
theorem b_drain : ∀ b a, (⟨a, b, 0, 0, 0⟩ : Q) [fm]⊢* ⟨a+2*b, 0, 0, 0, 0⟩ := by
  intro b; induction b with
  | zero => intro a; rw [show a+2*0 = a from by ring]; exists 0
  | succ b ih =>
    intro a
    have hstep : (⟨a, b+1, 0, 0, 0⟩ : Q) [fm]⊢ ⟨a+2, b, 0, 0, 0⟩ := by
      rcases a with _ | a <;> rfl
    apply stepStar_trans (step_stepStar hstep)
    have h := ih (a+2)
    rw [show a+2+2*b = a+2*(b+1) from by ring] at h
    exact h

/-- Endgame drain: from `(a,b,c,0,0)` the invariant `a+2b+3c` is preserved and the
orbit lands on `(a+2b+3c,0,0,0,0)`. Measure `3c+b` strictly decreases each step and
the guard `a ≥ 1 ∨ b ≥ 1` is maintained, so R1/R3 alternate without getting stuck. -/
theorem drain_bc : ∀ m a b c, 3*c + b = m → (a ≥ 1 ∨ b ≥ 1) →
    (⟨a, b, c, 0, 0⟩ : Q) [fm]⊢* ⟨a + 2*b + 3*c, 0, 0, 0, 0⟩ := by
  intro m
  induction' m using Nat.strongRecOn with m ih
  intro a b c hm hab
  rcases c with _ | c'
  · rw [show a + 2*b + 3*0 = a + 2*b from by ring]
    exact b_drain b a
  · rcases a with _ | a'
    · rcases b with _ | b'
      · rcases hab with h | h <;> omega
      · have hstep : (⟨0, b'+1, c'+1, 0, 0⟩ : Q) [fm]⊢ ⟨2, b', c'+1, 0, 0⟩ := rfl
        apply stepStar_trans (step_stepStar hstep)
        have h := ih (3*(c'+1) + b') (by omega) 2 b' (c'+1) rfl (by omega)
        rw [show 2 + 2*b' + 3*(c'+1) = 0 + 2*(b'+1) + 3*(c'+1) from by ring] at h
        exact h
    · have hstep : (⟨a'+1, b, c'+1, 0, 0⟩ : Q) [fm]⊢ ⟨a', b+2, c', 0, 0⟩ := rfl
      apply stepStar_trans (step_stepStar hstep)
      have h := ih (3*c' + (b+2)) (by omega) a' (b+2) c' rfl (by omega)
      rw [show a' + 2*(b+2) + 3*c' = (a'+1) + 2*b + 3*(c'+1) from by ring] at h
      exact h

/-- Canonical transition from an `a ≡ 1 (mod 3)` state: `a → a+1`. -/
theorem transA (k : ℕ) :
    (⟨3*k+1, 0, 0, 0, 0⟩ : Q) [fm]⊢⁺ ⟨3*k+2, 0, 0, 0, 0⟩ := by
  have p1 : (⟨3*k+1, 0, 0, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, 0, 6*k+2, 3*k+1⟩ := by
    have h := drain_a (3*k+1) 0 0
    rw [show (0:ℕ)+2*(3*k+1) = 6*k+2 from by ring,
        show (0:ℕ)+(3*k+1) = 3*k+1 from by ring] at h
    exact h
  have p2 : (⟨0, 0, 0, 6*k+2, 3*k+1⟩ : Q) [fm]⊢* ⟨0, 0, 3*k+1, 6*k+2, 0⟩ := by
    have h := e_to_c (3*k+1) 0 (6*k+2)
    rw [show (0:ℕ)+(3*k+1) = 3*k+1 from by ring] at h
    exact h
  have p3 : (⟨0, 0, 3*k+1, 6*k+2, 0⟩ : Q) [fm]⊢* ⟨0, 0, k+1, 2, 0⟩ := by
    have h := rounds (2*k) (k+1) 2
    rw [show (k+1)+2*k = 3*k+1 from by ring, show 2+3*(2*k) = 6*k+2 from by ring] at h
    exact h
  have p4 : (⟨0, 0, k+1, 2, 0⟩ : Q) [fm]⊢⁺ ⟨3*k+2, 0, 0, 0, 0⟩ := by
    have hd : (⟨0, 1, k, 0, 0⟩ : Q) [fm]⊢* ⟨3*k+2, 0, 0, 0, 0⟩ := by
      have h := drain_bc (3*k+1) 0 1 k rfl (by omega)
      rw [show 0 + 2*1 + 3*k = 3*k+2 from by ring] at h
      exact h
    refine stepPlus_stepStar_stepPlus ?_ hd
    step fm; step fm; step fm; finish
  exact stepStar_stepPlus_stepPlus (stepStar_trans p1 (stepStar_trans p2 p3)) p4

/-- Canonical transition from an `a ≡ 2 (mod 3)` state: `a → a+2`. -/
theorem transB (k : ℕ) :
    (⟨3*k+2, 0, 0, 0, 0⟩ : Q) [fm]⊢⁺ ⟨3*k+4, 0, 0, 0, 0⟩ := by
  have p1 : (⟨3*k+2, 0, 0, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, 0, 6*k+4, 3*k+2⟩ := by
    have h := drain_a (3*k+2) 0 0
    rw [show (0:ℕ)+2*(3*k+2) = 6*k+4 from by ring,
        show (0:ℕ)+(3*k+2) = 3*k+2 from by ring] at h
    exact h
  have p2 : (⟨0, 0, 0, 6*k+4, 3*k+2⟩ : Q) [fm]⊢* ⟨0, 0, 3*k+2, 6*k+4, 0⟩ := by
    have h := e_to_c (3*k+2) 0 (6*k+4)
    rw [show (0:ℕ)+(3*k+2) = 3*k+2 from by ring] at h
    exact h
  have p3 : (⟨0, 0, 3*k+2, 6*k+4, 0⟩ : Q) [fm]⊢* ⟨0, 0, k+1, 1, 0⟩ := by
    have h := rounds (2*k+1) (k+1) 1
    rw [show (k+1)+(2*k+1) = 3*k+2 from by ring, show 1+3*(2*k+1) = 6*k+4 from by ring] at h
    exact h
  have p4 : (⟨0, 0, k+1, 1, 0⟩ : Q) [fm]⊢⁺ ⟨3*k+4, 0, 0, 0, 0⟩ := by
    have hd : (⟨1, 0, k+1, 0, 0⟩ : Q) [fm]⊢* ⟨3*k+4, 0, 0, 0, 0⟩ := by
      have h := drain_bc (3*(k+1)) 1 0 (k+1) rfl (by omega)
      rw [show 1 + 2*0 + 3*(k+1) = 3*k+4 from by ring] at h
      exact h
    refine stepPlus_stepStar_stepPlus ?_ hd
    step fm; finish
  exact stepStar_stepPlus_stepPlus (stepStar_trans p1 (stepStar_trans p2 p3)) p4

/-- Two canonical steps map the family `(3k+1,…)` to `(3(k+1)+1,…)`. -/
theorem main_trans (k : ℕ) :
    (⟨3*k+1, 0, 0, 0, 0⟩ : Q) [fm]⊢⁺ ⟨3*(k+1)+1, 0, 0, 0, 0⟩ := by
  have h := stepPlus_trans (transA k) (transB k)
  rw [show 3*k+4 = 3*(k+1)+1 from by ring] at h
  exact h

theorem nonhalt : ¬halts fm c₀ := by
  apply progress_nonhalt_simple (fm := fm) (A := ℕ)
    (fun k ↦ (⟨3*k+1, 0, 0, 0, 0⟩ : Q)) 0
  intro k
  exact ⟨k+1, main_trans k⟩

end Sz23_694_unofficial_597
