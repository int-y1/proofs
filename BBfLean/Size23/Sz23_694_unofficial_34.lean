import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #34: [1/15, 9/14, 4/3, 275/2, 7/11, 2/5]

Vector representation:
```
 0 -1 -1  0  0
-1  2  0 -1  0
 2 -1  0  0  0
-1  0  2  0  1
 0  0  0  1 -1
 1  0 -1  0  0
```

This Fractran program doesn't halt.

The reachable orbit passes through canonical states `(A, 0, 0, 0, 0)` with `A ≡ 1`
or `A ≡ 2 (mod 3)`. From such a state the machine converts `a` into `c, e` (rule R4),
spills `e` into `d` (R5), drains `c, d` in `R6·R2·R1·R1` rounds, and finishes with a
short `b/d` drain governed by the conserved quantity `a + 2b + 3d`. The net effect is
`A ↦ A + 1` when `A ≡ 1 (mod 3)` and `A ↦ A + 2` when `A ≡ 2 (mod 3)`. Composing the two
steps gives a clean odometer `(3k+1, 0, 0, 0, 0) ⊢⁺ (3(k+1)+1, 0, 0, 0, 0)`, so the orbit
grows forever and never halts. The initial state `(1,0,0,0,0)` is exactly the `k = 0`
canonical state.

Author: Claude Opus 4.8
Tokens used: 105836
-/

namespace Sz23_694_unofficial_34

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a+1, b, c, d+1, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+2, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+1, b, c, d, e⟩
  | _ => none

-- Phase 1: rule R4 repeated, moving `a` into `c` (×2) and `e` (×1).
theorem phase1 : ∀ A c e, (⟨A, 0, c, 0, e⟩ : Q) [fm]⊢* ⟨0, 0, c + 2*A, 0, e + A⟩ := by
  intro A
  induction' A with A ih <;> intro c e
  · finish
  · step fm
    apply stepStar_trans (ih (c+2) (e+1))
    ring_nf; finish

-- Phase 2: rule R5 repeated, spilling `e` into `d`.
theorem phase2 : ∀ E c d, (⟨0, 0, c, d, E⟩ : Q) [fm]⊢* ⟨0, 0, c, d + E, 0⟩ := by
  intro E
  induction' E with E ih <;> intro c d
  · finish
  · step fm
    apply stepStar_trans (ih c (d+1))
    ring_nf; finish

-- Combined opening: reach the drain configuration `(0, 0, 2A, A, 0)`.
theorem setup : ∀ A, (⟨A, 0, 0, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, 2*A, A, 0⟩ := by
  intro A
  have h1 : (⟨A, 0, 0, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, 2*A, 0, A⟩ := by
    have := phase1 A 0 0; simpa using this
  have h2 : (⟨0, 0, 2*A, 0, A⟩ : Q) [fm]⊢* ⟨0, 0, 2*A, A, 0⟩ := by
    have := phase2 A (2*A) 0; simpa using this
  exact stepStar_trans h1 h2

-- One drain round: `R6·R2·R1·R1`, consuming 3 from `c` and 1 from `d`.
theorem round : ∀ c d, (⟨0, 0, c+3, d+1, 0⟩ : Q) [fm]⊢* ⟨0, 0, c, d, 0⟩ := by
  intro c d
  step fm; step fm; step fm; step fm; finish

-- `n` drain rounds.
theorem rounds : ∀ n c d, (⟨0, 0, c + 3*n, d + n, 0⟩ : Q) [fm]⊢* ⟨0, 0, c, d, 0⟩ := by
  intro n
  induction' n with n ih <;> intro c d
  · finish
  · have h1 : (⟨0, 0, c + 3*(n+1), d + (n+1), 0⟩ : Q) [fm]⊢* ⟨0, 0, c + 3*n, d + n, 0⟩ := by
      rw [show c + 3*(n+1) = (c + 3*n) + 3 from by ring,
          show d + (n+1) = (d + n) + 1 from by ring]
      exact round (c + 3*n) (d + n)
    exact stepStar_trans h1 (ih c d)

-- Drain of `b` alone (rule R3), when `d = 0`.
theorem drainB : ∀ b a, (⟨a, b, 0, 0, 0⟩ : Q) [fm]⊢* ⟨a + 2*b, 0, 0, 0, 0⟩ := by
  intro b
  induction' b with b ih <;> intro a
  · finish
  · step fm
    apply stepStar_trans (ih (a+2))
    ring_nf; finish

-- Combined `b/d` drain; `a + 2b + 3d` is conserved and equals the final `a`.
theorem drainBD : ∀ d a b, 1 ≤ a + b →
    (⟨a, b, 0, d, 0⟩ : Q) [fm]⊢* ⟨a + 2*b + 3*d, 0, 0, 0, 0⟩ := by
  intro d
  induction' d with d ih <;> intro a b hab
  · exact drainB b a
  · rcases a with _ | a'
    · obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      step fm; step fm
      apply stepStar_trans (ih 1 (b'+2) (by omega))
      ring_nf; finish
    · step fm
      apply stepStar_trans (ih a' (b+2) (by omega))
      ring_nf; finish

-- Endgame when the round drain stops at `c = 2` (case `A ≡ 1 mod 3`).
theorem endgame2 : ∀ d, (⟨0, 0, 2, d+1, 0⟩ : Q) [fm]⊢* ⟨3*d + 2, 0, 0, 0, 0⟩ := by
  intro d
  have h1 : (⟨0, 0, 2, d+1, 0⟩ : Q) [fm]⊢* ⟨2, 0, 0, d, 0⟩ := by
    step fm; step fm; step fm; step fm; finish
  have h2 : (⟨2, 0, 0, d, 0⟩ : Q) [fm]⊢* ⟨3*d + 2, 0, 0, 0, 0⟩ := by
    have h := drainBD d 2 0 (by omega)
    rwa [show 2 + 2*0 + 3*d = 3*d + 2 from by ring] at h
  exact stepStar_trans h1 h2

-- Endgame when the round drain stops at `c = 1` (case `A ≡ 2 mod 3`).
theorem endgame1 : ∀ d, (⟨0, 0, 1, d+1, 0⟩ : Q) [fm]⊢* ⟨3*d + 4, 0, 0, 0, 0⟩ := by
  intro d
  have h1 : (⟨0, 0, 1, d+1, 0⟩ : Q) [fm]⊢* ⟨2, 1, 0, d, 0⟩ := by
    step fm; step fm; step fm; finish
  have h2 : (⟨2, 1, 0, d, 0⟩ : Q) [fm]⊢* ⟨3*d + 4, 0, 0, 0, 0⟩ := by
    have h := drainBD d 2 1 (by omega)
    rwa [show 2 + 2*1 + 3*d = 3*d + 4 from by ring] at h
  exact stepStar_trans h1 h2

-- Canonical step for `A = 3k+1`: `A ↦ A+1`.
theorem macro1 : ∀ k, (⟨3*k+1, 0, 0, 0, 0⟩ : Q) [fm]⊢* ⟨3*k+2, 0, 0, 0, 0⟩ := by
  intro k
  apply stepStar_trans (setup (3*k+1))
  rw [show 2*(3*k+1) = 2 + 3*(2*k) from by ring,
      show 3*k+1 = (k+1) + 2*k from by ring]
  exact stepStar_trans (rounds (2*k) 2 (k+1)) (endgame2 k)

-- Canonical step for `A = 3k+2`: `A ↦ A+2`.
theorem macro2 : ∀ k, (⟨3*k+2, 0, 0, 0, 0⟩ : Q) [fm]⊢* ⟨3*k+4, 0, 0, 0, 0⟩ := by
  intro k
  apply stepStar_trans (setup (3*k+2))
  rw [show 2*(3*k+2) = 1 + 3*(2*k+1) from by ring,
      show 3*k+2 = (k+1) + (2*k+1) from by ring]
  exact stepStar_trans (rounds (2*k+1) 1 (k+1)) (endgame1 k)

-- Two canonical steps compose into the odometer map `k ↦ k+1`.
theorem macro_full : ∀ k,
    (⟨3*k+1, 0, 0, 0, 0⟩ : Q) [fm]⊢⁺ ⟨3*(k+1)+1, 0, 0, 0, 0⟩ := by
  intro k
  have hstar : (⟨3*k+1, 0, 0, 0, 0⟩ : Q) [fm]⊢* ⟨3*(k+1)+1, 0, 0, 0, 0⟩ := by
    apply stepStar_trans (macro1 k)
    rw [show 3*(k+1)+1 = 3*k+4 from by ring]
    exact macro2 k
  exact stepStar_stepPlus hstar (by intro h; injection h with h1 _; omega)

theorem nonhalt : ¬halts fm c₀ := by
  apply progress_nonhalt_simple (C := fun k => (⟨3*k+1, 0, 0, 0, 0⟩ : Q)) (i₀ := 0)
  intro k
  exact ⟨k+1, macro_full k⟩
