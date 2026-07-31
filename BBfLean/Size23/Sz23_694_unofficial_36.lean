import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #36: [1/15, 9/14, 4/3, 55/2, 35/11, 2/5]

Vector representation:
```
 0 -1 -1  0  0
-1  2  0 -1  0
 2 -1  0  0  0
-1  0  1  0  1
 0  0  1  1 -1
 1  0 -1  0  0
```

This Fractran program doesn't halt.

The reachable orbit is a clean odometer on the canonical family `(m,0,0,0,0)`.
From `(m,0,0,0,0)` the machine runs `a→c,e` (R4), then `e→c,d` (R5), then drains
`c,d` down through a coupled `d/b/a` phase, arriving back at `(m',0,0,0,0)`. The
index map is `m ↦ m+1` when `m ≡ 1 (mod 3)` and `m ↦ m+2` when `m ≡ 2 (mod 3)`,
so `m mod 3` alternates between `1` and `2` and never reaches `0`; no state ever
halts. Starting from `(1,0,0,0,0)` the sequence is `1,2,4,5,7,8,10,11,…`.

Author: Claude Opus 4.8
Tokens used: 123598
-/

namespace Sz23_694_unofficial_36

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a+1, b, c, d+1, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+1, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+1, d+1, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+1, b, c, d, e⟩
  | _ => none

/-- `a`-drain (R4 chain): each step moves one unit of `a` into `c` and `e`. -/
theorem aDrain : ∀ m c e, (⟨m, 0, c, 0, e⟩ : Q) [fm]⊢* ⟨0, 0, c + m, 0, e + m⟩ := by
  intro m; induction m with
  | zero =>
    intro c e
    rw [show c + 0 = c from by ring, show e + 0 = e from by ring]; exists 0
  | succ m ih =>
    intro c e
    step fm
    apply stepStar_trans (ih (c + 1) (e + 1))
    rw [show c + 1 + m = c + (m + 1) from by ring,
        show e + 1 + m = e + (m + 1) from by ring]; finish

/-- `e`-drain (R5 chain): each step moves one unit of `e` into `c` and `d`. -/
theorem eDrain : ∀ e c d, (⟨0, 0, c, d, e⟩ : Q) [fm]⊢* ⟨0, 0, c + e, d + e, 0⟩ := by
  intro e; induction e with
  | zero =>
    intro c d
    rw [show c + 0 = c from by ring, show d + 0 = d from by ring]; exists 0
  | succ e ih =>
    intro c d
    step fm
    apply stepStar_trans (ih (c + 1) (d + 1))
    rw [show c + 1 + e = c + (e + 1) from by ring,
        show d + 1 + e = d + (e + 1) from by ring]; finish

/-- `c,d`-subcycle (R6,R2,R1,R1 per round): each round removes `3` from `c` and `1`
from `d`. -/
theorem cChain : ∀ r c d, (⟨0, 0, c + 3 * r, d + r, 0⟩ : Q) [fm]⊢* ⟨0, 0, c, d, 0⟩ := by
  intro r; induction r with
  | zero =>
    intro c d
    rw [show c + 3 * 0 = c from by ring, show d + 0 = d from by ring]; exists 0
  | succ r ih =>
    intro c d
    rw [show c + 3 * (r + 1) = c + 3 * r + 3 from by ring,
        show d + (r + 1) = d + r + 1 from by ring]
    step fm; step fm; step fm; step fm
    exact ih c d

/-- Coupled drain of `d`,`b` into `a` (invariant `a + 2b + 3d`). As long as
`a + b ≥ 1` the drain reaches the canonical form `(a+2b+3d,0,0,0,0)`. -/
theorem drainAB : ∀ N a b d, 3 * d + b = N → 1 ≤ a + b →
    (⟨a, b, 0, d, 0⟩ : Q) [fm]⊢* ⟨a + 2 * b + 3 * d, 0, 0, 0, 0⟩ := by
  intro N
  induction' N using Nat.strongRecOn with N ih
  intro a b d hN hab
  rcases d with _ | d'
  · rcases b with _ | b'
    · rw [show a + 2 * 0 + 3 * 0 = a from by ring]; exists 0
    · step fm
      have h := ih (3 * 0 + b') (by omega) (a + 2) b' 0 rfl (by omega)
      rw [show a + 2 * (b' + 1) + 3 * 0 = a + 2 + 2 * b' + 3 * 0 from by ring]
      exact h
  · rcases a with _ | a'
    · rcases b with _ | b'
      · exfalso; omega
      · step fm
        have h := ih (3 * (d' + 1) + b') (by omega) 2 b' (d' + 1) rfl (by omega)
        rw [show 0 + 2 * (b' + 1) + 3 * (d' + 1) = 2 + 2 * b' + 3 * (d' + 1) from by ring]
        exact h
    · step fm
      have h := ih (3 * d' + (b + 2)) (by omega) a' (b + 2) d' rfl (by omega)
      rw [show a' + 1 + 2 * b + 3 * (d' + 1) = a' + 2 * (b + 2) + 3 * d' from by ring]
      exact h

/-- Macro step for `m ≡ 1 (mod 3)`: `(3t+1,0,0,0,0) → (3t+2,0,0,0,0)`. -/
theorem trans1 (t : ℕ) :
    (⟨3 * t + 1, 0, 0, 0, 0⟩ : Q) [fm]⊢⁺ ⟨3 * t + 2, 0, 0, 0, 0⟩ := by
  have hA : (⟨3 * t + 1, 0, 0, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, 3 * t + 1, 0, 3 * t + 1⟩ := by
    have h := aDrain (3 * t + 1) 0 0
    rw [show (0 : ℕ) + (3 * t + 1) = 3 * t + 1 from by ring] at h
    exact h
  have hB : (⟨0, 0, 3 * t + 1, 0, 3 * t + 1⟩ : Q) [fm]⊢* ⟨0, 0, 6 * t + 2, 3 * t + 1, 0⟩ := by
    have h := eDrain (3 * t + 1) (3 * t + 1) 0
    rw [show 3 * t + 1 + (3 * t + 1) = 6 * t + 2 from by ring,
        show (0 : ℕ) + (3 * t + 1) = 3 * t + 1 from by ring] at h
    exact h
  have hC : (⟨0, 0, 6 * t + 2, 3 * t + 1, 0⟩ : Q) [fm]⊢* ⟨0, 0, 2, t + 1, 0⟩ := by
    have h := cChain (2 * t) 2 (t + 1)
    rw [show (2 : ℕ) + 3 * (2 * t) = 6 * t + 2 from by ring,
        show t + 1 + 2 * t = 3 * t + 1 from by ring] at h
    exact h
  have hD : (⟨0, 0, 2, t + 1, 0⟩ : Q) [fm]⊢⁺ ⟨2, 0, 0, t, 0⟩ := by
    step fm; step fm; step fm; step fm; finish
  have hE : (⟨2, 0, 0, t, 0⟩ : Q) [fm]⊢* ⟨3 * t + 2, 0, 0, 0, 0⟩ := by
    have h := drainAB (3 * t) 2 0 t rfl (by omega)
    rw [show 2 + 2 * 0 + 3 * t = 3 * t + 2 from by ring] at h
    exact h
  have hfront := stepStar_trans hA (stepStar_trans hB hC)
  exact stepStar_stepPlus_stepPlus hfront (stepPlus_stepStar_stepPlus hD hE)

/-- Macro step for `m ≡ 2 (mod 3)`: `(3t+2,0,0,0,0) → (3t+4,0,0,0,0)`. -/
theorem trans2 (t : ℕ) :
    (⟨3 * t + 2, 0, 0, 0, 0⟩ : Q) [fm]⊢⁺ ⟨3 * t + 4, 0, 0, 0, 0⟩ := by
  have hA : (⟨3 * t + 2, 0, 0, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, 3 * t + 2, 0, 3 * t + 2⟩ := by
    have h := aDrain (3 * t + 2) 0 0
    rw [show (0 : ℕ) + (3 * t + 2) = 3 * t + 2 from by ring] at h
    exact h
  have hB : (⟨0, 0, 3 * t + 2, 0, 3 * t + 2⟩ : Q) [fm]⊢* ⟨0, 0, 6 * t + 4, 3 * t + 2, 0⟩ := by
    have h := eDrain (3 * t + 2) (3 * t + 2) 0
    rw [show 3 * t + 2 + (3 * t + 2) = 6 * t + 4 from by ring,
        show (0 : ℕ) + (3 * t + 2) = 3 * t + 2 from by ring] at h
    exact h
  have hC : (⟨0, 0, 6 * t + 4, 3 * t + 2, 0⟩ : Q) [fm]⊢* ⟨0, 0, 1, t + 1, 0⟩ := by
    have h := cChain (2 * t + 1) 1 (t + 1)
    rw [show (1 : ℕ) + 3 * (2 * t + 1) = 6 * t + 4 from by ring,
        show t + 1 + (2 * t + 1) = 3 * t + 2 from by ring] at h
    exact h
  have hD : (⟨0, 0, 1, t + 1, 0⟩ : Q) [fm]⊢⁺ ⟨0, 2, 0, t, 0⟩ := by
    step fm; step fm; finish
  have hE : (⟨0, 2, 0, t, 0⟩ : Q) [fm]⊢* ⟨3 * t + 4, 0, 0, 0, 0⟩ := by
    have h := drainAB (3 * t + 2) 0 2 t rfl (by omega)
    rw [show 0 + 2 * 2 + 3 * t = 3 * t + 4 from by ring] at h
    exact h
  have hfront := stepStar_trans hA (stepStar_trans hB hC)
  exact stepStar_stepPlus_stepPlus hfront (stepPlus_stepStar_stepPlus hD hE)

theorem nonhalt : ¬halts fm c₀ := by
  apply progress_nonhalt_simple (fm := fm) (A := ℕ)
    (fun j ↦ (⟨3 * j + 1, 0, 0, 0, 0⟩ : Q)) 0
  intro j
  refine ⟨j + 1, ?_⟩
  show (⟨3 * j + 1, 0, 0, 0, 0⟩ : Q) [fm]⊢⁺ ⟨3 * (j + 1) + 1, 0, 0, 0, 0⟩
  rw [show 3 * (j + 1) + 1 = 3 * j + 4 from by ring]
  exact stepPlus_trans (trans1 j) (trans2 j)

end Sz23_694_unofficial_36
