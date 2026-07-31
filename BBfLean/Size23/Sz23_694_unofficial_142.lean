import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #142: [11/105, 4/3, 75/22, 7/2, 99/7]

Vector representation:
```
 0 -1 -1 -1  1
 2 -1  0  0  0
-1  1  2  0 -1
-1  0  0  1  0
 0  2  0 -1  1
```

This Fractran program doesn't halt.

The orbit settles into a canonical family `(a, 0, C, 0, 0)` with `a` not divisible
by `3`, which grows quadratically. Each macro-step drains `a` into `d` (rule R4),
grinds `(c, d)` down in `R5,R1,R1` rounds building up `e`, then a short residue tail
(dispatched on `a mod 3`) followed by an `R3,R2` bounce that refills `a` and `c` for
the next canonical state. The induced map is a clean odometer: from `a ≡ 1 (mod 3)`
it maps `(a, C) ↦ (a+4, C+(4a+2)/3)`, and from `a ≡ 2 (mod 3)` it maps
`(a, C) ↦ (a+2, C+(4a+1)/3)`, with `a mod 3` alternating between `1` and `2` forever.
Combining the two residue steps yields `(6m+7, 0, 8m²+17m+9, 0, 0) ⊢⁺
(6m+13, 0, 8m²+33m+34, 0, 0)`, so the machine runs forever.

Author: Claude Code (Opus 4.8)
Tokens used: 136906
-/

namespace Sz23_694_unofficial_142

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d+1, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d, e+1⟩ => some ⟨a, b+1, c+2, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+2, c, d, e+1⟩
  | _ => none

/-- Phase A: drain register `a` into `d` using rule R4. -/
theorem r4_chain : ∀ k c d, (⟨k, 0, c, d, 0⟩ : Q) [fm]⊢* ⟨0, 0, c, d + k, 0⟩ := by
  intro k; induction k with
  | zero => intro c d; exists 0
  | succ k ih =>
    intro c d
    step fm
    apply stepStar_trans (ih c (d + 1))
    rw [show d + 1 + k = d + (k + 1) from by ring]; finish

/-- Phase B rounds: each `R5,R1,R1` round moves `3` out of `d` and `2` out of `c`,
adding `3` to `e`. -/
theorem r5r1r1_chain : ∀ k c d e,
    (⟨0, 0, c + 2 * k, d + 3 * k, e⟩ : Q) [fm]⊢* ⟨0, 0, c, d, e + 3 * k⟩ := by
  intro k; induction k with
  | zero => intro c d e; exists 0
  | succ k ih =>
    intro c d e
    rw [show c + 2 * (k + 1) = (c + 2 * k) + 2 from by ring,
        show d + 3 * (k + 1) = (d + 3 * k) + 3 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih c d (e + 3))
    rw [show e + 3 + 3 * k = e + 3 * (k + 1) from by ring]; finish

/-- Phase C: each `R3,R2` round adds `1` to `a` and `2` to `c`, spending one unit of
`e`. -/
theorem r3r2_chain : ∀ k a c,
    (⟨a + 1, 0, c, 0, k⟩ : Q) [fm]⊢* ⟨a + 1 + k, 0, c + 2 * k, 0, 0⟩ := by
  intro k; induction k with
  | zero => intro a c; exists 0
  | succ k ih =>
    intro a c
    step fm; step fm
    apply stepStar_trans (ih (a + 1) (c + 2))
    rw [show (a + 1) + 1 + k = a + 1 + (k + 1) from by ring,
        show (c + 2) + 2 * k = c + 2 * (k + 1) from by ring]; finish

/-- One canonical step from an `a ≡ 1 (mod 3)` state. -/
theorem transQ (q c : ℕ) :
    (⟨3 * q + 1, 0, c + 2 * q, 0, 0⟩ : Q) [fm]⊢⁺ ⟨3 * q + 5, 0, c + 6 * q + 2, 0, 0⟩ := by
  have p1 : (⟨3 * q + 1, 0, c + 2 * q, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, c + 2 * q, 3 * q + 1, 0⟩ := by
    have h := r4_chain (3 * q + 1) (c + 2 * q) 0
    rw [Nat.zero_add] at h; exact h
  have p2 : (⟨0, 0, c + 2 * q, 3 * q + 1, 0⟩ : Q) [fm]⊢* ⟨0, 0, c, 1, 3 * q⟩ := by
    have h := r5r1r1_chain q c 1 0
    rw [show (1 : ℕ) + 3 * q = 3 * q + 1 from by ring, Nat.zero_add] at h
    exact h
  have p3 : (⟨0, 0, c, 1, 3 * q⟩ : Q) [fm]⊢⁺ ⟨4, 0, c, 0, 3 * q + 1⟩ := by
    step fm; step fm; step fm; finish
  have p4 : (⟨4, 0, c, 0, 3 * q + 1⟩ : Q) [fm]⊢* ⟨3 * q + 5, 0, c + 6 * q + 2, 0, 0⟩ := by
    have h := r3r2_chain (3 * q + 1) 3 c
    rw [show 3 + 1 + (3 * q + 1) = 3 * q + 5 from by ring,
        show c + 2 * (3 * q + 1) = c + 6 * q + 2 from by ring] at h
    exact h
  exact stepStar_stepPlus_stepPlus p1
    (stepStar_stepPlus_stepPlus p2 (stepPlus_stepStar_stepPlus p3 p4))

/-- One canonical step from an `a ≡ 2 (mod 3)` state. -/
theorem transP (q c : ℕ) :
    (⟨3 * q + 2, 0, c + 2 * q + 1, 0, 0⟩ : Q) [fm]⊢⁺ ⟨3 * q + 4, 0, c + 6 * q + 4, 0, 0⟩ := by
  have p1 : (⟨3 * q + 2, 0, c + 2 * q + 1, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, c + 2 * q + 1, 3 * q + 2, 0⟩ := by
    have h := r4_chain (3 * q + 2) (c + 2 * q + 1) 0
    rw [Nat.zero_add] at h; exact h
  have p2 : (⟨0, 0, c + 2 * q + 1, 3 * q + 2, 0⟩ : Q) [fm]⊢* ⟨0, 0, c + 1, 2, 3 * q⟩ := by
    have h := r5r1r1_chain q (c + 1) 2 0
    rw [show (c + 1) + 2 * q = c + 2 * q + 1 from by ring,
        show (2 : ℕ) + 3 * q = 3 * q + 2 from by ring, Nat.zero_add] at h
    exact h
  have p3 : (⟨0, 0, c + 1, 2, 3 * q⟩ : Q) [fm]⊢⁺ ⟨2, 0, c, 0, 3 * q + 2⟩ := by
    step fm; step fm; step fm; finish
  have p4 : (⟨2, 0, c, 0, 3 * q + 2⟩ : Q) [fm]⊢* ⟨3 * q + 4, 0, c + 6 * q + 4, 0, 0⟩ := by
    have h := r3r2_chain (3 * q + 2) 1 c
    rw [show 1 + 1 + (3 * q + 2) = 3 * q + 4 from by ring,
        show c + 2 * (3 * q + 2) = c + 6 * q + 4 from by ring] at h
    exact h
  exact stepStar_stepPlus_stepPlus p1
    (stepStar_stepPlus_stepPlus p2 (stepPlus_stepStar_stepPlus p3 p4))

/-- Two canonical steps map the canonical family to itself. -/
theorem main_trans (m : ℕ) :
    (⟨6 * m + 7, 0, 8 * m * m + 17 * m + 9, 0, 0⟩ : Q) [fm]⊢⁺
    ⟨6 * m + 13, 0, 8 * m * m + 33 * m + 34, 0, 0⟩ := by
  have hQ := transQ (2 * m + 2) (8 * m * m + 13 * m + 5)
  have hP := transP (2 * m + 3) (8 * m * m + 21 * m + 12)
  rw [show 3 * (2 * m + 2) + 1 = 6 * m + 7 from by ring,
      show (8 * m * m + 13 * m + 5) + 2 * (2 * m + 2) = 8 * m * m + 17 * m + 9 from by ring,
      show 3 * (2 * m + 2) + 5 = 6 * m + 11 from by ring,
      show (8 * m * m + 13 * m + 5) + 6 * (2 * m + 2) + 2 = 8 * m * m + 25 * m + 19 from by ring]
    at hQ
  rw [show 3 * (2 * m + 3) + 2 = 6 * m + 11 from by ring,
      show (8 * m * m + 21 * m + 12) + 2 * (2 * m + 3) + 1 = 8 * m * m + 25 * m + 19 from by ring,
      show 3 * (2 * m + 3) + 4 = 6 * m + 13 from by ring,
      show (8 * m * m + 21 * m + 12) + 6 * (2 * m + 3) + 4 = 8 * m * m + 33 * m + 34 from by ring]
    at hP
  exact stepPlus_trans hQ hP

theorem nonhalt : ¬halts fm c₀ := by
  have key : ¬halts fm (⟨7, 0, 9, 0, 0⟩ : Q) := by
    apply progress_nonhalt_simple (fm := fm) (A := ℕ)
      (fun m ↦ ⟨6 * m + 7, 0, 8 * m * m + 17 * m + 9, 0, 0⟩) 0
    intro m
    refine ⟨m + 1, ?_⟩
    show (⟨6 * m + 7, 0, 8 * m * m + 17 * m + 9, 0, 0⟩ : Q) [fm]⊢⁺
      ⟨6 * (m + 1) + 7, 0, 8 * (m + 1) * (m + 1) + 17 * (m + 1) + 9, 0, 0⟩
    rw [show 6 * (m + 1) + 7 = 6 * m + 13 from by ring,
        show 8 * (m + 1) * (m + 1) + 17 * (m + 1) + 9 = 8 * m * m + 33 * m + 34 from by ring]
    exact main_trans m
  exact stepStar_not_halts_not_halts (c₂ := ⟨7, 0, 9, 0, 0⟩) (by execute fm 27) key

end Sz23_694_unofficial_142
