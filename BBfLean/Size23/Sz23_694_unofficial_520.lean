import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #520: [7/30, 121/3, 75/77, 2/11, 63/2]

Vector representation:
```
-1 -1 -1  1  0
 0 -1  0  0  2
 0  1  2 -1 -1
 1  0  0  0 -1
-1  2  0  1  0
```

This Fractran program doesn't halt.

This machine is a register-relabeling of #517 (and hence #142): under the cyclic
permutation `⟨A,B,C,D,E⟩ ↦ ⟨C,A,B,D,E⟩` its rule set coincides, in the same order
and with the same priorities, with that of #517, so the dynamics are conjugate.
The orbit settles into a canonical family `(0, 0, C, 0, e)` with `e` not divisible
by `3`, where `C` grows quadratically. Each macro-step drains `e` into the growing
register (rule R4/R3 chain), grinds the counter down in `R5,R1,R1`-type rounds, then
a short residue tail (dispatched on `e mod 3`) followed by an `R5`-type bounce that
refills the registers for the next canonical state. The induced map is a clean
odometer alternating between the two residues `e ≡ 1` and `e ≡ 2 (mod 3)`; combining
the two residue steps yields
`(0, 0, 8m²+17m+9, 0, 6m+7) ⊢⁺ (0, 0, 8m²+33m+34, 0, 6m+13)`, so the machine runs
forever.

Author: Claude
Tokens used: 68422
-/

namespace Sz23_694_unofficial_520

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c+1, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d, e+2⟩
  | ⟨a, b, c, d+1, e+1⟩ => some ⟨a, b+1, c+2, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a+1, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+2, c, d+1, e⟩
  | _ => none

/-- A single R5 step, proven generically over the symbolic `d` register so that the
match compiler does not stall on it (see the destructured `d`-slot pitfall). -/
theorem r5_step (b c d : ℕ) : (⟨c + 1, 0, b, d, 0⟩ : Q) [fm]⊢ ⟨c, 2, b, d + 1, 0⟩ := by
  cases d <;> rfl

/-- Phase A: drain register `e` into the growing register using rule R4/R3. -/
theorem r4_chain : ∀ k c d, (⟨d, 0, c, 0, k⟩ : Q) [fm]⊢* ⟨d + k, 0, c, 0, 0⟩ := by
  intro k; induction k with
  | zero => intro c d; exists 0
  | succ k ih =>
    intro c d
    step fm
    apply stepStar_trans (ih c (d + 1))
    rw [show d + 1 + k = d + (k + 1) from by ring]; finish

/-- Phase B rounds: each `R5,R1,R1` round moves `3` out of `d` and `2` out of `b`,
adding `3` to `c`. -/
theorem r5r1r1_chain : ∀ k c d e,
    (⟨d + 3 * k, 0, c + 2 * k, e, 0⟩ : Q) [fm]⊢* ⟨d, 0, c, e + 3 * k, 0⟩ := by
  intro k; induction k with
  | zero => intro c d e; exists 0
  | succ k ih =>
    intro c d e
    rw [show c + 2 * (k + 1) = (c + 2 * k) + 2 from by ring,
        show d + 3 * (k + 1) = (d + 3 * k) + 3 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih c d (e + 3))
    rw [show e + 3 + 3 * k = e + 3 * (k + 1) from by ring]; finish

/-- Phase C: each `R3,R2` round adds `1` to `e` and `2` to the growing register,
spending one unit of `d`. -/
theorem r3r2_chain : ∀ k a c,
    (⟨0, 0, c, k, a + 1⟩ : Q) [fm]⊢* ⟨0, 0, c + 2 * k, 0, a + 1 + k⟩ := by
  intro k; induction k with
  | zero => intro a c; exists 0
  | succ k ih =>
    intro a c
    step fm; step fm
    apply stepStar_trans (ih (a + 1) (c + 2))
    rw [show (a + 1) + 1 + k = a + 1 + (k + 1) from by ring,
        show (c + 2) + 2 * k = c + 2 * (k + 1) from by ring]; finish

/-- One canonical step from an `e ≡ 1 (mod 3)` state. -/
theorem transQ (q c : ℕ) :
    (⟨0, 0, c + 2 * q, 0, 3 * q + 1⟩ : Q) [fm]⊢⁺ ⟨0, 0, c + 6 * q + 2, 0, 3 * q + 5⟩ := by
  have p1 : (⟨0, 0, c + 2 * q, 0, 3 * q + 1⟩ : Q) [fm]⊢* ⟨3 * q + 1, 0, c + 2 * q, 0, 0⟩ := by
    have h := r4_chain (3 * q + 1) (c + 2 * q) 0
    rw [Nat.zero_add] at h; exact h
  have p2 : (⟨3 * q + 1, 0, c + 2 * q, 0, 0⟩ : Q) [fm]⊢* ⟨1, 0, c, 3 * q, 0⟩ := by
    have h := r5r1r1_chain q c 1 0
    rw [show (1 : ℕ) + 3 * q = 3 * q + 1 from by ring, Nat.zero_add] at h
    exact h
  have p3 : (⟨1, 0, c, 3 * q, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, c, 3 * q + 1, 4⟩ := by
    apply step_stepPlus_stepPlus (r5_step c 0 (3 * q))
    step fm; step fm; finish
  have p4 : (⟨0, 0, c, 3 * q + 1, 4⟩ : Q) [fm]⊢* ⟨0, 0, c + 6 * q + 2, 0, 3 * q + 5⟩ := by
    have h := r3r2_chain (3 * q + 1) 3 c
    rw [show 3 + 1 + (3 * q + 1) = 3 * q + 5 from by ring,
        show c + 2 * (3 * q + 1) = c + 6 * q + 2 from by ring] at h
    exact h
  exact stepStar_stepPlus_stepPlus p1
    (stepStar_stepPlus_stepPlus p2 (stepPlus_stepStar_stepPlus p3 p4))

/-- One canonical step from an `e ≡ 2 (mod 3)` state. -/
theorem transP (q c : ℕ) :
    (⟨0, 0, c + 2 * q + 1, 0, 3 * q + 2⟩ : Q) [fm]⊢⁺ ⟨0, 0, c + 6 * q + 4, 0, 3 * q + 4⟩ := by
  have p1 : (⟨0, 0, c + 2 * q + 1, 0, 3 * q + 2⟩ : Q) [fm]⊢* ⟨3 * q + 2, 0, c + 2 * q + 1, 0, 0⟩ := by
    have h := r4_chain (3 * q + 2) (c + 2 * q + 1) 0
    rw [Nat.zero_add] at h; exact h
  have p2 : (⟨3 * q + 2, 0, c + 2 * q + 1, 0, 0⟩ : Q) [fm]⊢* ⟨2, 0, c + 1, 3 * q, 0⟩ := by
    have h := r5r1r1_chain q (c + 1) 2 0
    rw [show (c + 1) + 2 * q = c + 2 * q + 1 from by ring,
        show (2 : ℕ) + 3 * q = 3 * q + 2 from by ring, Nat.zero_add] at h
    exact h
  have p3 : (⟨2, 0, c + 1, 3 * q, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, c, 3 * q + 2, 2⟩ := by
    apply step_stepPlus_stepPlus (r5_step (c + 1) 1 (3 * q))
    step fm; step fm; finish
  have p4 : (⟨0, 0, c, 3 * q + 2, 2⟩ : Q) [fm]⊢* ⟨0, 0, c + 6 * q + 4, 0, 3 * q + 4⟩ := by
    have h := r3r2_chain (3 * q + 2) 1 c
    rw [show 1 + 1 + (3 * q + 2) = 3 * q + 4 from by ring,
        show c + 2 * (3 * q + 2) = c + 6 * q + 4 from by ring] at h
    exact h
  exact stepStar_stepPlus_stepPlus p1
    (stepStar_stepPlus_stepPlus p2 (stepPlus_stepStar_stepPlus p3 p4))

/-- Two canonical steps map the canonical family to itself. -/
theorem main_trans (m : ℕ) :
    (⟨0, 0, 8 * m * m + 17 * m + 9, 0, 6 * m + 7⟩ : Q) [fm]⊢⁺
    ⟨0, 0, 8 * m * m + 33 * m + 34, 0, 6 * m + 13⟩ := by
  have hQ := transQ (2 * m + 2) (8 * m * m + 13 * m + 5)
  have hP := transP (2 * m + 3) (8 * m * m + 21 * m + 12)
  rw [show (8 * m * m + 13 * m + 5) + 2 * (2 * m + 2) = 8 * m * m + 17 * m + 9 from by ring,
      show 3 * (2 * m + 2) + 1 = 6 * m + 7 from by ring,
      show (8 * m * m + 13 * m + 5) + 6 * (2 * m + 2) + 2 = 8 * m * m + 25 * m + 19 from by ring,
      show 3 * (2 * m + 2) + 5 = 6 * m + 11 from by ring]
    at hQ
  rw [show (8 * m * m + 21 * m + 12) + 2 * (2 * m + 3) + 1 = 8 * m * m + 25 * m + 19 from by ring,
      show 3 * (2 * m + 3) + 2 = 6 * m + 11 from by ring,
      show (8 * m * m + 21 * m + 12) + 6 * (2 * m + 3) + 4 = 8 * m * m + 33 * m + 34 from by ring,
      show 3 * (2 * m + 3) + 4 = 6 * m + 13 from by ring]
    at hP
  exact stepPlus_trans hQ hP

theorem nonhalt : ¬halts fm c₀ := by
  have key : ¬halts fm (⟨0, 0, 9, 0, 7⟩ : Q) := by
    apply progress_nonhalt_simple (fm := fm) (A := ℕ)
      (fun m ↦ ⟨0, 0, 8 * m * m + 17 * m + 9, 0, 6 * m + 7⟩) 0
    intro m
    refine ⟨m + 1, ?_⟩
    show (⟨0, 0, 8 * m * m + 17 * m + 9, 0, 6 * m + 7⟩ : Q) [fm]⊢⁺
      ⟨0, 0, 8 * (m + 1) * (m + 1) + 17 * (m + 1) + 9, 0, 6 * (m + 1) + 7⟩
    rw [show 8 * (m + 1) * (m + 1) + 17 * (m + 1) + 9 = 8 * m * m + 33 * m + 34 from by ring,
        show 6 * (m + 1) + 7 = 6 * m + 13 from by ring]
    exact main_trans m
  exact stepStar_not_halts_not_halts (c₂ := ⟨0, 0, 9, 0, 7⟩) (by execute fm 26) key

end Sz23_694_unofficial_520
