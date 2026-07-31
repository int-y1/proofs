import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #23: [1/15, 4/3, 9/14, 55/2, 35/11, 2/5]

Vector representation:
```
 0 -1 -1  0  0
 2 -1  0  0  0
-1  2  0 -1  0
-1  0  1  0  1
 0  0  1  1 -1
 1  0 -1  0  0
```

This Fractran program doesn't halt.

The reachable orbit consists of canonical states `⟨a, 0, 0, 0, 0⟩`. One cycle maps
`a ↦ a+1` when `a ≡ 1 (mod 3)` and `a ↦ a+2` when `a ≡ 2 (mod 3)`. Starting from
`a = 1`, the value of `a` alternates between residues `1` and `2` modulo `3` and never
reaches `a ≡ 0 (mod 3)` (the only residue that would halt), so the machine runs forever.
Two consecutive cycles therefore map `⟨3k+1, 0, 0, 0, 0⟩` to `⟨3(k+1)+1, 0, 0, 0, 0⟩`.

Author: Claude Opus 4.8
Tokens used: 101810
-/

namespace Sz23_694_unofficial_23

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d+1, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+1, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+1, d+1, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+1, b, c, d, e⟩
  | _ => none

/-- Phase 1: drain register `a` into `c` and `e` using rule R4. -/
theorem r4_chain : ∀ k c e, (⟨k, 0, c, 0, e⟩ : Q) [fm]⊢* ⟨0, 0, c+k, 0, e+k⟩ := by
  intro k; induction k with
  | zero => intro c e; finish
  | succ k ih =>
    intro c e
    step fm
    apply stepStar_trans (ih (c+1) (e+1))
    rw [show c+1+k = c+(k+1) from by ring, show e+1+k = e+(k+1) from by ring]; finish

/-- Phase 2: pump register `e` into `c` and `d` using rule R5. -/
theorem r5_chain : ∀ k c d, (⟨0, 0, c, d, k⟩ : Q) [fm]⊢* ⟨0, 0, c+k, d+k, 0⟩ := by
  intro k; induction k with
  | zero => intro c d; finish
  | succ k ih =>
    intro c d
    step fm
    apply stepStar_trans (ih (c+1) (d+1))
    rw [show c+1+k = c+(k+1) from by ring, show d+1+k = d+(k+1) from by ring]; finish

/-- Phase 3 rounds: each round R6,R3,R1,R1 removes 3 from `c` and 1 from `d`. -/
theorem round_c : ∀ n c d, (⟨0, 0, c+3*n, d+n, 0⟩ : Q) [fm]⊢* ⟨0, 0, c, d, 0⟩ := by
  intro n; induction n with
  | zero => intro c d; finish
  | succ n ih =>
    intro c d
    rw [show c+3*(n+1) = (c+3*n)+3 from by ring, show d+(n+1) = (d+n)+1 from by ring]
    step fm; step fm; step fm; step fm
    exact ih c d

/-- Phase 4: drain register `d`, each round R3,R2,R2 adds 3 to `a`. -/
theorem achain : ∀ n a, (⟨a+1, 0, 0, n, 0⟩ : Q) [fm]⊢* ⟨a+1+3*n, 0, 0, 0, 0⟩ := by
  intro n; induction n with
  | zero => intro a; finish
  | succ n ih =>
    intro a
    step fm; step fm; step fm
    have h := ih (a+3)
    rw [show a+1+3*(n+1) = a+3+1+3*n from by ring]
    exact h

/-- One cycle from an `a ≡ 1 (mod 3)` state: `3m+1 ↦ 3m+2`. -/
theorem cycleA (m : ℕ) : (⟨3*m+1, 0, 0, 0, 0⟩ : Q) [fm]⊢⁺ ⟨3*m+2, 0, 0, 0, 0⟩ := by
  have p1 : (⟨3*m+1, 0, 0, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, 3*m+1, 0, 3*m+1⟩ := by
    have h := r4_chain (3*m+1) 0 0
    rw [Nat.zero_add] at h; exact h
  have p2 : (⟨0, 0, 3*m+1, 0, 3*m+1⟩ : Q) [fm]⊢* ⟨0, 0, 6*m+2, 3*m+1, 0⟩ := by
    have h := r5_chain (3*m+1) (3*m+1) 0
    rw [show (3*m+1)+(3*m+1) = 6*m+2 from by ring, Nat.zero_add] at h; exact h
  have p3 : (⟨0, 0, 6*m+2, 3*m+1, 0⟩ : Q) [fm]⊢* ⟨0, 0, 2, m+1, 0⟩ := by
    have h := round_c (2*m) 2 (m+1)
    rw [show 2+3*(2*m) = 6*m+2 from by ring, show (m+1)+2*m = 3*m+1 from by ring] at h
    exact h
  have p4 : (⟨0, 0, 2, m+1, 0⟩ : Q) [fm]⊢⁺ ⟨2, 0, 0, m, 0⟩ := by
    step fm; step fm; step fm; step fm; finish
  have p5 : (⟨2, 0, 0, m, 0⟩ : Q) [fm]⊢* ⟨3*m+2, 0, 0, 0, 0⟩ := by
    have h := achain m 1
    rw [show 1+1+3*m = 3*m+2 from by ring] at h; exact h
  exact stepStar_stepPlus_stepPlus
    (stepStar_trans p1 (stepStar_trans p2 p3)) (stepPlus_stepStar_stepPlus p4 p5)

/-- One cycle from an `a ≡ 2 (mod 3)` state: `3m+2 ↦ 3m+4`. -/
theorem cycleB (m : ℕ) : (⟨3*m+2, 0, 0, 0, 0⟩ : Q) [fm]⊢⁺ ⟨3*m+4, 0, 0, 0, 0⟩ := by
  have p1 : (⟨3*m+2, 0, 0, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, 3*m+2, 0, 3*m+2⟩ := by
    have h := r4_chain (3*m+2) 0 0
    rw [Nat.zero_add] at h; exact h
  have p2 : (⟨0, 0, 3*m+2, 0, 3*m+2⟩ : Q) [fm]⊢* ⟨0, 0, 6*m+4, 3*m+2, 0⟩ := by
    have h := r5_chain (3*m+2) (3*m+2) 0
    rw [show (3*m+2)+(3*m+2) = 6*m+4 from by ring, Nat.zero_add] at h; exact h
  have p3 : (⟨0, 0, 6*m+4, 3*m+2, 0⟩ : Q) [fm]⊢* ⟨0, 0, 1, m+1, 0⟩ := by
    have h := round_c (2*m+1) 1 (m+1)
    rw [show 1+3*(2*m+1) = 6*m+4 from by ring, show (m+1)+(2*m+1) = 3*m+2 from by ring] at h
    exact h
  have p4 : (⟨0, 0, 1, m+1, 0⟩ : Q) [fm]⊢⁺ ⟨4, 0, 0, m, 0⟩ := by
    step fm; step fm; step fm; step fm; finish
  have p5 : (⟨4, 0, 0, m, 0⟩ : Q) [fm]⊢* ⟨3*m+4, 0, 0, 0, 0⟩ := by
    have h := achain m 3
    rw [show 3+1+3*m = 3*m+4 from by ring] at h; exact h
  exact stepStar_stepPlus_stepPlus
    (stepStar_trans p1 (stepStar_trans p2 p3)) (stepPlus_stepStar_stepPlus p4 p5)

/-- Two cycles map the canonical family to itself: `3m+1 ↦ 3(m+1)+1`. -/
theorem main_trans (m : ℕ) :
    (⟨3*m+1, 0, 0, 0, 0⟩ : Q) [fm]⊢⁺ ⟨3*m+4, 0, 0, 0, 0⟩ :=
  stepPlus_trans (cycleA m) (cycleB m)

theorem nonhalt : ¬halts fm c₀ := by
  unfold c₀
  apply progress_nonhalt_simple (fm := fm) (A := ℕ)
    (fun k ↦ ⟨3*k+1, 0, 0, 0, 0⟩) 0
  intro m
  refine ⟨m+1, ?_⟩
  show (⟨3*m+1, 0, 0, 0, 0⟩ : Q) [fm]⊢⁺ ⟨3*(m+1)+1, 0, 0, 0, 0⟩
  rw [show 3*(m+1)+1 = 3*m+4 from by ring]
  exact main_trans m

end Sz23_694_unofficial_23
