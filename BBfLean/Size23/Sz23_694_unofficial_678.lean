import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #678: [9/70, 1/33, 4/3, 605/2, 63/11]

Vector representation:
```
-1  2 -1 -1  0
 0 -1  0  0 -1
 2 -1  0  0  0
-1  0  1  0  2
 0  2  0  1 -1
```

This Fractran program doesn't halt.

This machine is a register-relabelling of the proven #676 cluster (a member of the
large #24/#37/#88/#92/#113/#120/#302 family): under the column permutation
`σ : (a,b,c,d,e) ↦ (c,b,d,e,a)` one has `fm₆₇₈ ∘ σ = σ ∘ fm₆₇₆` as total functions.
Since `σ` does not fix `c₀`, the orbit from `(1,0,0,0,0)` is different, but after a
28-step bootstrap it lands in the σ-image of #676's canonical family,
`(0, 3n+2, c, 0, 0)` (only registers `b` and `c` matter). Each canonical step drains
`b` into `c` and shuffles the count through `a`, `d`, `e` via two `R…` legs, realising
the clean affine recurrence `n ↦ 4n+4`, `c ↦ c+6n+4`. Both registers grow without
bound, so the machine never halts. Because `b ≡ 2 (mod 3)` is preserved, a single
deterministic macro over `(n, c)` closes the argument.

Author: Claude
Tokens used: 65857
-/

namespace Sz23_694_unofficial_678

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b, c+1, d+1, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b+1, c, d, e+1⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+1, d, e+2⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b+2, c, d+1, e⟩
  | _ => none

/-! ## Elementary step lemmas -/

/-- R1: `b,c,d ≥ 1`, moves `(1,1,1)` from `(b,c,d)` and adds `2` to `a`. -/
theorem s_R1 (a b c d e : ℕ) : (⟨ b+1,a, c+1, d+1, e⟩ : Q) [fm]⊢ ⟨ b,a+2, c, d, e⟩ := rfl

/-- R2: `a ≥ 1`, `e ≥ 1` (with `b = 0`), decrements `a` and `e`. -/
theorem s_R2 (a c d e : ℕ) : (⟨ 0,a+1, c, d, e+1⟩ : Q) [fm]⊢ ⟨ 0,a, c, d, e⟩ := by
  rcases c with _|c <;> rcases d with _|d <;> rfl

/-- R3 with `d = e = 0` (general `b`): drain one `a` into `+2` on `b`. -/
theorem s_R3d0 (a b c : ℕ) : (⟨ b,a+1, c, 0, 0⟩ : Q) [fm]⊢ ⟨ b+2,a, c, 0, 0⟩ := by
  rcases b with _|b <;> rcases c with _|c <;> rfl

/-- R3 with `b = e = 0` (general `d`): drain one `a` into `+2` on `b`. -/
theorem s_R3b0 (a c d : ℕ) : (⟨ 0,a+1, c, d, 0⟩ : Q) [fm]⊢ ⟨ 2,a, c, d, 0⟩ := by
  rcases c with _|c <;> rcases d with _|d <;> rfl

/-- R4: `b ≥ 1` (with `a = d = 0`), moves `1` from `b` to `c` and adds `2` to `e`. -/
theorem s_R4 (b c e : ℕ) : (⟨ b+1,0, c, 0, e⟩ : Q) [fm]⊢ ⟨ b,0, c+1, 0, e+2⟩ := by
  rcases c with _|c <;> rcases e with _|e <;> rfl

/-- R5: `e ≥ 1` (with `a = b = 0`), moves `1` from `e` to `d` and adds `2` to `a`. -/
theorem s_R5 (c d e : ℕ) : (⟨ 0,0, c, d, e+1⟩ : Q) [fm]⊢ ⟨ 0,2, c, d+1, e⟩ := by
  rcases c with _|c <;> rcases d with _|d <;> rfl

/-! ## Phase lemmas -/

/-- R3 chain: drain register `a` into `b` (×2). -/
theorem phase1 : ∀ k b c, (⟨ b,k, c, 0, 0⟩ : Q) [fm]⊢* ⟨ b+2*k,0, c, 0, 0⟩ := by
  intro k; induction k with
  | zero => intro b c; finish
  | succ k ih =>
    intro b c
    rw [show b+2*(k+1) = (b+2)+2*k from by ring]
    exact stepStar_trans (step_stepStar (s_R3d0 k b c)) (ih (b+2) c)

/-- R4 chain: pour register `b` into `c` (×1) and `e` (×2). -/
theorem phase2 : ∀ k c e, (⟨ k,0, c, 0, e⟩ : Q) [fm]⊢* ⟨ 0,0, c+k, 0, e+2*k⟩ := by
  intro k; induction k with
  | zero => intro c e; finish
  | succ k ih =>
    intro c e
    rw [show c+(k+1) = (c+1)+k from by ring, show e+2*(k+1) = (e+2)+2*k from by ring]
    exact stepStar_trans (step_stepStar (s_R4 k c e)) (ih (c+1) (e+2))

/-- Odometer drain: each `R5,R2,R2` round moves `3` from `e` into `1` on `d`. -/
theorem phase3 : ∀ k c d e, (⟨ 0,0, c, d, e+3*k⟩ : Q) [fm]⊢* ⟨ 0,0, c, d+k, e⟩ := by
  intro k; induction k with
  | zero => intro c d e; finish
  | succ k ih =>
    intro c d e
    rw [show e+3*(k+1) = (e+3*k)+3 from by ring, show d+(k+1) = (d+1)+k from by ring]
    refine stepStar_trans (step_stepStar (s_R5 c d (e+3*k+2))) ?_
    refine stepStar_trans (step_stepStar (s_R2 1 c (d+1) (e+3*k+1))) ?_
    refine stepStar_trans (step_stepStar (s_R2 0 c (d+1) (e+3*k))) ?_
    exact ih c (d+1) e

/-- `R3,R1,R1` super-rounds: each round adds `3` to `a` and consumes `(2,2)` from `(c,d)`. -/
theorem phase4 : ∀ k a c d, (⟨ 0,a+1, c+2*k, d+2*k, 0⟩ : Q) [fm]⊢* ⟨ 0,a+3*k+1, c, d, 0⟩ := by
  intro k; induction k with
  | zero => intro a c d; finish
  | succ k ih =>
    intro a c d
    rw [show c+2*(k+1) = (c+2*k)+2 from by ring, show d+2*(k+1) = (d+2*k)+2 from by ring,
        show a+3*(k+1)+1 = (a+3)+3*k+1 from by ring]
    refine stepStar_trans (step_stepStar (s_R3b0 a ((c+2*k)+2) ((d+2*k)+2))) ?_
    refine stepStar_trans (step_stepStar (s_R1 a 1 ((c+2*k)+1) ((d+2*k)+1) 0)) ?_
    refine stepStar_trans (step_stepStar (s_R1 (a+2) 0 (c+2*k) (d+2*k) 0)) ?_
    exact ih (a+3) c d

/-! ## Canonical → canonical macro -/

/-- One canonical step: `(3n+2, 0, c, 0, 0) ⊢⁺ (12n+14, 0, c+6n+4, 0, 0)`. -/
theorem main_trans (n c : ℕ) :
    (⟨ 0,3*n+2, c, 0, 0⟩ : Q) [fm]⊢⁺ ⟨ 0,12*n+14, c+6*n+4, 0, 0⟩ := by
  -- Leg 1: A-state → intermediate B-state.
  have p1 : (⟨ 0,3*n+2, c, 0, 0⟩ : Q) [fm]⊢* ⟨ 6*n+4,0, c, 0, 0⟩ := by
    have h := phase1 (3*n+2) 0 c
    rw [show 0+2*(3*n+2) = 6*n+4 from by ring] at h; exact h
  have p2 : (⟨ 6*n+4,0, c, 0, 0⟩ : Q) [fm]⊢* ⟨ 0,0, c+6*n+4, 0, 12*n+8⟩ := by
    have h := phase2 (6*n+4) c 0
    rw [show c+(6*n+4) = c+6*n+4 from by ring, show 0+2*(6*n+4) = 12*n+8 from by ring] at h
    exact h
  have p3 : (⟨ 0,0, c+6*n+4, 0, 12*n+8⟩ : Q) [fm]⊢* ⟨ 0,0, c+6*n+4, 4*n+2, 2⟩ := by
    have h := phase3 (4*n+2) (c+6*n+4) 0 2
    rw [show 2+3*(4*n+2) = 12*n+8 from by ring, show 0+(4*n+2) = 4*n+2 from by ring] at h
    exact h
  have p4 : (⟨ 0,0, c+6*n+4, 4*n+2, 2⟩ : Q) [fm]⊢* ⟨ 0,1, c+6*n+4, 4*n+3, 0⟩ := by
    refine stepStar_trans (step_stepStar (s_R5 (c+6*n+4) (4*n+2) 1)) ?_
    refine stepStar_trans (step_stepStar (s_R2 1 (c+6*n+4) (4*n+3) 0)) ?_
    finish
  have p5 : (⟨ 0,1, c+6*n+4, 4*n+3, 0⟩ : Q) [fm]⊢* ⟨ 0,6*n+4, c+2*n+2, 1, 0⟩ := by
    have h := phase4 (2*n+1) 0 (c+2*n+2) 1
    rw [show (c+2*n+2)+2*(2*n+1) = c+6*n+4 from by ring,
        show 1+2*(2*n+1) = 4*n+3 from by ring,
        show 0+3*(2*n+1)+1 = 6*n+4 from by ring] at h
    exact h
  have p6 : (⟨ 0,6*n+4, c+2*n+2, 1, 0⟩ : Q) [fm]⊢* ⟨ 12*n+11,0, c+2*n+1, 0, 0⟩ := by
    refine stepStar_trans (step_stepStar (s_R3b0 (6*n+3) (c+2*n+2) 1)) ?_
    refine stepStar_trans (step_stepStar (s_R1 (6*n+3) 1 (c+2*n+1) 0 0)) ?_
    have h := phase1 (6*n+5) 1 (c+2*n+1)
    rw [show 1+2*(6*n+5) = 12*n+11 from by ring] at h
    exact h
  -- Leg 2: intermediate B-state → next A-state.
  have q1 : (⟨ 12*n+11,0, c+2*n+1, 0, 0⟩ : Q) [fm]⊢* ⟨ 0,0, c+14*n+12, 0, 24*n+22⟩ := by
    have h := phase2 (12*n+11) (c+2*n+1) 0
    rw [show (c+2*n+1)+(12*n+11) = c+14*n+12 from by ring,
        show 0+2*(12*n+11) = 24*n+22 from by ring] at h
    exact h
  have q2 : (⟨ 0,0, c+14*n+12, 0, 24*n+22⟩ : Q) [fm]⊢* ⟨ 0,0, c+14*n+12, 8*n+7, 1⟩ := by
    have h := phase3 (8*n+7) (c+14*n+12) 0 1
    rw [show 1+3*(8*n+7) = 24*n+22 from by ring, show 0+(8*n+7) = 8*n+7 from by ring] at h
    exact h
  have q3 : (⟨ 0,0, c+14*n+12, 8*n+7, 1⟩ : Q) [fm]⊢* ⟨ 0,2, c+14*n+12, 8*n+8, 0⟩ := by
    refine stepStar_trans (step_stepStar (s_R5 (c+14*n+12) (8*n+7) 0)) ?_
    finish
  have q4 : (⟨ 0,2, c+14*n+12, 8*n+8, 0⟩ : Q) [fm]⊢* ⟨ 0,12*n+11, c+6*n+6, 2, 0⟩ := by
    have h := phase4 (4*n+3) 1 (c+6*n+6) 2
    rw [show (c+6*n+6)+2*(4*n+3) = c+14*n+12 from by ring,
        show 2+2*(4*n+3) = 8*n+8 from by ring,
        show 1+3*(4*n+3)+1 = 12*n+11 from by ring] at h
    exact h
  have q5 : (⟨ 0,12*n+11, c+6*n+6, 2, 0⟩ : Q) [fm]⊢* ⟨ 0,12*n+14, c+6*n+4, 0, 0⟩ := by
    refine stepStar_trans (step_stepStar (s_R3b0 (12*n+10) (c+6*n+6) 2)) ?_
    refine stepStar_trans (step_stepStar (s_R1 (12*n+10) 1 (c+6*n+5) 1 0)) ?_
    refine stepStar_trans (step_stepStar (s_R1 (12*n+12) 0 (c+6*n+4) 0 0)) ?_
    finish
  have chain : (⟨ 0,3*n+2, c, 0, 0⟩ : Q) [fm]⊢* ⟨ 0,12*n+14, c+6*n+4, 0, 0⟩ :=
    stepStar_trans p1 (stepStar_trans p2 (stepStar_trans p3 (stepStar_trans p4
      (stepStar_trans p5 (stepStar_trans p6 (stepStar_trans q1 (stepStar_trans q2
        (stepStar_trans q3 (stepStar_trans q4 q5)))))))))
  exact stepStar_stepPlus chain (by intro h; simp only [Prod.mk.injEq] at h; omega)

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨0, 8, 1, 0, 0⟩) (by execute fm 28)
  apply progress_nonhalt_simple (fm := fm) (A := ℕ × ℕ)
    (fun ⟨n, c⟩ ↦ (⟨0, 3*n+2, c, 0, 0⟩ : Q)) (2, 1)
  intro ⟨n, c⟩
  refine ⟨⟨4*n+4, c+6*n+4⟩, ?_⟩
  show (⟨0, 3*n+2, c, 0, 0⟩ : Q) [fm]⊢⁺ ⟨0, 3*(4*n+4)+2, c+6*n+4, 0, 0⟩
  rw [show 3*(4*n+4)+2 = 12*n+14 from by ring]
  exact main_trans n c

end Sz23_694_unofficial_678
