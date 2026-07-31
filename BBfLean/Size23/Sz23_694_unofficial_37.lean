import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #37: [1/15, 9/154, 4/3, 175/2, 99/5]

Vector representation:
```
 0 -1 -1  0  0
-1  2  0 -1 -1
 2 -1  0  0  0
-1  0  2  1  0
 0  2 -1  0  1
```

This Fractran program doesn't halt.

The reachable orbit passes through canonical states `(3*m+1, 0, 0, D, 0)`.
Each such state advances (via a two-step macro) to `(12*m+16, 0, 0, D+3*m+1, 0)`,
which is again canonical of the same shape, so the machine runs forever.

Author: Claude (Opus 4.8)
Tokens used: 145137
-/

namespace Sz23_694_unofficial_37

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a+1, b, c, d+1, e+1⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+2, d+1, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b+2, c, d, e+1⟩
  | _ => none

/-- Single R4 step (`a` register drains into `c` and `d`), with `e = 0`. -/
theorem R4_step (n c d : ℕ) : (⟨n+1, 0, c, d, 0⟩ : Q) [fm]⊢ ⟨n, 0, c+2, d+1, 0⟩ := by
  rcases d with _ | d <;> rfl

/-- Single R3 step (`b` register drains into `a`), with `c = 0` and `e = 0`. -/
theorem R3_step (a B f : ℕ) : (⟨a, B+1, 0, f, 0⟩ : Q) [fm]⊢ ⟨a+2, B, 0, f, 0⟩ := by
  rcases a with _ | a <;> rcases f with _ | f <;> rfl

/-- Single R3 step from `a = 0` (general `d`, `e`). -/
theorem R3_step0 (b d e : ℕ) : (⟨0, b+1, 0, d, e⟩ : Q) [fm]⊢ ⟨2, b, 0, d, e⟩ := by
  rcases d with _ | d <;> rcases e with _ | e <;> rfl

/-- Single R2 step (`a`, `d`, `e` drain, `b` grows), with `c = 0`. -/
theorem R2_step (a b d e : ℕ) : (⟨a+1, b, 0, d+1, e+1⟩ : Q) [fm]⊢ ⟨a, b+2, 0, d, e⟩ := by
  rcases b with _ | b <;> rfl

/-- Phase 1: drain register `a` via R4 into `c` and `d`. -/
theorem r4_chain : ∀ n c d, (⟨n, 0, c, d, 0⟩ : Q) [fm]⊢* ⟨0, 0, c+2*n, d+n, 0⟩ := by
  intro n; induction' n with n ih <;> intro c d
  · rw [show c+2*0 = c from by ring, show d+0 = d from by ring]; finish
  · apply stepStar_trans (step_stepStar (R4_step n c d))
    have h := ih (c+2) (d+1)
    rw [show (c+2)+2*n = c+2*(n+1) from by ring,
        show (d+1)+n = d+(n+1) from by ring] at h
    exact h

/-- Phase 2 rounds: R5,R1,R1 repeated, moving `3k` from `c` into `e`. -/
theorem r5r1r1_chain : ∀ k c d e, (⟨0, 0, c+3*k, d, e⟩ : Q) [fm]⊢* ⟨0, 0, c, d, e+k⟩ := by
  intro k; induction' k with k ih <;> intro c d e
  · rw [show c+3*0 = c from by ring, show e+0 = e from by ring]; finish
  · rw [show c+3*(k+1) = (c+3*k)+3 from by ring]
    step fm; step fm; step fm
    have h := ih c d (e+1)
    rw [show e+1+k = e+(k+1) from by ring] at h
    exact h

/-- Phase 3 tail: drain register `b` via R3 into `a`, with `e = 0`. -/
theorem r3_chain : ∀ B a f, (⟨a, B, 0, f, 0⟩ : Q) [fm]⊢* ⟨a+2*B, 0, 0, f, 0⟩ := by
  intro B; induction' B with B ih <;> intro a f
  · rw [show a+2*0 = a from by ring]; finish
  · apply stepStar_trans (step_stepStar (R3_step a B f))
    have h := ih (a+2) f
    rw [show (a+2)+2*B = a+2*(B+1) from by ring] at h
    exact h

/-- Phase 3: drain register `e` (with `d` running alongside) into `a`. -/
theorem phase3 : ∀ E b f, (⟨0, b+1, 0, f+E, E⟩ : Q) [fm]⊢* ⟨2*(b+1)+3*E, 0, 0, f, 0⟩ := by
  intro E
  induction' E using Nat.strongRecOn with E ih
  intro b f
  rcases E with _ | _ | E'
  · rw [show f+0 = f from by ring, show 2*(b+1)+3*0 = 0+2*(b+1) from by ring]
    exact r3_chain (b+1) 0 f
  · apply stepStar_trans (step_stepStar (R3_step0 b (f+1) 1))
    apply stepStar_trans (step_stepStar (R2_step 1 b f 0))
    have h := r3_chain (b+2) 1 f
    rw [show 1+2*(b+2) = 2*(b+1)+3*1 from by ring] at h
    exact h
  · apply stepStar_trans (step_stepStar (R3_step0 b (f+(E'+2)) (E'+2)))
    apply stepStar_trans (step_stepStar (R2_step 1 b (f+(E'+1)) (E'+1)))
    apply stepStar_trans (step_stepStar (R2_step 0 (b+2) (f+E') E'))
    have h := ih E' (by omega) (b+3) f
    rw [show 2*((b+3)+1)+3*E' = 2*(b+1)+3*(E'+2) from by ring] at h
    exact h

/-- One canonical step from an `a ≡ 1 (mod 3)` state. -/
theorem transA (m D : ℕ) :
    (⟨3*m+1, 0, 0, D, 0⟩ : Q) [fm]⊢⁺ ⟨6*m+5, 0, 0, D+m, 0⟩ := by
  refine stepPlus_stepStar_stepPlus (step_stepPlus (R4_step (3*m) 0 D)) ?_
  have p1 : (⟨3*m, 0, 2, D+1, 0⟩ : Q) [fm]⊢* ⟨0, 0, 6*m+2, D+3*m+1, 0⟩ := by
    have h := r4_chain (3*m) 2 (D+1)
    rw [show 2+2*(3*m) = 6*m+2 from by ring,
        show (D+1)+3*m = D+3*m+1 from by ring] at h
    exact h
  have p2 : (⟨0, 0, 6*m+2, D+3*m+1, 0⟩ : Q) [fm]⊢* ⟨0, 0, 2, D+3*m+1, 2*m⟩ := by
    have h := r5r1r1_chain (2*m) 2 (D+3*m+1) 0
    rw [show 2+3*(2*m) = 6*m+2 from by ring, Nat.zero_add] at h
    exact h
  have p3 : (⟨0, 0, 2, D+3*m+1, 2*m⟩ : Q) [fm]⊢* ⟨0, 1, 0, D+3*m+1, 2*m+1⟩ := by
    step fm; step fm; finish
  have p4 : (⟨0, 1, 0, D+3*m+1, 2*m+1⟩ : Q) [fm]⊢* ⟨6*m+5, 0, 0, D+m, 0⟩ := by
    have h := phase3 (2*m+1) 0 (D+m)
    rw [show (D+m)+(2*m+1) = D+3*m+1 from by ring,
        show 2*(0+1)+3*(2*m+1) = 6*m+5 from by ring] at h
    exact h
  exact stepStar_trans p1 (stepStar_trans p2 (stepStar_trans p3 p4))

/-- One canonical step from an `a ≡ 2 (mod 3)` state. -/
theorem transB (m D : ℕ) :
    (⟨6*m+5, 0, 0, D, 0⟩ : Q) [fm]⊢⁺ ⟨12*m+16, 0, 0, D+2*m+1, 0⟩ := by
  refine stepPlus_stepStar_stepPlus (step_stepPlus (R4_step (6*m+4) 0 D)) ?_
  have p1 : (⟨6*m+4, 0, 2, D+1, 0⟩ : Q) [fm]⊢* ⟨0, 0, 12*m+10, D+6*m+5, 0⟩ := by
    have h := r4_chain (6*m+4) 2 (D+1)
    rw [show 2+2*(6*m+4) = 12*m+10 from by ring,
        show (D+1)+(6*m+4) = D+6*m+5 from by ring] at h
    exact h
  have p2 : (⟨0, 0, 12*m+10, D+6*m+5, 0⟩ : Q) [fm]⊢* ⟨0, 0, 1, D+6*m+5, 4*m+3⟩ := by
    have h := r5r1r1_chain (4*m+3) 1 (D+6*m+5) 0
    rw [show 1+3*(4*m+3) = 12*m+10 from by ring, Nat.zero_add] at h
    exact h
  have p3 : (⟨0, 0, 1, D+6*m+5, 4*m+3⟩ : Q) [fm]⊢* ⟨0, 2, 0, D+6*m+5, 4*m+4⟩ := by
    step fm; finish
  have p4 : (⟨0, 2, 0, D+6*m+5, 4*m+4⟩ : Q) [fm]⊢* ⟨12*m+16, 0, 0, D+2*m+1, 0⟩ := by
    have h := phase3 (4*m+4) 1 (D+2*m+1)
    rw [show (D+2*m+1)+(4*m+4) = D+6*m+5 from by ring,
        show 2*(1+1)+3*(4*m+4) = 12*m+16 from by ring] at h
    exact h
  exact stepStar_trans p1 (stepStar_trans p2 (stepStar_trans p3 p4))

/-- Two canonical steps map the canonical family to itself. -/
theorem main_trans (m D : ℕ) :
    (⟨3*m+1, 0, 0, D, 0⟩ : Q) [fm]⊢⁺ ⟨12*m+16, 0, 0, D+3*m+1, 0⟩ := by
  have hA := transA m D
  have hB := transB m (D+m)
  rw [show (D+m)+2*m+1 = D+3*m+1 from by ring] at hB
  exact stepPlus_trans hA hB

theorem nonhalt : ¬halts fm c₀ := by
  have key : ∀ i : ℕ × ℕ, ∃ i',
      ((fun p : ℕ × ℕ => (⟨3*p.1+1, 0, 0, p.2, 0⟩ : Q)) i) [fm]⊢⁺
        (fun p : ℕ × ℕ => (⟨3*p.1+1, 0, 0, p.2, 0⟩ : Q)) i' := by
    intro ⟨m, D⟩
    refine ⟨(4*m+5, 3*m+1+D), ?_⟩
    show (⟨3*m+1, 0, 0, D, 0⟩ : Q) [fm]⊢⁺ ⟨3*(4*m+5)+1, 0, 0, 3*m+1+D, 0⟩
    rw [show 3*(4*m+5)+1 = 12*m+16 from by ring,
        show 3*m+1+D = D+3*m+1 from by ring]
    exact main_trans m D
  exact progress_nonhalt_simple (fm := fm)
    (fun p : ℕ × ℕ => (⟨3*p.1+1, 0, 0, p.2, 0⟩ : Q)) (0, 0) key

end Sz23_694_unofficial_37
