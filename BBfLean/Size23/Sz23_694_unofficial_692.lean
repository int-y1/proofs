import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #692: [99/35, 5/6, 7/3, 8/77, 15/2]

Vector representation:
```
 0  2 -1 -1  1
-1 -1  1  0  0
 0 -1  0  1  0
 3  0  0 -1 -1
-1  1  1  0  0
```

This Fractran program doesn't halt.

The orbit is recurrent on the canonical family `C(k) = (2k+1, 0, 0, 0, 0)`, i.e. the
odd values of the first register. A full macro multiplies that register by `9`, so
`C(k) ⊢⁺ C(9k+4)` (since `9·(2k+1) = 2·(9k+4)+1`). Each macro runs through eight
phases: an `R5/R2` transfer draining `a` into `c`, an `R3/R1` up-diagonal moving `c`
into `b` and `e`, an `R3` drain of `b` into `d`, and an `R4` drain of `(d,e)` refilling
`a` — performed twice per cycle. This program is the fraction-order swap of #434 (the
first two fractions are exchanged, flipping the priority of the two consuming rules);
the macro table and canonical family are identical, but the half-cycle-2 opening path
differs (here `R1` fires before `R2`). Starting from `(1,0,0,0,0)` the register stays
odd forever (`9·odd = odd`), so the machine never reaches a dead state; an even first
register would halt, but that class is never visited.

Author: Claude
Tokens used: 68217
-/

namespace Sz23_694_unofficial_692

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a, b+2, c, d, e+1⟩
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b, c, d+1, e+1⟩ => some ⟨a+3, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c+1, d, e⟩
  | _ => none

/-- `R5/R2` transfer from an odd `a`: drains `a` into `c`, ending with one `b`. -/
theorem chain51 : ∀ m c e, (⟨2*m+1, 0, c, 0, e⟩ : Q) [fm]⊢⁺ ⟨0, 1, c+2*m+1, 0, e⟩ := by
  intro m; induction m with
  | zero =>
    intro c e
    rw [show c + 2*0 + 1 = c + 1 from by ring]
    step fm; finish
  | succ m ih =>
    intro c e
    rw [show 2*(m+1)+1 = 2*m+1+1+1 from by ring]
    step fm; step fm
    apply stepStar_trans (stepPlus_stepStar (ih (c+1+1) e))
    rw [show (c+1+1) + 2*m + 1 = c + 2*(m+1) + 1 from by ring]; finish

/-- `R3/R1` up-diagonal: consumes all of `c`, growing `b` and `e`. -/
theorem chain32 : ∀ c b e, (⟨0, b+1, c, 0, e⟩ : Q) [fm]⊢* ⟨0, b+1+c, 0, 0, e+c⟩ := by
  intro c; induction c with
  | zero =>
    intro b e
    rw [show b + 1 + 0 = b + 1 from by ring, show e + 0 = e from by ring]; finish
  | succ c ih =>
    intro b e
    step fm; step fm
    apply stepStar_trans (ih (b+1) (e+1))
    rw [show (b+1) + 1 + c = b + 1 + (c+1) from by ring,
        show (e+1) + c = e + (c+1) from by ring]; finish

/-- `R3` drain: moves all of `b` into `d`. -/
theorem drainBd : ∀ b d e, (⟨0, b, 0, d, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, d+b, e⟩ := by
  intro b; induction b with
  | zero => intro d e; rw [show d + 0 = d from by ring]; finish
  | succ b ih =>
    intro d e
    step fm
    apply stepStar_trans (ih (d+1) e)
    rw [show (d+1) + b = d + (b+1) from by ring]; finish

/-- Single `R4` step, generic over the symbolic register `a`. -/
theorem step4 (a d e : ℕ) : (⟨a, 0, 0, d+1, e+1⟩ : Q) [fm]⊢ ⟨a+3, 0, 0, d, e⟩ := by
  rcases a with _ | a <;> rfl

/-- `R4` drain: consumes `f` from both `d` and `e`, adding `3f` to `a`. -/
theorem drainDE : ∀ f a d, (⟨a, 0, 0, d+f, f⟩ : Q) [fm]⊢* ⟨a+3*f, 0, 0, d, 0⟩ := by
  intro f; induction f with
  | zero =>
    intro a d
    rw [show d + 0 = d from by ring, show a + 3*0 = a from by ring]; finish
  | succ f ih =>
    intro a d
    have h := stepStar_trans (step_stepStar (step4 a (d+f) f)) (ih (a+3) d)
    rw [show (a+3) + 3*f = a + 3*(f+1) from by ring] at h
    rw [show d + (f+1) = (d+f) + 1 from by ring]
    exact h

/-- Second half-cycle transfer: `(6k+3,0,0,1,0) ⊢⁺ (0,1,6k+2,0,1)`.

The opening fires `R5` then `R1` (priority flip vs #434), landing on
`(6k+2,3,0,0,1)`; three `R2` steps drain `b`, then `chain51` finishes the transfer. -/
theorem p5macro : ∀ k, (⟨6*k+3, 0, 0, 1, 0⟩ : Q) [fm]⊢⁺ ⟨0, 1, 6*k+2, 0, 1⟩ := by
  intro k
  rcases k with _ | k'
  · rw [show 6*0+3 = 3 from by ring, show 6*0+2 = 2 from by ring]
    step fm; step fm; step fm; step fm; finish
  · rw [show 6*(k'+1)+3 = 6*k'+9 from by ring, show 6*(k'+1)+2 = 6*k'+8 from by ring]
    step fm; step fm; step fm; step fm; step fm
    have h := chain51 (3*k'+2) 3 1
    rw [show 2*(3*k'+2)+1 = 6*k'+5 from by ring,
        show (3:ℕ) + 2*(3*k'+2) + 1 = 6*k'+8 from by ring] at h
    exact stepPlus_stepStar h

/-- Full macro: `C(k) = (2k+1,0,0,0,0) ⊢⁺ C(9k+4) = (18k+9,0,0,0,0)`. -/
theorem macro2 (k : ℕ) :
    (⟨2*k+1, 0, 0, 0, 0⟩ : Q) [fm]⊢⁺ ⟨18*k+9, 0, 0, 0, 0⟩ := by
  have h1 : (⟨2*k+1, 0, 0, 0, 0⟩ : Q) [fm]⊢⁺ ⟨0, 1, 2*k+1, 0, 0⟩ := by
    have h := chain51 k 0 0
    rwa [show (0:ℕ) + 2*k + 1 = 2*k+1 from by ring] at h
  have h2 : (⟨0, 1, 2*k+1, 0, 0⟩ : Q) [fm]⊢* ⟨0, 2*k+2, 0, 0, 2*k+1⟩ := by
    have h := chain32 (2*k+1) 0 0
    rwa [show (0:ℕ) + 1 + (2*k+1) = 2*k+2 from by ring,
         show (0:ℕ) + (2*k+1) = 2*k+1 from by ring,
         show (0:ℕ) + 1 = 1 from by ring] at h
  have h3 : (⟨0, 2*k+2, 0, 0, 2*k+1⟩ : Q) [fm]⊢* ⟨0, 0, 0, 2*k+2, 2*k+1⟩ := by
    have h := drainBd (2*k+2) 0 (2*k+1)
    rwa [show (0:ℕ) + (2*k+2) = 2*k+2 from by ring] at h
  have h4 : (⟨0, 0, 0, 2*k+2, 2*k+1⟩ : Q) [fm]⊢* ⟨6*k+3, 0, 0, 1, 0⟩ := by
    have h := drainDE (2*k+1) 0 1
    rwa [show (1:ℕ) + (2*k+1) = 2*k+2 from by ring,
         show (0:ℕ) + 3*(2*k+1) = 6*k+3 from by ring] at h
  have h5 : (⟨6*k+3, 0, 0, 1, 0⟩ : Q) [fm]⊢* ⟨0, 1, 6*k+2, 0, 1⟩ :=
    stepPlus_stepStar (p5macro k)
  have h6 : (⟨0, 1, 6*k+2, 0, 1⟩ : Q) [fm]⊢* ⟨0, 6*k+3, 0, 0, 6*k+3⟩ := by
    have h := chain32 (6*k+2) 0 1
    rwa [show (0:ℕ) + 1 = 1 from by ring,
         show (1:ℕ) + (6*k+2) = 6*k+3 from by ring] at h
  have h7 : (⟨0, 6*k+3, 0, 0, 6*k+3⟩ : Q) [fm]⊢* ⟨0, 0, 0, 6*k+3, 6*k+3⟩ := by
    have h := drainBd (6*k+3) 0 (6*k+3)
    rwa [show (0:ℕ) + (6*k+3) = 6*k+3 from by ring] at h
  have h8 : (⟨0, 0, 0, 6*k+3, 6*k+3⟩ : Q) [fm]⊢* ⟨18*k+9, 0, 0, 0, 0⟩ := by
    have h := drainDE (6*k+3) 0 0
    rwa [show (0:ℕ) + (6*k+3) = 6*k+3 from by ring,
         show (0:ℕ) + 3*(6*k+3) = 18*k+9 from by ring] at h
  exact stepPlus_stepStar_stepPlus h1
    (stepStar_trans h2 (stepStar_trans h3 (stepStar_trans h4
      (stepStar_trans h5 (stepStar_trans h6 (stepStar_trans h7 h8))))))

theorem nonhalt : ¬halts fm c₀ := by
  apply progress_nonhalt_simple (fm := fm) (A := ℕ)
    (fun k ↦ (⟨2*k+1, 0, 0, 0, 0⟩ : Q)) 0
  intro k
  exact ⟨9*k+4, by rw [show 2*(9*k+4)+1 = 18*k+9 from by ring]; exact macro2 k⟩

end Sz23_694_unofficial_692
