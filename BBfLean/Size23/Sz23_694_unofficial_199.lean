import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #199: [18/35, 1/33, 50/3, 121/25, 21/2]

Vector representation:
```
 1  2 -1 -1  0
 0 -1  0  0 -1
 1 -1  2  0  0
 0  0 -2  0  2
-1  1  0  1  0
```

This Fractran program doesn't halt.

This machine is matrix-similar to #15 (identical up to permuting fraction order
and relabeling registers). The orbit visits two canonical families,
`A(2k) = ⟨1,0,0,2k,0⟩` and `B(2k+1) = ⟨3,0,0,2k+1,0⟩`, with macro transitions
`A(2k) ⊢⁺ B(6k+1)` and `B(2k+1) ⊢⁺ A(6k+8)`. Since `d` roughly triples each macro,
the fourth register grows without bound, so the machine runs forever.

Author: Claude Opus 4.8
Tokens used: 56299
-/

namespace Sz23_694_unofficial_199

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a+1, b+2, c, d, e⟩
  | ⟨a, b+1, c, d, e+1⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+1, b, c+2, d, e⟩
  | ⟨a, b, c+2, d, e⟩ => some ⟨a, b, c, d, e+2⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d+1, e⟩
  | _ => none

/-- Cycle: with the `c`-slot holding 2, three steps move 2 out of the fourth
register while adding 3 to both `a` and `b`. -/
theorem cycle3 : ∀ n a b e, (⟨a, b, 2, e+2*n, 0⟩ : Q) [fm]⊢* ⟨a+3*n, b+3*n, 2, e, 0⟩ := by
  intro n; induction n with
  | zero => intro a b e; simp only [Nat.mul_zero, Nat.add_zero]; finish
  | succ n ih =>
    intro a b e
    rw [show e+2*(n+1) = (e+2*n)+2 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (a+3) (b+3) e)
    rw [show (a+3)+3*n = a+3*(n+1) from by ring, show (b+3)+3*n = b+3*(n+1) from by ring]
    finish

/-- Drain of `b` via repeated `R3`: each step moves 1 out of `b` into `a` and 2
into the third register. -/
theorem bdrain : ∀ n a d, (⟨a, n, d, 0, 0⟩ : Q) [fm]⊢* ⟨a+n, 0, d+2*n, 0, 0⟩ := by
  intro n; induction n with
  | zero => intro a d; simp only [Nat.add_zero, Nat.mul_zero]; finish
  | succ n ih =>
    intro a d
    step fm
    apply stepStar_trans (ih (a+1) (d+2))
    rw [show (a+1)+n = a+(n+1) from by ring, show (d+2)+2*n = d+2*(n+1) from by ring]
    finish

/-- Fill via repeated `R4`: each step moves 2 out of the third register into the
fifth. -/
theorem cfill : ∀ n a c d, (⟨a, 0, d+2*n, 0, c⟩ : Q) [fm]⊢* ⟨a, 0, d, 0, c+2*n⟩ := by
  intro n; induction n with
  | zero => intro a c d; simp only [Nat.mul_zero, Nat.add_zero]; finish
  | succ n ih =>
    intro a c d
    rw [show d+2*(n+1) = (d+2*n)+2 from by ring]
    step fm
    apply stepStar_trans (ih a (c+2) d)
    rw [show (c+2)+2*n = c+2*(n+1) from by ring]
    finish

/-- Final drain: repeated `R5,R2` pairs move the fifth register into the fourth. -/
theorem finaldrain : ∀ n a e, (⟨a+n, 0, 0, e, n⟩ : Q) [fm]⊢* ⟨a, 0, 0, e+n, 0⟩ := by
  intro n; induction n with
  | zero => intro a e; simp only [Nat.add_zero]; finish
  | succ n ih =>
    intro a e
    rw [show a+(n+1) = (a+n)+1 from by ring]
    step fm; step fm
    apply stepStar_trans (ih a (e+1))
    rw [show (e+1)+n = e+(n+1) from by ring]
    finish

/-- Single `R1` step at the end of the `cycle3` phase, where the `b` register is a
symbolic product that the pattern matcher cannot split on its own. -/
theorem stepR2mid (a b : ℕ) : (⟨a, b, 2, 1, 0⟩ : Q) [fm]⊢ ⟨a+1, b+2, 1, 0, 0⟩ := by
  rcases b with _ | b <;> rfl

/-- Transition block for the `A` macro: clears the leftover fourth-register 1 while
removing 3 from the fifth register. -/
theorem trans5 (a c : ℕ) : (⟨a+1, 0, 1, 0, c+3⟩ : Q) [fm]⊢* ⟨a+1, 0, 0, 0, c⟩ := by
  step fm; step fm; step fm; step fm; step fm; finish

/-- Macro transition on family `A`: `A(2k) ⊢⁺ B(6k+1)`. -/
theorem macroAB (k : ℕ) :
    (⟨1, 0, 0, 2*k, 0⟩ : Q) [fm]⊢⁺ ⟨3, 0, 0, 6*k+1, 0⟩ := by
  have popen : (⟨1, 0, 0, 2*k, 0⟩ : Q) [fm]⊢⁺ ⟨1, 0, 2, 2*k+1, 0⟩ := by
    step fm; step fm; finish
  have prest : (⟨1, 0, 2, 2*k+1, 0⟩ : Q) [fm]⊢* ⟨3, 0, 0, 6*k+1, 0⟩ := by
    have hc := cycle3 k 1 0 1
    rw [show (1:ℕ)+2*k = 2*k+1 from by ring] at hc
    apply stepStar_trans hc
    rw [show (1:ℕ)+3*k = 3*k+1 from by ring, show (0:ℕ)+3*k = 3*k from by ring]
    refine stepStar_trans (step_stepStar (stepR2mid (3*k+1) (3*k))) ?_
    rw [show 3*k+1+1 = 3*k+2 from by ring]
    have hb := bdrain (3*k+2) (3*k+2) 1
    rw [show (3*k+2)+(3*k+2) = 6*k+4 from by ring,
        show 1+2*(3*k+2) = 6*k+5 from by ring] at hb
    apply stepStar_trans hb
    have hf := cfill (3*k+2) (6*k+4) 0 1
    rw [show 1+2*(3*k+2) = 6*k+5 from by ring,
        show (0:ℕ)+2*(3*k+2) = 6*k+4 from by ring] at hf
    apply stepStar_trans hf
    have ht := trans5 (6*k+3) (6*k+1)
    rw [show (6*k+3)+1 = 6*k+4 from by ring, show (6*k+1)+3 = 6*k+4 from by ring] at ht
    apply stepStar_trans ht
    have hd := finaldrain (6*k+1) 3 0
    rw [show 3+(6*k+1) = 6*k+4 from by ring, show (0:ℕ)+(6*k+1) = 6*k+1 from by ring] at hd
    exact hd
  exact stepPlus_stepStar_stepPlus popen prest

/-- Macro transition on family `B`: `B(2k+1) ⊢⁺ A(6k+8)`. -/
theorem macroBA (k : ℕ) :
    (⟨3, 0, 0, 2*k+1, 0⟩ : Q) [fm]⊢⁺ ⟨1, 0, 0, 6*k+8, 0⟩ := by
  have popen : (⟨3, 0, 0, 2*k+1, 0⟩ : Q) [fm]⊢⁺ ⟨3, 0, 2, 2*k+2, 0⟩ := by
    step fm; step fm; finish
  have prest : (⟨3, 0, 2, 2*k+2, 0⟩ : Q) [fm]⊢* ⟨1, 0, 0, 6*k+8, 0⟩ := by
    have hc := cycle3 (k+1) 3 0 0
    rw [show (0:ℕ)+2*(k+1) = 2*k+2 from by ring,
        show 3+3*(k+1) = 3*k+6 from by ring, show (0:ℕ)+3*(k+1) = 3*k+3 from by ring] at hc
    apply stepStar_trans hc
    have hb := bdrain (3*k+3) (3*k+6) 2
    rw [show (3*k+6)+(3*k+3) = 6*k+9 from by ring,
        show 2+2*(3*k+3) = 6*k+8 from by ring] at hb
    apply stepStar_trans hb
    have hf := cfill (3*k+4) (6*k+9) 0 0
    rw [show (0:ℕ)+2*(3*k+4) = 6*k+8 from by ring] at hf
    apply stepStar_trans hf
    have hd := finaldrain (6*k+8) 1 0
    rw [show 1+(6*k+8) = 6*k+9 from by ring, show (0:ℕ)+(6*k+8) = 6*k+8 from by ring] at hd
    exact hd
  exact stepPlus_stepStar_stepPlus popen prest

theorem nonhalt : ¬halts fm c₀ := by
  apply progress_nonhalt
    (fun q => (∃ k, q = (⟨1, 0, 0, 2*k, 0⟩ : Q)) ∨ (∃ k, q = (⟨3, 0, 0, 2*k+1, 0⟩ : Q)))
  · rintro q (⟨k, rfl⟩ | ⟨k, rfl⟩)
    · refine ⟨⟨3, 0, 0, 2*(3*k)+1, 0⟩, Or.inr ⟨3*k, rfl⟩, ?_⟩
      rw [show 2*(3*k)+1 = 6*k+1 from by ring]
      exact macroAB k
    · refine ⟨⟨1, 0, 0, 2*(3*k+4), 0⟩, Or.inl ⟨3*k+4, rfl⟩, ?_⟩
      rw [show 2*(3*k+4) = 6*k+8 from by ring]
      exact macroBA k
  · exact Or.inl ⟨0, by simp [c₀]⟩

end Sz23_694_unofficial_199
