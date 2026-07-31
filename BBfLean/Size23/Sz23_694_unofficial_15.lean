import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #15: [1/15, 18/77, 98/3, 25/49, 33/2]

Vector representation:
```
 0 -1 -1  0  0
 1  2  0 -1 -1
 1 -1  0  2  0
 0  0  2 -2  0
-1  1  0  0  1
```

This Fractran program doesn't halt.

The orbit visits two canonical families, `A(2k) = ⟨1,0,0,0,2k⟩` and
`B(2k+1) = ⟨3,0,0,0,2k+1⟩`, with macro transitions `A(2k) ⊢⁺ B(6k+1)` and
`B(2k+1) ⊢⁺ A(6k+8)`. Since `e` roughly triples each macro, the second register
sum grows without bound, so the machine runs forever.

Author: Claude Opus 4.8
Tokens used: 126336
-/

namespace Sz23_694_unofficial_15

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b, c, d+1, e+1⟩ => some ⟨a+1, b+2, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+1, b, c, d+2, e⟩
  | ⟨a, b, c, d+2, e⟩ => some ⟨a, b, c+2, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d, e+1⟩
  | _ => none

/-- Cycle `R2,R2,R3`: with `c = 0`, three steps move 2 out of `e` while adding 3
to both `a` and `b`, keeping `d = 2`. -/
theorem cycle3 : ∀ n a b e, (⟨a, b, 0, 2, e+2*n⟩ : Q) [fm]⊢* ⟨a+3*n, b+3*n, 0, 2, e⟩ := by
  intro n; induction n with
  | zero => intro a b e; simp only [Nat.mul_zero, Nat.add_zero]; finish
  | succ n ih =>
    intro a b e
    rw [show e+2*(n+1) = (e+2*n)+2 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (a+3) (b+3) e)
    rw [show (a+3)+3*n = a+3*(n+1) from by ring, show (b+3)+3*n = b+3*(n+1) from by ring]
    finish

/-- Drain of `b` via repeated `R3`: with `c = e = 0`, each step moves 1 out of `b`
into `a` and 2 into `d`. -/
theorem bdrain : ∀ n a d, (⟨a, n, 0, d, 0⟩ : Q) [fm]⊢* ⟨a+n, 0, 0, d+2*n, 0⟩ := by
  intro n; induction n with
  | zero => intro a d; simp only [Nat.add_zero, Nat.mul_zero]; finish
  | succ n ih =>
    intro a d
    step fm
    apply stepStar_trans (ih (a+1) (d+2))
    rw [show (a+1)+n = a+(n+1) from by ring, show (d+2)+2*n = d+2*(n+1) from by ring]
    finish

/-- Fill of `c` via repeated `R4`: with `b = e = 0`, each step moves 2 out of `d`
into `c`. -/
theorem cfill : ∀ n a c d, (⟨a, 0, c, d+2*n, 0⟩ : Q) [fm]⊢* ⟨a, 0, c+2*n, d, 0⟩ := by
  intro n; induction n with
  | zero => intro a c d; simp only [Nat.mul_zero, Nat.add_zero]; finish
  | succ n ih =>
    intro a c d
    rw [show d+2*(n+1) = (d+2*n)+2 from by ring]
    step fm
    apply stepStar_trans (ih a (c+2) d)
    rw [show (c+2)+2*n = c+2*(n+1) from by ring]
    finish

/-- Final drain: repeated `R5,R1` pairs move `c` into `e` (with `b = d = 0`). -/
theorem finaldrain : ∀ n a e, (⟨a+n, 0, n, 0, e⟩ : Q) [fm]⊢* ⟨a, 0, 0, 0, e+n⟩ := by
  intro n; induction n with
  | zero => intro a e; simp only [Nat.add_zero]; finish
  | succ n ih =>
    intro a e
    rw [show a+(n+1) = (a+n)+1 from by ring]
    step fm; step fm
    apply stepStar_trans (ih a (e+1))
    rw [show (e+1)+n = e+(n+1) from by ring]
    finish

/-- Single `R2` step at the end of the `cycle3` phase, where the `b` register is a
symbolic product that the pattern matcher cannot split on its own. -/
theorem stepR2mid (a b : ℕ) : (⟨a, b, 0, 2, 1⟩ : Q) [fm]⊢ ⟨a+1, b+2, 0, 1, 0⟩ := by
  rcases b with _ | b <;> rfl

/-- Transition block for the `A` macro: clears the leftover `d = 1` while removing
3 from `c`. -/
theorem trans5 (a c : ℕ) : (⟨a+1, 0, c+3, 1, 0⟩ : Q) [fm]⊢* ⟨a+1, 0, c, 0, 0⟩ := by
  step fm; step fm; step fm; step fm; step fm; finish

/-- Macro transition on family `A`: `A(2k) ⊢⁺ B(6k+1)`. -/
theorem macroAB (k : ℕ) :
    (⟨1, 0, 0, 0, 2*k⟩ : Q) [fm]⊢⁺ ⟨3, 0, 0, 0, 6*k+1⟩ := by
  have popen : (⟨1, 0, 0, 0, 2*k⟩ : Q) [fm]⊢⁺ ⟨1, 0, 0, 2, 2*k+1⟩ := by
    step fm; step fm; finish
  have prest : (⟨1, 0, 0, 2, 2*k+1⟩ : Q) [fm]⊢* ⟨3, 0, 0, 0, 6*k+1⟩ := by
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
    (⟨3, 0, 0, 0, 2*k+1⟩ : Q) [fm]⊢⁺ ⟨1, 0, 0, 0, 6*k+8⟩ := by
  have popen : (⟨3, 0, 0, 0, 2*k+1⟩ : Q) [fm]⊢⁺ ⟨3, 0, 0, 2, 2*k+2⟩ := by
    step fm; step fm; finish
  have prest : (⟨3, 0, 0, 2, 2*k+2⟩ : Q) [fm]⊢* ⟨1, 0, 0, 0, 6*k+8⟩ := by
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
    (fun q => (∃ k, q = (⟨1, 0, 0, 0, 2*k⟩ : Q)) ∨ (∃ k, q = (⟨3, 0, 0, 0, 2*k+1⟩ : Q)))
  · rintro q (⟨k, rfl⟩ | ⟨k, rfl⟩)
    · refine ⟨⟨3, 0, 0, 0, 2*(3*k)+1⟩, Or.inr ⟨3*k, rfl⟩, ?_⟩
      rw [show 2*(3*k)+1 = 6*k+1 from by ring]
      exact macroAB k
    · refine ⟨⟨1, 0, 0, 0, 2*(3*k+4)⟩, Or.inl ⟨3*k+4, rfl⟩, ?_⟩
      rw [show 2*(3*k+4) = 6*k+8 from by ring]
      exact macroBA k
  · exact Or.inl ⟨0, by simp [c₀]⟩

end Sz23_694_unofficial_15
