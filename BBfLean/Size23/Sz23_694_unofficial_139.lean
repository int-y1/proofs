import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #139: [11/105, 36/5, 5/22, 7/2, 275/7]

Vector representation:
```
 0 -1 -1 -1  1
 2  2 -1  0  0
-1  0  1  0 -1
-1  0  0  1  0
 0  0  2 -1  1
```

This Fractran program does NOT halt.

## Orbit structure

The reachable orbit runs through the canonical family `(A, B, 0, 0, 0)` (registers
`c`, `d`, `e` empty). Each macro-step decomposes into four phases: `R4` transfers
`A` into `d`, an `R5,R1,R1` super-round drains `d` in units of three while filling
`e`, a short residue tail lands on `(a, b, 0, 0, e)`, and finally an `R3,R2` drain
moves `e` back into `a` and `b`. The net effect depends only on `A mod 3`:

* `A = 3k+2` advances to `A' = 3k+4 = 3(k+1)+1` (residue `2 ↦ 1`);
* `A = 3k+1` advances to `A' = 3k+5 = 3(k+1)+2` (residue `1 ↦ 2`).

Starting from `A = 5 ≡ 2 (mod 3)`, the residue strictly alternates `2, 1, 2, 1, …`
and so `A` never becomes divisible by `3` (the only residue that would halt). Since
`A` strictly increases, the machine runs forever.

Author: Claude Opus 4.8
Tokens used: 139055
-/

namespace Sz23_694_unofficial_139

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d+1, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+2, b+2, c, d, e⟩
  | ⟨a+1, b, c, d, e+1⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+2, d, e+1⟩
  | _ => none

/-- Transfer phase (`R4` repeated): with `c = e = 0`, all of `a` is moved into `d`. -/
theorem transfer : ∀ A B d, (⟨A, B, 0, d, 0⟩ : Q) [fm]⊢* ⟨0, B, 0, d + A, 0⟩ := by
  intro A; induction A with
  | zero => intro B d; rw [show d + 0 = d from by ring]; finish
  | succ A ih =>
    intro B d
    step fm
    apply stepStar_trans (ih B (d + 1))
    rw [show d + 1 + A = d + (A + 1) from by ring]; finish

/-- Super-round (`R5,R1,R1`) with `a = 0`: each round removes two units of `b` and
three units of `d`, adding three units of `e`. -/
theorem superRound : ∀ k b D e, (⟨0, b + 2 * k, 0, D + 3 * k, e⟩ : Q) [fm]⊢*
    ⟨0, b, 0, D, e + 3 * k⟩ := by
  intro k; induction k with
  | zero => intro b D e; simp only [Nat.mul_zero, Nat.add_zero]; finish
  | succ k ih =>
    intro b D e
    rw [show b + 2 * (k + 1) = (b + 2 * k) + 2 from by ring,
        show D + 3 * (k + 1) = (D + 3 * k) + 3 from by ring,
        show e + 3 * (k + 1) = (e + 3) + 3 * k from by ring]
    step fm; step fm; step fm
    exact ih b D (e + 3)

/-- Drain phase (`R3,R2` repeated): with `c = d = 0` and `a ≥ 1`, every unit of `e`
adds one to `a` and two to `b`. -/
theorem drain : ∀ e a b, (⟨a + 1, b, 0, 0, e⟩ : Q) [fm]⊢* ⟨a + 1 + e, b + 2 * e, 0, 0, 0⟩ := by
  intro e; induction e with
  | zero => intro a b; rw [show a + 1 + 0 = a + 1 from by ring, show b + 2 * 0 = b from by ring]
            finish
  | succ e ih =>
    intro a b
    step fm; step fm
    apply stepStar_trans (ih (a + 1) (b + 2))
    rw [show a + 1 + 1 + e = a + 1 + (e + 1) from by ring,
        show b + 2 + 2 * e = b + 2 * (e + 1) from by ring]; finish

/-- Canonical advance for `A ≡ 2 (mod 3)`: `(3k+2, B, 0,0,0) ⊢⁺ (3k+4, B', 0,0,0)`. -/
theorem macroR2 : ∀ k b0, (⟨3 * k + 2, 2 * k + 1 + b0, 0, 0, 0⟩ : Q) [fm]⊢⁺
    ⟨3 * k + 4, b0 + 6 * k + 6, 0, 0, 0⟩ := by
  intro k b0
  apply stepStar_stepPlus_stepPlus (transfer (3 * k + 2) (2 * k + 1 + b0) 0)
  rw [show (0 : ℕ) + (3 * k + 2) = 2 + 3 * k from by ring,
      show 2 * k + 1 + b0 = (b0 + 1) + 2 * k from by ring]
  apply stepStar_stepPlus_stepPlus (superRound k (b0 + 1) 2 0)
  rw [show (0 : ℕ) + 3 * k = 3 * k from by ring]
  step fm; step fm; step fm
  apply stepStar_trans (drain (3 * k + 2) 1 (b0 + 2))
  rw [show 1 + 1 + (3 * k + 2) = 3 * k + 4 from by ring,
      show b0 + 2 + 2 * (3 * k + 2) = b0 + 6 * k + 6 from by ring]; finish

/-- Canonical advance for `A ≡ 1 (mod 3)`: `(3k+1, B, 0,0,0) ⊢⁺ (3k+5, B', 0,0,0)`. -/
theorem macroR1 : ∀ k b0, (⟨3 * k + 1, 2 * k + b0, 0, 0, 0⟩ : Q) [fm]⊢⁺
    ⟨3 * k + 5, b0 + 6 * k + 6, 0, 0, 0⟩ := by
  intro k b0
  apply stepStar_stepPlus_stepPlus (transfer (3 * k + 1) (2 * k + b0) 0)
  rw [show (0 : ℕ) + (3 * k + 1) = 1 + 3 * k from by ring,
      show 2 * k + b0 = b0 + 2 * k from by ring]
  apply stepStar_stepPlus_stepPlus (superRound k b0 1 0)
  rw [show (0 : ℕ) + 3 * k = 3 * k from by ring]
  step fm; step fm; step fm
  apply stepStar_trans (drain (3 * k + 1) 3 (b0 + 4))
  rw [show 3 + 1 + (3 * k + 1) = 3 * k + 5 from by ring,
      show b0 + 4 + 2 * (3 * k + 1) = b0 + 6 * k + 6 from by ring]; finish

/-- Opening: `c₀` reaches the first canonical state `(5,6,0,0,0)`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨5, 6, 0, 0, 0⟩ : Q) := by execute fm 6

/-- The machine does not halt. -/
theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts bootstrap
  apply progress_nonhalt (fun q => (∃ k b0, q = (⟨3 * k + 2, 2 * k + 1 + b0, 0, 0, 0⟩ : Q)) ∨
      (∃ k b0, q = (⟨3 * k + 1, 2 * k + b0, 0, 0, 0⟩ : Q)))
  · rintro q (⟨k, b0, rfl⟩ | ⟨k, b0, rfl⟩)
    · refine ⟨⟨3 * k + 4, b0 + 6 * k + 6, 0, 0, 0⟩, Or.inr ⟨k + 1, b0 + 4 * k + 4, ?_⟩, macroR2 k b0⟩
      simp only [Prod.mk.injEq]
      refine ⟨by ring, by ring, trivial⟩
    · refine ⟨⟨3 * k + 5, b0 + 6 * k + 6, 0, 0, 0⟩, Or.inl ⟨k + 1, b0 + 4 * k + 3, ?_⟩, macroR1 k b0⟩
      simp only [Prod.mk.injEq]
      refine ⟨by ring, by ring, trivial⟩
  · exact Or.inl ⟨1, 3, rfl⟩

end Sz23_694_unofficial_139
