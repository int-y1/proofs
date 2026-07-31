import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #455: [63/10, 8/77, 33/2, 5/3, 4/11]

Vector representation:
```
-1  2 -1  1  0
 3  0  0 -1 -1
-1  1  0  0  1
 0 -1  1  0  0
 2  0  0  0 -1
```

This Fractran program doesn't halt.

The reachable orbit visits canonical states `(0, b, 0, 0, e)`. From such a state the
machine first transfers `b` into `c` (`R4`), fires one `R5`, and then runs a mod-3
`c`-drain: an initial `R1,R1,R2` adjustment followed by `R1,R1,R1,R2` super-rounds
(each removing `3` from `c`, adding `6` to `b`, `2` to `d`, `-1` to `e`) plus a short
residue tail, after which a coupled `R3,R2` drain of `d` and `a` runs to `0`. The net
canonical-to-canonical macro is `(0,b,0,0,e) ⊢⁺ (0, 4*b+2, 0, 0, b+e+1)`, an affine
odometer that doubles `b` twice while accumulating `e`. Writing `g = 3*e - b`, the macro
sends `g ↦ g+1`, so the invariant `3*e ≥ b + 3` (i.e. `g ≥ 3`) is preserved forever and
the machine never reaches a dead state.

Author: Claude
Tokens used: 189778
-/

namespace Sz23_694_unofficial_455

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b, c+1, d, e⟩ => some ⟨a, b+2, c, d+1, e⟩
  | ⟨a, b, c, d+1, e+1⟩ => some ⟨a+3, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d, e+1⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a+2, b, c, d, e⟩
  | _ => none

/-- Single `R4` step (`b → c`), generic over the symbolic `e` register. -/
theorem r4step : ∀ B c e, (⟨0, B+1, c, 0, e⟩ : Q) [fm]⊢ ⟨0, B, c+1, 0, e⟩ := by
  intro B c e; rcases e with _ | e <;> rfl

/-- Single `R3` step (`a → b, e`), generic over the symbolic `e` register. -/
theorem r3step : ∀ a B E, (⟨a+1, B, 0, 0, E⟩ : Q) [fm]⊢ ⟨a, B+1, 0, 0, E+1⟩ := by
  intro a B E; rcases E with _ | E <;> rfl

/-- Single `R2` step (`d, e → a`), generic over the symbolic `a` register. -/
theorem r2step : ∀ a B D, (⟨a, B, 0, D+1, 1⟩ : Q) [fm]⊢ ⟨a+3, B, 0, D, 0⟩ := by
  intro a B D; rcases a with _ | a <;> rfl

/-- Transfer phase: `R4` moves all of `b` onto `c`. -/
theorem transfer : ∀ n c e, (⟨0, n, c, 0, e⟩ : Q) [fm]⊢* ⟨0, 0, c+n, 0, e⟩ := by
  intro n; induction n with
  | zero => intro c e; simp only [Nat.add_zero]; finish
  | succ n ih =>
    intro c e
    apply stepStar_trans (step_stepStar (r4step n c e))
    apply stepStar_trans (ih (c+1) e)
    rw [show (c+1)+n = c+(n+1) from by ring]; finish

/-- `a`-drain: `R3` moves all of `a` onto `b` and `e`. -/
theorem aDrain : ∀ a B E, (⟨a, B, 0, 0, E⟩ : Q) [fm]⊢* ⟨0, B+a, 0, 0, E+a⟩ := by
  intro a; induction a with
  | zero => intro B E; simp only [Nat.add_zero]; finish
  | succ a ih =>
    intro B E
    apply stepStar_trans (step_stepStar (r3step a B E))
    apply stepStar_trans (ih (B+1) (E+1))
    rw [show (B+1)+a = B+(a+1) from by ring, show (E+1)+a = E+(a+1) from by ring]; finish

/-- Super-round phase: each `R1,R1,R1,R2` round removes `3` from `c`. -/
theorem SR : ∀ k B c d e, (⟨3, B, 3*k+c, d, k+e⟩ : Q) [fm]⊢* ⟨3, B+6*k, c, d+2*k, e⟩ := by
  intro k; induction k with
  | zero =>
    intro B c d e; simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero]; finish
  | succ k ih =>
    intro B c d e
    rw [show 3*(k+1)+c = ((3*k+c)+2)+1 from by ring, show (k+1)+e = (k+e)+1 from by ring]
    step fm; step fm; step fm; step fm
    apply stepStar_trans (ih (B+6) c (d+2) e)
    rw [show (B+6)+6*k = B+6*(k+1) from by ring, show (d+2)+2*k = d+2*(k+1) from by ring]
    finish

/-- Opening phase: `R5,R1,R1,R2` starts the `c`-drain from a `(0,0,c+2,0,·)` state. -/
theorem openPhase : ∀ c E, (⟨0, 0, c+2, 0, E+2⟩ : Q) [fm]⊢⁺ ⟨3, 4, c, 1, E⟩ := by
  intro c E; step fm; step fm; step fm; step fm; finish

/-- Coupled `d`/`a` drain: `R2`/`R3` empty `d` then `a`, given `a ≥ 1`. -/
theorem drainDE : ∀ D A B E,
    (⟨A+1, B, 0, D, E⟩ : Q) [fm]⊢* ⟨0, B+(A+1)+3*D, 0, 0, (A+1)+2*D+E⟩ := by
  intro D; induction D with
  | zero =>
    intro A B E
    simp only [Nat.mul_zero, Nat.add_zero]
    rw [show (A+1)+E = E+(A+1) from by ring]
    exact aDrain (A+1) B E
  | succ D ih =>
    intro A B E
    rcases E with _ | E'
    · step fm
      apply stepStar_trans (step_stepStar (r2step A (B+1) D))
      apply stepStar_trans (ih (A+2) (B+1) 0)
      rw [show (B+1)+((A+2)+1)+3*D = B+(A+1)+3*(D+1) from by ring,
          show ((A+2)+1)+2*D+0 = (A+1)+2*(D+1)+0 from by ring]; finish
    · step fm
      apply stepStar_trans (ih (A+3) B E')
      rw [show B+((A+3)+1)+3*D = B+(A+1)+3*(D+1) from by ring,
          show ((A+3)+1)+2*D+E' = (A+1)+2*(D+1)+(E'+1) from by ring]; finish

/-- Macro for `b ≡ 2 (mod 3)`. -/
theorem macro_r2 : ∀ q f,
    (⟨0, 3*q+2, 0, 0, q+2+f⟩ : Q) [fm]⊢⁺ ⟨0, 10+12*q, 0, 0, 5+4*q+f⟩ := by
  intro q f
  apply stepStar_stepPlus_stepPlus (transfer (3*q+2) 0 (q+2+f))
  rw [Nat.zero_add, show q+2+f = (q+f)+2 from by ring]
  apply stepPlus_stepStar_stepPlus (openPhase (3*q) (q+f))
  apply stepStar_trans (SR q 4 0 1 f)
  have h := drainDE (1+2*q) 2 (4+6*q) f
  rw [show (4+6*q)+(2+1)+3*(1+2*q) = 10+12*q from by ring,
      show (2+1)+2*(1+2*q)+f = 5+4*q+f from by ring] at h
  exact h

/-- Macro for `b ≡ 0 (mod 3)` (`b = 3q+3`). -/
theorem macro_r0 : ∀ q f,
    (⟨0, 3*q+3, 0, 0, q+2+f⟩ : Q) [fm]⊢⁺ ⟨0, 14+12*q, 0, 0, 6+4*q+f⟩ := by
  intro q f
  apply stepStar_stepPlus_stepPlus (transfer (3*q+3) 0 (q+2+f))
  rw [Nat.zero_add, show q+2+f = (q+f)+2 from by ring]
  apply stepPlus_stepStar_stepPlus (openPhase (3*q+1) (q+f))
  apply stepStar_trans (SR q 4 1 1 f)
  step fm
  rw [show 4+6*q+2 = 6+6*q from by ring, show 1+2*q+1 = 2+2*q from by ring]
  have h := drainDE (2+2*q) 1 (6+6*q) f
  rw [show (6+6*q)+(1+1)+3*(2+2*q) = 14+12*q from by ring,
      show (1+1)+2*(2+2*q)+f = 6+4*q+f from by ring] at h
  exact h

/-- Macro for `b ≡ 1 (mod 3)` (`b = 3q+4`). -/
theorem macro_r1 : ∀ q f,
    (⟨0, 3*q+4, 0, 0, q+2+f⟩ : Q) [fm]⊢⁺ ⟨0, 18+12*q, 0, 0, 7+4*q+f⟩ := by
  intro q f
  apply stepStar_stepPlus_stepPlus (transfer (3*q+4) 0 (q+2+f))
  rw [Nat.zero_add, show q+2+f = (q+f)+2 from by ring]
  apply stepPlus_stepStar_stepPlus (openPhase (3*q+2) (q+f))
  apply stepStar_trans (SR q 4 2 1 f)
  step fm; step fm
  rw [show 4+6*q+2+2 = 8+6*q from by ring, show 1+2*q+1+1 = 3+2*q from by ring]
  have h := drainDE (3+2*q) 0 (8+6*q) f
  rw [show (8+6*q)+(0+1)+3*(3+2*q) = 18+12*q from by ring,
      show (0+1)+2*(3+2*q)+f = 7+4*q+f from by ring] at h
  exact h

/-- The canonical macro `(0,b,0,0,e) ⊢⁺ (0,4b+2,0,0,b+e+1)` for all `b ≥ 2`, `3e ≥ b+3`. -/
theorem macroAll : ∀ b e, b ≥ 2 → 3*e ≥ b+3 →
    (⟨0, b, 0, 0, e⟩ : Q) [fm]⊢⁺ ⟨0, 4*b+2, 0, 0, b+e+1⟩ := by
  intro b e hb2 hinv
  obtain ⟨q, hbq⟩ : ∃ q, b = 3*q+2 ∨ b = 3*q+3 ∨ b = 3*q+4 := ⟨(b-2)/3, by omega⟩
  rcases hbq with h | h | h
  · subst h
    obtain ⟨f, hf⟩ : ∃ f, e = q+2+f := ⟨e-(q+2), by omega⟩
    subst hf
    rw [show 4*(3*q+2)+2 = 10+12*q from by ring, show (3*q+2)+(q+2+f)+1 = 5+4*q+f from by ring]
    exact macro_r2 q f
  · subst h
    obtain ⟨f, hf⟩ : ∃ f, e = q+2+f := ⟨e-(q+2), by omega⟩
    subst hf
    rw [show 4*(3*q+3)+2 = 14+12*q from by ring, show (3*q+3)+(q+2+f)+1 = 6+4*q+f from by ring]
    exact macro_r0 q f
  · subst h
    obtain ⟨f, hf⟩ : ∃ f, e = q+2+f := ⟨e-(q+2), by omega⟩
    subst hf
    rw [show 4*(3*q+4)+2 = 18+12*q from by ring, show (3*q+4)+(q+2+f)+1 = 7+4*q+f from by ring]
    exact macro_r1 q f

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨0, 6, 0, 0, 3⟩ : Q)) (by execute fm 9)
  apply progress_nonhalt (P := fun q ↦ ∃ b e, q = (⟨0, b, 0, 0, e⟩ : Q) ∧ b ≥ 2 ∧ 3*e ≥ b+3)
  · rintro q ⟨b, e, rfl, hb2, hinv⟩
    exact ⟨⟨0, 4*b+2, 0, 0, b+e+1⟩, ⟨4*b+2, b+e+1, rfl, by omega, by omega⟩, macroAll b e hb2 hinv⟩
  · exact ⟨6, 3, rfl, by omega, by omega⟩

end Sz23_694_unofficial_455
