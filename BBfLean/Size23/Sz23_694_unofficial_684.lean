import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #684: [99/35, 125/22, 6/5, 7/3, 25/2]

Vector representation:
```
 0  2 -1 -1  1
-1  0  3  0 -1
 1  1 -1  0  0
 0 -1  0  1  0
-1  0  2  0  0
```

This Fractran program doesn't halt.

This machine is the register relabel `σ : (a,b,c,d,e) ↦ (e,b,a,c,d)` of the proven
machine #455 (`Sz23_694_unofficial_455`); the conjugacy `fm₆₈₄ ∘ σ = σ ∘ fm₄₅₅`
holds as total functions with identical rule order, so the entire macro table ports
positionally. The reachable orbit visits canonical states `(A, B, 0, 0, 0)`. From
such a state the machine transfers `B` into `d` (`R4`), fires one `R5`, runs a mod-3
`d`-drain (an `R3,R3,R3,R2`-style super-round removing `3` from `d` each round plus a
short residue tail), and finally a coupled `R2,R3` drain of `e` and `c` back to `0`.
The net canonical-to-canonical macro is `(A,B,0,0,0) ⊢⁺ (A+B+1, 4*B+2, 0, 0, 0)`, an
affine odometer that doubles `B` twice while accumulating `A`. The invariant
`3*A ≥ B+3` is preserved forever (`3*(A+B+1) ≥ (4*B+2)+3` reduces to `3*A ≥ B+2`), so
the machine never reaches a dead state.

Author: Claude
Tokens used: 68090
-/

namespace Sz23_694_unofficial_684

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a, b+2, c, d, e+1⟩
  | ⟨a+1, b, c, d, e+1⟩ => some ⟨a, b, c+3, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+1, b+1, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+2, d, e⟩
  | _ => none

/-- Single `R4` step (`b → d`), generic over the symbolic `a` register. -/
theorem r4step : ∀ B c e, (⟨e, B+1, 0, c, 0⟩ : Q) [fm]⊢ ⟨e, B, 0, c+1, 0⟩ := by
  intro B c e; rcases e with _ | e <;> rfl

/-- Single `R3` step (`c → a, b`), generic over the symbolic `a` register. -/
theorem r3step : ∀ a B E, (⟨E, B, a+1, 0, 0⟩ : Q) [fm]⊢ ⟨E+1, B+1, a, 0, 0⟩ := by
  intro a B E; rcases E with _ | E <;> rfl

/-- Single `R2` step (`a, e → c`), generic over the symbolic `c` register. -/
theorem r2step : ∀ a B D, (⟨1, B, a, 0, D+1⟩ : Q) [fm]⊢ ⟨0, B, a+3, 0, D⟩ := by
  intro a B D; rcases a with _ | a <;> rfl

/-- Transfer phase: `R4` moves all of `b` onto `d`. -/
theorem transfer : ∀ n c e, (⟨e, n, 0, c, 0⟩ : Q) [fm]⊢* ⟨e, 0, 0, c+n, 0⟩ := by
  intro n; induction n with
  | zero => intro c e; simp only [Nat.add_zero]; finish
  | succ n ih =>
    intro c e
    apply stepStar_trans (step_stepStar (r4step n c e))
    apply stepStar_trans (ih (c+1) e)
    rw [show (c+1)+n = c+(n+1) from by ring]; finish

/-- `c`-drain: `R3` moves all of `c` onto `a` and `b`. -/
theorem aDrain : ∀ a B E, (⟨E, B, a, 0, 0⟩ : Q) [fm]⊢* ⟨E+a, B+a, 0, 0, 0⟩ := by
  intro a; induction a with
  | zero => intro B E; simp only [Nat.add_zero]; finish
  | succ a ih =>
    intro B E
    apply stepStar_trans (step_stepStar (r3step a B E))
    apply stepStar_trans (ih (B+1) (E+1))
    rw [show (B+1)+a = B+(a+1) from by ring, show (E+1)+a = E+(a+1) from by ring]; finish

/-- Super-round phase: each round removes `3` from `d`. -/
theorem SR : ∀ k B c d e, (⟨k+e, B, 3, 3*k+c, d⟩ : Q) [fm]⊢* ⟨e, B+6*k, 3, c, d+2*k⟩ := by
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

/-- Opening phase: `R5,R1,R1,R2` starts the `d`-drain. -/
theorem openPhase : ∀ c E, (⟨E+2, 0, 0, c+2, 0⟩ : Q) [fm]⊢⁺ ⟨E, 4, 3, c, 1⟩ := by
  intro c E; step fm; step fm; step fm; step fm; finish

/-- Coupled `e`/`c` drain: `R2`/`R3` empty `e` then `c`, given `c ≥ 1`. -/
theorem drainDE : ∀ D A B E,
    (⟨E, B, A+1, 0, D⟩ : Q) [fm]⊢* ⟨(A+1)+2*D+E, B+(A+1)+3*D, 0, 0, 0⟩ := by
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

/-- Macro for `B ≡ 2 (mod 3)`. -/
theorem macro_r2 : ∀ q f,
    (⟨q+2+f, 3*q+2, 0, 0, 0⟩ : Q) [fm]⊢⁺ ⟨5+4*q+f, 10+12*q, 0, 0, 0⟩ := by
  intro q f
  apply stepStar_stepPlus_stepPlus (transfer (3*q+2) 0 (q+2+f))
  rw [Nat.zero_add, show q+2+f = (q+f)+2 from by ring]
  apply stepPlus_stepStar_stepPlus (openPhase (3*q) (q+f))
  apply stepStar_trans (SR q 4 0 1 f)
  have h := drainDE (1+2*q) 2 (4+6*q) f
  rw [show (4+6*q)+(2+1)+3*(1+2*q) = 10+12*q from by ring,
      show (2+1)+2*(1+2*q)+f = 5+4*q+f from by ring] at h
  exact h

/-- Macro for `B ≡ 0 (mod 3)` (`B = 3q+3`). -/
theorem macro_r0 : ∀ q f,
    (⟨q+2+f, 3*q+3, 0, 0, 0⟩ : Q) [fm]⊢⁺ ⟨6+4*q+f, 14+12*q, 0, 0, 0⟩ := by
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

/-- Macro for `B ≡ 1 (mod 3)` (`B = 3q+4`). -/
theorem macro_r1 : ∀ q f,
    (⟨q+2+f, 3*q+4, 0, 0, 0⟩ : Q) [fm]⊢⁺ ⟨7+4*q+f, 18+12*q, 0, 0, 0⟩ := by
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

/-- The canonical macro `(A,B,0,0,0) ⊢⁺ (A+B+1,4*B+2,0,0,0)` for all `B ≥ 2`, `3*A ≥ B+3`. -/
theorem macroAll : ∀ b e, b ≥ 2 → 3*e ≥ b+3 →
    (⟨e, b, 0, 0, 0⟩ : Q) [fm]⊢⁺ ⟨b+e+1, 4*b+2, 0, 0, 0⟩ := by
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
  apply stepStar_not_halts_not_halts (c₂ := (⟨2, 2, 0, 0, 0⟩ : Q)) (by execute fm 3)
  apply progress_nonhalt (P := fun q ↦ ∃ A B, q = (⟨A, B, 0, 0, 0⟩ : Q) ∧ B ≥ 2 ∧ 3*A ≥ B+3)
  · rintro q ⟨A, B, rfl, hB2, hinv⟩
    exact ⟨⟨B+A+1, 4*B+2, 0, 0, 0⟩, ⟨B+A+1, 4*B+2, rfl, by omega, by omega⟩, macroAll B A hB2 hinv⟩
  · exact ⟨2, 2, rfl, by omega, by omega⟩

end Sz23_694_unofficial_684
