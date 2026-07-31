import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #202: [18/35, 5/33, 7/3, 121/49, 75/2]

Vector representation:
```
 1  2 -1 -1  0
 0 -1  1  0 -1
 0 -1  0  1  0
 0  0  0 -2  2
-1  1  2  0  0
```

This Fractran program doesn't halt.

The orbit settles into two alternating canonical families
`X m = (1,0,2m+2,0,0)` and `Y k = (3,0,2k+1,0,0)`, connected by two clean
affine macro-transitions `X m ⊢⁺ Y (3m+3)` and `Y k ⊢⁺ X (3k+5)`.  Each macro
decomposes into a growth phase (interleaved `R3`,`R1` transferring the size
register `c` into `a`,`b`), a `b→d` drain (`R3`), a `d→e` drain (`R4`), and an
`R5`,`R2` drain that rebuilds `c`.  Since both macros always land on the next
canonical state (the size register grows like `9c+O(1)`), the machine never
halts.  A `progress_nonhalt_simple` over the `Bool × ℕ` index family closes it.

Author: Claude Code (Opus 4.8)
Tokens used: 147923
-/

namespace Sz23_694_unofficial_202

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a+1, b+2, c, d, e⟩
  | ⟨a, b+1, c, d, e+1⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b, c, d+2, e⟩ => some ⟨a, b, c, d, e+2⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c+2, d, e⟩
  | _ => none

/-! ## Single-step lemmas (discharged by `simp [fm]` to avoid match-reduction stalls) -/

theorem LR1 (a b c d e : ℕ) : (⟨a, b, c+1, d+1, e⟩ : Q) [fm]⊢ ⟨a+1, b+2, c, d, e⟩ := by simp [fm]
theorem LR2 (a b c e : ℕ) : (⟨a, b+1, c, 0, e+1⟩ : Q) [fm]⊢ ⟨a, b, c+1, 0, e⟩ := by simp [fm]
theorem LR3c (a b c : ℕ) : (⟨a, b+1, c, 0, 0⟩ : Q) [fm]⊢ ⟨a, b, c, 1, 0⟩ := by simp [fm]
theorem LR3d (a b d : ℕ) : (⟨a, b+1, 0, d, 0⟩ : Q) [fm]⊢ ⟨a, b, 0, d+1, 0⟩ := by simp [fm]
theorem LR4 (a x e : ℕ) : (⟨a, 0, 0, x+2, e⟩ : Q) [fm]⊢ ⟨a, 0, 0, x, e+2⟩ := by simp [fm]
theorem LR5 (a c e : ℕ) : (⟨a+1, 0, c, 0, e⟩ : Q) [fm]⊢ ⟨a, 1, c+2, 0, e⟩ := by simp [fm]

/-! ## Phase lemmas -/

/-- Growth phase: `R3`,`R1` pairs transfer `c` into `a` and `b`. -/
theorem growth : ∀ n a b, (⟨a, b+1, n, 0, 0⟩ : Q) [fm]⊢* ⟨a+n, b+1+n, 0, 0, 0⟩ := by
  intro n
  induction' n with n ih <;> intro a b
  · finish
  · refine stepStar_trans (step_stepStar (LR3c a b (n+1))) ?_
    refine stepStar_trans (step_stepStar (LR1 a b n 0 0)) ?_
    have h := ih (a+1) (b+1)
    rw [show a+(n+1) = (a+1)+n from by omega, show b+1+(n+1) = b+1+1+n from by omega]
    exact h

/-- Drain `b` into `d` via `R3`. -/
theorem d3drain : ∀ b a d, (⟨a, b, 0, d, 0⟩ : Q) [fm]⊢* ⟨a, 0, 0, d+b, 0⟩ := by
  intro b
  induction' b with b ih <;> intro a d
  · finish
  · refine stepStar_trans (step_stepStar (LR3d a b d)) ?_
    have h := ih a (d+1)
    rw [show d+(b+1) = (d+1)+b from by omega]
    exact h

/-- Drain even `d` into `e` via `R4`. -/
theorem d4even : ∀ t a e, (⟨a, 0, 0, 2*t, e⟩ : Q) [fm]⊢* ⟨a, 0, 0, 0, e+2*t⟩ := by
  intro t
  induction' t with t ih <;> intro a e
  · finish
  · refine stepStar_trans (step_stepStar (LR4 a (2*t) e)) ?_
    have h := ih a (e+2)
    rw [show e+2*(t+1) = (e+2)+2*t from by omega]
    exact h

/-- Drain odd `d` into `e` via `R4`, leaving `d = 1`. -/
theorem d4odd : ∀ t a e, (⟨a, 0, 0, 2*t+1, e⟩ : Q) [fm]⊢* ⟨a, 0, 0, 1, e+2*t⟩ := by
  intro t
  induction' t with t ih <;> intro a e
  · finish
  · refine stepStar_trans (step_stepStar (LR4 a (2*t+1) e)) ?_
    have h := ih a (e+2)
    rw [show e+2*(t+1) = (e+2)+2*t from by omega]
    exact h

/-- `R5`,`R2` drain: reduces `a` and `e`, grows `c` by `3` per unit of `e`. -/
theorem rd : ∀ e a c, (⟨a+e, 0, c, 0, e⟩ : Q) [fm]⊢* ⟨a, 0, c+3*e, 0, 0⟩ := by
  intro e
  induction' e with e ih <;> intro a c
  · finish
  · refine stepStar_trans (step_stepStar (LR5 (a+e) c (e+1))) ?_
    refine stepStar_trans (step_stepStar (LR2 (a+e) 0 (c+2) e)) ?_
    have h := ih a (c+3)
    rw [show c+3*(e+1) = (c+3)+3*e from by omega]
    exact h

/-- Middle segment specific to the `X → Y` macro (finite, 5 steps). -/
theorem xy_mid (A E : ℕ) : (⟨A+1, 0, 0, 1, E+3⟩ : Q) [fm]⊢* ⟨A+1, 0, 4, 0, E⟩ := by
  refine stepStar_trans (step_stepStar (show (⟨A+1,0,0,1,E+3⟩:Q) [fm]⊢ ⟨A,1,2,1,E+3⟩ from by simp [fm])) ?_
  refine stepStar_trans (step_stepStar (show (⟨A,1,2,1,E+3⟩:Q) [fm]⊢ ⟨A+1,3,1,0,E+3⟩ from by simp [fm])) ?_
  refine stepStar_trans (step_stepStar (show (⟨A+1,3,1,0,E+3⟩:Q) [fm]⊢ ⟨A+1,2,2,0,E+2⟩ from by simp [fm])) ?_
  refine stepStar_trans (step_stepStar (show (⟨A+1,2,2,0,E+2⟩:Q) [fm]⊢ ⟨A+1,1,3,0,E+1⟩ from by simp [fm])) ?_
  refine stepStar_trans (step_stepStar (show (⟨A+1,1,3,0,E+1⟩:Q) [fm]⊢ ⟨A+1,0,4,0,E⟩ from by simp [fm])) ?_
  finish

/-! ## Canonical family and macro-transitions -/

def Cf : Bool × ℕ → Q
  | (false, m) => ⟨1, 0, 2*m+2, 0, 0⟩
  | (true, k)  => ⟨3, 0, 2*k+1, 0, 0⟩

/-- `X m ⊢⁺ Y (3m+3)`. -/
theorem macroXY (m : ℕ) : (⟨1, 0, 2*m+2, 0, 0⟩ : Q) [fm]⊢⁺ ⟨3, 0, 2*(3*m+3)+1, 0, 0⟩ := by
  have h0 : (⟨1, 0, 2*m+2, 0, 0⟩ : Q) [fm]⊢⁺ ⟨0, 1, 2*m+4, 0, 0⟩ :=
    step_stepPlus (show (⟨1,0,2*m+2,0,0⟩:Q) [fm]⊢ ⟨0,1,2*m+4,0,0⟩ from by simp [fm])
  have hg : (⟨0, 1, 2*m+4, 0, 0⟩ : Q) [fm]⊢* ⟨2*m+4, 2*m+5, 0, 0, 0⟩ := by
    have h := growth (2*m+4) 0 0
    simp only [Nat.zero_add] at h
    rw [show 1+(2*m+4) = 2*m+5 from by omega] at h
    exact h
  have hd3 : (⟨2*m+4, 2*m+5, 0, 0, 0⟩ : Q) [fm]⊢* ⟨2*m+4, 0, 0, 2*m+5, 0⟩ := by
    have h := d3drain (2*m+5) (2*m+4) 0
    simp only [Nat.zero_add] at h
    exact h
  have hd4 : (⟨2*m+4, 0, 0, 2*m+5, 0⟩ : Q) [fm]⊢* ⟨2*m+4, 0, 0, 1, 2*m+4⟩ := by
    have h := d4odd (m+2) (2*m+4) 0
    simp only [Nat.zero_add] at h
    rw [show 2*(m+2)+1 = 2*m+5 from by omega, show 2*(m+2) = 2*m+4 from by omega] at h
    exact h
  have hmid : (⟨2*m+4, 0, 0, 1, 2*m+4⟩ : Q) [fm]⊢* ⟨2*m+4, 0, 4, 0, 2*m+1⟩ := by
    have h := xy_mid (2*m+3) (2*m+1)
    rw [show (2*m+3)+1 = 2*m+4 from by omega, show (2*m+1)+3 = 2*m+4 from by omega] at h
    exact h
  have hrd : (⟨2*m+4, 0, 4, 0, 2*m+1⟩ : Q) [fm]⊢* ⟨3, 0, 2*(3*m+3)+1, 0, 0⟩ := by
    have h := rd (2*m+1) 3 4
    rw [show 3+(2*m+1) = 2*m+4 from by omega, show 4+3*(2*m+1) = 2*(3*m+3)+1 from by omega] at h
    exact h
  exact stepPlus_stepStar_stepPlus h0 (stepStar_trans hg (stepStar_trans hd3
    (stepStar_trans hd4 (stepStar_trans hmid hrd))))

/-- `Y k ⊢⁺ X (3k+5)`. -/
theorem macroYX (k : ℕ) : (⟨3, 0, 2*k+1, 0, 0⟩ : Q) [fm]⊢⁺ ⟨1, 0, 2*(3*k+5)+2, 0, 0⟩ := by
  have h0 : (⟨3, 0, 2*k+1, 0, 0⟩ : Q) [fm]⊢⁺ ⟨2, 1, 2*k+3, 0, 0⟩ :=
    step_stepPlus (show (⟨3,0,2*k+1,0,0⟩:Q) [fm]⊢ ⟨2,1,2*k+3,0,0⟩ from by simp [fm])
  have hg : (⟨2, 1, 2*k+3, 0, 0⟩ : Q) [fm]⊢* ⟨2*k+5, 2*k+4, 0, 0, 0⟩ := by
    have h := growth (2*k+3) 2 0
    simp only [Nat.zero_add] at h
    rw [show 2+(2*k+3) = 2*k+5 from by omega, show 1+(2*k+3) = 2*k+4 from by omega] at h
    exact h
  have hd3 : (⟨2*k+5, 2*k+4, 0, 0, 0⟩ : Q) [fm]⊢* ⟨2*k+5, 0, 0, 2*k+4, 0⟩ := by
    have h := d3drain (2*k+4) (2*k+5) 0
    simp only [Nat.zero_add] at h
    exact h
  have hd4 : (⟨2*k+5, 0, 0, 2*k+4, 0⟩ : Q) [fm]⊢* ⟨2*k+5, 0, 0, 0, 2*k+4⟩ := by
    have h := d4even (k+2) (2*k+5) 0
    simp only [Nat.zero_add] at h
    rw [show 2*(k+2) = 2*k+4 from by omega] at h
    exact h
  have hrd : (⟨2*k+5, 0, 0, 0, 2*k+4⟩ : Q) [fm]⊢* ⟨1, 0, 2*(3*k+5)+2, 0, 0⟩ := by
    have h := rd (2*k+4) 1 0
    simp only [Nat.zero_add] at h
    rw [show 1+(2*k+4) = 2*k+5 from by omega, show 3*(2*k+4) = 2*(3*k+5)+2 from by omega] at h
    exact h
  exact stepPlus_stepStar_stepPlus h0 (stepStar_trans hg (stepStar_trans hd3
    (stepStar_trans hd4 hrd)))

/-! ## Non-halting -/

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨1, 0, 12, 0, 0⟩) (by execute fm 33)
  apply progress_nonhalt_simple (fm := fm) Cf (false, 5)
  intro i
  obtain ⟨b, n⟩ := i
  cases b
  · exact ⟨(true, 3*n+3), macroXY n⟩
  · exact ⟨(false, 3*n+5), macroYX n⟩

end Sz23_694_unofficial_202
