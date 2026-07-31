import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #128: [1/90, 8/77, 21/2, 15/7, 22/3]

Vector representation:
```
-1 -2 -1  0  0
 3  0  0 -1 -1
-1  1  0  1  0
 0  1  1 -1  0
 1 -1  0  0  1
```

This Fractran program doesn't halt.

Starting from the canonical states `(n, 0, 0, 0, 0)`, the machine grows the first
register through exactly the values not divisible by 3 (1, 2, 4, 5, 7, 8, 10, 11, …),
so it never halts. Each macro cycle expands `n` into `(0, 2n, n, 0, 0)` via two
register-transfer chains (R3 then R4), runs `⌊2n/3⌋` rounds of `R5,R1` that shrink the
`(b, c)` pair by `(3, 1)` while pumping a counter, funnels into a state of the form
`(a, 0, c, 0, 2c)`, and drains that state with a 5-rule unit `R3,R2,R3,R1,R2` (each
iteration doing `a += 3, c -= 1, e -= 2`) back to `(a + 3c, 0, 0, 0, 0)`. We prove the
canonical family `C k = (3k+1, 0, 0, 0, 0)` progresses via the double macro
`C k ⊢⁺ C (k+1)`, giving non-halting.

Author: Claude (Opus 4.8)
Tokens used: 133925
-/

namespace Sz23_694_unofficial_128

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+2, c+1, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b, c, d+1, e+1⟩ => some ⟨a+3, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d+1, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+1, c+1, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+1, b, c, d, e+1⟩
  | _ => none

-- Atomic step lemmas (one per fired rule in the macro).
theorem sR3 (a b d : ℕ) : ((a+1, b, 0, d, 0):Q) [fm]⊢ (a, b+1, 0, d+1, 0) := by
  rcases b with _|_|b <;> rcases d with _|d <;> rfl
theorem sR4 (b c d : ℕ) : ((0,b,c,d+1,0):Q) [fm]⊢ (0,b+1,c+1,d,0) := by rfl
theorem sR5 (b c e : ℕ) : ((0,b+1,c,0,e):Q) [fm]⊢ (1,b,c,0,e+1) := by rfl
theorem sR1r (b c e : ℕ) : ((1,b+2,c+1,0,e):Q) [fm]⊢ (0,b,c,0,e) := by rfl
theorem sE1 (c e : ℕ) : ((1,1,c+1,0,e+1):Q) [fm]⊢ (0,2,c+1,1,e+1) := by rfl
theorem sE2 (c e : ℕ) : ((0,2,c+1,1,e+1):Q) [fm]⊢ (3,2,c+1,0,e) := by rfl
theorem sE3 (c e : ℕ) : ((3,2,c+1,0,e):Q) [fm]⊢ (2,0,c,0,e) := by rfl
theorem sF1 (a c e : ℕ) : ((a+1,0,c+1,0,e+2):Q) [fm]⊢ (a,1,c+1,1,e+2) := by rfl
theorem sF2 (a c e : ℕ) : ((a,1,c+1,1,e+2):Q) [fm]⊢ (a+3,1,c+1,0,e+1) := by
  rcases a with _|a <;> rfl
theorem sF3 (a c e : ℕ) : ((a+3,1,c+1,0,e+1):Q) [fm]⊢ (a+2,2,c+1,1,e+1) := by rfl
theorem sF4 (a c e : ℕ) : ((a+2,2,c+1,1,e+1):Q) [fm]⊢ (a+1,0,c,1,e+1) := by rfl
theorem sF5 (a c e : ℕ) : ((a+1,0,c,1,e+1):Q) [fm]⊢ (a+4,0,c,0,e) := by rfl

-- Phase 1: drain the first register into `b` and `d` (R3 repeated).
theorem chainR3gen : ∀ n b d, ((n,b,0,d,0):Q) [fm]⊢* (0,b+n,0,d+n,0) := by
  intro n; induction' n with n ih <;> intro b d
  · finish
  · refine stepStar_trans (step_stepStar (sR3 n b d)) ?_
    rw [show b+(n+1)=(b+1)+n from by ring, show d+(n+1)=(d+1)+n from by ring]
    exact ih (b+1) (d+1)

theorem chainR3 (n:ℕ) : ((n,0,0,0,0):Q) [fm]⊢* (0,n,0,n,0) := by
  have := chainR3gen n 0 0
  simp only [Nat.zero_add] at this
  exact this

-- Phase 2: drain `d` into `b` and `c` (R4 repeated).
theorem chainR4gen : ∀ n b c, ((0,b,c,n,0):Q) [fm]⊢* (0,b+n,c+n,0,0) := by
  intro n; induction' n with n ih <;> intro b c
  · finish
  · refine stepStar_trans (step_stepStar (sR4 b c n)) ?_
    rw [show b+(n+1)=(b+1)+n from by ring, show c+(n+1)=(c+1)+n from by ring]
    exact ih (b+1) (c+1)

-- Phase 3: one R5,R1 round shrinks `(b, c)` by `(3, 1)` and bumps the counter.
theorem roundU (X Y e : ℕ) : ((0,X+3,Y+1,0,e):Q) [fm]⊢* (0,X,Y,0,e+1) :=
  stepStar_trans (step_stepStar (sR5 (X+2) (Y+1) e)) (step_stepStar (sR1r X Y (e+1)))

theorem chainRound : ∀ k b c e, ((0,b+3*k,c+k,0,e):Q) [fm]⊢* (0,b,c,0,e+k) := by
  intro k; induction' k with k ih <;> intro b c e
  · finish
  · rw [show e+(k+1)=(e+1)+k from by ring]
    refine stepStar_trans ?_ (ih b c (e+1))
    rw [show b+3*(k+1)=(b+3*k)+3 from by ring, show c+(k+1)=(c+k)+1 from by ring]
    exact roundU (b+3*k) (c+k) e

-- Phase 4 (odd macro only): funnel `(1,1,c+1,0,e+1)` to the drain form.
theorem funnel (c e : ℕ) : ((1,1,c+1,0,e+1):Q) [fm]⊢* (2,0,c,0,e) :=
  stepStar_trans (step_stepStar (sE1 c e))
    (stepStar_trans (step_stepStar (sE2 c e)) (step_stepStar (sE3 c e)))

-- Phase 5: drain `(a+1,0,c,0,2c)` back to a canonical state via the 5-rule unit.
theorem drainU (a c : ℕ) : ((a+1,0,c+1,0,2*c+2):Q) [fm]⊢* (a+4,0,c,0,2*c) := by
  refine stepStar_trans (step_stepStar (sF1 a c (2*c))) ?_
  refine stepStar_trans (step_stepStar (sF2 a c (2*c))) ?_
  refine stepStar_trans (step_stepStar (sF3 a c (2*c))) ?_
  refine stepStar_trans (step_stepStar (sF4 a c (2*c))) ?_
  exact step_stepStar (sF5 a c (2*c))

theorem chainDrain0 : ∀ c a, ((a+1,0,c,0,2*c):Q) [fm]⊢* (a+1+3*c,0,0,0,0) := by
  intro c; induction' c with c ih <;> intro a
  · finish
  · refine stepStar_trans (drainU a c) ?_
    rw [show a+1+3*(c+1)=a+3+1+3*c from by ring]
    exact ih (a+3)

-- Macro from an `n ≡ 1 (mod 3)` canonical state to `n+1`.
theorem subA (j:ℕ) : ((3*j+1,0,0,0,0):Q) [fm]⊢⁺ (3*j+2,0,0,0,0) := by
  have s1 : ((3*j+1,0,0,0,0):Q) [fm]⊢* (0,3*j+1,0,3*j+1,0) := chainR3 (3*j+1)
  have s2 : ((0,3*j+1,0,3*j+1,0):Q) [fm]⊢* (0,6*j+2,3*j+1,0,0) := by
    have := chainR4gen (3*j+1) (3*j+1) 0
    rw [show (3*j+1)+(3*j+1)=6*j+2 from by ring, Nat.zero_add] at this
    exact this
  have s3 : ((0,6*j+2,3*j+1,0,0):Q) [fm]⊢* (0,2,j+1,0,2*j) := by
    have := chainRound (2*j) 2 (j+1) 0
    rw [show 2+3*(2*j)=6*j+2 from by ring, show (j+1)+2*j=3*j+1 from by ring,
      Nat.zero_add] at this
    exact this
  have s4 : ((0,2,j+1,0,2*j):Q) [fm]⊢ (1,1,j+1,0,2*j+1) := sR5 1 (j+1) (2*j)
  have s5 : ((1,1,j+1,0,2*j+1):Q) [fm]⊢* (2,0,j,0,2*j) := funnel j (2*j)
  have s6 : ((2,0,j,0,2*j):Q) [fm]⊢* (3*j+2,0,0,0,0) := by
    have := chainDrain0 j 1
    rw [show 1+1+3*j=3*j+2 from by ring] at this
    exact this
  exact stepStar_stepPlus_stepPlus s1 (stepStar_stepPlus_stepPlus s2
    (stepStar_stepPlus_stepPlus s3
      (stepPlus_stepStar_stepPlus (step_stepPlus s4) (stepStar_trans s5 s6))))

-- Macro from an `n ≡ 2 (mod 3)` canonical state to `n+2`.
theorem subB (j:ℕ) : ((3*j+2,0,0,0,0):Q) [fm]⊢⁺ (3*j+4,0,0,0,0) := by
  have s1 : ((3*j+2,0,0,0,0):Q) [fm]⊢* (0,3*j+2,0,3*j+2,0) := chainR3 (3*j+2)
  have s2 : ((0,3*j+2,0,3*j+2,0):Q) [fm]⊢* (0,6*j+4,3*j+2,0,0) := by
    have := chainR4gen (3*j+2) (3*j+2) 0
    rw [show (3*j+2)+(3*j+2)=6*j+4 from by ring, Nat.zero_add] at this
    exact this
  have s3 : ((0,6*j+4,3*j+2,0,0):Q) [fm]⊢* (0,1,j+1,0,2*j+1) := by
    have := chainRound (2*j+1) 1 (j+1) 0
    rw [show 1+3*(2*j+1)=6*j+4 from by ring, show (j+1)+(2*j+1)=3*j+2 from by ring,
      Nat.zero_add] at this
    exact this
  have s4 : ((0,1,j+1,0,2*j+1):Q) [fm]⊢ (1,0,j+1,0,2*j+2) := sR5 0 (j+1) (2*j+1)
  have s5 : ((1,0,j+1,0,2*j+2):Q) [fm]⊢* (3*j+4,0,0,0,0) := by
    have := chainDrain0 (j+1) 0
    rw [show (0:ℕ)+1+3*(j+1)=3*j+4 from by ring] at this
    exact this
  exact stepStar_stepPlus_stepPlus s1 (stepStar_stepPlus_stepPlus s2
    (stepStar_stepPlus_stepPlus s3
      (stepPlus_stepStar_stepPlus (step_stepPlus s4) s5)))

-- The double macro `C k ⊢⁺ C (k+1)` for `C k = (3k+1, 0, 0, 0, 0)`.
theorem macroStep (k:ℕ) : ((3*k+1,0,0,0,0):Q) [fm]⊢⁺ (3*(k+1)+1,0,0,0,0) :=
  stepPlus_trans (subA k) (subB k)

theorem nonhalt : ¬halts fm c₀ :=
  progress_nonhalt_simple (fm:=fm) (fun k:ℕ => ((3*k+1,0,0,0,0):Q)) 0
    (fun k => ⟨k+1, macroStep k⟩)

end Sz23_694_unofficial_128
