import BBfLean.FM
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# sz23_694_unofficial #70: [1/45, 196/15, 3/7, 125/2, 49/5]

Vector representation:
```
 0 -2 -1  0
 2 -1 -1  2
 0  1  0 -1
-1  0  3  0
 0  0 -1  2
```

This Fractran program doesn't halt.

The orbit repeatedly visits canonical states `⟨0, 0, C, 0⟩`. Each such state maps
to a next one via the rule `C ↦ C'` which is affine in `C` but depends on `C mod 6`;
concretely `C'` is roughly `5.5 * C`, so the values grow. Tracking the exact recurrence
shows that after finitely many steps the orbit reaches a canonical state with `C ≡ 2 (mod 6)`.
From such a state the "b-drain" phase does not return to canonical form: instead register
`b` gets stuck at the value `3` while register `a` grows forever, i.e. the machine enters the
self-loop `⟨a+1, 3, 0, 0⟩ ⊢⁺ ⟨a+4, 3, 0, 0⟩`. Either way the machine never halts, which we
prove with a single closed family covering both the canonical states and this terminal loop.

Author: Claude Opus 4.8
Tokens used: 154841
-/

namespace Sz23_694_unofficial_70

def Q := ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+2, c+1, d⟩ => some ⟨a, b, c, d⟩
  | ⟨a, b+1, c+1, d⟩ => some ⟨a+2, b, c, d+2⟩
  | ⟨a, b, c, d+1⟩ => some ⟨a, b+1, c, d⟩
  | ⟨a+1, b, c, d⟩ => some ⟨a, b, c+3, d⟩
  | ⟨a, b, c+1, d⟩ => some ⟨a, b, c, d+2⟩
  | _ => none

/-- Ascent chain: repeatedly `R3,R2` turns `c` into `a` (doubled) while shuffling `d`. -/
theorem ascent : ∀ n a d, (⟨a, 0, n, d+1⟩ : Q) [fm]⊢* ⟨a+2*n, 0, 0, d+1+n⟩ := by
  intro n; induction n with
  | zero => intro a d; rw [show a+2*0 = a from by ring, show d+1+0 = d+1 from by ring]; finish
  | succ n ih =>
    intro a d
    step fm; step fm
    apply stepStar_trans (ih (a+2) (d+1))
    rw [show a+2*(n+1) = (a+2)+2*n from by ring, show d+1+(n+1) = (d+1)+1+n from by ring]
    finish

/-- Transfer chain: rule `R3` moves all of `d` into `b`. -/
theorem transfer : ∀ k a b, (⟨a, b, 0, k⟩ : Q) [fm]⊢* ⟨a, b+k, 0, 0⟩ := by
  intro k; induction k with
  | zero => intro a b; rw [show b+0 = b from by ring]; finish
  | succ k ih =>
    intro a b
    step fm
    apply stepStar_trans (ih a (b+1))
    rw [show b+(k+1) = (b+1)+k from by ring]
    finish

/-- Drain chain: rule `R4` moves all of `a` into `c` (tripled). -/
theorem r4drain : ∀ a c, (⟨a, 0, c, 0⟩ : Q) [fm]⊢* ⟨0, 0, c+3*a, 0⟩ := by
  intro a; induction a with
  | zero => intro c; rw [show c+3*0 = c from by ring]; finish
  | succ a ih =>
    intro c
    step fm
    apply stepStar_trans (ih (c+3))
    rw [show c+3*(a+1) = (c+3)+3*a from by ring]
    finish

/-- Reduction chunk: `R4,R1,R1,R1` reduces `b` by 6 and `a` by 1. -/
theorem chunk_chain : ∀ k a b, (⟨a+k, b+6*k, 0, 0⟩ : Q) [fm]⊢* ⟨a, b, 0, 0⟩ := by
  intro k; induction k with
  | zero => intro a b; rw [show a+0 = a from by ring, show b+6*0 = b from by ring]; finish
  | succ k ih =>
    intro a b
    rw [show a+(k+1) = (a+k)+1 from by ring, show b+6*(k+1) = (b+6*k)+6 from by ring]
    step fm; step fm; step fm; step fm
    exact ih a b

/-- Phases A and B: `R5`, ascent, then transfer `d` into `b`. -/
theorem preC (m : ℕ) : (⟨0, 0, m+1, 0⟩ : Q) [fm]⊢⁺ ⟨2*m, m+2, 0, 0⟩ := by
  step fm
  have hasc := ascent m 0 1
  rw [show (0:ℕ)+2*m = 2*m from by ring, show 1+1+m = m+2 from by ring] at hasc
  have htr := transfer (m+2) (2*m) 0
  rw [show (0:ℕ)+(m+2) = m+2 from by ring] at htr
  exact stepStar_trans hasc htr

/-- Base case residue 0: drain the remaining `a`. -/
theorem base_r0 (a : ℕ) : (⟨a, 0, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, 3*a, 0⟩ := by
  have h := r4drain a 0
  rw [show (0:ℕ)+3*a = 3*a from by ring] at h
  exact h

/-- Base case residue 2. -/
theorem base_r2 (a : ℕ) : (⟨a+1, 2, 0, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 2+3*a, 0⟩ := by
  step fm; step fm
  exact r4drain a 2

/-- Base case residue 4. -/
theorem base_r4 (a : ℕ) : (⟨a+1, 4, 0, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 1+3*a, 0⟩ := by
  step fm; step fm; step fm
  exact r4drain a 1

/-- Base case residue 5: reduces to residue 2 with a larger `a`. -/
theorem base_r5 (a : ℕ) : (⟨a+1, 5, 0, 0⟩ : Q) [fm]⊢⁺ ⟨a+2, 2, 0, 0⟩ := by
  step fm; step fm; step fm; step fm; step fm; step fm; finish

/-- Base case residue 1: reduces to residue 4 with a larger `a`. -/
theorem base_r1 (a : ℕ) : (⟨a+1, 1, 0, 0⟩ : Q) [fm]⊢⁺ ⟨a+6, 4, 0, 0⟩ := by
  step fm; step fm; step fm; step fm; step fm
  step fm; step fm; step fm; step fm; step fm; finish

/-- Terminal self-loop: once `b` is stuck at 3, `a` grows by 3 forever. -/
theorem loop_step (a : ℕ) : (⟨a+1, 3, 0, 0⟩ : Q) [fm]⊢⁺ ⟨a+4, 3, 0, 0⟩ := by
  step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm; finish

/-- Canonical step from `C ≡ 0 (mod 6)`. -/
theorem trans0 (s : ℕ) : (⟨0, 0, 6*s+6, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 33*s+40, 0⟩ := by
  have h1 := preC (6*s+5)
  rw [show 2*(6*s+5) = 12*s+10 from by ring, show (6*s+5)+2 = 6*s+7 from by ring,
      show (6*s+5)+1 = 6*s+6 from by ring] at h1
  have h2 := chunk_chain (s+1) (11*s+9) 1
  rw [show (11*s+9)+(s+1) = 12*s+10 from by ring, show 1+6*(s+1) = 6*s+7 from by ring] at h2
  have h3 := base_r1 (11*s+8)
  rw [show (11*s+8)+1 = 11*s+9 from by ring, show (11*s+8)+6 = 11*s+14 from by ring] at h3
  have h4 := base_r4 (11*s+13)
  rw [show (11*s+13)+1 = 11*s+14 from by ring, show 1+3*(11*s+13) = 33*s+40 from by ring] at h4
  exact stepPlus_trans (stepPlus_stepStar_stepPlus h1 h2) (stepPlus_trans h3 h4)

/-- Canonical step from `C ≡ 1 (mod 6)`. -/
theorem trans1 (s : ℕ) : (⟨0, 0, 6*s+7, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 33*s+32, 0⟩ := by
  have h1 := preC (6*s+6)
  rw [show 2*(6*s+6) = 12*s+12 from by ring, show (6*s+6)+2 = 6*s+8 from by ring,
      show (6*s+6)+1 = 6*s+7 from by ring] at h1
  have h2 := chunk_chain (s+1) (11*s+11) 2
  rw [show (11*s+11)+(s+1) = 12*s+12 from by ring, show 2+6*(s+1) = 6*s+8 from by ring] at h2
  have h3 := base_r2 (11*s+10)
  rw [show (11*s+10)+1 = 11*s+11 from by ring, show 2+3*(11*s+10) = 33*s+32 from by ring] at h3
  exact stepPlus_trans (stepPlus_stepStar_stepPlus h1 h2) h3

/-- Canonical step from `C ≡ 2 (mod 6)`: enters the terminal loop family. -/
theorem transLoop (s : ℕ) : (⟨0, 0, 6*s+8, 0⟩ : Q) [fm]⊢⁺ ⟨11*s+13, 3, 0, 0⟩ := by
  have h1 := preC (6*s+7)
  rw [show 2*(6*s+7) = 12*s+14 from by ring, show (6*s+7)+2 = 6*s+9 from by ring,
      show (6*s+7)+1 = 6*s+8 from by ring] at h1
  have h2 := chunk_chain (s+1) (11*s+13) 3
  rw [show (11*s+13)+(s+1) = 12*s+14 from by ring, show 3+6*(s+1) = 6*s+9 from by ring] at h2
  exact stepPlus_stepStar_stepPlus h1 h2

/-- Canonical step from `C ≡ 3 (mod 6)`. -/
theorem trans3 (t : ℕ) : (⟨0, 0, 6*t+3, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 33*t+10, 0⟩ := by
  have h1 := preC (6*t+2)
  rw [show 2*(6*t+2) = 12*t+4 from by ring, show (6*t+2)+2 = 6*t+4 from by ring,
      show (6*t+2)+1 = 6*t+3 from by ring] at h1
  have h2 := chunk_chain t (11*t+4) 4
  rw [show (11*t+4)+t = 12*t+4 from by ring, show 4+6*t = 6*t+4 from by ring] at h2
  have h3 := base_r4 (11*t+3)
  rw [show (11*t+3)+1 = 11*t+4 from by ring, show 1+3*(11*t+3) = 33*t+10 from by ring] at h3
  exact stepPlus_trans (stepPlus_stepStar_stepPlus h1 h2) h3

/-- Canonical step from `C ≡ 4 (mod 6)`. -/
theorem trans4 (t : ℕ) : (⟨0, 0, 6*t+4, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 33*t+20, 0⟩ := by
  have h1 := preC (6*t+3)
  rw [show 2*(6*t+3) = 12*t+6 from by ring, show (6*t+3)+2 = 6*t+5 from by ring,
      show (6*t+3)+1 = 6*t+4 from by ring] at h1
  have h2 := chunk_chain t (11*t+6) 5
  rw [show (11*t+6)+t = 12*t+6 from by ring, show 5+6*t = 6*t+5 from by ring] at h2
  have h3 := base_r5 (11*t+5)
  rw [show (11*t+5)+1 = 11*t+6 from by ring, show (11*t+5)+2 = 11*t+7 from by ring] at h3
  have h4 := base_r2 (11*t+6)
  rw [show (11*t+6)+1 = 11*t+7 from by ring, show 2+3*(11*t+6) = 33*t+20 from by ring] at h4
  exact stepPlus_trans (stepPlus_stepStar_stepPlus h1 h2) (stepPlus_trans h3 h4)

/-- Canonical step from `C ≡ 5 (mod 6)`. -/
theorem trans5 (t : ℕ) : (⟨0, 0, 6*t+5, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 33*t+21, 0⟩ := by
  have h1 := preC (6*t+4)
  rw [show 2*(6*t+4) = 12*t+8 from by ring, show (6*t+4)+2 = 6*t+6 from by ring,
      show (6*t+4)+1 = 6*t+5 from by ring] at h1
  have h2 := chunk_chain (t+1) (11*t+7) 0
  rw [show (11*t+7)+(t+1) = 12*t+8 from by ring, show 0+6*(t+1) = 6*t+6 from by ring] at h2
  have h3 := base_r0 (11*t+7)
  rw [show 3*(11*t+7) = 33*t+21 from by ring] at h3
  exact stepPlus_stepStar_stepPlus h1 (stepStar_trans h2 h3)

/-- The invariant family: canonical states `⟨0,0,C,0⟩` with `C ≥ 3`, together with the
terminal loop states `⟨a+1,3,0,0⟩`. -/
def P (q : Q) : Prop :=
  (∃ C, q = (⟨0, 0, C, 0⟩ : Q) ∧ 3 ≤ C) ∨ (∃ a, q = (⟨a+1, 3, 0, 0⟩ : Q))

theorem progress : ∀ q, P q → ∃ q', P q' ∧ q [fm]⊢⁺ q' := by
  rintro q (⟨C, rfl, hC⟩ | ⟨a, rfl⟩)
  · obtain ⟨t, r, hr, rfl⟩ : ∃ t r, r < 6 ∧ C = 6 * t + r :=
      ⟨C / 6, C % 6, Nat.mod_lt _ (by norm_num), by omega⟩
    interval_cases r
    · obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
      refine ⟨⟨0, 0, 33*s+40, 0⟩, Or.inl ⟨33*s+40, rfl, by omega⟩, ?_⟩
      rw [show 6*(s+1)+0 = 6*s+6 from by ring]
      exact trans0 s
    · obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
      refine ⟨⟨0, 0, 33*s+32, 0⟩, Or.inl ⟨33*s+32, rfl, by omega⟩, ?_⟩
      rw [show 6*(s+1)+1 = 6*s+7 from by ring]
      exact trans1 s
    · obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
      refine ⟨⟨11*s+13, 3, 0, 0⟩, Or.inr ⟨11*s+12, rfl⟩, ?_⟩
      rw [show 6*(s+1)+2 = 6*s+8 from by ring]
      exact transLoop s
    · exact ⟨⟨0, 0, 33*t+10, 0⟩, Or.inl ⟨33*t+10, rfl, by omega⟩, trans3 t⟩
    · exact ⟨⟨0, 0, 33*t+20, 0⟩, Or.inl ⟨33*t+20, rfl, by omega⟩, trans4 t⟩
    · exact ⟨⟨0, 0, 33*t+21, 0⟩, Or.inl ⟨33*t+21, rfl, by omega⟩, trans5 t⟩
  · exact ⟨⟨a+4, 3, 0, 0⟩, Or.inr ⟨a+3, rfl⟩, loop_step a⟩

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨0, 0, 3, 0⟩) (by execute fm 1)
  exact progress_nonhalt P progress (Or.inl ⟨3, rfl, by norm_num⟩)

end Sz23_694_unofficial_70
