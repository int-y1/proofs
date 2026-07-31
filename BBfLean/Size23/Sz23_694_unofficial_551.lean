import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #551: [77/15, 1/1078, 9/11, 2/3, 1375/2]

Vector representation:
```
 0 -1 -1  1  1
-1  0  0 -2 -1
 0  2  0  0 -1
 1 -1  0  0  0
-1  0  3  0  1
```

This Fractran program doesn't halt.

The reachable canonical states have the form `⟨D+r, 0, 0, D, 0⟩` with `D ≥ 3` and
carry `r ∈ {1, 2}`.  Each macro first drains `a`/`d` into `c` via `R5,R2` pairs
(each pair does `a-=2, d-=2, c+=3`), runs a short case-dependent prelude down to a
state `⟨0, 0, C, d₀, 1⟩`, then a uniform middle phase repeatedly converts `c` into
`d`/`e` (`c-=2, d+=2, e+=1`) before draining `e` into `b` and `b` into `a`.  The
middle sends `⟨0,0,C,d,e+1⟩` to `⟨C+2e+2, 0, 0, C+d, 0⟩`.  Writing the successor
`D'` in terms of `D = 2m (+1)`, the map is affine per parity: `D` even ↦ `3m+3`
(r=1) or `3m+1` (r=2), and `D` odd ↦ `3m+2` (r=1) or `3m` (r=2); the new carry is
`2` when `D` is even and `1` when `D` is odd.  Every successor is again `≥ 3`, so
the family is closed and `D` grows without bound.

Author: Claude
Tokens used: 122516
-/

namespace Sz23_694_unofficial_551

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a, b, c, d+1, e+1⟩
  | ⟨a+1, b, c, d+2, e+1⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+1, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+3, d, e+1⟩
  | _ => none

/-!
## Phase primitives
-/

/-- Drain `a`/`d` into `c` via `R5,R2` pairs: each pair moves `2` of `a` and `2` of
`d` into `3` of `c`. -/
theorem p1 : ∀ k a c d, (⟨a+2*k, 0, c, d+2*k, 0⟩ : Q) [fm]⊢* ⟨a, 0, c+3*k, d, 0⟩ := by
  intro k; induction' k with k ih <;> intro a c d
  · rw [show a+2*0 = a from by ring, show d+2*0 = d from by ring,
        show c+3*0 = c from by ring]; exists 0
  · rw [show a+2*(k+1) = (a+2*k+1)+1 from by ring,
        show d+2*(k+1) = (d+2*k)+2 from by ring,
        show c+3*(k+1) = (c+3)+3*k from by ring]
    step fm
    step fm
    exact ih a (c+3) d

/-- Drain `e` into `b` via repeated `R3`. -/
theorem drainE : ∀ e b d, (⟨0, b, 0, d, e⟩ : Q) [fm]⊢* ⟨0, b+2*e, 0, d, 0⟩ := by
  intro e; induction' e with e ih <;> intro b d
  · rw [show b+2*0 = b from by ring]; exists 0
  · step fm
    rw [show b+2*(e+1) = (b+2)+2*e from by ring]
    exact ih (b+2) d

/-- Drain `b` into `a` via repeated `R4`. -/
theorem drainB : ∀ b a d, (⟨a, b, 0, d, 0⟩ : Q) [fm]⊢* ⟨a+b, 0, 0, d, 0⟩ := by
  intro b; induction' b with b ih <;> intro a d
  · rw [show a+0 = a from by ring]; exists 0
  · step fm
    rw [show a+(b+1) = (a+1)+b from by ring]
    exact ih (a+1) d

/-- Uniform middle phase: convert `c` into `d`/`e`, then drain `e`/`b` into `a`. -/
theorem middle : ∀ C d e, (⟨0, 0, C, d, e+1⟩ : Q) [fm]⊢* ⟨C+2*e+2, 0, 0, C+d, 0⟩ := by
  intro C; induction' C using Nat.strongRecOn with C ih; intro d e
  rcases C with _ | _ | c
  · -- C = 0
    have hE := drainE (e+1) 0 d
    have hB := drainB (0+2*(e+1)) 0 d
    have h := stepStar_trans hE hB
    rw [show (0:ℕ)+2*e+2 = 0+(0+2*(e+1)) from by ring, show (0:ℕ)+d = d from by ring]
    exact h
  · -- C = 1
    step fm
    step fm
    have hE := drainE (e+1) 1 (d+1)
    have hB := drainB (1+2*(e+1)) 0 (d+1)
    have h := stepStar_trans hE hB
    rw [show (1:ℕ)+2*e+2 = 0+(1+2*(e+1)) from by ring, show (1:ℕ)+d = d+1 from by ring]
    exact h
  · -- C = c+2
    step fm
    step fm
    step fm
    have hIH := ih c (by omega) (d+2) (e+1)
    rw [show c+2*(e+1)+2 = (c+2)+2*e+2 from by ring, show c+(d+2) = (c+2)+d from by ring] at hIH
    rw [show e+1+1 = (e+1)+1 from by ring]
    exact hIH

/-!
## Macro transitions between canonical states
-/

/-- `D = 2m`, carry `1`: `D ↦ 3m+3` with new carry `2`. -/
theorem macroEvenR1 : ∀ m, (⟨2*m+1, 0, 0, 2*m, 0⟩ : Q) [fm]⊢⁺ ⟨3*m+5, 0, 0, 3*m+3, 0⟩ := by
  intro m
  have hp := p1 m 1 0 0
  rw [show (1:ℕ)+2*m = 2*m+1 from by ring, show (0:ℕ)+2*m = 2*m from by ring,
      show (0:ℕ)+3*m = 3*m from by ring] at hp
  refine stepStar_stepPlus_stepPlus hp ?_
  step fm
  have hM := middle (3*m+3) 0 0
  rw [show 3*m+3+2*0+2 = 3*m+5 from by ring, show 3*m+3+0 = 3*m+3 from by ring] at hM
  exact hM

/-- `D = 2m`, carry `2`: `D ↦ 3m+1` with new carry `2`. -/
theorem macroEvenR2 : ∀ m, (⟨2*m+2, 0, 0, 2*m, 0⟩ : Q) [fm]⊢⁺ ⟨3*m+3, 0, 0, 3*m+1, 0⟩ := by
  intro m
  have hp := p1 m 2 0 0
  rw [show (2:ℕ)+2*m = 2*m+2 from by ring, show (0:ℕ)+2*m = 2*m from by ring,
      show (0:ℕ)+3*m = 3*m from by ring] at hp
  refine stepStar_stepPlus_stepPlus hp ?_
  step fm
  step fm
  step fm
  step fm
  step fm
  have hM := middle (3*m+1) 0 0
  rw [show 3*m+1+2*0+2 = 3*m+3 from by ring, show 3*m+1+0 = 3*m+1 from by ring] at hM
  exact hM

/-- `D = 2m+1`, carry `1`: `D ↦ 3m+2` with new carry `1`. -/
theorem macroOddR1 : ∀ m, (⟨2*m+2, 0, 0, 2*m+1, 0⟩ : Q) [fm]⊢⁺ ⟨3*m+3, 0, 0, 3*m+2, 0⟩ := by
  intro m
  have hp := p1 m 2 0 1
  rw [show (2:ℕ)+2*m = 2*m+2 from by ring, show (1:ℕ)+2*m = 2*m+1 from by ring,
      show (0:ℕ)+3*m = 3*m from by ring] at hp
  refine stepStar_stepPlus_stepPlus hp ?_
  step fm
  step fm
  step fm
  step fm
  step fm
  have hM := middle (3*m+1) 1 0
  rw [show 3*m+1+2*0+2 = 3*m+3 from by ring, show 3*m+1+1 = 3*m+2 from by ring] at hM
  exact hM

/-- `D = 2(m+1)+1`, carry `2`: `D ↦ 3(m+1)` with new carry `1`. -/
theorem macroOddR2 : ∀ m, (⟨2*m+5, 0, 0, 2*m+3, 0⟩ : Q) [fm]⊢⁺ ⟨3*m+4, 0, 0, 3*m+3, 0⟩ := by
  intro m
  have hp := p1 (m+1) 3 0 1
  rw [show (3:ℕ)+2*(m+1) = 2*m+5 from by ring, show (1:ℕ)+2*(m+1) = 2*m+3 from by ring,
      show (0:ℕ)+3*(m+1) = 3*m+3 from by ring] at hp
  refine stepStar_stepPlus_stepPlus hp ?_
  step fm
  step fm
  step fm
  step fm
  step fm
  step fm
  step fm
  step fm
  step fm
  have hM := middle (3*m+2) 1 0
  rw [show 3*m+2+2*0+2 = 3*m+4 from by ring, show 3*m+2+1 = 3*m+3 from by ring] at hM
  exact hM

/-!
## Non-halting
-/

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨5, 0, 0, 3, 0⟩ : Q)) (by unfold c₀; execute fm 13)
  apply progress_nonhalt
    (fun q => ∃ D, 3 ≤ D ∧ (q = (⟨D+1, 0, 0, D, 0⟩ : Q) ∨ q = (⟨D+2, 0, 0, D, 0⟩ : Q)))
  · rintro q ⟨D, hD, hq⟩
    rcases Nat.even_or_odd D with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rcases hq with rfl | rfl
      · refine ⟨(⟨3*m+5, 0, 0, 3*m+3, 0⟩ : Q), ⟨3*m+3, by omega, Or.inr rfl⟩, ?_⟩
        rw [show m+m+1 = 2*m+1 from by ring, show m+m = 2*m from by ring]
        exact macroEvenR1 m
      · refine ⟨(⟨3*m+3, 0, 0, 3*m+1, 0⟩ : Q), ⟨3*m+1, by omega, Or.inr rfl⟩, ?_⟩
        rw [show m+m+2 = 2*m+2 from by ring, show m+m = 2*m from by ring]
        exact macroEvenR2 m
    · rcases hq with rfl | rfl
      · refine ⟨(⟨3*m+3, 0, 0, 3*m+2, 0⟩ : Q), ⟨3*m+2, by omega, Or.inl rfl⟩, ?_⟩
        rw [show 2*m+1+1 = 2*m+2 from by ring]
        exact macroOddR1 m
      · obtain ⟨m', rfl⟩ : ∃ m', m = m'+1 := ⟨m-1, by omega⟩
        refine ⟨(⟨3*m'+4, 0, 0, 3*m'+3, 0⟩ : Q), ⟨3*m'+3, by omega, Or.inl rfl⟩, ?_⟩
        rw [show 2*(m'+1)+1+2 = 2*m'+5 from by ring, show 2*(m'+1)+1 = 2*m'+3 from by ring]
        exact macroOddR2 m'
  · exact ⟨3, by omega, Or.inr rfl⟩

end Sz23_694_unofficial_551
