import BBfLean.FM
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# sz23_694_unofficial #144: [11/105, 9/22, 10/3, 343/2, 6/7]

Vector representation:
```
 0 -1 -1 -1  1
-1  2  0  0 -1
 1 -1  1  0  0
-1  0  0  3  0
 1  1  0 -1  0
```

This Fractran program doesn't halt.

The orbit visits canonical "peak" states of the form `(a, 0, c, 0, 0)`. From such a
peak the machine drains `a` into `d` (rule R4), performs a `4/3`-odometer grind on the
`(c, d)` pair (each super-round removes `(3, 4)` from `(c, d)` and adds `2` to `e`), and
then refills, landing on the next peak `(2*⌊c/3⌋+2, 0, ⌊4c/3⌋+1, 0, 0)`. This map is a
clean piecewise-affine recurrence dispatched on `c mod 3`; the invariant `c+1 ≤ 2*a`
(equivalently `2a-c ∈ {1,2,3}`) is preserved, so every peak has enough `a` to complete
the macro and the machine runs forever.

Author: Claude (Opus 4.8)
Tokens used: 157453
-/

namespace Sz23_694_unofficial_144

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d+1, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a+1, b, c, d, e+1⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+1, b, c+1, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+3, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a+1, b+1, c, d, e⟩
  | _ => none

/-- Phase A: drain `a` into `d` via repeated R4. -/
theorem phaseA : ∀ a c d, (⟨a,0,c,d,0⟩:Q) [fm]⊢* ⟨0,0,c,d+3*a,0⟩ := by
  intro a
  induction' a with a ih <;> intro c d
  · finish
  · rw [show d+3*(a+1) = (d+3)+3*a from by ring]
    step fm
    exact ih c (d+3)

/-- U-drain: each super-round removes `(3,4)` from `(c,d)` and adds `2` to `e`. -/
theorem udrain : ∀ k c d e, (⟨0,0,c+3*k,d+4*k,e⟩:Q) [fm]⊢* ⟨0,0,c,d,e+2*k⟩ := by
  intro k
  induction' k with k ih <;> intro c d e
  · finish
  · rw [show c+3*(k+1) = (c+3*k)+3 from by ring, show d+4*(k+1) = (d+4*k)+4 from by ring]
    step fm
    step fm
    step fm
    step fm
    step fm
    rw [show e+2*(k+1) = (e+2)+2*k from by ring]
    exact ih c d (e+2)

/-- Tail block for `c ≡ 2`: `(0,1,0,d,e+1) →* (0,1,0,0,e+1)`. -/
theorem block2 : ∀ D E, (⟨0,1,0,D,E+1⟩:Q) [fm]⊢* ⟨0,1,0,0,E+1⟩ := by
  intro D
  induction' D with D ih <;> intro E
  · finish
  · step fm
    step fm
    step fm
    exact ih E

/-- Tail for `c ≡ 2`. -/
theorem tail2 : ∀ D E, (⟨0,0,2,D+3,E⟩:Q) [fm]⊢* ⟨0,1,0,0,E+1⟩ := by
  intro D E
  step fm
  step fm
  step fm
  step fm
  exact block2 D E

/-- Tail block for `c ≡ 1`: `(0,2,0,d,e) →* (0,2,0,0,e)`. -/
theorem block1 : ∀ D E, (⟨0,2,0,D,E⟩:Q) [fm]⊢* ⟨0,2,0,0,E⟩ := by
  intro D
  induction' D with D ih <;> intro E
  · finish
  · step fm
    step fm
    step fm
    exact ih E

/-- Tail for `c ≡ 1`. -/
theorem tail1 : ∀ D E, (⟨0,0,1,D+2,E⟩:Q) [fm]⊢* ⟨0,2,0,0,E⟩ := by
  intro D E
  step fm
  step fm
  step fm
  exact block1 D E

/-- Tail block for `c ≡ 0`: `(0,3,0,d,e) →* (0,3,0,0,e)`. -/
theorem block0 : ∀ D E, (⟨0,3,0,D,E⟩:Q) [fm]⊢* ⟨0,3,0,0,E⟩ := by
  intro D
  induction' D with D ih <;> intro E
  · finish
  · step fm
    step fm
    step fm
    exact ih E

/-- Tail for `c ≡ 0`. -/
theorem tail0 : ∀ D E, (⟨0,0,0,D+1,E+1⟩:Q) [fm]⊢* ⟨0,3,0,0,E⟩ := by
  intro D E
  step fm
  step fm
  exact block0 D E

/-- Refill: convert `e` into `(b,c)` via repeated `R3,R2`. -/
theorem refill : ∀ E B C, (⟨0,B+1,C,0,E⟩:Q) [fm]⊢* ⟨0,B+1+E,C+E,0,0⟩ := by
  intro E
  induction' E with E ih <;> intro B C
  · finish
  · step fm
    step fm
    rw [show B+1+(E+1) = (B+1)+1+E from by ring, show C+(E+1) = (C+1)+E from by ring]
    exact ih (B+1) (C+1)

/-- Final refill: dump `b` into `(a,c)` via repeated R3, reaching the next peak. -/
theorem r3drain : ∀ B a C, (⟨a,B,C,0,0⟩:Q) [fm]⊢* ⟨a+B,0,C+B,0,0⟩ := by
  intro B
  induction' B with B ih <;> intro a C
  · finish
  · step fm
    rw [show a+(B+1) = (a+1)+B from by ring, show C+(B+1) = (C+1)+B from by ring]
    exact ih (a+1) (C+1)

/-- Macro for `c = 3*m+2`. -/
theorem macro2 : ∀ m a, 4*m+3 ≤ 3*a → (⟨a,0,3*m+2,0,0⟩:Q) [fm]⊢⁺ ⟨2*m+2,0,4*m+3,0,0⟩ := by
  intro m a ha
  obtain ⟨D1, hD1⟩ : ∃ D1, 3*a = 4*m + (D1+3) := ⟨3*a-(4*m+3), by omega⟩
  have hstar : (⟨a,0,3*m+2,0,0⟩:Q) [fm]⊢* ⟨2*m+2,0,4*m+3,0,0⟩ := by
    refine stepStar_trans (phaseA a (3*m+2) 0) ?_
    rw [show (3*m+2) = 2+3*m from by ring, show (0+3*a) = (D1+3)+4*m from by omega]
    refine stepStar_trans (udrain m 2 (D1+3) 0) ?_
    rw [show (0+2*m) = 2*m from by ring]
    refine stepStar_trans (tail2 D1 (2*m)) ?_
    refine stepStar_trans (refill (2*m+1) 0 0) ?_
    rw [show (0+1+(2*m+1)) = 2*m+2 from by ring, show (0+(2*m+1)) = 2*m+1 from by ring]
    have h := r3drain (2*m+2) 0 (2*m+1)
    rw [show (0+(2*m+2)) = 2*m+2 from by ring, show ((2*m+1)+(2*m+2)) = 4*m+3 from by ring] at h
    exact h
  exact stepStar_stepPlus hstar (by simp only [ne_eq, Prod.mk.injEq]; omega)

/-- Macro for `c = 3*m+1`. -/
theorem macro1 : ∀ m a, 4*m+2 ≤ 3*a → (⟨a,0,3*m+1,0,0⟩:Q) [fm]⊢⁺ ⟨2*m+2,0,4*m+2,0,0⟩ := by
  intro m a ha
  obtain ⟨D1, hD1⟩ : ∃ D1, 3*a = 4*m + (D1+2) := ⟨3*a-(4*m+2), by omega⟩
  have hstar : (⟨a,0,3*m+1,0,0⟩:Q) [fm]⊢* ⟨2*m+2,0,4*m+2,0,0⟩ := by
    refine stepStar_trans (phaseA a (3*m+1) 0) ?_
    rw [show (3*m+1) = 1+3*m from by ring, show (0+3*a) = (D1+2)+4*m from by omega]
    refine stepStar_trans (udrain m 1 (D1+2) 0) ?_
    rw [show (0+2*m) = 2*m from by ring]
    refine stepStar_trans (tail1 D1 (2*m)) ?_
    refine stepStar_trans (refill (2*m) 1 0) ?_
    rw [show (1+1+2*m) = 2*m+2 from by ring, show (0+2*m) = 2*m from by ring]
    have h := r3drain (2*m+2) 0 (2*m)
    rw [show (0+(2*m+2)) = 2*m+2 from by ring, show (2*m+(2*m+2)) = 4*m+2 from by ring] at h
    exact h
  exact stepStar_stepPlus hstar (by simp only [ne_eq, Prod.mk.injEq]; omega)

/-- Macro for `c = 3*m`. -/
theorem macro0 : ∀ m a, 1 ≤ m → 4*m+1 ≤ 3*a →
    (⟨a,0,3*m,0,0⟩:Q) [fm]⊢⁺ ⟨2*m+2,0,4*m+1,0,0⟩ := by
  intro m a hm ha
  obtain ⟨m', rfl⟩ : ∃ m', m = m'+1 := ⟨m-1, by omega⟩
  obtain ⟨D1, hD1⟩ : ∃ D1, 3*a = 4*(m'+1) + (D1+1) := ⟨3*a-(4*(m'+1)+1), by omega⟩
  have hstar : (⟨a,0,3*(m'+1),0,0⟩:Q) [fm]⊢* ⟨2*(m'+1)+2,0,4*(m'+1)+1,0,0⟩ := by
    refine stepStar_trans (phaseA a (3*(m'+1)) 0) ?_
    rw [show (3*(m'+1)) = 0+3*(m'+1) from by ring, show (0+3*a) = (D1+1)+4*(m'+1) from by omega]
    refine stepStar_trans (udrain (m'+1) 0 (D1+1) 0) ?_
    rw [show (0+2*(m'+1)) = (2*m'+1)+1 from by ring]
    refine stepStar_trans (tail0 D1 (2*m'+1)) ?_
    refine stepStar_trans (refill (2*m'+1) 2 0) ?_
    rw [show (2+1+(2*m'+1)) = 2*m'+4 from by ring, show (0+(2*m'+1)) = 2*m'+1 from by ring]
    have h := r3drain (2*m'+4) 0 (2*m'+1)
    rw [show (0+(2*m'+4)) = 2*(m'+1)+2 from by ring,
        show ((2*m'+1)+(2*m'+4)) = 4*(m'+1)+1 from by ring] at h
    exact h
  exact stepStar_stepPlus hstar (by simp only [ne_eq, Prod.mk.injEq]; omega)

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨2,0,2,0,0⟩) (by execute fm 28)
  refine progress_nonhalt (fun q ↦ ∃ a c, q = ⟨a,0,c,0,0⟩ ∧ 2 ≤ c ∧ c+1 ≤ 2*a)
    ?_ ⟨2, 2, rfl, by omega, by omega⟩
  rintro q ⟨a, c, rfl, hc2, hca⟩
  obtain ⟨m, r, hr, rfl⟩ : ∃ m r, r < 3 ∧ c = 3*m+r :=
    ⟨c/3, c%3, Nat.mod_lt c (by omega), by omega⟩
  interval_cases r
  · exact ⟨⟨2*m+2,0,4*m+1,0,0⟩, ⟨2*m+2, 4*m+1, rfl, by omega, by omega⟩,
      macro0 m a (by omega) (by omega)⟩
  · exact ⟨⟨2*m+2,0,4*m+2,0,0⟩, ⟨2*m+2, 4*m+2, rfl, by omega, by omega⟩,
      macro1 m a (by omega)⟩
  · exact ⟨⟨2*m+2,0,4*m+3,0,0⟩, ⟨2*m+2, 4*m+3, rfl, by omega, by omega⟩,
      macro2 m a (by omega)⟩

end Sz23_694_unofficial_144
