import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #464: [7/15, 1/154, 6/7, 1375/2, 27/11]

Vector representation:
```
 0 -1 -1  1  0
-1  0  0 -1 -1
 1  1  0 -1  0
-1  0  3  0  1
 0  3  0  0 -1
```

This Fractran program doesn't halt.

The reachable orbit visits canonical states `(0,0,c,0,e)` with `c` and `e` both odd
and `2*c ≥ 3*e+3`. Register `c` grows without bound while `e` performs a bounded odometer
walk. There are three canonical-to-canonical macros, dispatched on `e`:

* stay   (`e ≥ 5`): `(0,0,C+6,0,E+4) ⊢⁺ (0,0,C,0,E)`   (`c -= 6`, `e -= 4`, `2c-3e` fixed)
* reset3 (`e = 3`) : `(0,0,m+6,0,3) ⊢⁺ (0,0,3*m+2,0,m)`
* reset1 (`e = 1`) : `(0,0,n+3,0,1) ⊢⁺ (0,0,3*n+5,0,n+1)`

A `stay` run drives `e` down by 4 each time (`2*c-3*e` is invariant) until `e` reaches its
residue `1` or `3`, at which point a reset roughly triples `c` and reopens a fresh, larger
`e`. The predicate `2*c ≥ 3*e+3` with `c`, `e` odd is preserved by all three macros and
covers every reachable canonical state, so the machine steps forever.

Author: Claude
Tokens used: 151889
-/

namespace Sz23_694_unofficial_464

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a+1, b, c, d+1, e+1⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a+1, b+1, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+3, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b+3, c, d, e⟩
  | _ => none

/-- Opening `R5,R1,R1,R1`: dump `e` into `b`, then drain `b` into `d` (uses 3 of `c`). -/
theorem opening : ∀ C E, (⟨0, 0, C+3, 0, E+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, C, 3, E⟩ := by
  intro C E; step fm; step fm; step fm; step fm; finish

/-- Super-round `R3,R1,R2`: decrement `c`, `d`, `e` together by one. -/
theorem round : ∀ C D E, (⟨0, 0, C+1, D+1, E+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, C, D, E⟩ := by
  intro C D E; step fm; step fm; step fm; finish

/-- `R3,R1` pumping with `e = 0`: drain `c` into `a`, keeping `d` fixed. -/
theorem p1 : ∀ C a D, (⟨a, 0, C, D+1, 0⟩ : Q) [fm]⊢* ⟨a+C, 0, 0, D+1, 0⟩ := by
  intro C; induction C with
  | zero => intro a D; finish
  | succ C ih =>
    intro a D
    step fm; step fm
    apply stepStar_trans (ih (a+1) D)
    rw [show (a+1)+C = a+(C+1) from by ring]; finish

/-- `R3` chain with `c = e = 0`: drain `d` into `a` and `b`. -/
theorem d3 : ∀ D a B, (⟨a, B, 0, D, 0⟩ : Q) [fm]⊢* ⟨a+D, B+D, 0, 0, 0⟩ := by
  intro D; induction D with
  | zero => intro a B; finish
  | succ D ih =>
    intro a B
    step fm
    apply stepStar_trans (ih (a+1) (B+1))
    rw [show (a+1)+D = a+(D+1) from by ring, show (B+1)+D = B+(D+1) from by ring]; finish

/-- `R4` escalator: drain `a` into `c` (and `e += a`). -/
theorem r4chain : ∀ a c e, (⟨a, 0, c, 0, e⟩ : Q) [fm]⊢* ⟨0, 0, c+3*a, 0, e+a⟩ := by
  intro a; induction a with
  | zero => intro c e; finish
  | succ a ih =>
    intro c e
    step fm
    apply stepStar_trans (ih (c+3) (e+1))
    rw [show (c+3)+3*a = c+3*(a+1) from by ring, show (e+1)+a = e+(a+1) from by ring]; finish

/-- `b = 1` funnel: `R4,R1,R2` yields the escalator seed `(P,0,2,0,0)`. -/
theorem dance1 : ∀ P, (⟨P+2, 1, 0, 0, 0⟩ : Q) [fm]⊢* ⟨P, 0, 2, 0, 0⟩ := by
  intro P; step fm; step fm; step fm; finish

/-- `b = 3` funnel: 17 steps peel `b` down to `0`, yielding the escalator seed. -/
theorem dance3 : ∀ P, (⟨P+3, 3, 0, 0, 0⟩ : Q) [fm]⊢* ⟨P+1, 0, 2, 0, 0⟩ := by
  intro P
  step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm
  step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm
  finish

/-- Stay macro (`e ≥ 5`): `(0,0,C+6,0,E+4) ⊢⁺ (0,0,C,0,E)`. -/
theorem stay : ∀ C E, (⟨0, 0, C+6, 0, E+4⟩ : Q) [fm]⊢⁺ ⟨0, 0, C, 0, E⟩ := by
  intro C E
  apply stepPlus_stepStar_stepPlus (opening (C+3) (E+3))
  apply stepStar_trans (stepPlus_stepStar (round (C+2) 2 (E+2)))
  apply stepStar_trans (stepPlus_stepStar (round (C+1) 1 (E+1)))
  exact stepPlus_stepStar (round C 0 E)

/-- Reset macro (`e = 1`): `(0,0,n+3,0,1) ⊢⁺ (0,0,3*n+5,0,n+1)`. -/
theorem reset1 : ∀ n, (⟨0, 0, n+3, 0, 1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 3*n+5, 0, n+1⟩ := by
  intro n
  apply stepPlus_stepStar_stepPlus (opening n 0)
  apply stepStar_trans (p1 n 0 2)
  simp only [Nat.zero_add]
  apply stepStar_trans (d3 3 n 0)
  simp only [Nat.zero_add]
  apply stepStar_trans (dance3 n)
  apply stepStar_trans (r4chain (n+1) 2 0)
  rw [show 2+3*(n+1) = 3*n+5 from by ring]
  simp only [Nat.zero_add]; finish

/-- Reset macro (`e = 3`): `(0,0,m+6,0,3) ⊢⁺ (0,0,3*m+2,0,m)`. -/
theorem reset3 : ∀ m, (⟨0, 0, m+6, 0, 3⟩ : Q) [fm]⊢⁺ ⟨0, 0, 3*m+2, 0, m⟩ := by
  intro m
  apply stepPlus_stepStar_stepPlus (opening (m+3) 2)
  apply stepStar_trans (stepPlus_stepStar (round (m+2) 2 1))
  apply stepStar_trans (stepPlus_stepStar (round (m+1) 1 0))
  apply stepStar_trans (p1 (m+1) 0 0)
  simp only [Nat.zero_add]
  apply stepStar_trans (d3 1 (m+1) 0)
  simp only [Nat.zero_add]
  apply stepStar_trans (dance1 m)
  apply stepStar_trans (r4chain m 2 0)
  rw [show 2+3*m = 3*m+2 from by ring]
  simp only [Nat.zero_add]; finish

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨0, 0, 3, 0, 1⟩ : Q)) (by execute fm 1)
  apply progress_nonhalt (P := fun q ↦
    ∃ g f, q = (⟨0, 0, 2*g+1, 0, 2*f+1⟩ : Q) ∧ 2*g ≥ 3*f+2)
  · rintro q ⟨g, f, rfl, hb⟩
    rcases f with _ | _ | f
    · obtain ⟨k, rfl⟩ : ∃ k, g = k+1 := ⟨g-1, by omega⟩
      exact ⟨⟨0, 0, 3*(2*k)+5, 0, 2*k+1⟩,
        ⟨3*k+2, k, by simp only [Prod.mk.injEq, and_true, true_and]; ring, by omega⟩,
        reset1 (2*k)⟩
    · obtain ⟨k, rfl⟩ : ∃ k, g = k+3 := ⟨g-3, by omega⟩
      exact ⟨⟨0, 0, 3*(2*k+1)+2, 0, 2*k+1⟩,
        ⟨3*k+2, k, by simp only [Prod.mk.injEq, and_true, true_and]; ring, by omega⟩,
        reset3 (2*k+1)⟩
    · obtain ⟨k, rfl⟩ : ∃ k, g = k+3 := ⟨g-3, by omega⟩
      exact ⟨⟨0, 0, 2*k+1, 0, 2*f+1⟩,
        ⟨k, f, rfl, by omega⟩, stay (2*k+1) (2*f+1)⟩
  · exact ⟨1, 0, rfl, by omega⟩

end Sz23_694_unofficial_464
