import BBfLean.FM
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# sz23_694_unofficial #56: [1/270, 98/15, 3/7, 125/2, 7/5]

Vector representation:
```
-1 -3 -1  0
 1 -1 -1  2
 0  1  0 -1
-1  0  3  0
 0  0 -1  1
```

This Fractran program doesn't halt.

Author: Claude Opus 4.8
Tokens used: 151594
-/

namespace Sz23_694_unofficial_56

def Q := ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+3, c+1, d⟩ => some ⟨a, b, c, d⟩
  | ⟨a, b+1, c+1, d⟩ => some ⟨a+1, b, c, d+2⟩
  | ⟨a, b, c, d+1⟩ => some ⟨a, b+1, c, d⟩
  | ⟨a+1, b, c, d⟩ => some ⟨a, b, c+3, d⟩
  | ⟨a, b, c+1, d⟩ => some ⟨a, b, c, d+1⟩
  | _ => none

/-!
The orbit is an odometer on troughs `T(k) = (0, 0, 3k+2, 0)`.  Writing `k = 3j+r`
with `r < 3`, one macro-step sends `T(k)` to `T(5j+r+1)`.  Concretely the three
residue classes give `T(3j) ⊢⁺ T(5j+1)`, `T(3j+1) ⊢⁺ T(5j+2)` and
`T(3j+2) ⊢⁺ T(5j+3)`.  Since `k` grows without bound, the machine never halts.
-/

/-- Phase-1 rounds: each `R3,R2` pair moves one unit of `c` into `a`, growing `d`. -/
theorem round_chain : ∀ n a d, (⟨a, 0, n, d+1⟩ : Q) [fm]⊢* ⟨a+n, 0, 0, d+n+1⟩ := by
  intro n; induction n with
  | zero => intro a d; exists 0
  | succ n ih =>
    intro a d
    step fm; step fm
    apply stepStar_trans (ih (a+1) (d+1))
    ring_nf; finish

/-- Phase 1: from a trough, `R5` then the rounds reach `(n, 0, 0, n+1)`. -/
theorem phase1 (n : ℕ) : (⟨0, 0, n+1, 0⟩ : Q) [fm]⊢⁺ ⟨n, 0, 0, n+1⟩ := by
  step fm
  have h := round_chain n 0 0
  rw [Nat.zero_add, Nat.zero_add] at h
  exact h

/-- Phase 2: `R3` carries all of `d` back into `b`. -/
theorem phase2 : ∀ e a b, (⟨a, b, 0, e⟩ : Q) [fm]⊢* ⟨a, b+e, 0, 0⟩ := by
  intro e; induction e with
  | zero => intro a b; exists 0
  | succ e ih =>
    intro a b
    step fm
    apply stepStar_trans (ih a (b+1))
    ring_nf; finish

/-- Fast drain: each `R4,R1,R1,R1` block removes `4` from `a` and `9` from `b`. -/
theorem fastdrain : ∀ j a b, (⟨a+4*j, b+9*j, 0, 0⟩ : Q) [fm]⊢* ⟨a, b, 0, 0⟩ := by
  intro j; induction j with
  | zero => intro a b; exists 0
  | succ j ih =>
    intro a b
    rw [show a+4*(j+1) = (a+4*j)+4 from by ring,
        show b+9*(j+1) = (b+9*j)+9 from by ring]
    step fm; step fm; step fm; step fm
    exact ih a b

/-- Remainder transition for `b = 2`. -/
theorem tail2 (a : ℕ) : (⟨a+1, 2, 0, 0⟩ : Q) [fm]⊢* ⟨a+3, 5, 0, 0⟩ := by execute fm 10

/-- Remainder transition for `b = 5`. -/
theorem tail5 (a : ℕ) : (⟨a+2, 5, 0, 0⟩ : Q) [fm]⊢* ⟨a+2, 4, 0, 0⟩ := by execute fm 8

/-- Remainder transition for `b = 4`. -/
theorem tail4 (a : ℕ) : (⟨a+2, 4, 0, 0⟩ : Q) [fm]⊢* ⟨a+2, 3, 0, 0⟩ := by execute fm 8

/-- Remainder transition for `b = 3`: reach the peak. -/
theorem tail3 (a : ℕ) : (⟨a+2, 3, 0, 0⟩ : Q) [fm]⊢* ⟨a, 0, 2, 0⟩ := by execute fm 2

/-- Remainder transition for `b = 8`. -/
theorem tail8 (a : ℕ) : (⟨a+3, 8, 0, 0⟩ : Q) [fm]⊢* ⟨a+1, 3, 0, 0⟩ := by execute fm 6

/-- Peak descent: `R4` empties `a` into `c`, forming the next trough. -/
theorem descend : ∀ a c, (⟨a, 0, c, 0⟩ : Q) [fm]⊢* ⟨0, 0, c+3*a, 0⟩ := by
  intro a; induction a with
  | zero => intro c; exists 0
  | succ a ih =>
    intro c
    step fm
    apply stepStar_trans (ih (c+3))
    ring_nf; finish

/-- Shared opening: phases 1 and 2 turn trough `(0,0,3k+2,0)` into `(3k+1, 3k+2, 0, 0)`. -/
theorem opening (m : ℕ) : (⟨0, 0, m+2, 0⟩ : Q) [fm]⊢⁺ ⟨m+1, m+2, 0, 0⟩ := by
  have h1 := phase1 (m+1)
  have h2 := phase2 (m+2) (m+1) 0
  rw [Nat.zero_add] at h2
  exact stepPlus_stepStar_stepPlus h1 h2

/-- Macro for `k = 3j` : `T(3j) ⊢⁺ T(5j+1)`. -/
theorem macro0 (j : ℕ) : (⟨0, 0, 9*j+2, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 15*j+5, 0⟩ := by
  have hop := opening (9*j)
  have h2 := fastdrain j (5*j+1) 2
  have h3 := tail2 (5*j)
  have h4 := tail5 (5*j+1)
  have h5 := tail4 (5*j+1)
  have h6 := tail3 (5*j+1)
  have h7 := descend (5*j+1) 2
  rw [show 9*j+2 = 9*j+2 from rfl] at hop
  rw [show (5*j+1)+4*j = 9*j+1 from by ring, show 2+9*j = 9*j+2 from by ring] at h2
  rw [show (5*j+1)+2 = 5*j+3 from by ring] at h4 h5 h6
  rw [show 2+3*(5*j+1) = 15*j+5 from by ring] at h7
  have tail : (⟨5*j+1, 2, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, 15*j+5, 0⟩ :=
    stepStar_trans h3 (stepStar_trans h4 (stepStar_trans h5 (stepStar_trans h6 h7)))
  have body : (⟨9*j+1, 9*j+2, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, 15*j+5, 0⟩ :=
    stepStar_trans h2 tail
  exact stepPlus_stepStar_stepPlus hop body

/-- Macro for `k = 3j+1` : `T(3j+1) ⊢⁺ T(5j+2)`. -/
theorem macro1 (j : ℕ) : (⟨0, 0, 9*j+5, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 15*j+8, 0⟩ := by
  have hop := opening (9*j+3)
  have h2 := fastdrain j (5*j+4) 5
  have h4 := tail5 (5*j+2)
  have h5 := tail4 (5*j+2)
  have h6 := tail3 (5*j+2)
  have h7 := descend (5*j+2) 2
  rw [show 9*j+3+2 = 9*j+5 from by ring, show 9*j+3+1 = 9*j+4 from by ring] at hop
  rw [show (5*j+4)+4*j = 9*j+4 from by ring, show 5+9*j = 9*j+5 from by ring] at h2
  rw [show (5*j+2)+2 = 5*j+4 from by ring] at h4 h5 h6
  rw [show 2+3*(5*j+2) = 15*j+8 from by ring] at h7
  have tail : (⟨5*j+4, 5, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, 15*j+8, 0⟩ :=
    stepStar_trans h4 (stepStar_trans h5 (stepStar_trans h6 h7))
  have body : (⟨9*j+4, 9*j+5, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, 15*j+8, 0⟩ :=
    stepStar_trans h2 tail
  exact stepPlus_stepStar_stepPlus hop body

/-- Macro for `k = 3j+2` : `T(3j+2) ⊢⁺ T(5j+3)`. -/
theorem macro2 (j : ℕ) : (⟨0, 0, 9*j+8, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 15*j+11, 0⟩ := by
  have hop := opening (9*j+6)
  have h2 := fastdrain j (5*j+7) 8
  have h6 := tail8 (5*j+4)
  have h7 := tail3 (5*j+3)
  have h8 := descend (5*j+3) 2
  rw [show 9*j+6+2 = 9*j+8 from by ring, show 9*j+6+1 = 9*j+7 from by ring] at hop
  rw [show (5*j+7)+4*j = 9*j+7 from by ring, show 8+9*j = 9*j+8 from by ring] at h2
  rw [show (5*j+4)+3 = 5*j+7 from by ring, show (5*j+4)+1 = 5*j+5 from by ring] at h6
  rw [show (5*j+3)+2 = 5*j+5 from by ring] at h7
  rw [show 2+3*(5*j+3) = 15*j+11 from by ring] at h8
  have tail : (⟨5*j+7, 8, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, 15*j+11, 0⟩ :=
    stepStar_trans h6 (stepStar_trans h7 h8)
  have body : (⟨9*j+7, 9*j+8, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, 15*j+11, 0⟩ :=
    stepStar_trans h2 tail
  exact stepPlus_stepStar_stepPlus hop body

theorem nonhalt : ¬halts fm c₀ := by
  have key : ¬halts fm (⟨0, 0, 2, 0⟩ : Q) := by
    apply progress_nonhalt_simple (fm := fm) (A := ℕ)
      (fun k ↦ ⟨0, 0, 3*k+2, 0⟩) 0
    intro k
    obtain ⟨j, r, hr, hk⟩ : ∃ j r, r < 3 ∧ k = 3*j + r := ⟨k/3, k%3, by omega, by omega⟩
    rw [hk]
    interval_cases r
    · exact ⟨5*j+1, by
        rw [show 3*(3*j+0)+2 = 9*j+2 from by ring, show 3*(5*j+1)+2 = 15*j+5 from by ring]
        exact macro0 j⟩
    · exact ⟨5*j+2, by
        rw [show 3*(3*j+1)+2 = 9*j+5 from by ring, show 3*(5*j+2)+2 = 15*j+8 from by ring]
        exact macro1 j⟩
    · exact ⟨5*j+3, by
        rw [show 3*(3*j+2)+2 = 9*j+8 from by ring, show 3*(5*j+3)+2 = 15*j+11 from by ring]
        exact macro2 j⟩
  exact stepStar_not_halts_not_halts (c₂ := ⟨0, 0, 2, 0⟩) (by execute fm 11) key
