import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #356: [5/12, 49/2, 4/385, 33/7, 10/3]

Vector representation:
```
-2 -1  1  0  0
-1  0  0  2  0
 2  0 -1 -1 -1
 0  1  0 -1  1
 1 -1  1  0  0
```

This Fractran program doesn't halt.

The orbit is recurrent on the single-register canonical family `C(k) = (0, 0, 0, 6k+2, 0)`.
This machine is the priority-flipped sibling of #355: swapping the 2nd/3rd fractions makes
the register-transfer rule `R3` (`a ↦ d+2`) outrank the up-diagonal rule `R2`, so `a` is
never allowed to reassemble — instead the size lives in `d`. From `(0,0,0,D,0)` the machine
pumps `d` into `b` and `e` via `R4` (`⊢* (0,D,0,0,D)`), runs the six-step super-round
`R5,R3,R2,R1,R2,R1` that removes `(3,2)` from `(b,e)` while raising `c`, draining `b` to its
residue `D mod 3 ∈ {1,2}`, then a short residue tail, and finally a `(R3,R3,R2)`-round drain
that converts `(c,e)` back into `d` (net `+3` to `d` per unit, `+4` for the leftover `a=2`).
The induced map is the clean odometer `D ↦ D+2` when `D ≡ 2 (mod 6)` and `D ↦ D+4` when
`D ≡ 4 (mod 6)`; `D` stays even and never `≡ 0 (mod 6)`, so `C(k) ⊢⁺ C(k+1)` and `d` grows
without bound, hence the machine never halts.

Author: Claude
Tokens used: 78061
-/

namespace Sz23_694_unofficial_356

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+2, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+2, e⟩
  | ⟨a, b, c+1, d+1, e+1⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+1, c, d, e+1⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+1, b, c+1, d, e⟩
  | _ => none

/-- `R4` chain: pump `d` into `b` and `e`. -/
theorem r4chain : ∀ D b e, (⟨0, b, 0, D, e⟩ : Q) [fm]⊢* ⟨0, b + D, 0, 0, e + D⟩ := by
  intro D; induction D with
  | zero => intro b e; rw [show b + 0 = b from by ring, show e + 0 = e from by ring]; exists 0
  | succ D ih =>
    intro b e
    step fm
    apply stepStar_trans (ih (b + 1) (e + 1))
    rw [show (b + 1) + D = b + (D + 1) from by ring,
        show (e + 1) + D = e + (D + 1) from by ring]; finish

/-- Super-round chain (`R5,R3,R2,R1,R2,R1`): each round removes `3` from `b`, `2` from
`e`, and adds `1` to `c`. -/
theorem srchain : ∀ j b c e, (⟨0, b + 3 * j, c, 0, e + 2 * j⟩ : Q) [fm]⊢* ⟨0, b, c + j, 0, e⟩ := by
  intro j; induction j with
  | zero =>
    intro b c e
    rw [show b + 3 * 0 = b from by ring, show e + 2 * 0 = e from by ring,
        show c + 0 = c from by ring]; exists 0
  | succ j ih =>
    intro b c e
    rw [show b + 3 * (j + 1) = (b + 3 * j) + 3 from by ring,
        show e + 2 * (j + 1) = (e + 2 * j) + 2 from by ring,
        show c + (j + 1) = (c + 1) + j from by ring]
    rcases c with _ | c <;>
      (step fm; step fm; step fm; step fm; step fm; step fm)
    · exact ih b 1 e
    · exact ih b (c + 1 + 1) e

/-- Residue-`2` tail (`R5,R3,R2,R1,R2`). -/
theorem tail2 : ∀ C E, (⟨0, 2, C, 0, E + 2⟩ : Q) [fm]⊢* ⟨2, 0, C, 0, E⟩ := by
  intro C E
  rcases C with _ | C <;> (step fm; step fm; step fm; step fm; step fm; finish)

/-- Residue-`1` tail (`R5`). -/
theorem tail1 : ∀ C E, (⟨0, 1, C, 0, E⟩ : Q) [fm]⊢* ⟨1, 0, C + 1, 0, E⟩ := by
  intro C E
  rcases C with _ | C <;> (step fm; finish)

/-- Drain round chain (`R3,R3,R2`): each round removes `1` from `c` and `e` and adds `3`
to `d`, keeping `a = 2`. -/
theorem drainRound : ∀ k C D E, (⟨2, 0, C + k, D, E + k⟩ : Q) [fm]⊢* ⟨2, 0, C, D + 3 * k, E⟩ := by
  intro k; induction k with
  | zero =>
    intro C D E
    rw [show C + 0 = C from by ring, show E + 0 = E from by ring, show D + 3 * 0 = D from by ring]
    exists 0
  | succ k ih =>
    intro C D E
    rw [show C + (k + 1) = (C + k) + 1 from by ring,
        show E + (k + 1) = (E + k) + 1 from by ring,
        show D + 3 * (k + 1) = (D + 3) + 3 * k from by ring]
    step fm
    step fm
    rw [show D + 2 + 2 = (D + 3) + 1 from by ring]
    step fm
    exact ih C (D + 3) E

/-- Residue-`2` drain: `(2,0,m,0,m) ⊢* (0,0,0,3m+4,0)`. -/
theorem drainA : ∀ m, (⟨2, 0, m, 0, m⟩ : Q) [fm]⊢* ⟨0, 0, 0, 3 * m + 4, 0⟩ := by
  intro m
  have h := drainRound m 0 0 0
  rw [show (0 : ℕ) + m = m from by ring, show (0 : ℕ) + 3 * m = 3 * m from by ring] at h
  apply stepStar_trans h
  step fm
  step fm
  rw [show 3 * m + 2 + 2 = 3 * m + 4 from by ring]; finish

/-- Residue-`1` drain: `(1,0,m+1,0,m+1) ⊢* (0,0,0,3m+5,0)`. -/
theorem drainB : ∀ m, (⟨1, 0, m + 1, 0, m + 1⟩ : Q) [fm]⊢* ⟨0, 0, 0, 3 * m + 5, 0⟩ := by
  intro m
  step fm
  step fm
  have h := drainRound m 0 1 0
  rw [show (0 : ℕ) + m = m from by ring, show (1 : ℕ) + 3 * m = 3 * m + 1 from by ring] at h
  apply stepStar_trans h
  step fm
  step fm
  rw [show 3 * m + 1 + 2 + 2 = 3 * m + 5 from by ring]; finish

/-- Macro for `D ≡ 2 (mod 6)`: `C(k) = (0,0,0,6k+2,0) ⊢⁺ (0,0,0,6k+4,0)`. -/
theorem macroA (k : ℕ) : (⟨0, 0, 0, 6 * k + 2, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 6 * k + 4, 0⟩ := by
  have h1 : (⟨0, 0, 0, 6 * k + 2, 0⟩ : Q) [fm]⊢* ⟨0, 6 * k + 2, 0, 0, 6 * k + 2⟩ := by
    have h := r4chain (6 * k + 2) 0 0
    rwa [show (0 : ℕ) + (6 * k + 2) = 6 * k + 2 from by ring] at h
  have h2 : (⟨0, 6 * k + 2, 0, 0, 6 * k + 2⟩ : Q) [fm]⊢* ⟨0, 2, 2 * k, 0, 2 * k + 2⟩ := by
    have h := srchain (2 * k) 2 0 (2 * k + 2)
    rwa [show 2 + 3 * (2 * k) = 6 * k + 2 from by ring,
         show (2 * k + 2) + 2 * (2 * k) = 6 * k + 2 from by ring,
         show (0 : ℕ) + 2 * k = 2 * k from by ring] at h
  have h3 : (⟨0, 2, 2 * k, 0, 2 * k + 2⟩ : Q) [fm]⊢* ⟨2, 0, 2 * k, 0, 2 * k⟩ := tail2 (2 * k) (2 * k)
  have h4 : (⟨2, 0, 2 * k, 0, 2 * k⟩ : Q) [fm]⊢* ⟨0, 0, 0, 6 * k + 4, 0⟩ := by
    have h := drainA (2 * k)
    rwa [show 3 * (2 * k) + 4 = 6 * k + 4 from by ring] at h
  exact stepStar_stepPlus
    (stepStar_trans h1 (stepStar_trans h2 (stepStar_trans h3 h4)))
    (by intro h; simp only [Prod.mk.injEq] at h; omega)

/-- Macro for `D ≡ 4 (mod 6)`: `(0,0,0,6k+4,0) ⊢⁺ C(k+1) = (0,0,0,6(k+1)+2,0)`. -/
theorem macroB (k : ℕ) : (⟨0, 0, 0, 6 * k + 4, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 6 * (k + 1) + 2, 0⟩ := by
  have h1 : (⟨0, 0, 0, 6 * k + 4, 0⟩ : Q) [fm]⊢* ⟨0, 6 * k + 4, 0, 0, 6 * k + 4⟩ := by
    have h := r4chain (6 * k + 4) 0 0
    rwa [show (0 : ℕ) + (6 * k + 4) = 6 * k + 4 from by ring] at h
  have h2 : (⟨0, 6 * k + 4, 0, 0, 6 * k + 4⟩ : Q) [fm]⊢* ⟨0, 1, 2 * k + 1, 0, 2 * k + 2⟩ := by
    have h := srchain (2 * k + 1) 1 0 (2 * k + 2)
    rwa [show 1 + 3 * (2 * k + 1) = 6 * k + 4 from by ring,
         show (2 * k + 2) + 2 * (2 * k + 1) = 6 * k + 4 from by ring,
         show (0 : ℕ) + (2 * k + 1) = 2 * k + 1 from by ring] at h
  have h3 : (⟨0, 1, 2 * k + 1, 0, 2 * k + 2⟩ : Q) [fm]⊢* ⟨1, 0, 2 * k + 2, 0, 2 * k + 2⟩ := by
    have h := tail1 (2 * k + 1) (2 * k + 2)
    rwa [show (2 * k + 1) + 1 = 2 * k + 2 from by ring] at h
  have h4 : (⟨1, 0, 2 * k + 2, 0, 2 * k + 2⟩ : Q) [fm]⊢* ⟨0, 0, 0, 6 * (k + 1) + 2, 0⟩ := by
    have h := drainB (2 * k + 1)
    rwa [show (2 * k + 1) + 1 = 2 * k + 2 from by ring,
         show 3 * (2 * k + 1) + 5 = 6 * (k + 1) + 2 from by ring] at h
  exact stepStar_stepPlus
    (stepStar_trans h1 (stepStar_trans h2 (stepStar_trans h3 h4)))
    (by intro h; simp only [Prod.mk.injEq] at h; omega)

/-- Full canonical macro `C(k) ⊢⁺ C(k+1)`. -/
theorem main (k : ℕ) : (⟨0, 0, 0, 6 * k + 2, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 6 * (k + 1) + 2, 0⟩ :=
  stepPlus_trans (macroA k) (macroB k)

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨0, 0, 0, 2, 0⟩ : Q)) (by execute fm 1)
  apply progress_nonhalt_simple (fm := fm) (A := ℕ) (fun k => (⟨0, 0, 0, 6 * k + 2, 0⟩ : Q)) 0
  intro k
  exact ⟨k + 1, main k⟩

end Sz23_694_unofficial_356
