import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #355: [5/12, 4/385, 49/2, 33/7, 10/3]

Vector representation:
```
-2 -1  1  0  0
 2  0 -1 -1 -1
-1  0  0  2  0
 0  1  0 -1  1
 1 -1  1  0  0
```

This Fractran program doesn't halt.

The orbit is recurrent on the single-register canonical family `C(k) = (3k+1, 0, 0, 0, 0)`.
From a canonical state `(a,0,0,0,0)` the machine first empties `a` into `d` via `R3`
(`(a,0,0,0,0) ⊢* (0,0,0,2a,0)`), then pumps `d` into `b` and `e` via `R4`
(`⊢* (0,2a,0,0,2a)`), then runs a six-step super-round (`R5,R3,R2,R1,R2,R1`) that
removes `(3,2)` from `(b,e)` while raising `c`, draining `b` down to its residue
`2a mod 3 ∈ {1,2}`; a short residue tail followed by a `R3,R2,R2` up-diagonal
reassembles everything into the next canonical `a`. The induced map is the clean
odometer `a ↦ a+1` when `a ≡ 1 (mod 3)` and `a ↦ a+2` when `a ≡ 2 (mod 3)`, i.e.
`C(k) ⊢⁺ C(k+1)`, so `a` grows without bound and the machine never halts.

Author: Claude
Tokens used: 141901
-/

namespace Sz23_694_unofficial_355

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+2, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c+1, d+1, e+1⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+2, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+1, c, d, e+1⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+1, b, c+1, d, e⟩
  | _ => none

/-- `R3` chain: empty `a` into `d`. -/
theorem r3chain : ∀ n d, (⟨n, 0, 0, d, 0⟩ : Q) [fm]⊢* ⟨0, 0, 0, d + 2 * n, 0⟩ := by
  intro n; induction n with
  | zero => intro d; rw [show d + 2 * 0 = d from by ring]; exists 0
  | succ n ih =>
    intro d
    step fm
    apply stepStar_trans (ih (d + 2))
    rw [show (d + 2) + 2 * n = d + 2 * (n + 1) from by ring]; finish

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

/-- Up-diagonal chain (`R3,R2,R2`): each round removes `2` from `c`, `2` from `e`, and
adds `3` to `a`. -/
theorem trchain : ∀ j A c e, (⟨A + 1, 0, c + 2 * j, 0, e + 2 * j⟩ : Q) [fm]⊢* ⟨A + 1 + 3 * j, 0, c, 0, e⟩ := by
  intro j; induction j with
  | zero =>
    intro A c e
    rw [show c + 2 * 0 = c from by ring, show e + 2 * 0 = e from by ring,
        show A + 1 + 3 * 0 = A + 1 from by ring]; exists 0
  | succ j ih =>
    intro A c e
    rw [show c + 2 * (j + 1) = (c + 2 * j) + 2 from by ring,
        show e + 2 * (j + 1) = (e + 2 * j) + 2 from by ring,
        show A + 1 + 3 * (j + 1) = (A + 3) + 1 + 3 * j from by ring]
    step fm; step fm; step fm
    exact ih (A + 3) c e

/-- Residue-`2` tail (`R5,R3,R2,R1,R2`). -/
theorem tail2 : ∀ C E, (⟨0, 2, C, 0, E + 2⟩ : Q) [fm]⊢* ⟨2, 0, C, 0, E⟩ := by
  intro C E
  rcases C with _ | C <;> (step fm; step fm; step fm; step fm; step fm; finish)

/-- Residue-`1` tail (`R5`). -/
theorem tail1 : ∀ C E, (⟨0, 1, C, 0, E⟩ : Q) [fm]⊢* ⟨1, 0, C + 1, 0, E⟩ := by
  intro C E
  rcases C with _ | C <;> (step fm; finish)

/-- Macro for `a ≡ 1 (mod 3)`: `C(3k+1) ⊢⁺ (3k+2, 0,0,0,0)`. -/
theorem macroA (k : ℕ) : (⟨3 * k + 1, 0, 0, 0, 0⟩ : Q) [fm]⊢⁺ ⟨3 * k + 2, 0, 0, 0, 0⟩ := by
  have h1 : (⟨3 * k + 1, 0, 0, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, 0, 6 * k + 2, 0⟩ := by
    have h := r3chain (3 * k + 1) 0
    rwa [show (0 : ℕ) + 2 * (3 * k + 1) = 6 * k + 2 from by ring] at h
  have h2 : (⟨0, 0, 0, 6 * k + 2, 0⟩ : Q) [fm]⊢* ⟨0, 6 * k + 2, 0, 0, 6 * k + 2⟩ := by
    have h := r4chain (6 * k + 2) 0 0
    rwa [show (0 : ℕ) + (6 * k + 2) = 6 * k + 2 from by ring] at h
  have h3 : (⟨0, 6 * k + 2, 0, 0, 6 * k + 2⟩ : Q) [fm]⊢* ⟨0, 2, 2 * k, 0, 2 * k + 2⟩ := by
    have h := srchain (2 * k) 2 0 (2 * k + 2)
    rwa [show 2 + 3 * (2 * k) = 6 * k + 2 from by ring,
         show (2 * k + 2) + 2 * (2 * k) = 6 * k + 2 from by ring,
         show (0 : ℕ) + 2 * k = 2 * k from by ring] at h
  have h4 : (⟨0, 2, 2 * k, 0, 2 * k + 2⟩ : Q) [fm]⊢* ⟨2, 0, 2 * k, 0, 2 * k⟩ := tail2 (2 * k) (2 * k)
  have h5 : (⟨2, 0, 2 * k, 0, 2 * k⟩ : Q) [fm]⊢* ⟨3 * k + 2, 0, 0, 0, 0⟩ := by
    have h := trchain k 1 0 0
    rwa [show (0 : ℕ) + 2 * k = 2 * k from by ring, show 1 + 1 + 3 * k = 3 * k + 2 from by ring] at h
  exact stepStar_stepPlus
    (stepStar_trans h1 (stepStar_trans h2 (stepStar_trans h3 (stepStar_trans h4 h5))))
    (by intro h; simp only [Prod.mk.injEq] at h; omega)

/-- Macro for `a ≡ 2 (mod 3)`: `(3k+2, 0,0,0,0) ⊢⁺ C(3(k+1)+1)`. -/
theorem macroB (k : ℕ) : (⟨3 * k + 2, 0, 0, 0, 0⟩ : Q) [fm]⊢⁺ ⟨3 * (k + 1) + 1, 0, 0, 0, 0⟩ := by
  have h1 : (⟨3 * k + 2, 0, 0, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, 0, 6 * k + 4, 0⟩ := by
    have h := r3chain (3 * k + 2) 0
    rwa [show (0 : ℕ) + 2 * (3 * k + 2) = 6 * k + 4 from by ring] at h
  have h2 : (⟨0, 0, 0, 6 * k + 4, 0⟩ : Q) [fm]⊢* ⟨0, 6 * k + 4, 0, 0, 6 * k + 4⟩ := by
    have h := r4chain (6 * k + 4) 0 0
    rwa [show (0 : ℕ) + (6 * k + 4) = 6 * k + 4 from by ring] at h
  have h3 : (⟨0, 6 * k + 4, 0, 0, 6 * k + 4⟩ : Q) [fm]⊢* ⟨0, 1, 2 * k + 1, 0, 2 * k + 2⟩ := by
    have h := srchain (2 * k + 1) 1 0 (2 * k + 2)
    rwa [show 1 + 3 * (2 * k + 1) = 6 * k + 4 from by ring,
         show (2 * k + 2) + 2 * (2 * k + 1) = 6 * k + 4 from by ring,
         show (0 : ℕ) + (2 * k + 1) = 2 * k + 1 from by ring] at h
  have h4 : (⟨0, 1, 2 * k + 1, 0, 2 * k + 2⟩ : Q) [fm]⊢* ⟨1, 0, 2 * k + 2, 0, 2 * k + 2⟩ := by
    have h := tail1 (2 * k + 1) (2 * k + 2)
    rwa [show (2 * k + 1) + 1 = 2 * k + 2 from by ring] at h
  have h5 : (⟨1, 0, 2 * k + 2, 0, 2 * k + 2⟩ : Q) [fm]⊢* ⟨3 * (k + 1) + 1, 0, 0, 0, 0⟩ := by
    have h := trchain (k + 1) 0 0 0
    rwa [show (0 : ℕ) + 2 * (k + 1) = 2 * k + 2 from by ring,
         show 0 + 1 + 3 * (k + 1) = 3 * (k + 1) + 1 from by ring] at h
  exact stepStar_stepPlus
    (stepStar_trans h1 (stepStar_trans h2 (stepStar_trans h3 (stepStar_trans h4 h5))))
    (by intro h; simp only [Prod.mk.injEq] at h; omega)

/-- Full canonical macro `C(k) ⊢⁺ C(k+1)`. -/
theorem main (k : ℕ) : (⟨3 * k + 1, 0, 0, 0, 0⟩ : Q) [fm]⊢⁺ ⟨3 * (k + 1) + 1, 0, 0, 0, 0⟩ :=
  stepPlus_trans (macroA k) (macroB k)

theorem nonhalt : ¬halts fm c₀ := by
  apply progress_nonhalt_simple (fm := fm) (A := ℕ) (fun k => (⟨3 * k + 1, 0, 0, 0, 0⟩ : Q)) 0
  intro k
  exact ⟨k + 1, main k⟩

end Sz23_694_unofficial_355
