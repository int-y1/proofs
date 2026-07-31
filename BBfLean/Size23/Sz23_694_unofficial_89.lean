import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #89: [1/6, 25/3, 9/35, 11/5, 28/11, 5/2]

Vector representation:
```
-1 -1  0  0  0
 0 -1  2  0  0
 0  2 -1 -1  0
 0  0 -1  0  1
 2  0  0  1 -1
-1  0  1  0  0
```

This Fractran program doesn't halt.

The canonical states have the form `(0, 0, 0, 0, e)`. From such a peak, rule R5
lifts `e` into `(2e, 0, 0, e, 0)`, a drain phase (R6,R3,R1,R1 rounds) reduces this
along the invariant `a = 3d - e` down to a small residue `a ∈ {1, 2}`, and a final
phase (R3,R2,R2 rounds then R4) rebuilds `c` and pours it back into `e`. The next
peak is `e+1` when `e ≡ 1 (mod 3)` and `e+2` when `e ≡ 2 (mod 3)`, so peaks are
exactly the positive integers not divisible by 3 and grow without bound. Two macro
steps map `(0,0,0,0,3m+1)` to `(0,0,0,0,3(m+1)+1)`.

Author: Claude Opus 4.8
Tokens used: 84880
-/

namespace Sz23_694_unofficial_89

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c+2, d, e⟩
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a+2, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | _ => none

/-- Phase A (rule R5): pour `e` into `a` and `d`. -/
theorem lift : ∀ n a d, (⟨a, 0, 0, d, n⟩ : Q) [fm]⊢* ⟨a+2*n, 0, 0, d+n, 0⟩ := by
  intro n; induction n with
  | zero => intro a d; rw [show a+2*0 = a from by ring, show d+0 = d from by ring]; finish
  | succ n ih =>
    intro a d
    step fm
    apply stepStar_trans (ih (a+2) (d+1))
    rw [show a+2+2*n = a+2*(n+1) from by ring, show d+1+n = d+(n+1) from by ring]; finish

/-- One drain round (R6,R3,R1,R1): moves 3 out of `a` and 1 out of `d`. -/
theorem drain_round (a d : ℕ) : (⟨a+3, 0, 0, d+1, 0⟩ : Q) [fm]⊢* ⟨a, 0, 0, d, 0⟩ := by
  step fm; step fm; step fm; step fm; finish

/-- Phase B: repeated drain rounds. -/
theorem drain_many : ∀ k a d, (⟨a+3*k, 0, 0, d+k, 0⟩ : Q) [fm]⊢* ⟨a, 0, 0, d, 0⟩ := by
  intro k; induction k with
  | zero => intro a d; rw [show a+3*0 = a from by ring, show d+0 = d from by ring]; finish
  | succ k ih =>
    intro a d
    rw [show a+3*(k+1) = (a+3*k)+3 from by ring, show d+(k+1) = (d+k)+1 from by ring]
    apply stepStar_trans (drain_round (a+3*k) (d+k))
    exact ih a d

/-- One rebuild round (R3,R2,R2): adds 3 to `c` and removes 1 from `d`. -/
theorem final_round (c d : ℕ) : (⟨0, 0, c+1, d+1, 0⟩ : Q) [fm]⊢* ⟨0, 0, c+4, d, 0⟩ := by
  step fm; step fm; step fm; finish

/-- Phase C: repeated rebuild rounds. -/
theorem final_many : ∀ k c d, (⟨0, 0, c+1, d+k, 0⟩ : Q) [fm]⊢* ⟨0, 0, c+1+3*k, d, 0⟩ := by
  intro k; induction k with
  | zero => intro c d; rw [show d+0 = d from by ring, show c+1+3*0 = c+1 from by ring]; finish
  | succ k ih =>
    intro c d
    rw [show d+(k+1) = (d+k)+1 from by ring]
    apply stepStar_trans (final_round c (d+k))
    rw [show c+4 = (c+3)+1 from by ring, show c+1+3*(k+1) = (c+3)+1+3*k from by ring]
    exact ih (c+3) d

/-- Phase D (rule R4): pour `c` back into `e`. -/
theorem e_drain : ∀ n e, (⟨0, 0, n, 0, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, 0, e+n⟩ := by
  intro n; induction n with
  | zero => intro e; rw [show e+0 = e from by ring]; finish
  | succ n ih =>
    intro e
    step fm
    apply stepStar_trans (ih (e+1))
    rw [show e+1+n = e+(n+1) from by ring]; finish

/-- Macro step from a peak with `e ≡ 1 (mod 3)`. -/
theorem trans1 (m : ℕ) : (⟨0, 0, 0, 0, 3*m+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 0, 3*m+2⟩ := by
  have prefix1 : (⟨0, 0, 0, 0, 3*m+1⟩ : Q) [fm]⊢* ⟨2, 0, 0, m+1, 0⟩ := by
    have h1 := lift (3*m+1) 0 0
    have h2 := drain_many (2*m) 2 (m+1)
    rw [show (0:ℕ)+2*(3*m+1) = 6*m+2 from by ring,
        show (0:ℕ)+(3*m+1) = 3*m+1 from by ring] at h1
    rw [show 2+3*(2*m) = 6*m+2 from by ring, show (m+1)+2*m = 3*m+1 from by ring] at h2
    exact stepStar_trans h1 h2
  have proc1 : (⟨2, 0, 0, m+1, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 2, m, 0⟩ := by
    step fm; step fm; step fm; step fm; finish
  have suffix1 : (⟨0, 0, 2, m, 0⟩ : Q) [fm]⊢* ⟨0, 0, 0, 0, 3*m+2⟩ := by
    have h3 := final_many m 1 0
    have h4 := e_drain (3*m+2) 0
    rw [show (0:ℕ)+m = m from by ring, show (1:ℕ)+1+3*m = 3*m+2 from by ring,
        show (1:ℕ)+1 = 2 from by ring] at h3
    rw [show (0:ℕ)+(3*m+2) = 3*m+2 from by ring] at h4
    exact stepStar_trans h3 h4
  exact stepStar_stepPlus_stepPlus prefix1 (stepPlus_stepStar_stepPlus proc1 suffix1)

/-- Macro step from a peak with `e ≡ 2 (mod 3)`. -/
theorem trans2 (m : ℕ) : (⟨0, 0, 0, 0, 3*m+2⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 0, 3*m+4⟩ := by
  have prefix2 : (⟨0, 0, 0, 0, 3*m+2⟩ : Q) [fm]⊢* ⟨1, 0, 0, m+1, 0⟩ := by
    have h1 := lift (3*m+2) 0 0
    have h2 := drain_many (2*m+1) 1 (m+1)
    rw [show (0:ℕ)+2*(3*m+2) = 6*m+4 from by ring,
        show (0:ℕ)+(3*m+2) = 3*m+2 from by ring] at h1
    rw [show 1+3*(2*m+1) = 6*m+4 from by ring, show (m+1)+(2*m+1) = 3*m+2 from by ring] at h2
    exact stepStar_trans h1 h2
  have proc2 : (⟨1, 0, 0, m+1, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 4, m, 0⟩ := by
    step fm; step fm; step fm; step fm; finish
  have suffix2 : (⟨0, 0, 4, m, 0⟩ : Q) [fm]⊢* ⟨0, 0, 0, 0, 3*m+4⟩ := by
    have h3 := final_many m 3 0
    have h4 := e_drain (3*m+4) 0
    rw [show (0:ℕ)+m = m from by ring, show 3+1+3*m = 3*m+4 from by ring,
        show (3:ℕ)+1 = 4 from by ring] at h3
    rw [show (0:ℕ)+(3*m+4) = 3*m+4 from by ring] at h4
    exact stepStar_trans h3 h4
  exact stepStar_stepPlus_stepPlus prefix2 (stepPlus_stepStar_stepPlus proc2 suffix2)

/-- Two macro steps map the canonical family to itself. -/
theorem main_trans (m : ℕ) :
    (⟨0, 0, 0, 0, 3*m+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 0, 3*m+4⟩ :=
  stepPlus_trans (trans1 m) (trans2 m)

theorem nonhalt : ¬halts fm c₀ := by
  have key : ¬halts fm (⟨0, 0, 0, 0, 1⟩ : Q) := by
    apply progress_nonhalt_simple (fm := fm) (A := ℕ)
      (fun m ↦ ⟨0, 0, 0, 0, 3*m+1⟩) 0
    intro m
    refine ⟨m+1, ?_⟩
    show (⟨0, 0, 0, 0, 3*m+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 0, 3*(m+1)+1⟩
    rw [show 3*(m+1)+1 = 3*m+4 from by ring]
    exact main_trans m
  exact stepStar_not_halts_not_halts (c₂ := ⟨0, 0, 0, 0, 1⟩) (by execute fm 2) key

end Sz23_694_unofficial_89
