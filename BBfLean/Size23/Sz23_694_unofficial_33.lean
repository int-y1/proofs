import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #33: [1/15, 9/14, 4/3, 275/2, 63/55]

Vector representation:
```
 0 -1 -1  0  0
-1  2  0 -1  0
 2 -1  0  0  0
-1  0  2  0  1
 0  2 -1  1 -1
```

This Fractran program doesn't halt.

The orbit stays on the canonical family `(a,0,0,0,e)`.  Register `e` is a passive
accumulator: each canonical step pumps `a` into `(c,e) = (2a, e+a)`, grinds `(c,e)`
down by repeated `(3,1)` subtraction (filling `d`), then shuffles `d,b` back into `a`.
The net map is `a ↦ 2a+3` when `a ≡ 1 (mod 3)` and `a ↦ 2a+6` when `a ≡ 2 (mod 3)`
(and `a ≡ 0 (mod 3)` halts, but is never reached).  Since `2a+3 ≡ 2` and `2a+6 ≡ 1`
mod 3, the residue alternates `1,2,1,2,…` and never becomes `0`, so `a` grows without
bound.  Composing the two phases gives `3k+1 ⊢⁺ 3(4k+5)+1`.

Author: Claude Opus 4.8
Tokens used: 112569
-/

namespace Sz23_694_unofficial_33

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a+1, b, c, d+1, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+2, d, e+1⟩
  | ⟨a, b, c+1, d, e+1⟩ => some ⟨a, b+2, c, d+1, e⟩
  | _ => none

/-- c-fill: repeated R4 turns `(a,0,c,0,e)` into `(0,0,c+2a,0,e+a)`. -/
theorem cfill : ∀ a c e, (⟨a, 0, c, 0, e⟩ : Q) [fm]⊢* ⟨0, 0, c + 2 * a, 0, e + a⟩ := by
  intro a; induction a with
  | zero =>
    intro c e
    rw [show c + 2 * 0 = c from by ring, show e + 0 = e from by ring]; exists 0
  | succ a ih =>
    intro c e
    step fm
    apply stepStar_trans (ih (c + 2) (e + 1))
    rw [show c + 2 + 2 * a = c + 2 * (a + 1) from by ring,
        show e + 1 + a = e + (a + 1) from by ring]; finish

/-- Grind: each round (R5,R1,R1) subtracts `3` from `c`, `1` from `e`, and adds `1` to `d`. -/
theorem grind : ∀ m C d E, (⟨0, 0, C + 3 * m, d, E + m⟩ : Q) [fm]⊢* ⟨0, 0, C, d + m, E⟩ := by
  intro m; induction m with
  | zero =>
    intro C d E
    rw [show C + 3 * 0 = C from by ring, show d + 0 = d from by ring,
        show E + 0 = E from by ring]; exists 0
  | succ m ih =>
    intro C d E
    rw [show C + 3 * (m + 1) = C + 3 * m + 3 from by ring,
        show E + (m + 1) = E + m + 1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih C (d + 1) E)
    rw [show d + 1 + m = d + (m + 1) from by ring]; finish

/-- b-drain: each R3 moves one unit of `b` into two of `a`. -/
theorem bdrain : ∀ B A E, (⟨A, B, 0, 0, E⟩ : Q) [fm]⊢* ⟨A + 2 * B, 0, 0, 0, E⟩ := by
  intro B; induction B with
  | zero =>
    intro A E
    rw [show A + 2 * 0 = A from by ring]; exists 0
  | succ B ih =>
    intro A E
    step fm
    apply stepStar_trans (ih (A + 2) E)
    rw [show A + 2 + 2 * B = A + 2 * (B + 1) from by ring]; finish

/-- Shuffle: from `(2,B,0,D,E)` drain `d` (via R2,R2,R3 rounds) then `b` into `a`. -/
theorem shuffle : ∀ D B E, (⟨2, B, 0, D, E⟩ : Q) [fm]⊢* ⟨2 + 2 * B + 3 * D, 0, 0, 0, E⟩ := by
  intro D
  induction' D using Nat.strongRecOn with D ih
  intro B E
  rcases D with _ | _ | D
  · apply stepStar_trans (bdrain B 2 E)
    rw [show 2 + 2 * B = 2 + 2 * B + 3 * 0 from by ring]; finish
  · step fm
    apply stepStar_trans (bdrain (B + 2) 1 E)
    rw [show 1 + 2 * (B + 2) = 2 + 2 * B + 3 * 1 from by ring]; finish
  · step fm; step fm; step fm
    apply stepStar_trans (ih D (by omega) (B + 3) E)
    rw [show 2 + 2 * (B + 3) + 3 * D = 2 + 2 * B + 3 * (D + 2) from by ring]; finish

/-- Endgame for `a ≡ 1 (mod 3)`: from `(0,0,2,d,E+1)` reach `(5+3d,0,0,0,E)`. -/
theorem endgame1 : ∀ d E, (⟨0, 0, 2, d, E + 1⟩ : Q) [fm]⊢* ⟨5 + 3 * d, 0, 0, 0, E⟩ := by
  intro d E
  step fm; step fm; step fm
  apply stepStar_trans (shuffle (d + 1) 0 E)
  rw [show 2 + 2 * 0 + 3 * (d + 1) = 5 + 3 * d from by ring]; finish

/-- Endgame for `a ≡ 2 (mod 3)`: from `(0,0,1,d,E+1)` reach `(7+3d,0,0,0,E)`. -/
theorem endgame2 : ∀ d E, (⟨0, 0, 1, d, E + 1⟩ : Q) [fm]⊢* ⟨7 + 3 * d, 0, 0, 0, E⟩ := by
  intro d E
  step fm; step fm
  apply stepStar_trans (shuffle (d + 1) 1 E)
  rw [show 2 + 2 * 1 + 3 * (d + 1) = 7 + 3 * d from by ring]; finish

/-- Macro for `a ≡ 1 (mod 3)`: `(3k+1,0,0,0,e) ⊢* (6k+5,0,0,0,e+k)`. -/
theorem adv1 (k e : ℕ) :
    (⟨3 * k + 1, 0, 0, 0, e⟩ : Q) [fm]⊢* ⟨6 * k + 5, 0, 0, 0, e + k⟩ := by
  have h1 := cfill (3 * k + 1) 0 e
  have h2 := grind (2 * k) 2 0 (e + k + 1)
  have h3 := endgame1 (2 * k) (e + k)
  rw [show (0 : ℕ) + 2 * (3 * k + 1) = 2 + 3 * (2 * k) from by ring,
      show e + (3 * k + 1) = e + k + 1 + 2 * k from by ring] at h1
  rw [show (0 : ℕ) + 2 * k = 2 * k from by ring] at h2
  rw [show 5 + 3 * (2 * k) = 6 * k + 5 from by ring] at h3
  exact stepStar_trans h1 (stepStar_trans h2 h3)

/-- Macro for `a ≡ 2 (mod 3)`: `(3k+2,0,0,0,e) ⊢* (6k+10,0,0,0,e+k)`. -/
theorem adv2 (k e : ℕ) :
    (⟨3 * k + 2, 0, 0, 0, e⟩ : Q) [fm]⊢* ⟨6 * k + 10, 0, 0, 0, e + k⟩ := by
  have h1 := cfill (3 * k + 2) 0 e
  have h2 := grind (2 * k + 1) 1 0 (e + k + 1)
  have h3 := endgame2 (2 * k + 1) (e + k)
  rw [show (0 : ℕ) + 2 * (3 * k + 2) = 1 + 3 * (2 * k + 1) from by ring,
      show e + (3 * k + 2) = e + k + 1 + (2 * k + 1) from by ring] at h1
  rw [show (0 : ℕ) + (2 * k + 1) = 2 * k + 1 from by ring] at h2
  rw [show 7 + 3 * (2 * k + 1) = 6 * k + 10 from by ring] at h3
  exact stepStar_trans h1 (stepStar_trans h2 h3)

/-- Two-step macro on the `a ≡ 1 (mod 3)` family: `3k+1 ⊢* 3(4k+5)+1`. -/
theorem advance (k e : ℕ) :
    (⟨3 * k + 1, 0, 0, 0, e⟩ : Q) [fm]⊢* ⟨3 * (4 * k + 5) + 1, 0, 0, 0, e + (3 * k + 1)⟩ := by
  have s1 := adv1 k e
  have s2 := adv2 (2 * k + 1) (e + k)
  rw [show 6 * k + 5 = 3 * (2 * k + 1) + 2 from by ring] at s1
  rw [show 6 * (2 * k + 1) + 10 = 3 * (4 * k + 5) + 1 from by ring,
      show e + k + (2 * k + 1) = e + (3 * k + 1) from by ring] at s2
  exact stepStar_trans s1 s2

theorem nonhalt : ¬halts fm c₀ := by
  apply progress_nonhalt_simple (fm := fm) (A := ℕ × ℕ)
    (fun p ↦ (⟨3 * p.1 + 1, 0, 0, 0, p.2⟩ : Q)) (0, 0)
  intro ⟨k, e⟩
  refine ⟨(4 * k + 5, e + (3 * k + 1)), stepStar_stepPlus (advance k e) ?_⟩
  intro h
  injection h with ha _
  omega

end Sz23_694_unofficial_33
