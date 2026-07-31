import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #294: [35/6, 605/2, 20/77, 3/5, 7/11]

Vector representation:
```
-1 -1  1  1  0
-1  0  1  0  2
 2  0  1 -1 -1
 0  1 -1  0  0
 0  0  0  1 -1
```

This Fractran program doesn't halt.

The orbit is recurrent on the canonical family `C(C,E) = (0, 0, C, 0, E)`.
Each canonical state runs four phases — an `R4` `c`-into-`b` fill, an `(R5,R3)`
opening, a `(R1,R1,R3)` super-round that drains `b` two-at-a-time while growing
`c`/`d`, and a final `(R2,R2,R3)`/`(R3,R2,R2)` back-half that drains `d` —
returning to the family via the clean affine odometer `C(C,E) ⊢⁺ C(3C+3, E+C+2)`.
Both `c` and `e` grow without bound, so the machine never halts. Concretely the
proof tracks the parity of `C` (writing `C = 2K` or `C = 2K+1`) and composes the
even and odd macros into a single step
`(0,0,2K,0,K+2+g) ⊢⁺ (0,0,2(9K+6),0,(9K+6)+2+(g+1))` of the even sub-family.

Author: Claude Code (Opus 4.8)
Tokens used: 105376
-/

namespace Sz23_694_unofficial_294

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c+1, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+1, d, e+2⟩
  | ⟨a, b, c, d+1, e+1⟩ => some ⟨a+2, b, c+1, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c, d+1, e⟩
  | _ => none

/-- `c`-fill phase (`R4`): each step moves one unit of `c` into `b`. -/
theorem phaseA : ∀ C b e, (⟨0, b, C, 0, e⟩ : Q) [fm]⊢* ⟨0, b + C, 0, 0, e⟩ := by
  intro C; induction C with
  | zero => intro b e; rw [show b + 0 = b from by ring]; exists 0
  | succ C ih =>
    intro b e
    step fm
    have h := ih (b + 1) e
    rw [show (b + 1) + C = b + (C + 1) from by ring] at h
    exact h

/-- Super-round phase `(R1,R1,R3)^K`: drains `b` two-at-a-time, growing `c` and `d`. -/
theorem chainC : ∀ K b c d e,
    (⟨2, 2 * K + b, c, d, K + e⟩ : Q) [fm]⊢* ⟨2, b, c + 3 * K, d + K, e⟩ := by
  intro K; induction K with
  | zero =>
    intro b c d e
    rw [show 2 * 0 + b = b from by ring, show 0 + e = e from by ring,
        show c + 3 * 0 = c from by ring, show d + 0 = d from by ring]
    exists 0
  | succ K ih =>
    intro b c d e
    rw [show 2 * (K + 1) + b = (2 * K + b) + 2 from by ring,
        show (K + 1) + e = (K + e) + 1 from by ring]
    step fm; step fm; step fm
    have h := ih b (c + 3) (d + 1) e
    apply stepStar_trans h
    rw [show c + 3 * (K + 1) = (c + 3) + 3 * K from by ring,
        show d + (K + 1) = (d + 1) + K from by ring]
    exists 0

/-- Even back-half `(R2,R2,R3)^D`: drains `d`, growing `c` and `e` (starts at `a=2`). -/
theorem drainEven : ∀ D c e, (⟨2, 0, c, D, e⟩ : Q) [fm]⊢* ⟨2, 0, c + 3 * D, 0, e + 3 * D⟩ := by
  intro D; induction D with
  | zero =>
    intro c e
    rw [show c + 3 * 0 = c from by ring, show e + 3 * 0 = e from by ring]
    exists 0
  | succ D ih =>
    intro c e
    step fm; step fm; step fm
    have h := ih (c + 3) (e + 3)
    apply stepStar_trans h
    rw [show c + 3 * (D + 1) = (c + 3) + 3 * D from by ring,
        show e + 3 * (D + 1) = (e + 3) + 3 * D from by ring]
    exists 0

/-- Odd back-half `(R3,R2,R2)^D`: drains `d`, growing `c` and `e` (starts at `a=0`). -/
theorem drainOdd : ∀ D c e, (⟨0, 0, c, D, e + 1⟩ : Q) [fm]⊢* ⟨0, 0, c + 3 * D, 0, e + 1 + 3 * D⟩ := by
  intro D; induction D with
  | zero =>
    intro c e
    rw [show c + 3 * 0 = c from by ring, show e + 1 + 3 * 0 = e + 1 from by ring]
    exists 0
  | succ D ih =>
    intro c e
    step fm; step fm; step fm
    have h := ih (c + 3) (e + 3)
    apply stepStar_trans h
    rw [show c + 3 * (D + 1) = (c + 3) + 3 * D from by ring,
        show e + 1 + 3 * (D + 1) = (e + 3) + 1 + 3 * D from by ring]
    exists 0

/-- Even macro: `C(2K, K+2+g) ⊢⁺ C(6K+3, 3K+4+g)`. -/
theorem macroEven (g K : ℕ) :
    (⟨0, 0, 2 * K, 0, K + 2 + g⟩ : Q) [fm]⊢⁺ ⟨0, 0, 6 * K + 3, 0, 3 * K + 4 + g⟩ := by
  have hA : (⟨0, 0, 2 * K, 0, K + 2 + g⟩ : Q) [fm]⊢* ⟨0, 2 * K, 0, 0, K + 2 + g⟩ := by
    have h := phaseA (2 * K) 0 (K + 2 + g)
    rwa [show 0 + 2 * K = 2 * K from by ring] at h
  have hB : (⟨0, 2 * K, 0, 0, K + 2 + g⟩ : Q) [fm]⊢⁺ ⟨2, 2 * K, 1, 0, K + g⟩ := by
    rw [show K + 2 + g = K + g + 1 + 1 from by ring]
    step fm; step fm; exists 0
  have hC : (⟨2, 2 * K, 1, 0, K + g⟩ : Q) [fm]⊢* ⟨2, 0, 1 + 3 * K, K, g⟩ := by
    have h := chainC K 0 1 0 g
    rwa [show 2 * K + 0 = 2 * K from by ring, show 0 + K = K from by ring] at h
  have hD : (⟨2, 0, 1 + 3 * K, K, g⟩ : Q) [fm]⊢* ⟨2, 0, 1 + 6 * K, 0, g + 3 * K⟩ := by
    have h := drainEven K (1 + 3 * K) g
    rwa [show 1 + 3 * K + 3 * K = 1 + 6 * K from by ring] at h
  have hE : (⟨2, 0, 1 + 6 * K, 0, g + 3 * K⟩ : Q) [fm]⊢⁺ ⟨0, 0, 6 * K + 3, 0, 3 * K + 4 + g⟩ := by
    rw [show 6 * K + 3 = 1 + 6 * K + 1 + 1 from by ring,
        show 3 * K + 4 + g = g + 3 * K + 2 + 2 from by ring]
    step fm; step fm; exists 0
  exact stepStar_stepPlus_stepPlus hA
    (stepPlus_trans hB (stepStar_stepPlus_stepPlus (stepStar_trans hC hD) hE))

/-- Odd macro: `C(2K+1, K+2+g) ⊢⁺ C(6K+6, 3K+5+g)`. -/
theorem macroOdd (g K : ℕ) :
    (⟨0, 0, 2 * K + 1, 0, K + 2 + g⟩ : Q) [fm]⊢⁺ ⟨0, 0, 6 * K + 6, 0, 3 * K + 5 + g⟩ := by
  have hA : (⟨0, 0, 2 * K + 1, 0, K + 2 + g⟩ : Q) [fm]⊢* ⟨0, 2 * K + 1, 0, 0, K + 2 + g⟩ := by
    have h := phaseA (2 * K + 1) 0 (K + 2 + g)
    rwa [show 0 + (2 * K + 1) = 2 * K + 1 from by ring] at h
  have hB : (⟨0, 2 * K + 1, 0, 0, K + 2 + g⟩ : Q) [fm]⊢⁺ ⟨2, 2 * K + 1, 1, 0, K + g⟩ := by
    rw [show K + 2 + g = K + g + 1 + 1 from by ring]
    step fm; step fm; exists 0
  have hC : (⟨2, 2 * K + 1, 1, 0, K + g⟩ : Q) [fm]⊢* ⟨2, 1, 1 + 3 * K, K, g⟩ := by
    have h := chainC K 1 1 0 g
    rwa [show 0 + K = K from by ring] at h
  have hTail : (⟨2, 1, 1 + 3 * K, K, g⟩ : Q) [fm]⊢⁺ ⟨0, 0, 3 + 3 * K, K + 1, g + 2⟩ := by
    rw [show 3 + 3 * K = 1 + 3 * K + 1 + 1 from by ring]
    step fm; step fm; exists 0
  have hD : (⟨0, 0, 3 + 3 * K, K + 1, g + 2⟩ : Q) [fm]⊢* ⟨0, 0, 6 * K + 6, 0, 3 * K + 5 + g⟩ := by
    have h := drainOdd (K + 1) (3 + 3 * K) (g + 1)
    rwa [show (g + 1) + 1 = g + 2 from by ring,
         show 3 + 3 * K + 3 * (K + 1) = 6 * K + 6 from by ring,
         show g + 2 + 3 * (K + 1) = 3 * K + 5 + g from by ring] at h
  exact stepStar_stepPlus_stepPlus hA
    (stepPlus_trans hB (stepPlus_stepStar_stepPlus
      (stepStar_stepPlus_stepPlus hC hTail) hD))

/-- Combined even-family macro: `C(2K, K+2+g) ⊢⁺ C(2(9K+6), (9K+6)+2+(g+1))`. -/
theorem macroFull (g K : ℕ) :
    (⟨0, 0, 2 * K, 0, K + 2 + g⟩ : Q) [fm]⊢⁺
      ⟨0, 0, 2 * (9 * K + 6), 0, (9 * K + 6) + 2 + (g + 1)⟩ := by
  have h1 := macroEven g K
  have h2 := macroOdd (g + 1) (3 * K + 1)
  rw [show 2 * (3 * K + 1) + 1 = 6 * K + 3 from by ring,
      show (3 * K + 1) + 2 + (g + 1) = 3 * K + 4 + g from by ring,
      show 6 * (3 * K + 1) + 6 = 2 * (9 * K + 6) from by ring,
      show 3 * (3 * K + 1) + 5 + (g + 1) = (9 * K + 6) + 2 + (g + 1) from by ring] at h2
  exact stepPlus_trans h1 h2

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨0, 0, 6, 0, 5⟩ : Q)) (by execute fm 9)
  apply progress_nonhalt_simple (fm := fm) (A := ℕ × ℕ)
    (fun p ↦ (⟨0, 0, 2 * p.2, 0, p.2 + 2 + p.1⟩ : Q)) (0, 3)
  intro p
  exact ⟨(p.1 + 1, 9 * p.2 + 6), macroFull p.1 p.2⟩

end Sz23_694_unofficial_294
