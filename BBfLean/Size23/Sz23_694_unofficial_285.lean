import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #285: [35/6, 28/55, 847/2, 3/7, 5/11]

Vector representation:
```
-1 -1  1  1  0
 2  0 -1  1 -1
-1  0  0  1  2
 0  1  0 -1  0
 0  0  1  0 -1
```

This Fractran program doesn't halt.

The orbit is recurrent on the canonical family `C(D,E) = (0, 0, 0, D, E)`.
Each canonical state runs four phases — an `R4` `d`-into-`b` fill, one `R5`, a
`(R2,R1,R1)` super-round that drains `b` two-at-a-time while growing `c`/`d`, and a
final `R2`/`R3` up-diagonal back-half — returning to the family via the clean affine
odometer `C(D,E) ⊢⁺ C(3D+3, E+D+2)`. Both `d` and `e` grow without bound, so the
machine never halts. Concretely the proof tracks the parity of `D` (writing `D = 2K`
or `D = 2K+1`) and composes the even and odd macros into a single step
`(0,0,0,2K,K+2+g) ⊢⁺ (0,0,0,2(9K+6),(9K+6)+2+(g+1))` of the even sub-family.

Author: Claude Code (Opus 4.8)
Tokens used: 140289
-/

namespace Sz23_694_unofficial_285

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c+1, d+1, e⟩
  | ⟨a, b, c+1, d, e+1⟩ => some ⟨a+2, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+1, e+2⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+1, d, e⟩
  | _ => none

/-- `d`-fill phase (`R4`): each step moves one unit of `d` into `b`. -/
theorem phaseA : ∀ D b e, (⟨0, b, 0, D, e⟩ : Q) [fm]⊢* ⟨0, b + D, 0, 0, e⟩ := by
  intro D; induction D with
  | zero => intro b e; rw [show b + 0 = b from by ring]; exists 0
  | succ D ih =>
    intro b e
    step fm
    have h := ih (b + 1) e
    rw [show (b + 1) + D = b + (D + 1) from by ring] at h
    exact h

/-- Super-round phase `(R2,R1,R1)^K`: drains `b` two-at-a-time, growing `c` and `d`. -/
theorem chainC : ∀ K b c d e,
    (⟨0, 2 * K + b, c + 1, d, K + e + 1⟩ : Q) [fm]⊢* ⟨0, b, c + 1 + K, 3 * K + d, e + 1⟩ := by
  intro K; induction K with
  | zero =>
    intro b c d e
    rw [show 2 * 0 + b = b from by ring, show 0 + e + 1 = e + 1 from by ring,
        show c + 1 + 0 = c + 1 from by ring, show 3 * 0 + d = d from by ring]
    exists 0
  | succ K ih =>
    intro b c d e
    rw [show 2 * (K + 1) + b = (2 * K + b) + 2 from by ring,
        show (K + 1) + e + 1 = (K + e + 1) + 1 from by ring]
    step fm; step fm; step fm
    have h := ih b (c + 1) (d + 3) e
    apply stepStar_trans h
    rw [show c + 1 + (K + 1) = (c + 1) + 1 + K from by ring,
        show 3 * (K + 1) + d = 3 * K + (d + 3) from by ring]
    exists 0

/-- Back-half drain (`R2`/`R3` up-diagonal): from `(a,0,c,d,e)` reach
`(0,0,0, d+a+3c, e+2a+3c)`. Proven by strong induction on the measure `a + 3c`. -/
theorem BH : ∀ m a c d e, a + 3 * c = m → (1 ≤ a ∨ 1 ≤ e) →
    (⟨a, 0, c, d, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, d + a + 3 * c, e + 2 * a + 3 * c⟩ := by
  intro m
  induction' m using Nat.strongRecOn with m ih
  intro a c d e hm hcond
  rcases c with _ | C
  · rcases a with _ | A
    · rw [show d + 0 + 3 * 0 = d from by ring, show e + 2 * 0 + 3 * 0 = e from by ring]
      exists 0
    · step fm
      have h := ih A (by omega) A 0 (d + 1) (e + 2) (by ring) (Or.inr (by omega))
      apply stepStar_trans h
      rw [show d + (A + 1) + 3 * 0 = (d + 1) + A + 3 * 0 from by ring,
          show e + 2 * (A + 1) + 3 * 0 = (e + 2) + 2 * A + 3 * 0 from by ring]
      exists 0
  · rcases e with _ | E
    · rcases a with _ | A
      · exfalso; omega
      · step fm
        have h := ih (A + 3 * (C + 1)) (by omega) A (C + 1) (d + 1) 2 (by ring) (Or.inr (by omega))
        apply stepStar_trans h
        rw [show d + (A + 1) + 3 * (C + 1) = (d + 1) + A + 3 * (C + 1) from by ring,
            show 0 + 2 * (A + 1) + 3 * (C + 1) = 2 + 2 * A + 3 * (C + 1) from by ring]
        exists 0
    · step fm
      have h := ih ((a + 2) + 3 * C) (by omega) (a + 2) C (d + 1) E (by ring) (Or.inl (by omega))
      apply stepStar_trans h
      rw [show d + a + 3 * (C + 1) = (d + 1) + (a + 2) + 3 * C from by ring,
          show (E + 1) + 2 * a + 3 * (C + 1) = E + 2 * (a + 2) + 3 * C from by ring]
      exists 0

/-- Even macro: `C(2K, K+2+g) ⊢⁺ C(6K+3, 3K+4+g)`. -/
theorem macroEven (g K : ℕ) :
    (⟨0, 0, 0, 2 * K, K + 2 + g⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 6 * K + 3, 3 * K + 4 + g⟩ := by
  have hA : (⟨0, 0, 0, 2 * K, K + 2 + g⟩ : Q) [fm]⊢* ⟨0, 2 * K, 0, 0, K + 2 + g⟩ := by
    have h := phaseA (2 * K) 0 (K + 2 + g)
    rwa [show 0 + 2 * K = 2 * K from by ring] at h
  have hBC : (⟨0, 2 * K, 0, 0, K + 2 + g⟩ : Q) [fm]⊢⁺ ⟨0, 0, K + 1, 3 * K, g + 1⟩ := by
    rw [show K + 2 + g = (K + 1 + g) + 1 from by ring]
    step fm
    have h := chainC K 0 0 0 g
    rw [show 2 * K + 0 = 2 * K from by ring, show (0 : ℕ) + 1 = 1 from by ring,
        show K + g + 1 = K + 1 + g from by ring, show (0 : ℕ) + 1 + K = K + 1 from by ring,
        show 3 * K + 0 = 3 * K from by ring] at h
    exact h
  have hBH : (⟨0, 0, K + 1, 3 * K, g + 1⟩ : Q) [fm]⊢* ⟨0, 0, 0, 6 * K + 3, 3 * K + 4 + g⟩ := by
    have h := BH (3 * (K + 1)) 0 (K + 1) (3 * K) (g + 1) (by ring) (Or.inr (by omega))
    rwa [show 3 * K + 0 + 3 * (K + 1) = 6 * K + 3 from by ring,
         show (g + 1) + 2 * 0 + 3 * (K + 1) = 3 * K + 4 + g from by ring] at h
  exact stepStar_stepPlus_stepPlus hA (stepPlus_stepStar_stepPlus hBC hBH)

/-- Odd macro: `C(2K+1, K+2+g) ⊢⁺ C(6K+6, 3K+5+g)`. -/
theorem macroOdd (g K : ℕ) :
    (⟨0, 0, 0, 2 * K + 1, K + 2 + g⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 6 * K + 6, 3 * K + 5 + g⟩ := by
  have hA : (⟨0, 0, 0, 2 * K + 1, K + 2 + g⟩ : Q) [fm]⊢* ⟨0, 2 * K + 1, 0, 0, K + 2 + g⟩ := by
    have h := phaseA (2 * K + 1) 0 (K + 2 + g)
    rwa [show 0 + (2 * K + 1) = 2 * K + 1 from by ring] at h
  have hBC : (⟨0, 2 * K + 1, 0, 0, K + 2 + g⟩ : Q) [fm]⊢⁺ ⟨0, 1, K + 1, 3 * K, g + 1⟩ := by
    rw [show K + 2 + g = (K + 1 + g) + 1 from by ring]
    step fm
    have h := chainC K 1 0 0 g
    rw [show 2 * K + 1 = 2 * K + 1 from rfl, show (0 : ℕ) + 1 = 1 from by ring,
        show K + g + 1 = K + 1 + g from by ring, show (0 : ℕ) + 1 + K = K + 1 from by ring,
        show 3 * K + 0 = 3 * K from by ring] at h
    exact h
  have hTail : (⟨0, 1, K + 1, 3 * K, g + 1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 6 * K + 6, 3 * K + 5 + g⟩ := by
    step fm; step fm
    have h := BH (1 + 3 * (K + 1)) 1 (K + 1) (3 * K + 2) g (by ring) (Or.inl (by omega))
    rwa [show (3 * K + 2) + 1 + 3 * (K + 1) = 6 * K + 6 from by ring,
         show g + 2 * 1 + 3 * (K + 1) = 3 * K + 5 + g from by ring] at h
  exact stepStar_stepPlus_stepPlus hA (stepPlus_trans hBC hTail)

/-- Combined even-family macro: `C(2K, K+2+g) ⊢⁺ C(2(9K+6), (9K+6)+2+(g+1))`. -/
theorem macroFull (g K : ℕ) :
    (⟨0, 0, 0, 2 * K, K + 2 + g⟩ : Q) [fm]⊢⁺
      ⟨0, 0, 0, 2 * (9 * K + 6), (9 * K + 6) + 2 + (g + 1)⟩ := by
  have h1 := macroEven g K
  have h2 := macroOdd (g + 1) (3 * K + 1)
  rw [show 2 * (3 * K + 1) + 1 = 6 * K + 3 from by ring,
      show (3 * K + 1) + 2 + (g + 1) = 3 * K + 4 + g from by ring,
      show 6 * (3 * K + 1) + 6 = 2 * (9 * K + 6) from by ring,
      show 3 * (3 * K + 1) + 5 + (g + 1) = (9 * K + 6) + 2 + (g + 1) from by ring] at h2
  exact stepPlus_trans h1 h2

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨0, 0, 0, 6, 5⟩ : Q)) (by execute fm 9)
  apply progress_nonhalt_simple (fm := fm) (A := ℕ × ℕ)
    (fun p ↦ (⟨0, 0, 0, 2 * p.2, p.2 + 2 + p.1⟩ : Q)) (0, 3)
  intro p
  exact ⟨(p.1 + 1, 9 * p.2 + 6), macroFull p.1 p.2⟩

end Sz23_694_unofficial_285
