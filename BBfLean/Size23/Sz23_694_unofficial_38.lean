import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #38: [1/15, 9/35, 22/3, 5/11, 49/2, 25/7]

Vector representation:
```
 0 -1 -1  0  0
 0  2 -1 -1  0
 1 -1  0  0  1
 0  0  1  0 -1
-1  0  0  2  0
 0  0  2 -1  0
```

This Fractran program doesn't halt.

The orbit passes through canonical states `⟨0,0,0,N,0⟩`. Writing `C = N-1 = 6*q+r`,
each macro-step maps `⟨0,0,0,N,0⟩` to a next canonical state when `r ∈ {0,1,3,5}` and
otherwise (`r ∈ {2,4}`) escapes into the linear attractor `⟨a,0,2,0,0⟩`, where the
10-step cycle `⟨a,0,2,0,0⟩ ⊢⁺ ⟨a+2,0,2,0,0⟩` runs forever. The reachable canonical
sequence is `2 → 7 → 20 → 73 → 262 → 955 → 3496 → 12813`, and `12813` (with `r = 2`)
escapes to `⟨23488,0,2,0,0⟩`, which never halts.

Author: Claude
Tokens used: 156171
-/

namespace Sz23_694_unofficial_38

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+1, b, c, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+2, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+2, d, e⟩
  | _ => none

/-- Phase A: open a canonical state, moving one unit from `d` into `a`/`e`. -/
theorem phaseA (M : ℕ) : (⟨0, 0, 0, M+2, 0⟩ : Q) [fm]⊢* ⟨1, 0, 0, M, 1⟩ := by
  step fm; step fm; step fm; step fm; finish

/-- Diagonal round: `a += 2`, `d -= 1`, `e += 1`. -/
theorem round_B (a d e : ℕ) : (⟨a, 0, 0, d+1, e+1⟩ : Q) [fm]⊢* ⟨a+2, 0, 0, d, e+2⟩ := by
  step fm; step fm; step fm; step fm; finish

/-- Diagonal phase: repeat `round_B`, draining `d` into `a` (doubled) and `e`. -/
theorem phaseB : ∀ k a e, (⟨a, 0, 0, k, e+1⟩ : Q) [fm]⊢* ⟨a+2*k, 0, 0, 0, e+1+k⟩ := by
  intro k; induction' k with k ih <;> intro a e
  · finish
  · apply stepStar_trans (round_B a k e)
    rw [show a+2*(k+1) = (a+2)+2*k from by ring, show e+1+(k+1) = (e+1)+1+k from by ring]
    exact ih (a+2) (e+1)

/-- Phase C: drain `e` into `c`. -/
theorem phaseC : ∀ k a c, (⟨a, 0, c, 0, k⟩ : Q) [fm]⊢* ⟨a, 0, c+k, 0, 0⟩ := by
  intro k; induction' k with k ih <;> intro a c
  · finish
  · step fm
    rw [show c+(k+1) = (c+1)+k from by ring]
    exact ih a (c+1)

/-- Drain round: `a -= 1`, `c -= 6`. -/
theorem round_D (x y : ℕ) : (⟨x+1, 0, y+6, 0, 0⟩ : Q) [fm]⊢* ⟨x, 0, y, 0, 0⟩ := by
  step fm; step fm; step fm; step fm; step fm; step fm; step fm; finish

/-- Drain phase: repeat `round_D`, `k` times. -/
theorem drain : ∀ k x y, (⟨x+k, 0, y+6*k, 0, 0⟩ : Q) [fm]⊢* ⟨x, 0, y, 0, 0⟩ := by
  intro k; induction' k with k ih <;> intro x y
  · finish
  · rw [show x+(k+1) = (x+k)+1 from by ring, show y+6*(k+1) = (y+6*k)+6 from by ring]
    apply stepStar_trans (round_D (x+k) (y+6*k))
    exact ih x y

/-- Tail: drain `a` into `d` (doubled), landing on a canonical state. -/
theorem tail : ∀ a d, (⟨a, 0, 0, d, 0⟩ : Q) [fm]⊢* ⟨0, 0, 0, d+2*a, 0⟩ := by
  intro a; induction' a with a ih <;> intro d
  · finish
  · step fm
    rw [show d+2*(a+1) = (d+2)+2*a from by ring]
    exact ih (d+2)

/-- Endgame with remainder `r = 1`. -/
theorem E1 (a : ℕ) : (⟨a+1, 0, 1, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, 0, 2*a+7, 0⟩ := by
  step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm
  step fm; step fm; step fm; step fm; step fm; step fm; step fm
  rw [show (2*a+7 : ℕ) = 1+2*(a+3) from by ring]
  exact tail (a+3) 1

/-- Endgame with remainder `r = 3`. -/
theorem E3 (a : ℕ) : (⟨a+1, 0, 3, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, 0, 2*a+1, 0⟩ := by
  step fm; step fm; step fm; step fm
  rw [show (2*a+1 : ℕ) = 1+2*a from by ring]
  exact tail a 1

/-- Attractor cycle: `⟨a+1,0,2,0,0⟩ ⊢⁺ ⟨a+3,0,2,0,0⟩`. -/
theorem round_attr (a : ℕ) : (⟨a+1, 0, 2, 0, 0⟩ : Q) [fm]⊢⁺ ⟨a+3, 0, 2, 0, 0⟩ := by
  execute fm 10

/-- Any attractor state fails to halt. -/
theorem attractor_nonhalt (a₀ : ℕ) : ¬halts fm (⟨a₀+1, 0, 2, 0, 0⟩ : Q) :=
  progress_nonhalt_simple (fun a => (⟨a+1, 0, 2, 0, 0⟩ : Q)) a₀
    (fun i => ⟨i+2, round_attr i⟩)

/-- Macro step for `N = 6*q+2` (remainder `r = 1`), returning canonical. -/
theorem macro_r1 (q : ℕ) : (⟨0, 0, 0, 6*q+2, 0⟩ : Q) [fm]⊢* ⟨0, 0, 0, 22*q+7, 0⟩ := by
  apply stepStar_trans (phaseA (6*q))
  apply stepStar_trans (phaseB (6*q) 1 0)
  rw [show (1 : ℕ)+2*(6*q) = 12*q+1 from by ring, show (0 : ℕ)+1+6*q = 6*q+1 from by ring]
  apply stepStar_trans (phaseC (6*q+1) (12*q+1) 0)
  rw [show (0 : ℕ)+(6*q+1) = 1+6*q from by ring, show (12*q+1 : ℕ) = (11*q+1)+q from by ring]
  apply stepStar_trans (drain q (11*q+1) 1)
  rw [show (22*q+7 : ℕ) = 2*(11*q)+7 from by ring]
  exact E1 (11*q)

/-- Macro step for `N = 6*q+7` (remainder `r = 0`), returning canonical. -/
theorem macro_r0 (q : ℕ) : (⟨0, 0, 0, 6*q+7, 0⟩ : Q) [fm]⊢* ⟨0, 0, 0, 22*q+20, 0⟩ := by
  apply stepStar_trans (phaseA (6*q+5))
  apply stepStar_trans (phaseB (6*q+5) 1 0)
  rw [show (1 : ℕ)+2*(6*q+5) = 12*q+11 from by ring,
      show (0 : ℕ)+1+(6*q+5) = 6*q+6 from by ring]
  apply stepStar_trans (phaseC (6*q+6) (12*q+11) 0)
  rw [show (0 : ℕ)+(6*q+6) = 0+6*(q+1) from by ring,
      show (12*q+11 : ℕ) = (11*q+10)+(q+1) from by ring]
  apply stepStar_trans (drain (q+1) (11*q+10) 0)
  rw [show (22*q+20 : ℕ) = 0+2*(11*q+10) from by ring]
  exact tail (11*q+10) 0

/-- Macro step for `N = 6*q+4` (remainder `r = 3`), returning canonical. -/
theorem macro_r3 (q : ℕ) : (⟨0, 0, 0, 6*q+4, 0⟩ : Q) [fm]⊢* ⟨0, 0, 0, 22*q+9, 0⟩ := by
  apply stepStar_trans (phaseA (6*q+2))
  apply stepStar_trans (phaseB (6*q+2) 1 0)
  rw [show (1 : ℕ)+2*(6*q+2) = 12*q+5 from by ring,
      show (0 : ℕ)+1+(6*q+2) = 6*q+3 from by ring]
  apply stepStar_trans (phaseC (6*q+3) (12*q+5) 0)
  rw [show (0 : ℕ)+(6*q+3) = 3+6*q from by ring, show (12*q+5 : ℕ) = (11*q+5)+q from by ring]
  apply stepStar_trans (drain q (11*q+5) 3)
  rw [show (22*q+9 : ℕ) = 2*(11*q+4)+1 from by ring]
  exact E3 (11*q+4)

/-- Macro step for `N = 6*q+3` (remainder `r = 2`), escaping into the attractor. -/
theorem macro_r2 (q : ℕ) : (⟨0, 0, 0, 6*q+3, 0⟩ : Q) [fm]⊢* ⟨11*q+3, 0, 2, 0, 0⟩ := by
  apply stepStar_trans (phaseA (6*q+1))
  apply stepStar_trans (phaseB (6*q+1) 1 0)
  rw [show (1 : ℕ)+2*(6*q+1) = 12*q+3 from by ring,
      show (0 : ℕ)+1+(6*q+1) = 6*q+2 from by ring]
  apply stepStar_trans (phaseC (6*q+2) (12*q+3) 0)
  rw [show (0 : ℕ)+(6*q+2) = 2+6*q from by ring, show (12*q+3 : ℕ) = (11*q+3)+q from by ring]
  exact drain q (11*q+3) 2

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨23488, 0, 2, 0, 0⟩)
  · unfold c₀
    have boot : (⟨1, 0, 0, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, 0, 2, 0⟩ := by step fm; finish
    apply stepStar_trans boot
    apply stepStar_trans (macro_r1 0)
    apply stepStar_trans (macro_r0 0)
    apply stepStar_trans (macro_r1 3)
    apply stepStar_trans (macro_r0 11)
    apply stepStar_trans (macro_r3 43)
    apply stepStar_trans (macro_r0 158)
    apply stepStar_trans (macro_r3 582)
    exact macro_r2 2135
  · exact attractor_nonhalt 23487

end Sz23_694_unofficial_38
