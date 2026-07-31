import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #87: [1/6, 25/2, 4/35, 99/5, 7/11, 5/3]

Vector representation:
```
-1 -1  0  0  0
-1  0  2  0  0
 2  0 -1 -1  0
 0  2 -1  0  1
 0  0  0  1 -1
 0 -1  1  0  0
```

This Fractran program doesn't halt.

The reachable orbit visits canonical states `(0,0,C,0,0)` (all mass in the `c`
register). Each big cycle expands `c` into `b`/`e`, drains `e` into `d`, then
drains `b`/`d` in three-step rounds before returning to a new `(0,0,C',0,0)`.
The induced map on `C` is `C ↦ C+2` when `C ≡ 2 (mod 3)` and `C ↦ C+1` when
`C ≡ 1 (mod 3)` (a state `C ≡ 0 (mod 3)` would halt, but is never reached).
Starting from `C = 2` the value strictly increases through the residues
`2, 1, 2, 1, …`, never hitting `0 (mod 3)`, so the program runs forever. We use
the single-parameter family `(0,0,3k+2,0,0)` and prove the two-cycle macro
`(0,0,3k+2,0,0) ⊢⁺ (0,0,3(k+1)+2,0,0)`.

Author: Claude
Tokens used: 92788
-/

namespace Sz23_694_unofficial_87

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+2, d, e⟩
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b+2, c, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | _ => none

/-- Expansion phase: R4 repeated, moving `C` from `c` into `b` (×2) and `e`. -/
theorem phase_expand : ∀ C b e, (⟨0, b, C, 0, e⟩ : Q) [fm]⊢* ⟨0, b+2*C, 0, 0, e+C⟩ := by
  intro C
  induction' C with C ih <;> intro b e
  · finish
  · step fm
    rw [show b+2*(C+1) = (b+2)+2*C from by ring, show e+(C+1) = (e+1)+C from by ring]
    exact ih (b+2) (e+1)

/-- e-drain phase: R5 repeated, moving `E` from `e` into `d`. -/
theorem phase_edrain : ∀ E B d, (⟨0, B, 0, d, E⟩ : Q) [fm]⊢* ⟨0, B, 0, d+E, 0⟩ := by
  intro E
  induction' E with E ih <;> intro B d
  · finish
  · step fm
    rw [show d+(E+1) = (d+1)+E from by ring]
    exact ih B (d+1)

/-- Round-drain phase: R6,R3,R1,R1 repeated, removing `3` from `b` and `1` from `d`. -/
theorem phase_bddrain : ∀ m b d, (⟨0, b+3*m, 0, d+m, 0⟩ : Q) [fm]⊢* ⟨0, b, 0, d, 0⟩ := by
  intro m
  induction' m with m ih <;> intro b d
  · finish
  · rw [show b+3*(m+1) = (b+3*m)+3 from by ring, show d+(m+1) = (d+m)+1 from by ring]
    step fm; step fm; step fm; step fm
    exact ih b d

/-- Simple drain: R3,R2,R2 repeated, moving `m` from `d` into `c` (×3). -/
theorem simple_drain : ∀ m c, (⟨0, 0, c+1, m, 0⟩ : Q) [fm]⊢* ⟨0, 0, c+1+3*m, 0, 0⟩ := by
  intro m
  induction' m with m ih <;> intro c
  · finish
  · step fm; step fm; step fm
    rw [show c+1+3*(m+1) = (c+3)+1+3*m from by ring]
    exact ih (c+3)

/-- Macro A: from `C = 3k+2` (≡ 2 mod 3), one big cycle reaches `C+2 = 3k+4`. -/
theorem macroA (k : ℕ) : (⟨0, 0, 3*k+2, 0, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 3*k+4, 0, 0⟩ := by
  apply stepStar_stepPlus_stepPlus (phase_expand (3*k+2) 0 0)
  rw [show (0:ℕ)+2*(3*k+2) = 6*k+4 from by ring, show (0:ℕ)+(3*k+2) = 3*k+2 from by ring]
  apply stepStar_stepPlus_stepPlus (phase_edrain (3*k+2) (6*k+4) 0)
  rw [show (0:ℕ)+(3*k+2) = 3*k+2 from by ring,
      show 6*k+4 = 1+3*(2*k+1) from by ring, show 3*k+2 = (k+1)+(2*k+1) from by ring]
  apply stepStar_stepPlus_stepPlus (phase_bddrain (2*k+1) 1 (k+1))
  step fm
  apply stepStar_trans (simple_drain (k+1) 0)
  rw [show (0:ℕ)+1+3*(k+1) = 3*k+4 from by ring]
  finish

/-- Macro B: from `C = 3k+4` (≡ 1 mod 3), one big cycle reaches `C+1 = 3k+5`. -/
theorem macroB (k : ℕ) : (⟨0, 0, 3*k+4, 0, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 3*k+5, 0, 0⟩ := by
  apply stepStar_stepPlus_stepPlus (phase_expand (3*k+4) 0 0)
  rw [show (0:ℕ)+2*(3*k+4) = 6*k+8 from by ring, show (0:ℕ)+(3*k+4) = 3*k+4 from by ring]
  apply stepStar_stepPlus_stepPlus (phase_edrain (3*k+4) (6*k+8) 0)
  rw [show (0:ℕ)+(3*k+4) = 3*k+4 from by ring,
      show 6*k+8 = 2+3*(2*k+2) from by ring, show 3*k+4 = (k+2)+(2*k+2) from by ring]
  apply stepStar_stepPlus_stepPlus (phase_bddrain (2*k+2) 2 (k+2))
  step fm; step fm; step fm; step fm
  apply stepStar_trans (simple_drain (k+1) 1)
  rw [show 1+1+3*(k+1) = 3*k+5 from by ring]
  finish

/-- Two-cycle macro: `(0,0,3k+2,0,0) ⊢⁺ (0,0,3(k+1)+2,0,0)`. -/
theorem cycle (k : ℕ) : (⟨0, 0, 3*k+2, 0, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 3*(k+1)+2, 0, 0⟩ := by
  apply stepPlus_trans (macroA k)
  rw [show 3*(k+1)+2 = 3*k+5 from by ring]
  exact macroB k

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨0, 0, 2, 0, 0⟩)
  · unfold c₀; execute fm 1
  · refine progress_nonhalt_simple (fun k => (⟨0, 0, 3*k+2, 0, 0⟩ : Q)) 0 (fun k => ?_)
    exact ⟨k+1, cycle k⟩

end Sz23_694_unofficial_87
