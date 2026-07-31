import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #44: [1/1575, 4/21, 75/2, 49/5, 3/7]

Vector representation:
```
 0 -2 -2 -1
 2 -1  0 -1
-1  1  2  0
 0  0 -1  2
 0  1  0 -1
```

This Fractran program doesn't halt.

The reachable canonical states have the form `⟨0, 0, 0, D⟩` with `D` odd.  Each
such state runs through the same macro (open, ramp, drain `a`, drain `b`, drain
`c`) and returns to a canonical state whose `D` grows by roughly a factor of
`11/2`.  The exact successor depends on `D mod 4`:
`D = 4t+3 ↦ 22t+13` and `D = 4t+5 ↦ 22t+33`.  Both successors are again odd, so
the family is closed and `D` increases without bound.

Author: Claude
Tokens used: 129846
-/

namespace Sz23_694_unofficial_44

def Q := ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+2, c+2, d+1⟩ => some ⟨a, b, c, d⟩
  | ⟨a, b+1, c, d+1⟩ => some ⟨a+2, b, c, d⟩
  | ⟨a+1, b, c, d⟩ => some ⟨a, b+1, c+2, d⟩
  | ⟨a, b, c+1, d⟩ => some ⟨a, b, c, d+2⟩
  | ⟨a, b, c, d+1⟩ => some ⟨a, b+1, c, d⟩
  | _ => none

/-!
## Phase primitives
-/

/-- Opening: `R5` then `R2` turns one unit of `d` into two units of `a`. -/
theorem phaseA : ∀ n, (⟨0, 0, 0, n+2⟩ : Q) [fm]⊢⁺ ⟨2, 0, 0, n⟩ := by
  intro n
  step fm
  step fm
  finish

/-- Ramp: repeated `R3,R2` rounds carry `d` into `a` and `c`. -/
theorem phaseB : ∀ n a c, (⟨a+1, 0, c, n⟩ : Q) [fm]⊢* ⟨a+1+n, 0, c+2*n, 0⟩ := by
  intro n; induction' n with n ih <;> intro a c
  · rw [show a+1+0 = a+1 from by ring, show c+2*0 = c from by ring]; exists 0
  · step fm
    step fm
    rw [show a+1+(n+1) = (a+1)+1+n from by ring, show c+2*(n+1) = (c+2)+2*n from by ring]
    exact ih (a+1) (c+2)

/-- Drain `a`: repeated `R3` carries `a` into `b` and `c`. -/
theorem phaseC : ∀ n b c, (⟨n, b, c, 0⟩ : Q) [fm]⊢* ⟨0, b+n, c+2*n, 0⟩ := by
  intro n; induction' n with n ih <;> intro b c
  · rw [show b+0 = b from by ring, show c+2*0 = c from by ring]; exists 0
  · step fm
    rw [show b+(n+1) = (b+1)+n from by ring, show c+2*(n+1) = (c+2)+2*n from by ring]
    exact ih (b+1) (c+2)

/-- Drain `b`: repeated `R4,R1,R1` rounds reduce `b` by 4 and `c` by 5. -/
theorem phaseD : ∀ r b c, (⟨0, b+4*r, c+5*r, 0⟩ : Q) [fm]⊢* ⟨0, b, c, 0⟩ := by
  intro r; induction' r with r ih <;> intro b c
  · rw [show b+4*0 = b from by ring, show c+5*0 = c from by ring]; exists 0
  · rw [show b+4*(r+1) = (b+4*r)+4 from by ring, show c+5*(r+1) = (c+5*r)+5 from by ring]
    step fm
    step fm
    step fm
    exact ih b c

/-- Drain `c`: repeated `R4` carries `c` into `d`. -/
theorem drainC : ∀ c d, (⟨0, 0, c, d⟩ : Q) [fm]⊢* ⟨0, 0, 0, d+2*c⟩ := by
  intro c; induction' c with c ih <;> intro d
  · rw [show d+2*0 = d from by ring]; exists 0
  · step fm
    rw [show d+2*(c+1) = (d+2)+2*c from by ring]
    exact ih (d+2)

/-- Tail for `D ≡ 3 (mod 4)` (`b = 3`). -/
theorem tail3 : ∀ m, (⟨0, 3, m+3, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, m+1, 1⟩ := by
  intro m
  step fm; step fm; step fm; step fm; step fm; step fm; step fm
  finish

/-- Tail for `D ≡ 1 (mod 4)` (`b = 1`). -/
theorem tail1 : ∀ m, (⟨0, 1, m+1, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, m+6, 1⟩ := by
  intro m
  step fm; step fm; step fm; step fm; step fm; step fm; step fm
  step fm; step fm; step fm; step fm; step fm; step fm; step fm
  finish

/-!
## Macro transitions between canonical states
-/

/-- `D = 4t+3 ↦ 22t+13`. -/
theorem macro3 : ∀ t, (⟨0, 0, 0, 4*t+3⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 22*t+13⟩ := by
  intro t
  have hA : (⟨0, 0, 0, 4*t+3⟩ : Q) [fm]⊢⁺ ⟨2, 0, 0, 4*t+1⟩ := by
    rw [show 4*t+3 = (4*t+1)+2 from by ring]; exact phaseA (4*t+1)
  have hB : (⟨2, 0, 0, 4*t+1⟩ : Q) [fm]⊢* ⟨4*t+3, 0, 8*t+2, 0⟩ := by
    have h := phaseB (4*t+1) 1 0
    rw [show (1:ℕ)+1+(4*t+1) = 4*t+3 from by ring, show (0:ℕ)+2*(4*t+1) = 8*t+2 from by ring] at h
    exact h
  have hC : (⟨4*t+3, 0, 8*t+2, 0⟩ : Q) [fm]⊢* ⟨0, 4*t+3, 16*t+8, 0⟩ := by
    have h := phaseC (4*t+3) 0 (8*t+2)
    rw [show (0:ℕ)+(4*t+3) = 4*t+3 from by ring, show 8*t+2+2*(4*t+3) = 16*t+8 from by ring] at h
    exact h
  have hD : (⟨0, 4*t+3, 16*t+8, 0⟩ : Q) [fm]⊢* ⟨0, 3, 11*t+8, 0⟩ := by
    have h := phaseD t 3 (11*t+8)
    rw [show (3:ℕ)+4*t = 4*t+3 from by ring, show 11*t+8+5*t = 16*t+8 from by ring] at h
    exact h
  have hT : (⟨0, 3, 11*t+8, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 11*t+6, 1⟩ := by
    have h := tail3 (11*t+5)
    rw [show 11*t+5+3 = 11*t+8 from by ring, show 11*t+5+1 = 11*t+6 from by ring] at h
    exact h
  have hDC : (⟨0, 0, 11*t+6, 1⟩ : Q) [fm]⊢* ⟨0, 0, 0, 22*t+13⟩ := by
    have h := drainC (11*t+6) 1
    rw [show (1:ℕ)+2*(11*t+6) = 22*t+13 from by ring] at h
    exact h
  exact stepPlus_stepStar_stepPlus
    (stepPlus_trans
      (stepPlus_stepStar_stepPlus
        (stepPlus_stepStar_stepPlus (stepPlus_stepStar_stepPlus hA hB) hC) hD) hT) hDC

/-- `D = 4t+5 ↦ 22t+33`. -/
theorem macro1 : ∀ t, (⟨0, 0, 0, 4*t+5⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 22*t+33⟩ := by
  intro t
  have hA : (⟨0, 0, 0, 4*t+5⟩ : Q) [fm]⊢⁺ ⟨2, 0, 0, 4*t+3⟩ := by
    rw [show 4*t+5 = (4*t+3)+2 from by ring]; exact phaseA (4*t+3)
  have hB : (⟨2, 0, 0, 4*t+3⟩ : Q) [fm]⊢* ⟨4*t+5, 0, 8*t+6, 0⟩ := by
    have h := phaseB (4*t+3) 1 0
    rw [show (1:ℕ)+1+(4*t+3) = 4*t+5 from by ring, show (0:ℕ)+2*(4*t+3) = 8*t+6 from by ring] at h
    exact h
  have hC : (⟨4*t+5, 0, 8*t+6, 0⟩ : Q) [fm]⊢* ⟨0, 4*t+5, 16*t+16, 0⟩ := by
    have h := phaseC (4*t+5) 0 (8*t+6)
    rw [show (0:ℕ)+(4*t+5) = 4*t+5 from by ring, show 8*t+6+2*(4*t+5) = 16*t+16 from by ring] at h
    exact h
  have hD : (⟨0, 4*t+5, 16*t+16, 0⟩ : Q) [fm]⊢* ⟨0, 1, 11*t+11, 0⟩ := by
    have h := phaseD (t+1) 1 (11*t+11)
    rw [show (1:ℕ)+4*(t+1) = 4*t+5 from by ring, show 11*t+11+5*(t+1) = 16*t+16 from by ring] at h
    exact h
  have hT : (⟨0, 1, 11*t+11, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 11*t+16, 1⟩ := by
    have h := tail1 (11*t+10)
    rw [show 11*t+10+1 = 11*t+11 from by ring, show 11*t+10+6 = 11*t+16 from by ring] at h
    exact h
  have hDC : (⟨0, 0, 11*t+16, 1⟩ : Q) [fm]⊢* ⟨0, 0, 0, 22*t+33⟩ := by
    have h := drainC (11*t+16) 1
    rw [show (1:ℕ)+2*(11*t+16) = 22*t+33 from by ring] at h
    exact h
  exact stepPlus_stepStar_stepPlus
    (stepPlus_trans
      (stepPlus_stepStar_stepPlus
        (stepPlus_stepStar_stepPlus (stepPlus_stepStar_stepPlus hA hB) hC) hD) hT) hDC

/-!
## Non-halting
-/

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨0, 0, 0, 15⟩ : Q)) (by unfold c₀; execute fm 22)
  apply progress_nonhalt (fun q => ∃ D, q = (⟨0, 0, 0, D⟩ : Q) ∧ Odd D ∧ 3 ≤ D)
  · rintro q ⟨D, rfl, hodd, h3⟩
    obtain ⟨k, rfl⟩ := hodd
    rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · obtain ⟨s, rfl⟩ : ∃ s, t = s+1 := ⟨t-1, by omega⟩
      refine ⟨⟨0, 0, 0, 22*s+33⟩, ⟨22*s+33, rfl, ⟨11*s+16, by ring⟩, by omega⟩, ?_⟩
      have h := macro1 s
      rw [show 4*s+5 = 2*((s+1)+(s+1))+1 from by ring] at h
      exact h
    · refine ⟨⟨0, 0, 0, 22*t+13⟩, ⟨22*t+13, rfl, ⟨11*t+6, by ring⟩, by omega⟩, ?_⟩
      have h := macro3 t
      rw [show 4*t+3 = 2*(2*t+1)+1 from by ring] at h
      exact h
  · exact ⟨15, rfl, ⟨7, by ring⟩, by omega⟩

end Sz23_694_unofficial_44
