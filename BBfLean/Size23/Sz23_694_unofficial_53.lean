import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #53: [1/270, 14/15, 9/7, 125/2, 3/5]

Vector representation:
```
-1 -3 -1  0
 1 -1 -1  1
 0  2  0 -1
-1  0  3  0
 0  1 -1  0
```

This Fractran program doesn't halt.

The reachable orbit passes through canonical states `(0, 0, C, 0)` with `C ≡ 2 (mod 3)`.
Writing `C = 9*q + r` with `r ∈ {2, 5, 8}`, one macro-cycle maps
`(0, 0, 9*q+r, 0)` to `(0, 0, 15*q+r+3, 0)`. Each cycle first ascends to the top state
`(C-1, C, 0, 0)`, then drains `q` blocks of the form `R4,R1,R1,R1` (removing 9 from `b`),
and finally runs a residue-specific mop-up that refills register `c`. Since every canonical
state reaches a strictly larger canonical state, the machine never halts.

Author: Claude (Opus 4.8)
Tokens used: 163898
-/

namespace Sz23_694_unofficial_53

def Q := ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+3, c+1, d⟩ => some ⟨a, b, c, d⟩
  | ⟨a, b+1, c+1, d⟩ => some ⟨a+1, b, c, d+1⟩
  | ⟨a, b, c, d+1⟩ => some ⟨a, b+2, c, d⟩
  | ⟨a+1, b, c, d⟩ => some ⟨a, b, c+3, d⟩
  | ⟨a, b, c+1, d⟩ => some ⟨a, b+1, c, d⟩
  | _ => none

/-- Draining `d` into `b` via `R3`: `(a, b, 0, d) ⊢* (a, b+2d, 0, 0)`. -/
theorem ddrain (d : ℕ) : ∀ a b, (⟨a, b, 0, d⟩ : Q) [fm]⊢* ⟨a, b + 2*d, 0, 0⟩ := by
  induction d with
  | zero => intro a b; rw [show b + 2*0 = b from by ring]; finish
  | succ d ih =>
    intro a b
    step fm
    apply stepStar_trans (ih a (b+2))
    ring_nf; finish

/-- Ascent + drain core: `(a, 0, c, d+1) ⊢* (a+c, 2(d+1)+c, 0, 0)`. -/
theorem core (c : ℕ) : ∀ a d, (⟨a, 0, c, d+1⟩ : Q) [fm]⊢* ⟨a + c, 2*(d+1) + c, 0, 0⟩ := by
  induction' c using Nat.strongRecOn with c ih
  intro a d
  rcases c with _ | _ | e
  · apply stepStar_trans (ddrain (d+1) a 0); ring_nf; finish
  · step fm; step fm
    apply stepStar_trans (ddrain (d+1) (a+1) 1); ring_nf; finish
  · step fm; step fm; step fm
    apply stepStar_trans (ih e (by omega) (a+2) (d+1)); ring_nf; finish

/-- Phase I: `(0, 0, C+2, 0) ⊢⁺ (C+1, C+2, 0, 0)`. -/
theorem phaseI (C : ℕ) : (⟨0, 0, C+2, 0⟩ : Q) [fm]⊢⁺ ⟨C+1, C+2, 0, 0⟩ := by
  step fm; step fm
  apply stepStar_trans (core C 1 0)
  ring_nf; finish

/-- Flush register `a` into `c` via `R4`: `(a, 0, c, 0) ⊢* (0, 0, c+3a, 0)`. -/
theorem flush (a c : ℕ) : (⟨a, 0, c, 0⟩ : Q) [fm]⊢* ⟨0, 0, c + 3*a, 0⟩ := by
  induction a generalizing c with
  | zero => rw [show c + 3*0 = c from by ring]; finish
  | succ a ih =>
    step fm
    apply stepStar_trans (ih (c+3))
    ring_nf; finish

/-- The `R4,R1,R1,R1` block repeated `q` times: `(a+4q, b+9q, 0, 0) ⊢* (a, b, 0, 0)`. -/
theorem block1 (q a b : ℕ) : (⟨a + 4*q, b + 9*q, 0, 0⟩ : Q) [fm]⊢* ⟨a, b, 0, 0⟩ := by
  induction q with
  | zero => rw [show a + 4*0 = a from by ring, show b + 9*0 = b from by ring]; finish
  | succ q ih =>
    rw [show a + 4*(q+1) = (a + 4*q) + 4 from by ring,
        show b + 9*(q+1) = (b + 9*q) + 9 from by ring]
    step fm; step fm; step fm; step fm
    exact ih

/-- Mop-up for residue `r = 2`: `(a+1, 2, 0, 0) ⊢⁺ (0, 0, 3a+5, 0)`. -/
theorem sub2r2 (a : ℕ) : (⟨a+1, 2, 0, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 3*a + 5, 0⟩ := by
  step fm; step fm; step fm; step fm; step fm; step fm; step fm
  step fm; step fm; step fm; step fm; step fm; step fm
  step fm; step fm; step fm; step fm; step fm; step fm
  step fm; step fm
  apply stepStar_trans (flush _ 2)
  ring_nf; finish

/-- Mop-up for residue `r = 5`: `(a+2, 5, 0, 0) ⊢⁺ (0, 0, 3a+2, 0)`. -/
theorem sub2r5 (a : ℕ) : (⟨a+2, 5, 0, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 3*a + 2, 0⟩ := by
  step fm; step fm; step fm; step fm; step fm; step fm
  step fm; step fm; step fm; step fm; step fm; step fm
  step fm; step fm
  apply stepStar_trans (flush _ 2)
  ring_nf; finish

/-- Mop-up for residue `r = 8`: `(a+7, 8, 0, 0) ⊢⁺ (0, 0, 3a+11, 0)`. -/
theorem sub2r8 (a : ℕ) : (⟨a+7, 8, 0, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 3*a + 11, 0⟩ := by
  step fm; step fm; step fm; step fm; step fm
  step fm; step fm
  apply stepStar_trans (flush _ 2)
  ring_nf; finish

/-- Macro cycle, residue `C ≡ 2 (mod 9)`. -/
theorem macro0 (q : ℕ) : (⟨0, 0, 3*(3*q)+2, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 3*(5*q+1)+2, 0⟩ := by
  rw [show 3*(3*q)+2 = 9*q+2 from by ring, show 3*(5*q+1)+2 = 15*q+5 from by ring]
  apply stepPlus_stepStar_stepPlus (phaseI (9*q))
  have hb := block1 q (5*q+1) 2
  rw [show (5*q+1) + 4*q = 9*q+1 from by ring, show 2 + 9*q = 9*q+2 from by ring] at hb
  apply stepStar_trans hb
  have h2 := sub2r2 (5*q)
  rw [show 3*(5*q) + 5 = 15*q+5 from by ring] at h2
  exact stepPlus_stepStar h2

/-- Macro cycle, residue `C ≡ 5 (mod 9)`. -/
theorem macro1 (q : ℕ) : (⟨0, 0, 3*(3*q+1)+2, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 3*(5*q+2)+2, 0⟩ := by
  rw [show 3*(3*q+1)+2 = 9*q+5 from by ring, show 3*(5*q+2)+2 = 15*q+8 from by ring]
  apply stepPlus_stepStar_stepPlus (phaseI (9*q+3))
  have hb := block1 q (5*q+4) 5
  rw [show (5*q+4) + 4*q = 9*q+4 from by ring, show 5 + 9*q = 9*q+5 from by ring] at hb
  apply stepStar_trans hb
  have h2 := sub2r5 (5*q+2)
  rw [show 3*(5*q+2) + 2 = 15*q+8 from by ring] at h2
  exact stepPlus_stepStar h2

/-- Macro cycle, residue `C ≡ 8 (mod 9)`. -/
theorem macro2 (q : ℕ) : (⟨0, 0, 3*(3*q+2)+2, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 3*(5*q+3)+2, 0⟩ := by
  rw [show 3*(3*q+2)+2 = 9*q+8 from by ring, show 3*(5*q+3)+2 = 15*q+11 from by ring]
  apply stepPlus_stepStar_stepPlus (phaseI (9*q+6))
  have hb := block1 q (5*q+7) 8
  rw [show (5*q+7) + 4*q = 9*q+7 from by ring, show 8 + 9*q = 9*q+8 from by ring] at hb
  apply stepStar_trans hb
  have h2 := sub2r8 (5*q)
  rw [show 3*(5*q) + 11 = 15*q+11 from by ring] at h2
  exact stepPlus_stepStar h2

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨0, 0, 2, 0⟩) (by execute fm 8)
  apply progress_nonhalt_simple (fm := fm) (C := fun n : ℕ => (⟨0, 0, 3*n+2, 0⟩ : Q)) (i₀ := 0)
  intro n
  have h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h with h | h | h
  · obtain ⟨q, rfl⟩ : ∃ q, n = 3*q := ⟨n/3, by omega⟩
    exact ⟨5*q+1, macro0 q⟩
  · obtain ⟨q, rfl⟩ : ∃ q, n = 3*q+1 := ⟨n/3, by omega⟩
    exact ⟨5*q+2, macro1 q⟩
  · obtain ⟨q, rfl⟩ : ∃ q, n = 3*q+2 := ⟨n/3, by omega⟩
    exact ⟨5*q+3, macro2 q⟩

end Sz23_694_unofficial_53
