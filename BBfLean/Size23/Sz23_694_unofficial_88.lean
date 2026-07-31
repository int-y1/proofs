import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #88: [1/6, 25/2, 4/385, 63/5, 44/3]

Vector representation:
```
-1 -1  0  0  0
-1  0  2  0  0
 2  0 -1 -1 -1
 0  2 -1  1  0
 2 -1  0  0  1
```

This Fractran program doesn't halt.

The orbit repeatedly reaches canonical states of the form `(0,0,C,D,0)`. From such a
state the machine (i) empties register `c` into `b` and `d` (each unit of `c` adds `2` to `b`
and `1` to `d`), (ii) drains `b` (which is `2C`) three at a time into `e`, leaving a small
remainder `2` or `4` in `c` depending on `C mod 3`, and (iii) runs an `R3,R2,R2` cycle that
consumes `e` while growing `c`, arriving at the next canonical state. This yields
`C ↦ 2C+3` when `C ≡ 1 (mod 3)` and `C ↦ 2C+6` when `C ≡ 2 (mod 3)`, and `C` alternates
`1 → 2 → 1 → 2 (mod 3)` forever, never hitting `C ≡ 0 (mod 3)` (which is the only halting
case, where `b` drains to `0`). Hence the machine runs forever.

Author: Claude
Tokens used: 106214
-/

namespace Sz23_694_unofficial_88

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+2, d, e⟩
  | ⟨a, b, c+1, d+1, e+1⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b+2, c, d+1, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+2, b, c, d, e+1⟩
  | _ => none

/-- Phase A: drain register `c` into `b` and `d` (via rule R4). -/
theorem phaseA : ∀ c b d, (⟨0, b, c, d, 0⟩ : Q) [fm]⊢* ⟨0, b + 2 * c, 0, d + c, 0⟩ := by
  intro c; induction' c with c ih <;> intro b d
  · ring_nf; finish
  · step fm
    apply stepStar_trans (ih (b + 2) (d + 1))
    ring_nf; finish

/-- One `b`-drain round (R5,R1,R1): moves `3` out of `b` into one unit of `e`. -/
theorem roundB1 : ∀ b d e, (⟨0, b + 3, 0, d, e⟩ : Q) [fm]⊢* ⟨0, b, 0, d, e + 1⟩ := by
  intro b d e; step fm; step fm; step fm; finish

/-- Phase B main loop: drain `b` three at a time, accumulating into `e`. -/
theorem roundB : ∀ k b d e, (⟨0, 3 * k + b, 0, d, e⟩ : Q) [fm]⊢* ⟨0, b, 0, d, e + k⟩ := by
  intro k; induction' k with k ih <;> intro b d e
  · ring_nf; finish
  · rw [show 3 * (k + 1) + b = (3 * k + b) + 3 from by ring]
    apply stepStar_trans (roundB1 (3 * k + b) d e)
    apply stepStar_trans (ih b d (e + 1))
    ring_nf; finish

/-- Tail of phase B when `2` units of `b` remain (leaves `c = 2`). -/
theorem remB2 : ∀ d e, (⟨0, 2, 0, d, e⟩ : Q) [fm]⊢* ⟨0, 0, 2, d, e + 1⟩ := by
  intro d e; step fm; step fm; step fm; finish

/-- Tail of phase B when `1` unit of `b` remains (leaves `c = 4`). -/
theorem remB1 : ∀ d e, (⟨0, 1, 0, d, e⟩ : Q) [fm]⊢* ⟨0, 0, 4, d, e + 1⟩ := by
  intro d e; step fm; step fm; step fm; finish

/-- Phase B, type I (`b = 6m+2`): drains to `c = 2`, `e = 2m+1`. -/
theorem phaseB_I : ∀ m D1, (⟨0, 6 * m + 2, 0, D1, 0⟩ : Q) [fm]⊢* ⟨0, 0, 2, D1, 2 * m + 1⟩ := by
  intro m D1
  have h1 := roundB (2 * m) 2 D1 0
  rw [show 3 * (2 * m) + 2 = 6 * m + 2 from by ring, show (0 : ℕ) + 2 * m = 2 * m from by ring]
    at h1
  apply stepStar_trans h1
  exact remB2 D1 (2 * m)

/-- Phase B, type II (`b = 6m+4`): drains to `c = 4`, `e = 2m+2`. -/
theorem phaseB_II : ∀ m D1, (⟨0, 6 * m + 4, 0, D1, 0⟩ : Q) [fm]⊢* ⟨0, 0, 4, D1, 2 * m + 2⟩ := by
  intro m D1
  have h1 := roundB (2 * m + 1) 1 D1 0
  rw [show 3 * (2 * m + 1) + 1 = 6 * m + 4 from by ring,
      show (0 : ℕ) + (2 * m + 1) = 2 * m + 1 from by ring] at h1
  apply stepStar_trans h1
  exact remB1 D1 (2 * m + 1)

/-- Phase C: `R3,R2,R2` cycle consuming `e` while growing `c`. -/
theorem phaseC : ∀ E c d, (⟨0, 0, c + 1, d + E, E⟩ : Q) [fm]⊢* ⟨0, 0, c + 1 + 3 * E, d, 0⟩ := by
  intro E; induction' E with E ih <;> intro c d
  · ring_nf; finish
  · rw [show d + (E + 1) = (d + E) + 1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (c + 3) d)
    ring_nf; finish

/-- Macro transition, type I: `(0,0,3m+1,D,0) ↦ (0,0,3(2m+1)+2,D+m,0)`. -/
theorem macroI (m D : ℕ) :
    (⟨0, 0, 3 * m + 1, D, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 3 * (2 * m + 1) + 2, D + m, 0⟩ := by
  apply stepStar_stepPlus
  · apply stepStar_trans (phaseA (3 * m + 1) 0 D)
    rw [show (0 : ℕ) + 2 * (3 * m + 1) = 6 * m + 2 from by ring,
        show D + (3 * m + 1) = (D + m) + (2 * m + 1) from by ring]
    apply stepStar_trans (phaseB_I m ((D + m) + (2 * m + 1)))
    have hC := phaseC (2 * m + 1) 1 (D + m)
    rw [show (1 : ℕ) + 1 + 3 * (2 * m + 1) = 3 * (2 * m + 1) + 2 from by ring] at hC
    exact hC
  · intro h
    have h3 : (3 * m + 1 : ℕ) = 3 * (2 * m + 1) + 2 := congrArg (fun x : Q => x.2.2.1) h
    omega

/-- Macro transition, type II: `(0,0,3m+2,D,0) ↦ (0,0,3(2m+3)+1,D+m,0)`. -/
theorem macroII (m D : ℕ) :
    (⟨0, 0, 3 * m + 2, D, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 3 * (2 * m + 3) + 1, D + m, 0⟩ := by
  apply stepStar_stepPlus
  · apply stepStar_trans (phaseA (3 * m + 2) 0 D)
    rw [show (0 : ℕ) + 2 * (3 * m + 2) = 6 * m + 4 from by ring,
        show D + (3 * m + 2) = (D + m) + (2 * m + 2) from by ring]
    apply stepStar_trans (phaseB_II m ((D + m) + (2 * m + 2)))
    have hC := phaseC (2 * m + 2) 3 (D + m)
    rw [show (3 : ℕ) + 1 + 3 * (2 * m + 2) = 3 * (2 * m + 3) + 1 from by ring] at hC
    exact hC
  · intro h
    have h3 : (3 * m + 2 : ℕ) = 3 * (2 * m + 3) + 1 := congrArg (fun x : Q => x.2.2.1) h
    omega

/-- Canonical family: `false` = type I (`C ≡ 1 mod 3`), `true` = type II (`C ≡ 2 mod 3`). -/
def Cfun : Bool × ℕ × ℕ → Q
  | (false, m, D) => ⟨0, 0, 3 * m + 1, D, 0⟩
  | (true, m, D) => ⟨0, 0, 3 * m + 2, D, 0⟩

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨0, 0, 2, 0, 0⟩) (by execute fm 1)
  apply progress_nonhalt_simple (fm := fm) (A := Bool × ℕ × ℕ) Cfun (true, 0, 0)
  rintro ⟨tp, m, D⟩
  cases tp
  · exact ⟨(true, 2 * m + 1, D + m), macroI m D⟩
  · exact ⟨(false, 2 * m + 3, D + m), macroII m D⟩

end Sz23_694_unofficial_88
