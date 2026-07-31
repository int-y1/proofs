import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #116: [1/6, 9/35, 11/5, 25/3, 28/11, 5/2]

Vector representation:
```
-1 -1  0  0  0
 0  2 -1 -1  0
 0  0 -1  0  1
 0 -1  2  0  0
 2  0  0  1 -1
-1  0  1  0  0
```

This Fractran program doesn't halt.

The orbit is recurrent on the canonical family `C(E) = (0, 0, 0, 0, E)`. Each canonical
state runs through four phases: an `R5` fill `(0,0,0,0,E) ⊢* (2E,0,0,E,0)`, an
`R6/R2/R1/R1` drain that peels `(3,1)` off `(a,d)` until `a < 3`, a short residue-specific
bridge, and a `d`-shuffle that dumps everything into `e` while conserving the quantity
`e + 2b + c + 3d` (the `a = 0` region uses only `R2/R3/R4`). The induced map is a clean
odometer `E ↦ E+1` when `E ≡ 1 (mod 3)` and `E ↦ E+2` when `E ≡ 2 (mod 3)`, so `E` runs
monotonically through every natural not divisible by 3 and the machine never halts.

Author: Claude Code (Opus 4.8)
Tokens used: 122441
-/

namespace Sz23_694_unofficial_116

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c+2, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a+2, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | _ => none

/-- One `R5` step (generic over the symbolic register `a`, dodging a `step fm` stall). -/
theorem r5step (a d e : ℕ) : (⟨a, 0, 0, d, e + 1⟩ : Q) [fm]⊢ ⟨a + 2, 0, 0, d + 1, e⟩ := by
  rcases a with _ | a <;> rfl

/-- Phase A (`R5`): drain `e` into `a` (2 each) and `d` (1 each). -/
theorem fillAD : ∀ e a d, (⟨a, 0, 0, d, e⟩ : Q) [fm]⊢* ⟨a + 2 * e, 0, 0, d + e, 0⟩ := by
  intro e; induction e with
  | zero => intro a d; rw [show a + 2 * 0 = a from by ring, show d + 0 = d from by ring]; exists 0
  | succ e ih =>
    intro a d
    apply stepStar_trans (step_stepStar (r5step a d e))
    apply stepStar_trans (ih (a + 2) (d + 1))
    rw [show (a + 2) + 2 * e = a + 2 * (e + 1) from by ring,
        show (d + 1) + e = d + (e + 1) from by ring]; finish

/-- One drain round (`R6/R2/R1/R1`): removes 3 from `a` and 1 from `d`. -/
theorem roundP : ∀ A D, (⟨A + 3, 0, 0, D + 1, 0⟩ : Q) [fm]⊢* ⟨A, 0, 0, D, 0⟩ := by
  intro A D; step fm; step fm; step fm; step fm; finish

/-- Phase B: drain `k` rounds off `(a,d)`. -/
theorem drainP : ∀ k A D, (⟨A + 3 * k, 0, 0, D + k, 0⟩ : Q) [fm]⊢* ⟨A, 0, 0, D, 0⟩ := by
  intro k; induction k with
  | zero => intro A D; rw [show A + 3 * 0 = A from by ring, show D + 0 = D from by ring]; exists 0
  | succ k ih =>
    intro A D
    rw [show A + 3 * (k + 1) = (A + 3 * k) + 3 from by ring,
        show D + (k + 1) = (D + k) + 1 from by ring]
    exact stepStar_trans (roundP (A + 3 * k) (D + k)) (ih A D)

/-- Bridge for the `a`-residue-2 tail (`R6/R2/R1`). -/
theorem prelude1 : ∀ D, (⟨2, 0, 0, D + 1, 0⟩ : Q) [fm]⊢⁺ ⟨0, 1, 0, D, 0⟩ := by
  intro D; step fm; step fm; step fm; finish

/-- Bridge for the `a`-residue-1 tail (`R6`). -/
theorem prelude2 : ∀ D, (⟨1, 0, 0, D, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 1, D, 0⟩ := by
  intro D; step fm; finish

/-- The `a = 0` drain region: `R2/R3/R4` conserve `e + 2b + c + 3d` and terminate on the
    invariant `d ≥ 1 → b ≥ 1 ∨ c ≥ 1` (so `R5` is never re-triggered mid-drain). -/
theorem region : ∀ M b c d e, 6 * d + 3 * b + c = M → (1 ≤ d → 1 ≤ b ∨ 1 ≤ c) →
    (⟨0, b, c, d, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, 0, e + 2 * b + c + 3 * d⟩ := by
  intro M
  induction' M using Nat.strongRecOn with M ih
  intro b c d e hM hH
  rcases c with _ | c
  · rcases b with _ | b
    · rcases d with _ | d
      · rw [show e + 2 * 0 + 0 + 3 * 0 = e from by ring]; exists 0
      · rcases hH (by omega) with h | h <;> omega
    · have h := ih (6 * d + 3 * b + 2) (by omega) b 2 d e (by ring) (by intro _; omega)
      rw [show e + 2 * b + 2 + 3 * d = e + 2 * (b + 1) + 0 + 3 * d from by ring] at h
      exact stepStar_trans (by step fm; finish) h
  · rcases d with _ | d
    · have h := ih (3 * b + c) (by omega) b c 0 (e + 1) (by ring) (by intro hd; omega)
      rw [show (e + 1) + 2 * b + c + 3 * 0 = e + 2 * b + (c + 1) + 3 * 0 from by ring] at h
      exact stepStar_trans (by step fm; finish) h
    · have h := ih (6 * d + 3 * (b + 2) + c) (by omega) (b + 2) c d e (by ring) (by intro _; omega)
      rw [show e + 2 * (b + 2) + c + 3 * d = e + 2 * b + (c + 1) + 3 * (d + 1) from by ring] at h
      exact stepStar_trans (by step fm; finish) h

/-- Odometer macro for `E ≡ 1 (mod 3)`: `E = 3m+1 ↦ E+1 = 3m+2`. -/
theorem macro1 (m : ℕ) :
    (⟨0, 0, 0, 0, 3 * m + 1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 0, 3 * m + 2⟩ := by
  have hA : (⟨0, 0, 0, 0, 3 * m + 1⟩ : Q) [fm]⊢* ⟨6 * m + 2, 0, 0, 3 * m + 1, 0⟩ := by
    have h := fillAD (3 * m + 1) 0 0
    rwa [show (0 : ℕ) + 2 * (3 * m + 1) = 6 * m + 2 from by ring,
         show (0 : ℕ) + (3 * m + 1) = 3 * m + 1 from by ring] at h
  have hC : (⟨6 * m + 2, 0, 0, 3 * m + 1, 0⟩ : Q) [fm]⊢* ⟨2, 0, 0, m + 1, 0⟩ := by
    have h := drainP (2 * m) 2 (m + 1)
    rwa [show (2 : ℕ) + 3 * (2 * m) = 6 * m + 2 from by ring,
         show (m + 1) + 2 * m = 3 * m + 1 from by ring] at h
  have hP : (⟨2, 0, 0, m + 1, 0⟩ : Q) [fm]⊢⁺ ⟨0, 1, 0, m, 0⟩ := prelude1 m
  have hR : (⟨0, 1, 0, m, 0⟩ : Q) [fm]⊢* ⟨0, 0, 0, 0, 3 * m + 2⟩ := by
    have h := region (6 * m + 3) 1 0 m 0 (by ring) (fun _ => Or.inl (by omega))
    rwa [show (0 : ℕ) + 2 * 1 + 0 + 3 * m = 3 * m + 2 from by ring] at h
  exact stepStar_stepPlus_stepPlus hA
    (stepStar_stepPlus_stepPlus hC (stepPlus_stepStar_stepPlus hP hR))

/-- Odometer macro for `E ≡ 2 (mod 3)`: `E = 3m+2 ↦ E+2 = 3m+4`. -/
theorem macro2 (m : ℕ) :
    (⟨0, 0, 0, 0, 3 * m + 2⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 0, 3 * m + 4⟩ := by
  have hA : (⟨0, 0, 0, 0, 3 * m + 2⟩ : Q) [fm]⊢* ⟨6 * m + 4, 0, 0, 3 * m + 2, 0⟩ := by
    have h := fillAD (3 * m + 2) 0 0
    rwa [show (0 : ℕ) + 2 * (3 * m + 2) = 6 * m + 4 from by ring,
         show (0 : ℕ) + (3 * m + 2) = 3 * m + 2 from by ring] at h
  have hC : (⟨6 * m + 4, 0, 0, 3 * m + 2, 0⟩ : Q) [fm]⊢* ⟨1, 0, 0, m + 1, 0⟩ := by
    have h := drainP (2 * m + 1) 1 (m + 1)
    rwa [show (1 : ℕ) + 3 * (2 * m + 1) = 6 * m + 4 from by ring,
         show (m + 1) + (2 * m + 1) = 3 * m + 2 from by ring] at h
  have hP : (⟨1, 0, 0, m + 1, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 1, m + 1, 0⟩ := prelude2 (m + 1)
  have hR : (⟨0, 0, 1, m + 1, 0⟩ : Q) [fm]⊢* ⟨0, 0, 0, 0, 3 * m + 4⟩ := by
    have h := region (6 * m + 7) 0 1 (m + 1) 0 (by ring) (fun _ => Or.inr (by omega))
    rwa [show (0 : ℕ) + 2 * 0 + 1 + 3 * (m + 1) = 3 * m + 4 from by ring] at h
  exact stepStar_stepPlus_stepPlus hA
    (stepStar_stepPlus_stepPlus hC (stepPlus_stepStar_stepPlus hP hR))

/-- Canonical family indexed by `ℕ × Bool`: `false` gives `E ≡ 1`, `true` gives `E ≡ 2`. -/
def Cf : ℕ × Bool → Q := fun p ↦ ⟨0, 0, 0, 0, if p.2 then 3 * p.1 + 2 else 3 * p.1 + 1⟩

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨0, 0, 0, 0, 1⟩ : Q)) (by execute fm 2)
  apply progress_nonhalt_simple (fm := fm) Cf (0, false)
  intro i
  obtain ⟨j, flag⟩ := i
  cases flag with
  | false => exact ⟨(j, true), macro1 j⟩
  | true => exact ⟨(j + 1, false), macro2 j⟩

end Sz23_694_unofficial_116
