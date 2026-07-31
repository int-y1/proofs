import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #105: [1/6, 4/35, 11/5, 25/2, 63/11, 5/3]

Vector representation:
```
-1 -1  0  0  0
 2  0 -1 -1  0
 0  0 -1  0  1
-1  0  2  0  0
 0  2  0  1 -1
 0 -1  1  0  0
```

This Fractran program doesn't halt.

The orbit is recurrent on the canonical family `C(E) = (0, 0, 0, 0, E)`. Each canonical
state runs through four phases: an `R5` fill `(0,0,0,0,E) ⊢* (0,2E,0,E,0)`, an
`R6/R2/R1` drain that peels `(3,1)` off `(b,d)` until `b < 3`, a short residue-specific
`R6/R2/R1` bridge, and a `d`-to-`a` conversion (`R4/R2/R2` rounds obeying the invariant
`(a,0,0,D,0) ⊢* (0,0,0,0,2a+3D)`) followed by an `R4/R3/R3` refill back to canonical
form. The induced map is a clean odometer `E ↦ E+2` when `E ≡ 2 (mod 3)` and `E ↦ E+1`
when `E ≡ 1 (mod 3)`, so `E` runs monotonically through every natural not divisible by 3
and the machine never halts.

Author: Claude Code (Opus 4.8)
Tokens used: 145975
-/

namespace Sz23_694_unofficial_105

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+2, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b+2, c, d+1, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | _ => none

/-- Phase A (`R4/R3/R3`): drain register `a` into `e`, each unit of `a` giving 2 of `e`. -/
theorem drainA : ∀ a e, (⟨a, 0, 0, 0, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, 0, e + 2 * a⟩ := by
  intro a; induction a with
  | zero => intro e; rw [show e + 2 * 0 = e from by ring]; exists 0
  | succ a ih =>
    intro e
    step fm; step fm; step fm
    apply stepStar_trans (ih (e + 2))
    rw [show (e + 2) + 2 * a = e + 2 * (a + 1) from by ring]; finish

/-- Phase B (`R5`): convert all of `e` into `b` (2 each) and `d` (1 each). -/
theorem fillBD : ∀ e b d, (⟨0, b, 0, d, e⟩ : Q) [fm]⊢* ⟨0, b + 2 * e, 0, d + e, 0⟩ := by
  intro e; induction e with
  | zero => intro b d; rw [show b + 2 * 0 = b from by ring, show d + 0 = d from by ring]; exists 0
  | succ e ih =>
    intro b d
    step fm
    apply stepStar_trans (ih (b + 2) (d + 1))
    rw [show (b + 2) + 2 * e = b + 2 * (e + 1) from by ring,
        show (d + 1) + e = d + (e + 1) from by ring]; finish

/-- One drain round (`R6/R2/R1/R1`): removes 3 from `b` and 1 from `d`. -/
theorem roundC : ∀ b d, (⟨0, b + 3, 0, d + 1, 0⟩ : Q) [fm]⊢* ⟨0, b, 0, d, 0⟩ := by
  intro b d; step fm; step fm; step fm; step fm; finish

/-- Phase C: drain `n` rounds off `(b,d)`. -/
theorem drainC : ∀ n b d, (⟨0, b + 3 * n, 0, d + n, 0⟩ : Q) [fm]⊢* ⟨0, b, 0, d, 0⟩ := by
  intro n; induction n with
  | zero => intro b d; rw [show b + 3 * 0 = b from by ring, show d + 0 = d from by ring]; exists 0
  | succ n ih =>
    intro b d
    rw [show b + 3 * (n + 1) = (b + 3 * n) + 3 from by ring,
        show d + (n + 1) = (d + n) + 1 from by ring]
    exact stepStar_trans (roundC (b + 3 * n) (d + n)) (ih b d)

/-- Bridge for `b`-residue 1 (`R6/R2`). -/
theorem preT2 : ∀ d, (⟨0, 1, 0, d + 1, 0⟩ : Q) [fm]⊢⁺ ⟨2, 0, 0, d, 0⟩ := by
  intro d; step fm; step fm; finish

/-- Bridge for `b`-residue 2 (`R6/R2/R1`). -/
theorem preT1 : ∀ d, (⟨0, 2, 0, d + 1, 0⟩ : Q) [fm]⊢⁺ ⟨1, 0, 0, d, 0⟩ := by
  intro d; step fm; step fm; step fm; finish

/-- One `d`-to-`a` round (`R4/R2/R2`): `a += 3`, `d -= 2`. -/
theorem roundX : ∀ A d, (⟨A + 1, 0, 0, d + 2, 0⟩ : Q) [fm]⊢* ⟨A + 4, 0, 0, d, 0⟩ := by
  intro A d; step fm; step fm; step fm; finish

/-- Odd tail of the `d`-to-`a` phase (`R4/R2/R3`). -/
theorem finalX : ∀ A, (⟨A + 1, 0, 0, 1, 0⟩ : Q) [fm]⊢* ⟨A + 2, 0, 0, 0, 1⟩ := by
  intro A; step fm; step fm; step fm; finish

/-- Full `d`-to-`a` conversion then refill: `(a+1,0,0,D,0) ⊢* (0,0,0,0,2(a+1)+3D)`. -/
theorem dtoaFull : ∀ D a, (⟨a + 1, 0, 0, D, 0⟩ : Q) [fm]⊢* ⟨0, 0, 0, 0, 2 * (a + 1) + 3 * D⟩ := by
  intro D; induction' D using Nat.strongRecOn with D ih; intro a
  rcases D with _ | _ | D
  · have h := drainA (a + 1) 0
    rw [show (0 : ℕ) + 2 * (a + 1) = 2 * (a + 1) + 3 * 0 from by ring] at h
    exact h
  · have h := drainA (a + 2) 1
    rw [show 1 + 2 * (a + 2) = 2 * (a + 1) + 3 * 1 from by ring] at h
    exact stepStar_trans (finalX a) h
  · have h := ih D (by omega) (a + 3)
    rw [show 2 * ((a + 3) + 1) + 3 * D = 2 * (a + 1) + 3 * (D + 2) from by ring] at h
    exact stepStar_trans (roundX a D) h

/-- Odometer macro for `E ≡ 2 (mod 3)`: `E = 3j+2 ↦ E+2 = 3j+4`. -/
theorem macroFalse (j : ℕ) :
    (⟨0, 0, 0, 0, 3 * j + 2⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 0, 3 * j + 4⟩ := by
  have hB : (⟨0, 0, 0, 0, 3 * j + 2⟩ : Q) [fm]⊢* ⟨0, 6 * j + 4, 0, 3 * j + 2, 0⟩ := by
    have h := fillBD (3 * j + 2) 0 0
    rwa [show 0 + 2 * (3 * j + 2) = 6 * j + 4 from by ring,
         show 0 + (3 * j + 2) = 3 * j + 2 from by ring] at h
  have hC : (⟨0, 6 * j + 4, 0, 3 * j + 2, 0⟩ : Q) [fm]⊢* ⟨0, 1, 0, j + 1, 0⟩ := by
    have h := drainC (2 * j + 1) 1 (j + 1)
    rwa [show 1 + 3 * (2 * j + 1) = 6 * j + 4 from by ring,
         show (j + 1) + (2 * j + 1) = 3 * j + 2 from by ring] at h
  have hFull : (⟨1 + 1, 0, 0, j, 0⟩ : Q) [fm]⊢* ⟨0, 0, 0, 0, 3 * j + 4⟩ := by
    have h := dtoaFull j 1
    rwa [show 2 * (1 + 1) + 3 * j = 3 * j + 4 from by ring] at h
  exact stepStar_stepPlus_stepPlus hB
    (stepStar_stepPlus_stepPlus hC (stepPlus_stepStar_stepPlus (preT2 j) hFull))

/-- Odometer macro for `E ≡ 1 (mod 3)`: `E = 3j+4 ↦ E+1 = 3j+5`. -/
theorem macroTrue (j : ℕ) :
    (⟨0, 0, 0, 0, 3 * j + 4⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 0, 3 * j + 5⟩ := by
  have hB : (⟨0, 0, 0, 0, 3 * j + 4⟩ : Q) [fm]⊢* ⟨0, 6 * j + 8, 0, 3 * j + 4, 0⟩ := by
    have h := fillBD (3 * j + 4) 0 0
    rwa [show 0 + 2 * (3 * j + 4) = 6 * j + 8 from by ring,
         show 0 + (3 * j + 4) = 3 * j + 4 from by ring] at h
  have hC : (⟨0, 6 * j + 8, 0, 3 * j + 4, 0⟩ : Q) [fm]⊢* ⟨0, 2, 0, j + 2, 0⟩ := by
    have h := drainC (2 * j + 2) 2 (j + 2)
    rwa [show 2 + 3 * (2 * j + 2) = 6 * j + 8 from by ring,
         show (j + 2) + (2 * j + 2) = 3 * j + 4 from by ring] at h
  have hPre : (⟨0, 2, 0, j + 2, 0⟩ : Q) [fm]⊢⁺ ⟨1, 0, 0, j + 1, 0⟩ := by
    have h := preT1 (j + 1)
    rwa [show (j + 1) + 1 = j + 2 from by ring] at h
  have hFull : (⟨0 + 1, 0, 0, j + 1, 0⟩ : Q) [fm]⊢* ⟨0, 0, 0, 0, 3 * j + 5⟩ := by
    have h := dtoaFull (j + 1) 0
    rwa [show 2 * (0 + 1) + 3 * (j + 1) = 3 * j + 5 from by ring] at h
  exact stepStar_stepPlus_stepPlus hB
    (stepStar_stepPlus_stepPlus hC (stepPlus_stepStar_stepPlus hPre hFull))

/-- Canonical family indexed by `ℕ × Bool`: `false` gives `E ≡ 2`, `true` gives `E ≡ 1`. -/
def Cf : ℕ × Bool → Q := fun p ↦ ⟨0, 0, 0, 0, if p.2 then 3 * p.1 + 4 else 3 * p.1 + 2⟩

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨0, 0, 0, 0, 2⟩ : Q)) (by execute fm 3)
  apply progress_nonhalt_simple (fm := fm) Cf (0, false)
  intro i
  obtain ⟨j, flag⟩ := i
  cases flag with
  | false => exact ⟨(j, true), macroFalse j⟩
  | true => exact ⟨(j + 1, false), macroTrue j⟩

end Sz23_694_unofficial_105
