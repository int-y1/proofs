import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #107: [1/6, 4/35, 25/2, 33/5, 21/11, 5/3]

Vector representation:
```
-1 -1  0  0  0
 2  0 -1 -1  0
-1  0  2  0  0
 0  1 -1  0  1
 0  1  0  1 -1
 0 -1  1  0  0
```

This Fractran program doesn't halt.

The orbit funnels into the canonical family `(0,0,c,0,0)`. From such a state the
machine unpacks `c` into `b,e` (rule R4), moves `e` into `d` (R5), then drains the
`(b,d)` pair by repeated `R6,R2,R1,R1` super-rounds followed by a short tail, landing
on the next canonical state. The induced map is a clean base-3 odometer:
`c ≡ 1 (mod 3) ↦ c+1`, `c ≡ 2 (mod 3) ↦ c+2`, while `c ≡ 0 (mod 3)` would halt.
Starting from `c₀ ⊢ (0,0,2,0,0)` the value `c` stays in residues `{1,2} (mod 3)`
forever (2 → 4 → 5 → 7 → 8 → …), never reaching a multiple of 3, so it never halts.
We track the reachable `≡ 2 (mod 3)` subfamily `C m = (0,0,3m+2,0,0)` and prove
`C m ⊢⁺ C (m+1)` as a composition of the two odometer macros.

Author: Claude Opus 4.8
Tokens used: 110461
-/

namespace Sz23_694_unofficial_107

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+2, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b+1, c, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b+1, c, d+1, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | _ => none

/-- Phase A: unpack `c` into `b` and `e` via rule R4. -/
theorem phaseA : ∀ c b e, (⟨0, b, c, 0, e⟩ : Q) [fm]⊢* ⟨0, b + c, 0, 0, e + c⟩ := by
  intro c
  induction' c with c ih <;> intro b e
  · finish
  · step fm
    have h := ih (b + 1) (e + 1)
    rwa [show b + (c + 1) = (b + 1) + c from by ring,
      show e + (c + 1) = (e + 1) + c from by ring]

/-- Phase B: move `e` into `d` via rule R5. -/
theorem phaseB : ∀ e b d, (⟨0, b, 0, d, e⟩ : Q) [fm]⊢* ⟨0, b + e, 0, d + e, 0⟩ := by
  intro e
  induction' e with e ih <;> intro b d
  · finish
  · step fm
    have h := ih (b + 1) (d + 1)
    rwa [show b + (e + 1) = (b + 1) + e from by ring,
      show d + (e + 1) = (d + 1) + e from by ring]

/-- One `R6,R2,R1,R1` super-round: reduce `(b,d)` by `(3,1)`. -/
theorem superround : ∀ b d, (⟨0, b + 3, 0, d + 1, 0⟩ : Q) [fm]⊢* ⟨0, b, 0, d, 0⟩ := by
  intro b d
  step fm
  step fm
  step fm
  step fm
  finish

/-- Iterated super-round: reduce `(b,d)` by `(3k, k)`. -/
theorem superiter : ∀ k b d, (⟨0, b + 3 * k, 0, d + k, 0⟩ : Q) [fm]⊢* ⟨0, b, 0, d, 0⟩ := by
  intro k
  induction' k with k ih <;> intro b d
  · finish
  · have h1 : (⟨0, b + 3 * (k + 1), 0, d + (k + 1), 0⟩ : Q) [fm]⊢* ⟨0, b + 3 * k, 0, d + k, 0⟩ := by
      rw [show b + 3 * (k + 1) = (b + 3 * k) + 3 from by ring,
        show d + (k + 1) = (d + k) + 1 from by ring]
      exact superround (b + 3 * k) (d + k)
    exact stepStar_trans h1 (ih b d)

/-- Middle drain: `(a,0,c,d,0)` with `a+c ≥ 1` drains to `(0,0,2a+c+3d,0,0)`.
The quantity `2a+c+3d` is conserved; termination is via the measure `4d+a`. -/
theorem middrain : ∀ N M a c d, 4 * d + a = N → 2 * a + c + 3 * d = M → 1 ≤ a + c →
    (⟨a, 0, c, d, 0⟩ : Q) [fm]⊢* ⟨0, 0, M, 0, 0⟩ := by
  intro N
  induction' N using Nat.strongRecOn with N ih
  intro M a c d hN hM hac
  rcases d with _ | d'
  · rcases a with _ | a'
    · have hMc : M = c := by omega
      subst hMc
      finish
    · step fm
      exact ih a' (by omega) M a' (c + 2) 0 (by omega) (by omega) (by omega)
  · rcases c with _ | c'
    · rcases a with _ | a'
      · exact absurd hac (by omega)
      · step fm
        exact ih (4 * (d' + 1) + a') (by omega) M a' 2 (d' + 1) (by omega) (by omega) (by omega)
    · step fm
      exact ih (4 * d' + (a + 2)) (by omega) M (a + 2) c' d' (by omega) (by omega) (by omega)

/-- Tail for the `≡ 2` case: `(0,1,0,d+1,0) ⊢⁺ (0,0,3d+4,0,0)`. -/
theorem tail1 : ∀ d, (⟨0, 1, 0, d + 1, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 3 * d + 4, 0, 0⟩ := by
  intro d
  have hdrain := middrain (4 * d + 2) (3 * d + 4) 2 0 d (by ring) (by ring) (by omega)
  step fm
  step fm
  exact hdrain

/-- Tail for the `≡ 1` case: `(0,2,0,d+1,0) ⊢⁺ (0,0,3d+2,0,0)`. -/
theorem tail2 : ∀ d, (⟨0, 2, 0, d + 1, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 3 * d + 2, 0, 0⟩ := by
  intro d
  have hdrain := middrain (4 * d + 1) (3 * d + 2) 1 0 d (by ring) (by ring) (by omega)
  step fm
  step fm
  step fm
  exact hdrain

/-- Odometer macro on `c ≡ 2 (mod 3)`: `(0,0,3m+2,0,0) ⊢⁺ (0,0,3m+4,0,0)`. -/
theorem macro2 : ∀ m, (⟨0, 0, 3 * m + 2, 0, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 3 * m + 4, 0, 0⟩ := by
  intro m
  have hA : (⟨0, 0, 3 * m + 2, 0, 0⟩ : Q) [fm]⊢* ⟨0, 3 * m + 2, 0, 0, 3 * m + 2⟩ := by
    have h := phaseA (3 * m + 2) 0 0
    simpa only [Nat.zero_add] using h
  have hB : (⟨0, 3 * m + 2, 0, 0, 3 * m + 2⟩ : Q) [fm]⊢* ⟨0, 6 * m + 4, 0, 3 * m + 2, 0⟩ := by
    have h := phaseB (3 * m + 2) (3 * m + 2) 0
    rw [show (3 * m + 2) + (3 * m + 2) = 6 * m + 4 from by ring, Nat.zero_add] at h
    exact h
  have hC : (⟨0, 6 * m + 4, 0, 3 * m + 2, 0⟩ : Q) [fm]⊢* ⟨0, 1, 0, m + 1, 0⟩ := by
    have h := superiter (2 * m + 1) 1 (m + 1)
    rw [show 1 + 3 * (2 * m + 1) = 6 * m + 4 from by ring,
      show (m + 1) + (2 * m + 1) = 3 * m + 2 from by ring] at h
    exact h
  exact stepStar_stepPlus_stepPlus (stepStar_trans hA (stepStar_trans hB hC)) (tail1 m)

/-- Odometer macro on `c ≡ 1 (mod 3)`: `(0,0,3m+1,0,0) ⊢⁺ (0,0,3m+2,0,0)`. -/
theorem macro1 : ∀ m, (⟨0, 0, 3 * m + 1, 0, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 3 * m + 2, 0, 0⟩ := by
  intro m
  have hA : (⟨0, 0, 3 * m + 1, 0, 0⟩ : Q) [fm]⊢* ⟨0, 3 * m + 1, 0, 0, 3 * m + 1⟩ := by
    have h := phaseA (3 * m + 1) 0 0
    simpa only [Nat.zero_add] using h
  have hB : (⟨0, 3 * m + 1, 0, 0, 3 * m + 1⟩ : Q) [fm]⊢* ⟨0, 6 * m + 2, 0, 3 * m + 1, 0⟩ := by
    have h := phaseB (3 * m + 1) (3 * m + 1) 0
    rw [show (3 * m + 1) + (3 * m + 1) = 6 * m + 2 from by ring, Nat.zero_add] at h
    exact h
  have hC : (⟨0, 6 * m + 2, 0, 3 * m + 1, 0⟩ : Q) [fm]⊢* ⟨0, 2, 0, m + 1, 0⟩ := by
    have h := superiter (2 * m) 2 (m + 1)
    rw [show 2 + 3 * (2 * m) = 6 * m + 2 from by ring,
      show (m + 1) + 2 * m = 3 * m + 1 from by ring] at h
    exact h
  exact stepStar_stepPlus_stepPlus (stepStar_trans hA (stepStar_trans hB hC)) (tail2 m)

/-- The canonical cycle: `(0,0,3m+2,0,0) ⊢⁺ (0,0,3(m+1)+2,0,0)`. -/
theorem cycle : ∀ m, (⟨0, 0, 3 * m + 2, 0, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 3 * (m + 1) + 2, 0, 0⟩ := by
  intro m
  have h1 := macro1 (m + 1)
  rw [show 3 * (m + 1) + 1 = 3 * m + 4 from by ring] at h1
  exact stepPlus_trans (macro2 m) h1

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨0, 0, 2, 0, 0⟩) (by execute fm 1)
  apply progress_nonhalt_simple (fm := fm) (A := ℕ) (fun m ↦ ⟨0, 0, 3 * m + 2, 0, 0⟩) 0
  intro m
  exact ⟨m + 1, cycle m⟩

end Sz23_694_unofficial_107
