import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #110: [1/6, 4/35, 25/2, 99/5, 7/11, 5/3]

Vector representation:
```
-1 -1  0  0  0
 2  0 -1 -1  0
-1  0  2  0  0
 0  2 -1  0  1
 0  0  0  1 -1
 0 -1  1  0  0
```

This Fractran program doesn't halt.

The orbit is recurrent on the canonical family `C = (0, 0, c, 0, 0)`. Each canonical
state runs through four phases: an `R4` fill `(0,0,c,0,0) ⊢* (0,2c,0,0,c)`, an `R5`
fill `(0,2c,0,0,c) ⊢* (0,2c,0,c,0)`, an `R6/R2/R1/R1` drain that peels `(3,1)` off
`(b,d)` until `b < 3`, and a residue-specific bridge into a `d`-to-`c` conversion
obeying the invariant `(a,0,c,D,0) ⊢* (0,0,2a+c+3D,0,0)`. The induced map is a clean
odometer `c ↦ c+2` when `c ≡ 2 (mod 3)` and `c ↦ c+1` when `c ≡ 1 (mod 3)`, so `c`
runs monotonically through every natural not divisible by 3 and the machine never halts.

Author: Claude Code (Opus 4.8)
Tokens used: 145320
-/

namespace Sz23_694_unofficial_110

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+2, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b+2, c, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | _ => none

/-- `R2` step (with `b = 0`), generic over the symbolic register `a`. -/
theorem sR2 (a c d e : ℕ) : (⟨a, 0, c+1, d+1, e⟩ : Q) [fm]⊢ ⟨a+2, 0, c, d, e⟩ := by
  cases a <;> rfl

/-- `R3` step out of a fully-drained `c` (with `b = 0`, `c = 0`). -/
theorem sR3 (a d e : ℕ) : (⟨a+1, 0, 0, d, e⟩ : Q) [fm]⊢ ⟨a, 0, 2, d, e⟩ := rfl

/-- `R3` step generic over the symbolic register `c` (with `b = 0`, `d = 0`). -/
theorem sR3c (a c : ℕ) : (⟨a+1, 0, c, 0, 0⟩ : Q) [fm]⊢ ⟨a, 0, c+2, 0, 0⟩ := by
  cases c <;> rfl

/-- `R3` chain: drain register `a` into `c` (2 each) when `d = e = 0`. -/
theorem r3chain : ∀ a c, (⟨a, 0, c, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, c + 2 * a, 0, 0⟩ := by
  intro a; induction a with
  | zero => intro c; rw [show c + 2 * 0 = c from by ring]; exists 0
  | succ a ih =>
    intro c
    have h := ih (c + 2)
    rw [show (c + 2) + 2 * a = c + 2 * (a + 1) from by ring] at h
    exact stepStar_trans (step_stepStar (sR3c a c)) h

/-- The `d`-to-`c` conversion, obeying the invariant `2a + c + 3D`. Valid whenever the
subsystem cannot get stuck in the halting state `(0,0,0,D,0)`, i.e. `0 < a + c`. -/
theorem drain : ∀ D a c, 0 < a + c →
    (⟨a, 0, c, D, 0⟩ : Q) [fm]⊢* ⟨0, 0, 2 * a + c + 3 * D, 0, 0⟩ := by
  intro D; induction D with
  | zero =>
    intro a c _
    have h := r3chain a c
    rwa [show 2 * a + c + 3 * 0 = c + 2 * a from by ring]
  | succ D ih =>
    intro a c hac
    rcases c with _ | c'
    · obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      have h := ih (a' + 2) 1 (by omega)
      rw [show 2 * (a' + 2) + 1 + 3 * D = 2 * (a' + 1) + 0 + 3 * (D + 1) from by ring] at h
      exact stepStar_trans (step_stepStar (sR3 a' (D + 1) 0))
        (stepStar_trans (step_stepStar (sR2 a' 1 D 0)) h)
    · have h := ih (a + 2) c' (by omega)
      rw [show 2 * (a + 2) + c' + 3 * D = 2 * a + (c' + 1) + 3 * (D + 1) from by ring] at h
      exact stepStar_trans (step_stepStar (sR2 a c' D 0)) h

/-- Phase A (`R4`): convert all of `c` into `b` (2 each) and `e` (1 each). -/
theorem fillB : ∀ c b e, (⟨0, b, c, 0, e⟩ : Q) [fm]⊢* ⟨0, b + 2 * c, 0, 0, e + c⟩ := by
  intro c; induction c with
  | zero => intro b e; rw [show b + 2 * 0 = b from by ring, show e + 0 = e from by ring]; exists 0
  | succ c ih =>
    intro b e
    step fm
    apply stepStar_trans (ih (b + 2) (e + 1))
    rw [show (b + 2) + 2 * c = b + 2 * (c + 1) from by ring,
        show (e + 1) + c = e + (c + 1) from by ring]; finish

/-- Phase B (`R5`): convert all of `e` into `d`. -/
theorem fillD : ∀ e b d, (⟨0, b, 0, d, e⟩ : Q) [fm]⊢* ⟨0, b, 0, d + e, 0⟩ := by
  intro e; induction e with
  | zero => intro b d; rw [show d + 0 = d from by ring]; exists 0
  | succ e ih =>
    intro b d
    step fm
    apply stepStar_trans (ih b (d + 1))
    rw [show (d + 1) + e = d + (e + 1) from by ring]; finish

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

/-- Bridge for `b`-residue 1 (`R6/R2`) then the `d`-to-`c` conversion. -/
theorem tailA : ∀ d, (⟨0, 1, 0, d + 1, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 3 * d + 4, 0, 0⟩ := by
  intro d
  step fm; step fm
  have h := drain d 2 0 (by omega)
  rw [show 2 * 2 + 0 + 3 * d = 3 * d + 4 from by ring] at h
  exact h

/-- Bridge for `b`-residue 2 (`R6/R2/R1/R3`) then the `d`-to-`c` conversion. -/
theorem tailB : ∀ d, (⟨0, 2, 0, d + 1, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 3 * d + 2, 0, 0⟩ := by
  intro d
  step fm; step fm; step fm; step fm
  have h := drain d 0 2 (by omega)
  rw [show 2 * 0 + 2 + 3 * d = 3 * d + 2 from by ring] at h
  exact h

/-- Odometer macro for `c ≡ 2 (mod 3)`: `c = 3m+2 ↦ c+2 = 3m+4`. -/
theorem macroA (m : ℕ) : (⟨0, 0, 3 * m + 2, 0, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 3 * m + 4, 0, 0⟩ := by
  have hB : (⟨0, 0, 3 * m + 2, 0, 0⟩ : Q) [fm]⊢* ⟨0, 6 * m + 4, 0, 0, 3 * m + 2⟩ := by
    have h := fillB (3 * m + 2) 0 0
    rwa [show 0 + 2 * (3 * m + 2) = 6 * m + 4 from by ring,
         show 0 + (3 * m + 2) = 3 * m + 2 from by ring] at h
  have hD : (⟨0, 6 * m + 4, 0, 0, 3 * m + 2⟩ : Q) [fm]⊢* ⟨0, 6 * m + 4, 0, 3 * m + 2, 0⟩ := by
    have h := fillD (3 * m + 2) (6 * m + 4) 0
    rwa [show 0 + (3 * m + 2) = 3 * m + 2 from by ring] at h
  have hC : (⟨0, 6 * m + 4, 0, 3 * m + 2, 0⟩ : Q) [fm]⊢* ⟨0, 1, 0, m + 1, 0⟩ := by
    have h := drainC (2 * m + 1) 1 (m + 1)
    rwa [show 1 + 3 * (2 * m + 1) = 6 * m + 4 from by ring,
         show (m + 1) + (2 * m + 1) = 3 * m + 2 from by ring] at h
  exact stepStar_stepPlus_stepPlus hB
    (stepStar_stepPlus_stepPlus hD (stepStar_stepPlus_stepPlus hC (tailA m)))

/-- Odometer macro for `c ≡ 1 (mod 3)`: `c = 3m+4 ↦ c+1 = 3m+5`. -/
theorem macroB (m : ℕ) : (⟨0, 0, 3 * m + 4, 0, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 3 * m + 5, 0, 0⟩ := by
  have hB : (⟨0, 0, 3 * m + 4, 0, 0⟩ : Q) [fm]⊢* ⟨0, 6 * m + 8, 0, 0, 3 * m + 4⟩ := by
    have h := fillB (3 * m + 4) 0 0
    rwa [show 0 + 2 * (3 * m + 4) = 6 * m + 8 from by ring,
         show 0 + (3 * m + 4) = 3 * m + 4 from by ring] at h
  have hD : (⟨0, 6 * m + 8, 0, 0, 3 * m + 4⟩ : Q) [fm]⊢* ⟨0, 6 * m + 8, 0, 3 * m + 4, 0⟩ := by
    have h := fillD (3 * m + 4) (6 * m + 8) 0
    rwa [show 0 + (3 * m + 4) = 3 * m + 4 from by ring] at h
  have hC : (⟨0, 6 * m + 8, 0, 3 * m + 4, 0⟩ : Q) [fm]⊢* ⟨0, 2, 0, m + 2, 0⟩ := by
    have h := drainC (2 * m + 2) 2 (m + 2)
    rwa [show 2 + 3 * (2 * m + 2) = 6 * m + 8 from by ring,
         show (m + 2) + (2 * m + 2) = 3 * m + 4 from by ring] at h
  have hT : (⟨0, 2, 0, m + 2, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 3 * m + 5, 0, 0⟩ := by
    have h := tailB (m + 1)
    rwa [show (m + 1) + 1 = m + 2 from by ring, show 3 * (m + 1) + 2 = 3 * m + 5 from by ring] at h
  exact stepStar_stepPlus_stepPlus hB
    (stepStar_stepPlus_stepPlus hD (stepStar_stepPlus_stepPlus hC hT))

/-- Canonical family indexed by `ℕ × Bool`: `false` gives `c ≡ 2`, `true` gives `c ≡ 1`. -/
def Cf : ℕ × Bool → Q := fun p ↦ ⟨0, 0, if p.2 then 3 * p.1 + 4 else 3 * p.1 + 2, 0, 0⟩

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨0, 0, 2, 0, 0⟩ : Q)) (by execute fm 1)
  apply progress_nonhalt_simple (fm := fm) Cf (0, false)
  intro i
  obtain ⟨m, flag⟩ := i
  cases flag with
  | false => exact ⟨(m, true), macroA m⟩
  | true => exact ⟨(m + 1, false), macroB m⟩

end Sz23_694_unofficial_110
