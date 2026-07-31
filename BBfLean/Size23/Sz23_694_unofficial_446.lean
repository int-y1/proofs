import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #446: [63/10, 33/2, 8/77, 5/9, 7/3]

Vector representation:
```
-1  2 -1  1  0
-1  1  0  0  1
 3  0  0 -1 -1
 0 -2  1  0  0
 0 -1  0  1  0
```

This Fractran program doesn't halt.

The orbit is recurrent on the canonical family `C(m,f) = (0, 2m+1, 0, 0, f+1)` (register
`b` always odd, register `e` always positive). From a canonical state, `R4` folds `b`
down to `1` while filling `c` with `m`, then `R5`/`R3` set up the state `(3,0,m,0,f)`. A
"grind" phase built from `R1` (transfer `c` into `d`, `a → 0`), `R2` (drain leftover `a`
into `e`), and `R3` (refill `a := 3`, consuming one `d` and one `e`) then drains `a`, `c`
and `d` to zero while conserving `a+c+2d+e` and `b+3c+d-e`. The grind decreases the
measure `2a+5c+6d+e` by one per step, and the invariant `c+d ≤ e` (equivalently `f ≥ m`)
keeps `e` positive so it never stalls, landing on the next canonical state. The induced map
is `m ↦ 2m+1`, `f ↦ f+m+2`, with `f ≥ m` preserved (`f'-m' = (f-m)+1`), so both indices
grow without bound and the machine never halts.

Author: Claude
Tokens used: 122306
-/

namespace Sz23_694_unofficial_446

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b, c+1, d, e⟩ => some ⟨a, b+2, c, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d, e+1⟩
  | ⟨a, b, c, d+1, e+1⟩ => some ⟨a+3, b, c, d, e⟩
  | ⟨a, b+2, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | _ => none

/-- `R4` chain: fold `2*k` units of `b` into `c` (each `R4` moves `2` from `b` to `1` of `c`). -/
theorem r4chain : ∀ e k b c, (⟨0, b + 2 * k, c, 0, e⟩ : Q) [fm]⊢* ⟨0, b, c + k, 0, e⟩ := by
  intro e k
  induction k with
  | zero => intro b c; rw [show b + 2 * 0 = b from by ring, show c + 0 = c from by ring]; exists 0
  | succ k ih =>
    intro b c
    rw [show b + 2 * (k + 1) = (b + 2 * k) + 2 from by ring]
    step fm
    apply stepStar_trans (ih b (c + 1))
    rw [show (c + 1) + k = c + (k + 1) from by ring]; finish

/-- Phase A: bootstrap a canonical state into the grinding start state `(3,0,m,0,f)`. -/
theorem phaseA : ∀ m f, (⟨0, 2 * m + 1, 0, 0, f + 1⟩ : Q) [fm]⊢⁺ ⟨3, 0, m, 0, f⟩ := by
  intro m f
  have h := r4chain (f + 1) m 1 0
  rw [show (1 : ℕ) + 2 * m = 2 * m + 1 from by ring, show 0 + m = m from by ring] at h
  apply stepStar_stepPlus_stepPlus h
  step fm; step fm; finish

/-- The grinding phase (`R1`/`R2`/`R3` only). Drains `a`, `c`, `d` to zero, conserving
`a+c+2d+e` and `b+3c+d-e`; the invariant `c+d ≤ e` keeps `e > 0` so it never stalls. -/
theorem grind : ∀ (M a b c d e : ℕ), 2 * a + 5 * c + 6 * d + e = M → c + d ≤ e →
    (1 ≤ a ∨ 1 ≤ d ∨ c = 0) →
    (⟨a, b, c, d, e⟩ : Q) [fm]⊢* ⟨0, a + b + 4 * c + 3 * d, 0, 0, a + c + 2 * d + e⟩ := by
  intro M
  induction' M using Nat.strongRecOn with M ih
  intro a b c d e hM hcd hadc
  rcases a with _ | a
  · rcases d with _ | d
    · have hc : c = 0 := by omega
      subst hc
      rw [show 0 + b + 4 * 0 + 3 * 0 = b from by ring, show (0 : ℕ) + 0 + 2 * 0 + e = e from by ring]
      finish
    · rcases e with _ | e
      · exact absurd hcd (by omega)
      · step fm
        rw [show 0 + b + 4 * c + 3 * (d + 1) = 3 + b + 4 * c + 3 * d from by ring,
            show 0 + c + 2 * (d + 1) + (e + 1) = 3 + c + 2 * d + e from by ring]
        exact ih (6 + 5 * c + 6 * d + e) (by omega) 3 b c d e (by ring) (by omega) (by omega)
  · rcases c with _ | c
    · step fm
      rw [show (a + 1) + b + 4 * 0 + 3 * d = a + (b + 1) + 4 * 0 + 3 * d from by ring,
          show (a + 1) + 0 + 2 * d + e = a + 0 + 2 * d + (e + 1) from by ring]
      exact ih (2 * a + 6 * d + (e + 1)) (by omega) a (b + 1) 0 d (e + 1) (by ring) (by omega) (by omega)
    · step fm
      rw [show (a + 1) + b + 4 * (c + 1) + 3 * d = a + (b + 2) + 4 * c + 3 * (d + 1) from by ring,
          show (a + 1) + (c + 1) + 2 * d + e = a + c + 2 * (d + 1) + e from by ring]
      exact ih (2 * a + 5 * c + 6 * (d + 1) + e) (by omega) a (b + 2) c (d + 1) e (by ring) (by omega) (by omega)

/-- Canonical macro: `C(m,f) ⊢⁺ C(2m+1, f+m+2)` provided `m ≤ f`. -/
theorem macroStep : ∀ m f, m ≤ f →
    (⟨0, 2 * m + 1, 0, 0, f + 1⟩ : Q) [fm]⊢⁺ ⟨0, 2 * (2 * m + 1) + 1, 0, 0, (f + m + 2) + 1⟩ := by
  intro m f hmf
  have hG := grind (6 + 5 * m + f) 3 0 m 0 f (by ring) (by omega) (by omega)
  rw [show 3 + 0 + 4 * m + 3 * 0 = 2 * (2 * m + 1) + 1 from by ring,
      show 3 + m + 2 * 0 + f = (f + m + 2) + 1 from by ring] at hG
  exact stepPlus_stepStar_stepPlus (phaseA m f) hG

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨0, 1, 0, 0, 1⟩ : Q)) (by execute fm 1)
  apply progress_nonhalt (fm := fm)
    (P := fun q ↦ ∃ m f, q = (⟨0, 2 * m + 1, 0, 0, f + 1⟩ : Q) ∧ m ≤ f)
  · intro q ⟨m, f, hq, hmf⟩
    subst hq
    exact ⟨_, ⟨2 * m + 1, f + m + 2, rfl, by omega⟩, macroStep m f hmf⟩
  · exact ⟨0, 0, rfl, by omega⟩

end Sz23_694_unofficial_446
