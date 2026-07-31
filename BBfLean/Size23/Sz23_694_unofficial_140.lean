import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #140: [11/105, 4/3, 15/22, 7/2, 297/7]

Vector representation:
```
 0 -1 -1 -1  1
 2 -1  0  0  0
-1  1  1  0 -1
-1  0  0  1  0
 0  3  0 -1  1
```

This Fractran program does NOT halt.

## Orbit structure

The reachable orbit runs through the canonical family `(0, 0, c, D, 0)` (registers
`a`, `b`, `e` empty). Naively tracking `c` alone gives a Collatz-like, two-regime
map, but the family is clean once we carry the growing register `D`: writing
`D = 4·m + r` with `r ∈ {1, 3}` and `c = 3·m + e + 2` (slack `e ≥ 0`), every
canonical state advances by a uniform macro to another canonical state:

* `r = 1` : `(0,0,3m+e+2,4m+1,0) ⊢⁺ (0,0,4m+e+3,4m+7,0)` (new `r = 3`),
* `r = 3` : `(0,0,3m+e+2,4m+3,0) ⊢⁺ (0,0,4m+e+3,4m+5,0)` (new `r = 1`).

In both cases `m ↦ m + 1`, `e ↦ m + e - 2` and `r` toggles `1 ↔ 3`. So `D` stays
odd forever (it never reaches the `D ≡ 0 (mod 4)` classes where the machine could
die), `m` and hence the size register `c` grow without bound, and the invariant
`m ≥ 2`, `e ≥ 0` is preserved. The machine therefore runs forever.

## Proof structure

Each macro decomposes into four reusable phases: `phase1` (the `R5,R1,R1,R1`
drain super-block, repeated `m` times), a short residue-specific tail, `phase2`
(the `R3,R2` growth chain that turns the accumulator `e`-register back into `a`
and `c`), and `phase3` (the `R4` drain of `a` into `D`). `macroA`/`macroB`
assemble these; `progress_nonhalt` turns the covered transition table into
`¬halts` after a 217-step opening to the first canonical state `(0,0,14,17,0)`.

Author: Claude Opus 4.8
Tokens used: 175607
-/

namespace Sz23_694_unofficial_140

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d+1, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d, e+1⟩ => some ⟨a, b+1, c+1, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+3, c, d, e+1⟩
  | _ => none

/-- Drain super-block (`R5, R1, R1, R1`) repeated `k` times: each block moves 3
units of `c` and 4 units of `d` into the accumulator `e`. -/
theorem phase1 : ∀ k c d e, (⟨0, 0, c + 3*k, d + 4*k, e⟩ : Q) [fm]⊢* ⟨0, 0, c, d, e + 4*k⟩ := by
  intro k
  induction k with
  | zero =>
    intro c d e
    rw [show c + 3*0 = c from by ring, show d + 4*0 = d from by ring,
        show e + 4*0 = e from by ring]; finish
  | succ k ih =>
    intro c d e
    rw [show c + 3*(k+1) = (c + 3*k) + 3 from by ring,
        show d + 4*(k+1) = (d + 4*k) + 4 from by ring]
    step fm; step fm; step fm; step fm
    apply stepStar_trans (ih c d (e+4))
    rw [show e + 4 + 4*k = e + 4*(k+1) from by ring]; finish

/-- Growth chain (`R3, R2` repeated): with `d = 0`, every unit of the accumulator
`e` is turned into one unit of `a` and one unit of `c`. -/
theorem phase2 : ∀ K a c, (⟨a+1, 0, c, 0, K⟩ : Q) [fm]⊢* ⟨a+1+K, 0, c+K, 0, 0⟩ := by
  intro K
  induction K with
  | zero =>
    intro a c
    rw [show a+1+0 = a+1 from by ring, show c+0 = c from by ring]; finish
  | succ K ih =>
    intro a c
    step fm; step fm
    apply stepStar_trans (ih (a+1) (c+1))
    rw [show a+1+1+K = a+1+(K+1) from by ring, show c+1+K = c+(K+1) from by ring]; finish

/-- `a`-drain (`R4` repeated): all of `a` is moved into `d`. -/
theorem phase3 : ∀ A c d, (⟨A, 0, c, d, 0⟩ : Q) [fm]⊢* ⟨0, 0, c, d+A, 0⟩ := by
  intro A
  induction A with
  | zero => intro c d; rw [show d+0 = d from by ring]; finish
  | succ A ih =>
    intro c d
    step fm
    apply stepStar_trans (ih c (d+1))
    rw [show d+1+A = d+(A+1) from by ring]; finish

/-- Canonical advance for `D = 4m+1`: `(0,0,3m+e+2,4m+1,0) ⊢⁺ (0,0,4m+e+3,4m+7,0)`. -/
theorem macroA : ∀ m e, (⟨0, 0, 3*m + e + 2, 4*m + 1, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 4*m + e + 3, 4*m + 7, 0⟩ := by
  intro m e
  rw [show 3*m + e + 2 = (e+2) + 3*m from by ring, show 4*m + 1 = 1 + 4*m from by ring]
  apply stepStar_stepPlus_stepPlus (phase1 m (e+2) 1 0)
  rw [show (0:ℕ) + 4*m = 4*m from by ring]
  step fm; step fm; step fm; step fm
  apply stepStar_trans (phase2 (4*m+1) 5 (e+2))
  rw [show 5+1+(4*m+1) = 4*m+7 from by ring, show (e+2)+(4*m+1) = 4*m+e+3 from by ring]
  apply stepStar_trans (phase3 (4*m+7) (4*m+e+3) 0)
  rw [show (0:ℕ)+(4*m+7) = 4*m+7 from by ring]; finish

/-- Canonical advance for `D = 4m+3`: `(0,0,3m+e+2,4m+3,0) ⊢⁺ (0,0,4m+e+3,4m+5,0)`. -/
theorem macroB : ∀ m e, (⟨0, 0, 3*m + e + 2, 4*m + 3, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 4*m + e + 3, 4*m + 5, 0⟩ := by
  intro m e
  rw [show 3*m + e + 2 = (e+2) + 3*m from by ring, show 4*m + 3 = 3 + 4*m from by ring]
  apply stepStar_stepPlus_stepPlus (phase1 m (e+2) 3 0)
  rw [show (0:ℕ) + 4*m = 4*m from by ring]
  step fm; step fm; step fm; step fm
  apply stepStar_trans (phase2 (4*m+3) 1 e)
  rw [show 1+1+(4*m+3) = 4*m+5 from by ring, show e+(4*m+3) = 4*m+e+3 from by ring]
  apply stepStar_trans (phase3 (4*m+5) (4*m+e+3) 0)
  rw [show (0:ℕ)+(4*m+5) = 4*m+5 from by ring]; finish

/-- Opening: `c₀` reaches the first canonical state `(0,0,14,17,0)`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 14, 17, 0⟩ : Q) := by
  execute fm 217

/-- The machine does not halt. -/
theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨0, 0, 14, 17, 0⟩ : Q)) bootstrap
  apply progress_nonhalt
    (fun q => ∃ c D, (∃ m e, 2 ≤ m ∧ c = 3*m + e + 2 ∧ (D = 4*m + 1 ∨ D = 4*m + 3)) ∧
      q = (⟨0, 0, c, D, 0⟩ : Q))
  · rintro q ⟨c, D, ⟨m, e, hm, rfl, (rfl | rfl)⟩, rfl⟩
    · exact ⟨⟨0, 0, 4*m+e+3, 4*m+7, 0⟩,
        ⟨4*m+e+3, 4*m+7, ⟨m+1, m+e-2, by omega, by omega, Or.inr (by omega)⟩, rfl⟩,
        macroA m e⟩
    · exact ⟨⟨0, 0, 4*m+e+3, 4*m+5, 0⟩,
        ⟨4*m+e+3, 4*m+5, ⟨m+1, m+e-2, by omega, by omega, Or.inl (by omega)⟩, rfl⟩,
        macroB m e⟩
  · exact ⟨14, 17, ⟨4, 0, by omega, by omega, Or.inl (by omega)⟩, rfl⟩

end Sz23_694_unofficial_140
