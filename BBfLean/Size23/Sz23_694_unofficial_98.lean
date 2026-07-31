import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #98: [1/6, 35/2, 4/55, 3/5, 5324/21]

Vector representation:
```
-1 -1  0  0  0
-1  0  1  1  0
 2  0 -1  0 -1
 0  1 -1  0  0
 2 -1  0 -1  3
```

This Fractran program doesn't halt.

## Orbit structure

The reachable orbit runs through the canonical family `(a, 0, 0, d, 3n)` with the
lead register `a ∈ {1, 2}` and `n ≥ 1`.  Each macro-step decomposes into three
phases:

* **Growth phase** (`phaseA2`, rules `R2, R2, R3`): while `e` is positive, `c` and
  `d` grow and `e` drains to `0`, ending in `(0, 0, C, D, 0)`.
* **`c`-drain** (`phaseB`, rule `R4`): the whole of `c` moves into `b`, giving
  `(0, C, 0, D, 0)`.
* **`b`-drain super-round** (`pc1`/`pc2`, rules `R5, R1, R1`): each round spends
  one unit of `d` to remove three units of `b` while pushing `3` into `e`.

Because the accumulated `c` (which becomes `b`) is always `≡ 1` or `2 (mod 3)`, the
`b`-drain always leaves exactly one unit of `a` behind (never landing on the
halting case `b ≡ 0 (mod 3)`), so the machine advances forever:

* `(2, 0, 0, D, 3n) ⊢⁺ (1, 0, 0, D + 5n + 1, 3(n+1))`
* `(1, 0, 0, D, 3n) ⊢⁺ (2, 0, 0, D + 5n,     3(n+1))`

The register `d` grows quadratically, so the machine never halts.

Author: Claude Opus 4.8
Tokens used: 126801
-/

namespace Sz23_694_unofficial_98

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+1, d+1, e⟩
  | ⟨a, b, c+1, d, e+1⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a, b+1, c, d+1, e⟩ => some ⟨a+2, b, c, d, e+3⟩
  | _ => none

/-- Growth phase (`R2, R2, R3` chain): with lead register `2`, `c` and `d` grow
while `e` drains to `0`. -/
theorem phaseA2 : ∀ E C D, (⟨2, 0, C, D, E⟩ : Q) [fm]⊢* ⟨0, 0, C + E + 2, D + 2 * E + 2, 0⟩ := by
  intro E; induction E with
  | zero =>
    intro C D
    step fm; step fm
    rw [show C + 0 + 2 = C + 2 from by ring, show D + 2 * 0 + 2 = D + 2 from by ring]; finish
  | succ E ih =>
    intro C D
    step fm; step fm; step fm
    apply stepStar_trans (ih (C + 1) (D + 2))
    rw [show (C + 1) + E + 2 = C + (E + 1) + 2 from by ring,
      show (D + 2) + 2 * E + 2 = D + 2 * (E + 1) + 2 from by ring]; finish

/-- `c`-drain (`R4` repeated): with `e = 0`, all of `c` moves into `b`. -/
theorem phaseB : ∀ C B D, (⟨0, B, C, D, 0⟩ : Q) [fm]⊢* ⟨0, B + C, 0, D, 0⟩ := by
  intro C; induction C with
  | zero => intro B D; rw [show B + 0 = B from by ring]; finish
  | succ C ih =>
    intro B D
    step fm
    apply stepStar_trans (ih (B + 1) D)
    rw [show (B + 1) + C = B + (C + 1) from by ring]; finish

/-- `b`-drain super-round (`R5, R1, R1`) ending on lead register `1`
(the `b ≡ 2 (mod 3)` case). -/
theorem pc2 : ∀ k d0 e, (⟨0, 3 * k + 2, 0, d0 + k + 1, e⟩ : Q) [fm]⊢⁺ ⟨1, 0, 0, d0, e + 3 * (k + 1)⟩ := by
  intro k; induction k with
  | zero =>
    intro d0 e
    rw [show 3 * 0 + 2 = 2 from by ring, show d0 + 0 + 1 = d0 + 1 from by ring]
    step fm; step fm
    rw [show e + 3 * (0 + 1) = e + 3 from by ring]; finish
  | succ k ih =>
    intro d0 e
    rw [show 3 * (k + 1) + 2 = (3 * k + 2) + 3 from by ring,
      show d0 + (k + 1) + 1 = (d0 + k + 1) + 1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (stepPlus_stepStar (ih d0 (e + 3)))
    rw [show e + 3 * ((k + 1) + 1) = (e + 3) + 3 * (k + 1) from by ring]; finish

/-- `b`-drain super-round (`R5, R1, R1`) ending on lead register `2`
(the `b ≡ 1 (mod 3)` case). -/
theorem pc1 : ∀ k d0 e, (⟨0, 3 * k + 1, 0, d0 + k + 1, e⟩ : Q) [fm]⊢⁺ ⟨2, 0, 0, d0, e + 3 * (k + 1)⟩ := by
  intro k; induction k with
  | zero =>
    intro d0 e
    rw [show 3 * 0 + 1 = 1 from by ring, show d0 + 0 + 1 = d0 + 1 from by ring]
    step fm
    rw [show e + 3 * (0 + 1) = e + 3 from by ring]; finish
  | succ k ih =>
    intro d0 e
    rw [show 3 * (k + 1) + 1 = (3 * k + 1) + 3 from by ring,
      show d0 + (k + 1) + 1 = (d0 + k + 1) + 1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (stepPlus_stepStar (ih d0 (e + 3)))
    rw [show e + 3 * ((k + 1) + 1) = (e + 3) + 3 * (k + 1) from by ring]; finish

/-- Opening (`R2, R3`) for the lead-register-`1` macro. -/
theorem openA1 : ∀ D e, (⟨1, 0, 0, D, e + 1⟩ : Q) [fm]⊢* ⟨2, 0, 0, D + 1, e⟩ := by
  intro D e; step fm; step fm; finish

/-- Macro advance from a lead-register-`2` canonical state. -/
theorem macroA2 (m D : ℕ) :
    (⟨2, 0, 0, D, 3 * m + 3⟩ : Q) [fm]⊢⁺ ⟨1, 0, 0, D + 5 * m + 6, 3 * (m + 1) + 3⟩ := by
  apply stepStar_stepPlus_stepPlus (phaseA2 (3 * m + 3) 0 D)
  rw [show 0 + (3 * m + 3) + 2 = 3 * m + 5 from by ring,
    show D + 2 * (3 * m + 3) + 2 = D + 6 * m + 8 from by ring]
  apply stepStar_stepPlus_stepPlus (phaseB (3 * m + 5) 0 (D + 6 * m + 8))
  rw [show 0 + (3 * m + 5) = 3 * (m + 1) + 2 from by ring,
    show D + 6 * m + 8 = (D + 5 * m + 6) + (m + 1) + 1 from by ring,
    show 3 * (m + 1) + 3 = 0 + 3 * ((m + 1) + 1) from by ring]
  exact pc2 (m + 1) (D + 5 * m + 6) 0

/-- Macro advance from a lead-register-`1` canonical state. -/
theorem macroA1 (m D : ℕ) :
    (⟨1, 0, 0, D, 3 * m + 3⟩ : Q) [fm]⊢⁺ ⟨2, 0, 0, D + 5 * m + 5, 3 * (m + 1) + 3⟩ := by
  rw [show 3 * m + 3 = (3 * m + 2) + 1 from by ring]
  apply stepStar_stepPlus_stepPlus (openA1 D (3 * m + 2))
  apply stepStar_stepPlus_stepPlus (phaseA2 (3 * m + 2) 0 (D + 1))
  rw [show 0 + (3 * m + 2) + 2 = 3 * m + 4 from by ring,
    show (D + 1) + 2 * (3 * m + 2) + 2 = D + 6 * m + 7 from by ring]
  apply stepStar_stepPlus_stepPlus (phaseB (3 * m + 4) 0 (D + 6 * m + 7))
  rw [show 0 + (3 * m + 4) = 3 * (m + 1) + 1 from by ring,
    show D + 6 * m + 7 = (D + 5 * m + 5) + (m + 1) + 1 from by ring,
    show 3 * (m + 1) + 3 = 0 + 3 * ((m + 1) + 1) from by ring]
  exact pc1 (m + 1) (D + 5 * m + 5) 0

/-- The machine does not halt. -/
theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨2, 0, 0, 0, 3⟩) (by execute fm 3)
  apply progress_nonhalt
    (fun q => ∃ D m, q = (⟨2, 0, 0, D, 3 * m + 3⟩ : Q) ∨ q = (⟨1, 0, 0, D, 3 * m + 3⟩ : Q))
  · rintro q ⟨D, m, hq | hq⟩
    · subst hq; exact ⟨_, ⟨D + 5 * m + 6, m + 1, Or.inr rfl⟩, macroA2 m D⟩
    · subst hq; exact ⟨_, ⟨D + 5 * m + 5, m + 1, Or.inl rfl⟩, macroA1 m D⟩
  · exact ⟨0, 0, Or.inl rfl⟩

end Sz23_694_unofficial_98
