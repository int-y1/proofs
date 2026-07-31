import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #387: [5/6, 392/55, 77/2, 3/7, 4/11]

Vector representation:
```
-1 -1  1  0  0
 3  0 -1  2 -1
-1  0  0  1  1
 0  1  0 -1  0
 2  0  0  0 -1
```

This Fractran program doesn't halt. Writing the state as `(a,b,c,d,e)`, the orbit
funnels into the canonical family `(0,0,0,d,e)` with `1 ≤ e` and `d + 2 ≤ 3*e`, and
one macro-cycle sends `(0,0,0,d,e) ⊢⁺ (0,0,0,4*d+2, d+e+1)`. The cycle first empties
`d` into `b` (rule R4), fires R5 once to seed `a`, then runs a coupled drain of rules
R1/R2/R3: this drain strictly decreases the measure `M = a+4*b+4*c` by one per step
while preserving the linear quantities `a+4*b+5*c+d` and `a+b+2*c+e`, so it always
lands on the next canonical state. The guard `a+3*e ≥ b+1` (equivalent to `d+2 ≤ 3*e`
at the canonical state) keeps the register `e` positive throughout the drain, which is
exactly what prevents the machine from ever reaching a dead state. Since `e` grows
without bound (`e ↦ d+e+1`), the program runs forever.

Author: Claude
Tokens used: 178174
-/

namespace Sz23_694_unofficial_387

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c+1, d, e+1⟩ => some ⟨a+3, b, c, d+2, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+1, e+1⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a+2, b, c, d, e⟩
  | _ => none

/-- Rule R4 chain: move the `d` register into `b`. -/
theorem phase4 : ∀ D b E, (0, b, 0, D, E) [fm]⊢* (0, b + D, 0, 0, E) := by
  intro D
  induction D with
  | zero => intro b E; finish
  | succ D ih =>
    intro b E
    step fm
    rw [show b + (D + 1) = (b + 1) + D from by ring]
    exact ih (b + 1) E

/-- The coupled drain of rules R1/R2/R3. The guard `a + 3*e ≥ b + 1` keeps `e`
positive; the second guard rules out the only stuck shape (`a = 0`, `c = 0`, `b ≥ 1`).
Strong induction on the measure `M = a + 4*b + 4*c`. -/
theorem middle (M : ℕ) : ∀ D E a b c dr e, a + 4 * b + 4 * c = M →
    D = a + 4 * b + 5 * c + dr → E = a + b + 2 * c + e →
    a + 3 * e ≥ b + 1 → (a ≥ 1 ∨ c ≥ 1 ∨ b = 0) →
    (a, b, c, dr, e) [fm]⊢* (0, 0, 0, D, E) := by
  induction' M using Nat.strongRecOn with M ih
  intro D E a b c dr e hM hD hE hg1 hg2
  rcases a with _ | a
  · -- a = 0
    rcases c with _ | c
    · -- a = 0, c = 0
      rcases b with _ | b
      · -- canonical
        obtain rfl : D = dr := by omega
        obtain rfl : E = e := by omega
        finish
      · exfalso; omega
    · -- a = 0, c ≥ 1  (R2, after showing e ≥ 1)
      rcases e with _ | e
      · exfalso; omega
      · step fm
        exact ih (3 + 4 * b + 4 * c) (by omega) D E 3 b c (dr + 2) e
          (by omega) (by omega) (by omega) (by omega) (by omega)
  · -- a ≥ 1
    rcases b with _ | b
    · -- a ≥ 1, b = 0
      rcases c with _ | c
      · -- c = 0 : R3
        step fm
        exact ih a (by omega) D E a 0 0 (dr + 1) (e + 1)
          (by omega) (by omega) (by omega) (by omega) (by omega)
      · -- c ≥ 1
        rcases e with _ | e
        · -- e = 0 : R3
          step fm
          exact ih (a + 4 * (c + 1)) (by omega) D E a 0 (c + 1) (dr + 1) 1
            (by omega) (by omega) (by omega) (by omega) (by omega)
        · -- e ≥ 1 : R2
          step fm
          exact ih (a + 4 + 4 * c) (by omega) D E (a + 4) 0 c (dr + 2) e
            (by omega) (by omega) (by omega) (by omega) (by omega)
    · -- a ≥ 1, b ≥ 1 : R1
      step fm
      exact ih (a + 4 * b + 4 * (c + 1)) (by omega) D E a b (c + 1) dr e
        (by omega) (by omega) (by omega) (by omega) (by omega)

/-- One canonical macro-cycle. -/
theorem macroStep (D E : ℕ) (hE : 1 ≤ E) (hDE : D + 2 ≤ 3 * E) :
    (0, 0, 0, D, E) [fm]⊢⁺ (0, 0, 0, 4 * D + 2, D + E + 1) := by
  obtain ⟨E, rfl⟩ : ∃ E', E = E' + 1 := ⟨E - 1, by omega⟩
  have hp4 : (0, 0, 0, D, E + 1) [fm]⊢* (0, D, 0, 0, E + 1) := by
    have h := phase4 D 0 (E + 1); simpa using h
  apply stepStar_stepPlus_stepPlus hp4
  apply step_stepStar_stepPlus (c₂ := (2, D, 0, 0, E)) (by rfl)
  exact middle (2 + 4 * D) (4 * D + 2) (D + (E + 1) + 1) 2 D 0 0 E
    (by ring) (by ring) (by ring) (by omega) (by omega)

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ((0 : ℕ), 0, 0, 1, 1)) (by execute fm 1)
  apply progress_nonhalt (fun q ↦ ∃ D E, q = ((0 : ℕ), 0, 0, D, E) ∧ 1 ≤ E ∧ D + 2 ≤ 3 * E)
  · rintro q ⟨D, E, rfl, hE, hDE⟩
    exact ⟨(0, 0, 0, 4 * D + 2, D + E + 1),
      ⟨4 * D + 2, D + E + 1, rfl, by omega, by omega⟩, macroStep D E hE hDE⟩
  · exact ⟨1, 1, rfl, by omega, by omega⟩

end Sz23_694_unofficial_387
