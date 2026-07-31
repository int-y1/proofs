import BBfLean.FM

/-!
# sz23_694_unofficial #490: [7/15, 3267/14, 22/3, 5/11, 9/2]

Vector representation:
```
 0 -1 -1  1  0
-1  3  0 -1  2
 1 -1  0  0  1
 0  0  1  0 -1
-1  2  0  0  0
```

This Fractran program doesn't halt. Writing the state as `(a,b,c,d,e)`, the orbit
funnels into the canonical family `(a,0,c,0,0)` with the guard `c + 2 ≤ 3*a`, and one
macro-cycle sends `(a,0,c,0,0) ⊢⁺ (a+c+1, 0, 4*c+2, 0, 0)`. The cycle fires R5 once to
seed `b`, then runs a coupled drain of rules R1/R2/R3 that empties `b`, `c`, `d` while
strictly decreasing the measure `M = b + 4*c + 4*d` by one per step and preserving the
two linear quantities `a + b + c + 2*d` and `b + 4*c + 5*d + e`; this always lands on the
next canonical state `(a+c+1, 0, 0, 0, 4*c+2)`, after which R4 drains `e` back into `c`.
The guard `c + 2 ≤ 3*a` keeps register `a` positive throughout the drain (so R2 always
fires when needed), which is exactly what prevents the machine from reaching a dead
state; it is preserved by the map since `3*(a+c+1) ≥ (4*c+2)+2`. Since `c` grows without
bound (`c ↦ 4*c+2`), the program runs forever.

Author: Claude
Tokens used: 92136
-/

namespace Sz23_694_unofficial_490

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a+1, b, c, d+1, e⟩ => some ⟨a, b+3, c, d, e+2⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+1, b, c, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+2, c, d, e⟩
  | _ => none

/-- Rule R4 chain: move the `e` register into `c`. -/
theorem phaseR4 : ∀ E a c, (a, 0, c, 0, E) [fm]⊢* (a, 0, c + E, 0, 0) := by
  intro E
  induction E with
  | zero => intro a c; finish
  | succ E ih =>
    intro a c
    step fm
    rw [show c + (E + 1) = (c + 1) + E from by omega]
    exact ih a (c + 1)

/-- The coupled drain of rules R1/R2/R3. The guard `c + 1 ≤ 3*a + b` keeps `a` positive
whenever it must fire R2; the second guard rules out the only unreachable stuck shape
(`b = 0`, `c ≥ 1`, `d = 0`). Strong induction on the measure `M = b + 4*c + 4*d`. -/
theorem middle (M : ℕ) : ∀ A E a b c d e, b + 4 * c + 4 * d = M →
    A = a + b + c + 2 * d → E = b + 4 * c + 5 * d + e →
    c + 1 ≤ 3 * a + b → (b ≥ 1 ∨ c = 0 ∨ d ≥ 1) →
    (a, b, c, d, e) [fm]⊢* (A, 0, 0, 0, E) := by
  induction' M using Nat.strongRecOn with M ih
  intro A E a b c d e hM hA hE hg hstuck
  rcases b with _ | b
  · -- b = 0
    rcases c with _ | c
    · -- b = 0, c = 0
      rcases d with _ | d
      · -- terminal
        obtain rfl : A = a := by omega
        obtain rfl : E = e := by omega
        finish
      · -- d ≥ 1 : R2 (a ≥ 1 from guard)
        rcases a with _ | a
        · exfalso; omega
        · step fm
          exact ih (3 + 4 * 0 + 4 * d) (by omega) A E a 3 0 d (e + 2)
            (by omega) (by omega) (by omega) (by omega) (by omega)
    · -- b = 0, c ≥ 1 : forced d ≥ 1, then R2
      rcases d with _ | d
      · exfalso; omega
      · rcases a with _ | a
        · exfalso; omega
        · step fm
          exact ih (3 + 4 * (c + 1) + 4 * d) (by omega) A E a 3 (c + 1) d (e + 2)
            (by omega) (by omega) (by omega) (by omega) (by omega)
  · -- b ≥ 1
    rcases c with _ | c
    · -- b ≥ 1, c = 0
      rcases d with _ | d
      · -- d = 0 : R3
        step fm
        exact ih (b + 4 * 0 + 4 * 0) (by omega) A E (a + 1) b 0 0 (e + 1)
          (by omega) (by omega) (by omega) (by omega) (by omega)
      · -- d ≥ 1
        rcases a with _ | a
        · -- a = 0 : R3
          step fm
          exact ih (b + 4 * 0 + 4 * (d + 1)) (by omega) A E 1 b 0 (d + 1) (e + 1)
            (by omega) (by omega) (by omega) (by omega) (by omega)
        · -- a ≥ 1 : R2
          step fm
          exact ih (b + 4 + 4 * 0 + 4 * d) (by omega) A E a (b + 4) 0 d (e + 2)
            (by omega) (by omega) (by omega) (by omega) (by omega)
    · -- b ≥ 1, c ≥ 1 : R1
      step fm
      exact ih (b + 4 * c + 4 * (d + 1)) (by omega) A E a b c (d + 1) e
        (by omega) (by omega) (by omega) (by omega) (by omega)

/-- One canonical macro-cycle. -/
theorem macroStep (a c : ℕ) (hg : c + 2 ≤ 3 * a) :
    (a, 0, c, 0, 0) [fm]⊢⁺ (a + c + 1, 0, 4 * c + 2, 0, 0) := by
  obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  apply step_stepStar_stepPlus (c₂ := ((a : ℕ), 2, c, 0, 0)) (by rfl)
  have hm : ((a : ℕ), 2, c, 0, 0) [fm]⊢* (a + c + 2, 0, 0, 0, 4 * c + 2) :=
    middle (2 + 4 * c + 4 * 0) (a + c + 2) (4 * c + 2) a 2 c 0 0
      (by omega) (by omega) (by omega) (by omega) (by omega)
  have hr : ((a + c + 2 : ℕ), 0, 0, 0, 4 * c + 2) [fm]⊢* (a + c + 2, 0, 4 * c + 2, 0, 0) := by
    simpa using phaseR4 (4 * c + 2) (a + c + 2) 0
  rw [show a + 1 + c + 1 = a + c + 2 from by omega]
  exact stepStar_trans hm hr

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ((2 : ℕ), 0, 2, 0, 0)) (by execute fm 5)
  apply progress_nonhalt (fun q ↦ ∃ a c, q = ((a : ℕ), 0, c, 0, 0) ∧ c + 2 ≤ 3 * a)
  · rintro q ⟨a, c, rfl, hg⟩
    exact ⟨(a + c + 1, 0, 4 * c + 2, 0, 0),
      ⟨a + c + 1, 4 * c + 2, rfl, by omega⟩, macroStep a c hg⟩
  · exact ⟨2, 2, rfl, by omega⟩

end Sz23_694_unofficial_490
