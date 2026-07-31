import BBfLean.FM
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# sz23_694_unofficial #265: [28/45, 5/22, 189/2, 11/7, 2/3]

Vector representation:
```
 2 -2 -1  1  0
-1  0  1  0 -1
-1  3  0  1  0
 0  0  0 -1  1
 1 -1  0  0  0
```

This Fractran program doesn't halt.

The orbit settles into canonical states `(0, b, 0, d, 0)`. From such a state the
machine drains `d` into `e` (`R4`), then runs a doubling engine that consumes the
`e`-counter to rebuild `d`, ending at the next canonical `(0, b+d+2, 0, 2d+1, 0)`;
so `d` follows `d ↦ 2d+1` (`d = 2^n-1`) and `b ↦ b+d+2`, with the gap `b-d`
growing by `1` each round. The doubling engine is captured by a single invariant
family `(a, b, 1, a, e) ⊢* (0, b+3a+e+4, 0, 2a+2e+3, 0)` (parameter `a+b-e` is
conserved, so the precondition `a+b ≥ e+2` is preserved), proved by induction on
`e`: while `b ≥ 2` a round `(a,b,1,a,e) → (a+1,b-2,1,a+1,e-1)` fires; when `b < 2`
the leftover `e` is drained into a mod-`3` carry cascade. Since `b-d ≥ 2` is
maintained, the family is closed and `d` grows without bound; the machine never
halts.

Author: Claude Opus 4.8
Tokens used: 165535
-/

namespace Sz23_694_unofficial_265

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+2, c+1, d, e⟩ => some ⟨a+2, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e+1⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+3, c, d+1, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+1, b, c, d, e⟩
  | _ => none

/-- `R3`-cascade: `(a,b,0,d,0)` drains `a` into `b,d` reaching `(0, b+3a, 0, d+a, 0)`. -/
theorem cascade : ∀ a b d, ((a, b, 0, d, 0) : Q) [fm]⊢* (0, b + 3 * a, 0, d + a, 0) := by
  intro a; induction a with
  | zero => intro b d; simp only [Nat.mul_zero, Nat.add_zero]; finish
  | succ a ih =>
    intro b d
    step fm
    apply stepStar_trans (ih (b + 3) (d + 1))
    rw [show (b + 3) + 3 * a = b + 3 * (a + 1) from by ring,
        show (d + 1) + a = d + (a + 1) from by ring]
    finish

/-- `R4`-drain: `(0,b,0,d,e)` drains `d` into `e` reaching `(0,b,0,0,d+e)`. -/
theorem drainD : ∀ d b e, ((0, b, 0, d, e) : Q) [fm]⊢* (0, b, 0, 0, d + e) := by
  intro d; induction d with
  | zero => intro b e; simp only [Nat.zero_add]; finish
  | succ d ih =>
    intro b e
    step fm
    apply stepStar_trans (ih b (e + 1))
    rw [show d + (e + 1) = (d + 1) + e from by ring]
    finish

/-- `R2`-drain for `b = 0`: transfers `e` from register `e` into `c`. -/
theorem r2drain0 : ∀ e a c d, ((a + e, 0, c, d, e) : Q) [fm]⊢* (a, 0, c + e, d, 0) := by
  intro e; induction e with
  | zero => intro a c d; simp only [Nat.add_zero]; finish
  | succ e ih =>
    intro a c d
    step fm
    apply stepStar_trans (ih a (c + 1) d)
    rw [show (c + 1) + e = c + (e + 1) from by ring]
    finish

/-- `R2`-drain for `b = 1`. -/
theorem r2drain1 : ∀ e a c d, ((a + e, 1, c, d, e) : Q) [fm]⊢* (a, 1, c + e, d, 0) := by
  intro e; induction e with
  | zero => intro a c d; simp only [Nat.add_zero]; finish
  | succ e ih =>
    intro a c d
    step fm
    apply stepStar_trans (ih a (c + 1) d)
    rw [show (c + 1) + e = c + (e + 1) from by ring]
    finish

/-- Mod-`3` carry cascade: `(A+1, b, C, D, 0)` (with `b ≤ 2`) drains `C` into `b, d`,
reaching the canonical `(0, b+3(A+1)+4C, 0, (A+1)+D+3C, 0)`. -/
theorem cdrain : ∀ C b A D, b ≤ 2 →
    ((A + 1, b, C, D, 0) : Q) [fm]⊢* (0, b + 3 * (A + 1) + 4 * C, 0, (A + 1) + D + 3 * C, 0) := by
  intro C; induction C with
  | zero =>
    intro b A D _
    rw [show b + 3 * (A + 1) + 4 * 0 = b + 3 * (A + 1) from by ring,
        show (A + 1) + D + 3 * 0 = D + (A + 1) from by ring]
    exact cascade (A + 1) b D
  | succ C ih =>
    intro b A D hb
    interval_cases b
    · -- b = 0
      step fm; step fm
      rw [show (0 : ℕ) + 3 * (A + 1) + 4 * (C + 1) = 1 + 3 * ((A + 1) + 1) + 4 * C from by ring,
          show (A + 1) + D + 3 * (C + 1) = ((A + 1) + 1) + (D + 2) + 3 * C from by ring]
      exact ih 1 (A + 1) (D + 2) (by omega)
    · -- b = 1
      step fm; step fm
      rw [show (1 : ℕ) + 3 * (A + 1) + 4 * (C + 1) = 2 + 3 * ((A + 1) + 1) + 4 * C from by ring,
          show (A + 1) + D + 3 * (C + 1) = ((A + 1) + 1) + (D + 2) + 3 * C from by ring]
      exact ih 2 (A + 1) (D + 2) (by omega)
    · -- b = 2
      step fm
      rw [show (2 : ℕ) + 3 * (A + 1) + 4 * (C + 1) = 0 + 3 * ((A + 2) + 1) + 4 * C from by ring,
          show (A + 1) + D + 3 * (C + 1) = ((A + 2) + 1) + (D + 1) + 3 * C from by ring]
      exact ih 0 (A + 2) (D + 1) (by omega)

/-- The doubling engine invariant family. -/
theorem P2 : ∀ e a b, a + b ≥ e + 2 →
    ((a, b, 1, a, e) : Q) [fm]⊢* (0, b + 3 * a + e + 4, 0, 2 * a + 2 * e + 3, 0) := by
  intro e; induction e with
  | zero =>
    intro a b h
    rcases Nat.lt_or_ge b 2 with hb | hb
    · interval_cases b
      · -- b = 0, a ≥ 2
        obtain ⟨A, rfl⟩ : ∃ A, a = A + 1 := ⟨a - 1, by omega⟩
        rw [show (0 : ℕ) + 3 * (A + 1) + 0 + 4 = 0 + 3 * (A + 1) + 4 * 1 from by ring,
            show 2 * (A + 1) + 2 * 0 + 3 = (A + 1) + (A + 1) + 3 * 1 from by ring]
        exact cdrain 1 0 A (A + 1) (by omega)
      · -- b = 1, a ≥ 1
        obtain ⟨A, rfl⟩ : ∃ A, a = A + 1 := ⟨a - 1, by omega⟩
        rw [show (1 : ℕ) + 3 * (A + 1) + 0 + 4 = 1 + 3 * (A + 1) + 4 * 1 from by ring,
            show 2 * (A + 1) + 2 * 0 + 3 = (A + 1) + (A + 1) + 3 * 1 from by ring]
        exact cdrain 1 1 A (A + 1) (by omega)
    · -- b ≥ 2
      obtain ⟨B, rfl⟩ : ∃ B, b = B + 2 := ⟨b - 2, by omega⟩
      step fm
      rw [show (B + 2) + 3 * a + 0 + 4 = B + 3 * (a + 2) from by ring,
          show 2 * a + 2 * 0 + 3 = (a + 1) + (a + 2) from by ring]
      exact cascade (a + 2) B (a + 1)
  | succ e ih =>
    intro a b h
    rcases Nat.lt_or_ge b 2 with hb | hb
    · interval_cases b
      · -- b = 0, a ≥ e + 3
        obtain ⟨a', rfl⟩ : ∃ a', a = a' + (e + 1) := ⟨a - (e + 1), by omega⟩
        apply stepStar_trans (r2drain0 (e + 1) a' 1 (a' + (e + 1)))
        obtain ⟨A, rfl⟩ : ∃ A, a' = A + 1 := ⟨a' - 1, by omega⟩
        rw [show (1 : ℕ) + (e + 1) = e + 2 from by ring,
            show (0 : ℕ) + 3 * ((A + 1) + (e + 1)) + (e + 1) + 4
              = 0 + 3 * (A + 1) + 4 * (e + 2) from by ring,
            show 2 * ((A + 1) + (e + 1)) + 2 * (e + 1) + 3
              = (A + 1) + ((A + 1) + (e + 1)) + 3 * (e + 2) from by ring]
        exact cdrain (e + 2) 0 A ((A + 1) + (e + 1)) (by omega)
      · -- b = 1, a ≥ e + 2
        obtain ⟨a', rfl⟩ : ∃ a', a = a' + (e + 1) := ⟨a - (e + 1), by omega⟩
        apply stepStar_trans (r2drain1 (e + 1) a' 1 (a' + (e + 1)))
        obtain ⟨A, rfl⟩ : ∃ A, a' = A + 1 := ⟨a' - 1, by omega⟩
        rw [show (1 : ℕ) + (e + 1) = e + 2 from by ring,
            show (1 : ℕ) + 3 * ((A + 1) + (e + 1)) + (e + 1) + 4
              = 1 + 3 * (A + 1) + 4 * (e + 2) from by ring,
            show 2 * ((A + 1) + (e + 1)) + 2 * (e + 1) + 3
              = (A + 1) + ((A + 1) + (e + 1)) + 3 * (e + 2) from by ring]
        exact cdrain (e + 2) 1 A ((A + 1) + (e + 1)) (by omega)
    · -- b ≥ 2: one round then induction
      obtain ⟨B, rfl⟩ : ∃ B, b = B + 2 := ⟨b - 2, by omega⟩
      step fm; step fm
      rw [show (B + 2) + 3 * a + (e + 1) + 4 = B + 3 * (a + 1) + e + 4 from by ring,
          show 2 * a + 2 * (e + 1) + 3 = 2 * (a + 1) + 2 * e + 3 from by ring]
      exact ih (a + 1) B (by omega)

/-- Canonical macro-transition: `(0,b,0,d,0) ⊢⁺ (0, b+d+2, 0, 2d+1, 0)`, parameterized
so `d = m+1 ≥ 1` and `b = m+g+3` (gap `b-d = g+2 ≥ 2`). -/
theorem macroStep (m g : ℕ) :
    ((0, m + g + 3, 0, m + 1, 0) : Q) [fm]⊢⁺ (0, 2 * m + g + 6, 0, 2 * m + 3, 0) := by
  refine stepStar_stepPlus_stepPlus (drainD (m + 1) (m + g + 3) 0) ?_
  rw [show (m + 1) + 0 = m + 1 from by ring]
  step fm
  step fm
  have h4 := P2 m 0 (m + g + 2) (by omega)
  rw [show (m + g + 2) + 3 * 0 + m + 4 = 2 * m + g + 6 from by ring,
      show 2 * 0 + 2 * m + 3 = 2 * m + 3 from by ring] at h4
  exact h4

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ((0, 3, 0, 1, 0) : Q)) (by execute fm 1)
  apply progress_nonhalt_simple (fm := fm) (A := ℕ × ℕ)
    (fun p ↦ ((0, p.1 + p.2 + 3, 0, p.1 + 1, 0) : Q)) (0, 0)
  intro p
  obtain ⟨m, g⟩ := p
  refine ⟨(2 * m + 2, g + 1), ?_⟩
  show ((0, m + g + 3, 0, m + 1, 0) : Q) [fm]⊢⁺ (0, (2 * m + 2) + (g + 1) + 3, 0, (2 * m + 2) + 1, 0)
  rw [show (2 * m + 2) + (g + 1) + 3 = 2 * m + g + 6 from by ring,
      show (2 * m + 2) + 1 = 2 * m + 3 from by ring]
  exact macroStep m g

end Sz23_694_unofficial_265
