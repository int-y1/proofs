import BBfLean.FM
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# sz23_694_unofficial #266: [28/45, 5/22, 189/2, 11/7, 5/11]

Vector representation:
```
 2 -2 -1  1  0
-1  0  1  0 -1
-1  3  0  1  0
 0  0  0 -1  1
 0  0  1  0 -1
```

This Fractran program doesn't halt.

The orbit settles into the canonical family `C(D,g) = (0, D+g+2, 0, D+1, 0)`.
From such a state the machine drains `d` into `e` (`R4`), then a long interleaved
computation (`R2`/`R1` alternation followed by an `R3`/`R1` escalator) rebuilds the
registers, doubling the `d` register: `(0, b, 0, d, 0) ⊢⁺ (0, b+d+3, 0, 2d+1, 0)`
whenever `b ≥ d+1`. In the `(D,g)` parameterization this is the deterministic
odometer `(D,g) ↦ (2D+2, g+2)`, which grows forever, so the machine never halts.

Author: Claude Code (Opus 4.8)
Tokens used: 147771
-/

namespace Sz23_694_unofficial_266

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+2, c+1, d, e⟩ => some ⟨a+2, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e+1⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+3, c, d+1, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+1, d, e⟩
  | _ => none

/-- `R4` chain: with `a=c=0`, each step moves one unit of `d` into `e`. -/
theorem R4chain : ∀ n b e, (⟨0, b, 0, n, e⟩ : Q) [fm]⊢* ⟨0, b, 0, 0, n + e⟩ := by
  intro n; induction n with
  | zero => intro b e; simp only [Nat.zero_add]; exists 0
  | succ n ih =>
    intro b e
    step fm
    apply stepStar_trans (ih b (e + 1))
    rw [show n + (e + 1) = (n + 1) + e from by ring]; finish

/-- Pure `R3` drain of `a` (fires when `c=e=0`). -/
theorem R3drain : ∀ A β D, (⟨A, β, 0, D, 0⟩ : Q) [fm]⊢* ⟨0, β + 3 * A, 0, D + A, 0⟩ := by
  intro A; induction A with
  | zero => intro β D; simp only [Nat.mul_zero, Nat.add_zero]; exists 0
  | succ A ih =>
    intro β D
    step fm
    apply stepStar_trans (ih (β + 3) (D + 1))
    rw [show (β + 3) + 3 * A = β + 3 * (A + 1) from by ring,
        show (D + 1) + A = D + (A + 1) from by ring]; finish

/-- `R2` chain (`β ≤ 1`, so `R1` never preempts): moves `e` into `c`. -/
theorem R2chain : ∀ β, β ≤ 1 → ∀ n A c D,
    (⟨A + n, β, c, D, n⟩ : Q) [fm]⊢* ⟨A, β, c + n, D, 0⟩ := by
  intro β hβ
  interval_cases β <;>
  · intro n
    induction n with
    | zero => intro A c D; simp only [Nat.add_zero]; exists 0
    | succ n ih =>
      intro A c D
      rw [show A + (n + 1) = (A + n) + 1 from by ring]
      step fm
      apply stepStar_trans (ih A (c + 1) D)
      rw [show (c + 1) + n = c + (n + 1) from by ring]; finish

/-- The `e = 0` sub-machine: drains `c` via `R3`/`R1` alternation, then `a` via `R3`. -/
theorem E0 : ∀ c A β D, (1 ≤ A ∨ 2 ≤ β) →
    (⟨A, β, c, D, 0⟩ : Q) [fm]⊢* ⟨0, 3 * A + β + 4 * c, 0, D + A + 3 * c, 0⟩ := by
  intro c; induction c with
  | zero =>
    intro A β D _
    have hh := R3drain A β D
    rw [show 3 * A + β + 4 * 0 = β + 3 * A from by ring,
        show D + A + 3 * 0 = D + A from by ring]
    exact hh
  | succ c ih =>
    intro A β D h
    rcases Nat.lt_or_ge β 2 with hb | hb
    · obtain ⟨A', rfl⟩ : ∃ A', A = A' + 1 := ⟨A - 1, by omega⟩
      interval_cases β
      · step fm
        step fm
        have hih := ih (A' + 2) 1 (D + 1 + 1) (Or.inl (by omega))
        rwa [show 3 * (A' + 2) + 1 + 4 * c = 3 * (A' + 1) + 0 + 4 * (c + 1) from by ring,
             show (D + 1 + 1) + (A' + 2) + 3 * c = D + (A' + 1) + 3 * (c + 1) from by ring] at hih
      · step fm
        step fm
        have hih := ih (A' + 2) 2 (D + 1 + 1) (Or.inl (by omega))
        rwa [show 3 * (A' + 2) + 2 + 4 * c = 3 * (A' + 1) + 1 + 4 * (c + 1) from by ring,
             show (D + 1 + 1) + (A' + 2) + 3 * c = D + (A' + 1) + 3 * (c + 1) from by ring] at hih
    · obtain ⟨β', rfl⟩ : ∃ β', β = β' + 2 := ⟨β - 2, by omega⟩
      step fm
      have hih := ih (A + 2) β' (D + 1) (Or.inl (by omega))
      rwa [show 3 * (A + 2) + β' + 4 * c = 3 * A + (β' + 2) + 4 * (c + 1) from by ring,
           show (D + 1) + (A + 2) + 3 * c = D + A + 3 * (c + 1) from by ring] at hih

/-- Core drain: from `(a, β, 0, D, e)` with `a ≥ 1` and `a + β ≥ e + 2`. -/
theorem CORE : ∀ e A β D, 1 ≤ A → e + 2 ≤ A + β →
    (⟨A, β, 0, D, e⟩ : Q) [fm]⊢* ⟨0, 3 * A + β + e, 0, D + A + 2 * e, 0⟩ := by
  intro e; induction e with
  | zero =>
    intro A β D _ _
    have hh := R3drain A β D
    rw [show 3 * A + β + 0 = β + 3 * A from by ring,
        show D + A + 2 * 0 = D + A from by ring]
    exact hh
  | succ e ihe =>
    intro A β D hA hab
    rcases Nat.lt_or_ge β 2 with hb | hb
    · obtain ⟨A', rfl⟩ : ∃ A', A = A' + (e + 1) := ⟨A - (e + 1), by omega⟩
      have h1 := R2chain β (by omega) (e + 1) A' 0 D
      rw [show (0 : ℕ) + (e + 1) = e + 1 from by ring] at h1
      have hE := E0 (e + 1) A' β D (Or.inl (by omega))
      have hchain := stepStar_trans h1 hE
      rwa [show 3 * A' + β + 4 * (e + 1) = 3 * (A' + (e + 1)) + β + (e + 1) from by ring,
           show D + A' + 3 * (e + 1) = D + (A' + (e + 1)) + 2 * (e + 1) from by ring] at hchain
    · obtain ⟨β', rfl⟩ : ∃ β', β = β' + 2 := ⟨β - 2, by omega⟩
      obtain ⟨A', rfl⟩ : ∃ A', A = A' + 1 := ⟨A - 1, by omega⟩
      step fm
      step fm
      have hih := ihe (A' + 2) β' (D + 1) (by omega) (by omega)
      rwa [show 3 * (A' + 2) + β' + e = 3 * (A' + 1) + (β' + 2) + (e + 1) from by ring,
           show (D + 1) + (A' + 2) + 2 * e = D + (A' + 1) + 2 * (e + 1) from by ring] at hih

/-- Full canonical macro: `C(D,g) ⊢⁺ C(2D+2, g+2)`. -/
theorem main : ∀ D g,
    (⟨0, D + g + 2, 0, D + 1, 0⟩ : Q) [fm]⊢⁺
      ⟨0, (2 * D + 2) + (g + 2) + 2, 0, (2 * D + 2) + 1, 0⟩ := by
  intro D g
  have hP1 := R4chain (D + 1) (D + g + 2) 0
  rw [show (D + 1) + 0 = D + 1 from by ring] at hP1
  have hP2 : (⟨0, D + g + 2, 0, 0, D + 1⟩ : Q) [fm]⊢ ⟨0, D + g + 2, 1, 0, D⟩ := by rfl
  have hP3 : (⟨0, D + g + 2, 1, 0, D⟩ : Q) [fm]⊢ ⟨2, D + g, 0, 1, D⟩ := by rfl
  have hP4 := CORE D 2 (D + g) 1 (by omega) (by omega)
  rw [show 3 * 2 + (D + g) + D = (2 * D + 2) + (g + 2) + 2 from by ring,
      show 1 + 2 + 2 * D = (2 * D + 2) + 1 from by ring] at hP4
  have hstep3 := stepPlus_stepStar_stepPlus (step_stepPlus hP3) hP4
  have hstep2 := stepStar_stepPlus_stepPlus (step_stepStar hP2) hstep3
  exact stepStar_stepPlus_stepPlus hP1 hstep2

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨0, 7, 0, 3, 0⟩) (by execute fm 6)
  apply progress_nonhalt_simple (fm := fm) (A := ℕ × ℕ)
    (fun p ↦ (⟨0, p.1 + p.2 + 2, 0, p.1 + 1, 0⟩ : Q)) (2, 3)
  intro p
  exact ⟨(2 * p.1 + 2, p.2 + 2), main p.1 p.2⟩

end Sz23_694_unofficial_266
