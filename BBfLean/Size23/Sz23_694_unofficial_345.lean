import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #345: [4/15, 99/14, 275/2, 7/11, 4/5]

Vector representation:
```
 2 -1 -1  0  0
-1  2  0 -1  1
-1  0  2  0  1
 0  0  0  1 -1
 2  0 -1  0  0
```

This Fractran program doesn't halt.

The orbit is recurrent on the canonical family `C(C, E) = (0, 0, C, 0, E)`, closed
under the clean affine map `C ↦ C + 4E + 3`, `E ↦ 4E + 2`. Each macro runs through
five phases: an `R4` drain of `e` into `d`, an `R5` kick-off, an `R2/R1/R1` "grind"
that consumes `c` in pairs while pushing `a` and `e` up, an `R2` transfer building `b`,
an `R3/R1/R1` drain of `b`, and a final `R3` drain of `a` that refills `c`. The reachable
orbit keeps the invariant `E + 2 ≤ 2C ≤ 4E + 2` (both bounds are preserved by the map),
so `c` always runs out before `d` and the register `E` grows by a factor of `4` forever;
the machine therefore never halts.

Author: Claude
Tokens used: 137630
-/

namespace Sz23_694_unofficial_345

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d+1, e⟩ => some ⟨a, b+2, c, d, e+1⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+2, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | _ => none

/-- `R4` drain: move all of `e` into `d`. -/
theorem driftE : ∀ E, ∀ C d, (⟨0, 0, C, d, E⟩ : Q) [fm]⊢* ⟨0, 0, C, d + E, 0⟩ := by
  intro E; induction E with
  | zero => intro C d; rw [show d + 0 = d from by ring]; exists 0
  | succ E ih =>
    intro C d
    step fm
    apply stepStar_trans (ih C (d + 1))
    rw [show (d + 1) + E = d + (E + 1) from by ring]; finish

/-- Grind phase (`R2`, `R1`, `R1` per round): each round removes 2 from `c`, 1 from `d`,
adds 3 to `a`, and 1 to `e`. -/
theorem grindK : ∀ k, ∀ a c d e,
    (⟨a + 1, 0, c + 2 * k, d + k, e⟩ : Q) [fm]⊢* ⟨a + 1 + 3 * k, 0, c, d, e + k⟩ := by
  intro k; induction k with
  | zero =>
    intro a c d e
    rw [show c + 2 * 0 = c from by ring, show d + 0 = d from by ring,
        show a + 1 + 3 * 0 = a + 1 from by ring, show e + 0 = e from by ring]; exists 0
  | succ k ih =>
    intro a c d e
    rw [show c + 2 * (k + 1) = (c + 2 * k) + 2 from by ring,
        show d + (k + 1) = (d + k) + 1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (a + 3) c d (e + 1))
    rw [show (a + 3) + 1 + 3 * k = a + 1 + 3 * (k + 1) from by ring,
        show (e + 1) + k = e + (k + 1) from by ring]; finish

/-- Transfer phase (`R2` with `c = 0`): each step moves one unit of `d` into `b` (×2). -/
theorem transferD : ∀ D, ∀ A b e,
    (⟨A + D, b, 0, D, e⟩ : Q) [fm]⊢* ⟨A, b + 2 * D, 0, 0, e + D⟩ := by
  intro D; induction D with
  | zero =>
    intro A b e
    rw [show A + 0 = A from by ring, show b + 2 * 0 = b from by ring,
        show e + 0 = e from by ring]; exists 0
  | succ D ih =>
    intro A b e
    rw [show A + (D + 1) = (A + D) + 1 from by ring]
    step fm
    apply stepStar_trans (ih A (b + 2) (e + 1))
    rw [show (b + 2) + 2 * D = b + 2 * (D + 1) from by ring,
        show (e + 1) + D = e + (D + 1) from by ring]; finish

/-- `b`-drain phase (`R3`, `R1`, `R1` per round): each round removes 2 from `b`,
adds 3 to `a`, and 1 to `e`. -/
theorem phaseD : ∀ m, ∀ A b e,
    (⟨A + 1, b + 2 * m, 0, 0, e⟩ : Q) [fm]⊢* ⟨A + 1 + 3 * m, b, 0, 0, e + m⟩ := by
  intro m; induction m with
  | zero =>
    intro A b e
    rw [show b + 2 * 0 = b from by ring, show A + 1 + 3 * 0 = A + 1 from by ring,
        show e + 0 = e from by ring]; exists 0
  | succ m ih =>
    intro A b e
    rw [show b + 2 * (m + 1) = (b + 2 * m) + 2 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (A + 3) b (e + 1))
    rw [show (A + 3) + 1 + 3 * m = A + 1 + 3 * (m + 1) from by ring,
        show (e + 1) + m = e + (m + 1) from by ring]; finish

/-- Final `R3` drain: `a` empties into `c` (×2) and `e`. -/
theorem phaseE : ∀ a, ∀ c e, (⟨a, 0, c, 0, e⟩ : Q) [fm]⊢* ⟨0, 0, c + 2 * a, 0, e + a⟩ := by
  intro a; induction a with
  | zero =>
    intro c e
    rw [show c + 2 * 0 = c from by ring, show e + 0 = e from by ring]; exists 0
  | succ a ih =>
    intro c e
    step fm
    apply stepStar_trans (ih (c + 2) (e + 1))
    rw [show (c + 2) + 2 * a = c + 2 * (a + 1) from by ring,
        show (e + 1) + a = e + (a + 1) from by ring]; finish

/-- Canonical macro `(0,0,C,0,E) ⊢⁺ (0,0,C+4E+3,0,4E+2)`, valid on the reachable
invariant `E + 2 ≤ 2C ≤ 4E + 2`. -/
theorem cycle : ∀ C E, E + 2 ≤ 2 * C → C ≤ 2 * E + 1 →
    (⟨0, 0, C, 0, E⟩ : Q) [fm]⊢⁺ ⟨0, 0, C + 4 * E + 3, 0, 4 * E + 2⟩ := by
  intro C E hlo hhi
  obtain ⟨Cm, rfl⟩ : ∃ Cm, C = Cm + 1 := ⟨C - 1, by omega⟩
  have hA : (⟨0, 0, Cm + 1, 0, E⟩ : Q) [fm]⊢* ⟨0, 0, Cm + 1, E, 0⟩ := by
    have h := driftE E (Cm + 1) 0
    rwa [show (0 : ℕ) + E = E from by ring] at h
  have hB : (⟨0, 0, Cm + 1, E, 0⟩ : Q) [fm]⊢⁺ ⟨2, 0, Cm, E, 0⟩ := by
    step fm; finish
  obtain ⟨k, hk | hk⟩ : ∃ k, Cm = 2 * k ∨ Cm = 2 * k + 1 := ⟨Cm / 2, by omega⟩
  · subst hk
    obtain ⟨d0, rfl⟩ : ∃ d0, E = k + d0 := ⟨E - k, by omega⟩
    have hG : (⟨2, 0, 2 * k, k + d0, 0⟩ : Q) [fm]⊢* ⟨3 * k + 2, 0, 0, d0, k⟩ := by
      have h := grindK k 1 0 d0 0
      rw [show (0 : ℕ) + 2 * k = 2 * k from by ring, show d0 + k = k + d0 from by ring,
          show (1 + 1 + 3 * k : ℕ) = 3 * k + 2 from by ring,
          show (0 : ℕ) + k = k from by ring] at h
      exact h
    obtain ⟨A, hA2⟩ : ∃ A, 3 * k + 2 = A + d0 := ⟨3 * k + 2 - d0, by omega⟩
    have hT : (⟨3 * k + 2, 0, 0, d0, k⟩ : Q) [fm]⊢* ⟨A, 2 * d0, 0, 0, k + d0⟩ := by
      have h := transferD d0 A 0 k
      rw [← hA2, show (0 : ℕ) + 2 * d0 = 2 * d0 from by ring] at h
      exact h
    obtain ⟨A', rfl⟩ : ∃ A', A = A' + 1 := ⟨A - 1, by omega⟩
    have hD : (⟨A' + 1, 2 * d0, 0, 0, k + d0⟩ : Q) [fm]⊢*
        ⟨A' + 3 * d0 + 1, 0, 0, 0, k + 2 * d0⟩ := by
      have h := phaseD d0 A' 0 (k + d0)
      rw [show (0 : ℕ) + 2 * d0 = 2 * d0 from by ring,
          show A' + 1 + 3 * d0 = A' + 3 * d0 + 1 from by ring,
          show (k + d0) + d0 = k + 2 * d0 from by ring] at h
      exact h
    have hE : (⟨A' + 3 * d0 + 1, 0, 0, 0, k + 2 * d0⟩ : Q) [fm]⊢*
        ⟨0, 0, 2 * (A' + 3 * d0 + 1), 0, (k + 2 * d0) + (A' + 3 * d0 + 1)⟩ := by
      have h := phaseE (A' + 3 * d0 + 1) 0 (k + 2 * d0)
      rwa [show (0 : ℕ) + 2 * (A' + 3 * d0 + 1) = 2 * (A' + 3 * d0 + 1) from by ring] at h
    have hfull := stepStar_stepPlus_stepPlus hA
      (stepPlus_stepStar_stepPlus hB
        (stepStar_trans hG (stepStar_trans hT (stepStar_trans hD hE))))
    rw [show 2 * (A' + 3 * d0 + 1) = (2 * k + 1) + 4 * (k + d0) + 3 from by omega,
        show (k + 2 * d0) + (A' + 3 * d0 + 1) = 4 * (k + d0) + 2 from by omega] at hfull
    exact hfull
  · subst hk
    obtain ⟨d1, rfl⟩ : ∃ d1, E = k + 1 + d1 := ⟨E - k - 1, by omega⟩
    have hG : (⟨2, 0, 2 * k + 1, k + 1 + d1, 0⟩ : Q) [fm]⊢* ⟨3 * k + 2, 0, 1, d1 + 1, k⟩ := by
      have h := grindK k 1 1 (d1 + 1) 0
      rw [show (1 : ℕ) + 2 * k = 2 * k + 1 from by ring,
          show (d1 + 1) + k = k + 1 + d1 from by ring,
          show (1 + 1 + 3 * k : ℕ) = 3 * k + 2 from by ring,
          show (0 : ℕ) + k = k from by ring] at h
      exact h
    have hS1 : (⟨3 * k + 2, 0, 1, d1 + 1, k⟩ : Q) [fm]⊢* ⟨3 * k + 3, 1, 0, d1, k + 1⟩ := by
      step fm; step fm; finish
    obtain ⟨A, hA2⟩ : ∃ A, 3 * k + 3 = A + d1 := ⟨3 * k + 3 - d1, by omega⟩
    have hT : (⟨3 * k + 3, 1, 0, d1, k + 1⟩ : Q) [fm]⊢* ⟨A, 1 + 2 * d1, 0, 0, (k + 1) + d1⟩ := by
      have h := transferD d1 A 1 (k + 1)
      rw [← hA2] at h
      exact h
    obtain ⟨A', rfl⟩ : ∃ A', A = A' + 1 := ⟨A - 1, by omega⟩
    have hD : (⟨A' + 1, 1 + 2 * d1, 0, 0, (k + 1) + d1⟩ : Q) [fm]⊢*
        ⟨A' + 3 * d1 + 1, 1, 0, 0, (k + 1) + 2 * d1⟩ := by
      have h := phaseD d1 A' 1 ((k + 1) + d1)
      rw [show A' + 1 + 3 * d1 = A' + 3 * d1 + 1 from by ring,
          show ((k + 1) + d1) + d1 = (k + 1) + 2 * d1 from by ring] at h
      exact h
    have hS2 : (⟨A' + 3 * d1 + 1, 1, 0, 0, (k + 1) + 2 * d1⟩ : Q) [fm]⊢*
        ⟨A' + 3 * d1 + 2, 0, 1, 0, (k + 1) + 2 * d1 + 1⟩ := by
      step fm; step fm; finish
    have hE : (⟨A' + 3 * d1 + 2, 0, 1, 0, (k + 1) + 2 * d1 + 1⟩ : Q) [fm]⊢*
        ⟨0, 0, 1 + 2 * (A' + 3 * d1 + 2), 0,
          ((k + 1) + 2 * d1 + 1) + (A' + 3 * d1 + 2)⟩ := by
      have h := phaseE (A' + 3 * d1 + 2) 1 ((k + 1) + 2 * d1 + 1)
      exact h
    have hfull := stepStar_stepPlus_stepPlus hA
      (stepPlus_stepStar_stepPlus hB
        (stepStar_trans hG (stepStar_trans hS1 (stepStar_trans hT
          (stepStar_trans hD (stepStar_trans hS2 hE))))))
    rw [show 1 + 2 * (A' + 3 * d1 + 2) = (2 * k + 1 + 1) + 4 * (k + 1 + d1) + 3 from by omega,
        show ((k + 1) + 2 * d1 + 1) + (A' + 3 * d1 + 2) = 4 * (k + 1 + d1) + 2 from by omega]
      at hfull
    exact hfull

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨0, 0, 2, 0, 1⟩) (by execute fm 1)
  refine progress_nonhalt (fm := fm)
    (fun q ↦ ∃ C E, q = ⟨0, 0, C, 0, E⟩ ∧ E + 2 ≤ 2 * C ∧ C ≤ 2 * E + 1)
    ?_ ⟨2, 1, rfl, by omega, by omega⟩
  rintro q ⟨C, E, rfl, hlo, hhi⟩
  exact ⟨⟨0, 0, C + 4 * E + 3, 0, 4 * E + 2⟩,
    ⟨C + 4 * E + 3, 4 * E + 2, rfl, by omega, by omega⟩, cycle C E hlo hhi⟩

end Sz23_694_unofficial_345
