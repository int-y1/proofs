import BBfLean.FM
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# sz23_694_unofficial #29: [1/15, 686/3, 3/77, 5/343, 363/2]

Vector representation:
```
 0 -1 -1  0  0
 1 -1  0  3  0
 0  1  0 -1 -1
 0  0  1 -3  0
-1  1  0  0  2
```

This Fractran program doesn't halt.

Author: Claude Opus 4.8
Tokens used: 104974
-/

namespace Sz23_694_unofficial_29

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+1, b, c, d+3, e⟩
  | ⟨a, b, c, d+1, e+1⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a, b, c, d+3, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d, e+2⟩
  | _ => none

/-- Up-diagonal phase: each round (R3 then R2) increases `a` by 1, `d` by 2 and
consumes one unit of `e`. -/
theorem upB : ∀ f x d, (⟨x, 0, 0, d + 1, f⟩ : Q) [fm]⊢* ⟨x + f, 0, 0, d + 1 + 2 * f, 0⟩ := by
  intro f; induction f with
  | zero =>
    intro x d
    rw [show x + 0 = x from by ring, show d + 1 + 2 * 0 = d + 1 from by ring]; exists 0
  | succ f ih =>
    intro x d
    step fm; step fm
    apply stepStar_trans (ih (x + 1) (d + 2))
    rw [show x + 1 + f = x + (f + 1) from by ring,
        show d + 2 + 1 + 2 * f = d + 1 + 2 * (f + 1) from by ring]; finish

/-- c-fill phase: each R4 moves 3 from `d` into `c`. -/
theorem cfill : ∀ q x cc r, (⟨x, 0, cc, 3 * q + r, 0⟩ : Q) [fm]⊢* ⟨x, 0, cc + q, r, 0⟩ := by
  intro q; induction q with
  | zero =>
    intro x cc r
    rw [show 3 * 0 + r = r from by ring, show cc + 0 = cc from by ring]; exists 0
  | succ q ih =>
    intro x cc r
    rw [show 3 * (q + 1) + r = 3 * q + r + 3 from by ring]
    step fm
    apply stepStar_trans (ih x (cc + 1) r)
    rw [show cc + 1 + q = cc + (q + 1) from by ring]; finish

/-- Pure drain: each round (R5 then R1) moves one unit of `c` (and one of `a`) into
two units of `e`. -/
theorem drain : ∀ cc x e0, (⟨x + cc, 0, cc, 0, e0⟩ : Q) [fm]⊢* ⟨x, 0, 0, 0, e0 + 2 * cc⟩ := by
  intro cc; induction cc with
  | zero =>
    intro x e0
    rw [show x + 0 = x from by ring, show e0 + 2 * 0 = e0 from by ring]; exists 0
  | succ cc ih =>
    intro x e0
    step fm; step fm
    apply stepStar_trans (ih x (e0 + 2))
    rw [show e0 + 2 + 2 * cc = e0 + 2 * (cc + 1) from by ring]; finish

/-- Canonical macro step for `e ≡ 0 (mod 3)`. -/
theorem macro0 (a k : ℕ) :
    (⟨a + 1, 0, 0, 0, 3 * k⟩ : Q) [fm]⊢⁺ ⟨a + k + 1 + 1, 0, 0, 0, 4 * k + 1⟩ := by
  have hA : (⟨a + 1, 0, 0, 0, 3 * k⟩ : Q) [fm]⊢⁺ ⟨a + 1, 0, 0, 3, 3 * k + 2⟩ := by
    step fm; step fm; finish
  have hB : (⟨a + 1, 0, 0, 3, 3 * k + 2⟩ : Q) [fm]⊢* ⟨a + 3 * k + 3, 0, 0, 6 * k + 7, 0⟩ := by
    have h := upB (3 * k + 2) (a + 1) 2
    rw [show (2 : ℕ) + 1 + 2 * (3 * k + 2) = 6 * k + 7 from by ring,
        show (2 : ℕ) + 1 = 3 from by ring,
        show a + 1 + (3 * k + 2) = a + 3 * k + 3 from by ring] at h
    exact h
  have hC : (⟨a + 3 * k + 3, 0, 0, 6 * k + 7, 0⟩ : Q) [fm]⊢* ⟨a + 3 * k + 3, 0, 2 * k + 2, 1, 0⟩ := by
    have h := cfill (2 * k + 2) (a + 3 * k + 3) 0 1
    rw [show 3 * (2 * k + 2) + 1 = 6 * k + 7 from by ring,
        show (0 : ℕ) + (2 * k + 2) = 2 * k + 2 from by ring] at h
    exact h
  have hP : (⟨a + 3 * k + 3, 0, 2 * k + 2, 1, 0⟩ : Q) [fm]⊢* ⟨a + 3 * k + 2, 0, 2 * k, 0, 1⟩ := by
    step fm; step fm; step fm; step fm; finish
  have hD : (⟨a + 3 * k + 2, 0, 2 * k, 0, 1⟩ : Q) [fm]⊢* ⟨a + k + 2, 0, 0, 0, 4 * k + 1⟩ := by
    have h := drain (2 * k) (a + k + 2) 1
    rw [show a + k + 2 + 2 * k = a + 3 * k + 2 from by ring,
        show 1 + 2 * (2 * k) = 4 * k + 1 from by ring] at h
    exact h
  have hfin : (⟨a + 1, 0, 0, 0, 3 * k⟩ : Q) [fm]⊢⁺ ⟨a + k + 2, 0, 0, 0, 4 * k + 1⟩ :=
    stepPlus_stepStar_stepPlus hA (stepStar_trans hB (stepStar_trans hC (stepStar_trans hP hD)))
  exact hfin

/-- Canonical macro step for `e ≡ 1 (mod 3)`. -/
theorem macro1 (a k : ℕ) :
    (⟨a + 1, 0, 0, 0, 3 * k + 1⟩ : Q) [fm]⊢⁺ ⟨a + k + 1, 0, 0, 0, 4 * k + 6⟩ := by
  have hA : (⟨a + 1, 0, 0, 0, 3 * k + 1⟩ : Q) [fm]⊢⁺ ⟨a + 1, 0, 0, 3, 3 * k + 3⟩ := by
    step fm; step fm; finish
  have hB : (⟨a + 1, 0, 0, 3, 3 * k + 3⟩ : Q) [fm]⊢* ⟨a + 3 * k + 4, 0, 0, 6 * k + 9, 0⟩ := by
    have h := upB (3 * k + 3) (a + 1) 2
    rw [show (2 : ℕ) + 1 + 2 * (3 * k + 3) = 6 * k + 9 from by ring,
        show (2 : ℕ) + 1 = 3 from by ring,
        show a + 1 + (3 * k + 3) = a + 3 * k + 4 from by ring] at h
    exact h
  have hC : (⟨a + 3 * k + 4, 0, 0, 6 * k + 9, 0⟩ : Q) [fm]⊢* ⟨a + 3 * k + 4, 0, 2 * k + 3, 0, 0⟩ := by
    have h := cfill (2 * k + 3) (a + 3 * k + 4) 0 0
    rw [show 3 * (2 * k + 3) + 0 = 6 * k + 9 from by ring,
        show (0 : ℕ) + (2 * k + 3) = 2 * k + 3 from by ring] at h
    exact h
  have hP : (⟨a + 3 * k + 4, 0, 2 * k + 3, 0, 0⟩ : Q) [fm]⊢* ⟨a + 3 * k + 3, 0, 2 * k + 2, 0, 2⟩ := by
    step fm; step fm; finish
  have hD : (⟨a + 3 * k + 3, 0, 2 * k + 2, 0, 2⟩ : Q) [fm]⊢* ⟨a + k + 1, 0, 0, 0, 4 * k + 6⟩ := by
    have h := drain (2 * k + 2) (a + k + 1) 2
    rw [show a + k + 1 + (2 * k + 2) = a + 3 * k + 3 from by ring,
        show 2 + 2 * (2 * k + 2) = 4 * k + 6 from by ring] at h
    exact h
  exact stepPlus_stepStar_stepPlus hA (stepStar_trans hB (stepStar_trans hC (stepStar_trans hP hD)))

/-- Canonical macro step for `e ≡ 2 (mod 3)`. -/
theorem macro2 (a k : ℕ) :
    (⟨a + 1, 0, 0, 0, 3 * k + 2⟩ : Q) [fm]⊢⁺ ⟨a + k + 3 + 1, 0, 0, 0, 4 * k⟩ := by
  have hA : (⟨a + 1, 0, 0, 0, 3 * k + 2⟩ : Q) [fm]⊢⁺ ⟨a + 1, 0, 0, 3, 3 * k + 4⟩ := by
    step fm; step fm; finish
  have hB : (⟨a + 1, 0, 0, 3, 3 * k + 4⟩ : Q) [fm]⊢* ⟨a + 3 * k + 5, 0, 0, 6 * k + 11, 0⟩ := by
    have h := upB (3 * k + 4) (a + 1) 2
    rw [show (2 : ℕ) + 1 + 2 * (3 * k + 4) = 6 * k + 11 from by ring,
        show (2 : ℕ) + 1 = 3 from by ring,
        show a + 1 + (3 * k + 4) = a + 3 * k + 5 from by ring] at h
    exact h
  have hC : (⟨a + 3 * k + 5, 0, 0, 6 * k + 11, 0⟩ : Q) [fm]⊢* ⟨a + 3 * k + 5, 0, 2 * k + 3, 2, 0⟩ := by
    have h := cfill (2 * k + 3) (a + 3 * k + 5) 0 2
    rw [show 3 * (2 * k + 3) + 2 = 6 * k + 11 from by ring,
        show (0 : ℕ) + (2 * k + 3) = 2 * k + 3 from by ring] at h
    exact h
  have hP : (⟨a + 3 * k + 5, 0, 2 * k + 3, 2, 0⟩ : Q) [fm]⊢* ⟨a + 3 * k + 4, 0, 2 * k, 0, 0⟩ := by
    step fm; step fm; step fm; step fm; step fm; step fm; finish
  have hD : (⟨a + 3 * k + 4, 0, 2 * k, 0, 0⟩ : Q) [fm]⊢* ⟨a + k + 4, 0, 0, 0, 4 * k⟩ := by
    have h := drain (2 * k) (a + k + 4) 0
    rw [show a + k + 4 + 2 * k = a + 3 * k + 4 from by ring,
        show 0 + 2 * (2 * k) = 4 * k from by ring] at h
    exact h
  exact stepPlus_stepStar_stepPlus hA (stepStar_trans hB (stepStar_trans hC (stepStar_trans hP hD)))

theorem nonhalt : ¬halts fm c₀ := by
  apply progress_nonhalt_simple (fm := fm) (A := ℕ × ℕ)
    (fun p ↦ (⟨p.1 + 1, 0, 0, 0, p.2⟩ : Q)) (0, 0)
  intro i
  obtain ⟨a, e⟩ := i
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 3 ∧ e = 3 * k + r := ⟨e / 3, e % 3, by omega, by omega⟩
  interval_cases r
  · refine ⟨(a + k + 1, 4 * k + 1), ?_⟩
    show (⟨a + 1, 0, 0, 0, 3 * k + 0⟩ : Q) [fm]⊢⁺ ⟨a + k + 1 + 1, 0, 0, 0, 4 * k + 1⟩
    rw [Nat.add_zero]; exact macro0 a k
  · exact ⟨(a + k, 4 * k + 6), macro1 a k⟩
  · exact ⟨(a + k + 3, 4 * k), macro2 a k⟩

end Sz23_694_unofficial_29
