import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #65: [1/30, 9/7, 49/15, 22/3, 5/11, 7/2]

Vector representation:
```
-1 -1 -1  0  0
 0  2  0 -1  0
 0 -1 -1  2  0
 1 -1  0  0  1
 0  0  1  0 -1
-1  0  0  1  0
```

This Fractran program doesn't halt.

The reachable orbit passes through the "diagonal" canonical states `(N,0,0,0,N)`
with `N` even and `N ≢ 0 (mod 6)`. Each such state runs through four phases
(drain `e` into `c`, a grinding phase that reduces `a` in units of `3`, a phase
that rebuilds `b` from `c`, and finally rebuilds the diagonal from `b`) and maps
`N ↦ N+2` when `N ≡ 2 (mod 6)` and `N ↦ N+4` when `N ≡ 4 (mod 6)`. Composing the
two half-steps turns `N = 6m+2` into `6m+8 = 6(m+1)+2`, a clean `+6` recurrence,
so `N` grows without bound.

Author: Claude Opus 4.8
Tokens used: 84215
-/

namespace Sz23_694_unofficial_65

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c+1, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a, b, c, d+2, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+1, b, c, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | _ => none

/-- Phase 1: rule 5 drains `e` into `c`. -/
theorem e2c : ∀ e a c, (⟨a, 0, c, 0, e⟩ : Q) [fm]⊢* ⟨a, 0, c + e, 0, 0⟩ := by
  intro e; induction e with
  | zero => intro a c; rw [Nat.add_zero]; exists 0
  | succ e ih =>
    intro a c
    step fm
    apply stepStar_trans (ih a (c + 1))
    rw [show c + 1 + e = c + (e + 1) from by ring]; finish

/-- Phase 2a: each unit (rules 6,2,1,1) removes `3` from `a` and `2` from `c`. -/
theorem grindA : ∀ k X Y, (⟨3 * k + X, 0, 2 * k + Y, 0, 0⟩ : Q) [fm]⊢* ⟨X, 0, Y, 0, 0⟩ := by
  intro k; induction k with
  | zero => intro X Y; rw [show 3 * 0 + X = X from by ring, show 2 * 0 + Y = Y from by ring]; exists 0
  | succ k ih =>
    intro X Y
    rw [show 3 * (k + 1) + X = 3 * k + X + 3 from by ring,
        show 2 * (k + 1) + Y = 2 * k + Y + 2 from by ring]
    step fm; step fm; step fm; step fm
    exact ih X Y

/-- Phase 2b: each unit (rules 3,2,2) removes `1` from `c` and adds `3` to `b`. -/
theorem grindB : ∀ c b, (⟨0, b + 1, c, 0, 0⟩ : Q) [fm]⊢* ⟨0, b + 1 + 3 * c, 0, 0, 0⟩ := by
  intro c; induction c with
  | zero => intro b; rw [show b + 1 + 3 * 0 = b + 1 from by ring]; exists 0
  | succ c ih =>
    intro b
    step fm; step fm; step fm
    apply stepStar_trans (ih (b + 3))
    rw [show b + 3 + 1 + 3 * c = b + 1 + 3 * (c + 1) from by ring]; finish

/-- Phase 3: rule 4 rebuilds the diagonal, moving `b` into `a` and `e`. -/
theorem b2diag : ∀ b a e, (⟨a, b, 0, 0, e⟩ : Q) [fm]⊢* ⟨a + b, 0, 0, 0, e + b⟩ := by
  intro b; induction b with
  | zero => intro a e; rw [Nat.add_zero, Nat.add_zero]; exists 0
  | succ b ih =>
    intro a e
    step fm
    apply stepStar_trans (ih (a + 1) (e + 1))
    rw [show a + 1 + b = a + (b + 1) from by ring, show e + 1 + b = e + (b + 1) from by ring]; finish

/-- Half-macro for `N = 6m+2` (i.e. `N ≡ 2 mod 6`): `N ↦ N+2`. -/
theorem macroP (m : ℕ) :
    (⟨6 * m + 2, 0, 0, 0, 6 * m + 2⟩ : Q) [fm]⊢⁺ ⟨6 * m + 4, 0, 0, 0, 6 * m + 4⟩ := by
  have h1 : (⟨6 * m + 2, 0, 0, 0, 6 * m + 2⟩ : Q) [fm]⊢* ⟨6 * m + 2, 0, 6 * m + 2, 0, 0⟩ := by
    have h := e2c (6 * m + 2) (6 * m + 2) 0
    rwa [show 0 + (6 * m + 2) = 6 * m + 2 from by ring] at h
  have h2 : (⟨6 * m + 2, 0, 6 * m + 2, 0, 0⟩ : Q) [fm]⊢* ⟨2, 0, 2 * m + 2, 0, 0⟩ := by
    have h := grindA (2 * m) 2 (2 * m + 2)
    rwa [show 3 * (2 * m) + 2 = 6 * m + 2 from by ring,
         show 2 * (2 * m) + (2 * m + 2) = 6 * m + 2 from by ring] at h
  have h3 : (⟨2, 0, 2 * m + 2, 0, 0⟩ : Q) [fm]⊢⁺ ⟨0, 1, 2 * m + 1, 0, 0⟩ := by
    step fm; step fm; step fm; finish
  have h4 : (⟨0, 1, 2 * m + 1, 0, 0⟩ : Q) [fm]⊢* ⟨0, 6 * m + 4, 0, 0, 0⟩ := by
    have h := grindB (2 * m + 1) 0
    rwa [show 0 + 1 + 3 * (2 * m + 1) = 6 * m + 4 from by ring] at h
  have h5 : (⟨0, 6 * m + 4, 0, 0, 0⟩ : Q) [fm]⊢* ⟨6 * m + 4, 0, 0, 0, 6 * m + 4⟩ := by
    have h := b2diag (6 * m + 4) 0 0
    rwa [show 0 + (6 * m + 4) = 6 * m + 4 from by ring] at h
  exact stepStar_stepPlus_stepPlus h1 (stepStar_stepPlus_stepPlus h2
    (stepPlus_stepStar_stepPlus h3 (stepStar_trans h4 h5)))

/-- Half-macro for `N = 6m+4` (i.e. `N ≡ 4 mod 6`): `N ↦ N+4`. -/
theorem macroQ (m : ℕ) :
    (⟨6 * m + 4, 0, 0, 0, 6 * m + 4⟩ : Q) [fm]⊢⁺ ⟨6 * m + 8, 0, 0, 0, 6 * m + 8⟩ := by
  have h1 : (⟨6 * m + 4, 0, 0, 0, 6 * m + 4⟩ : Q) [fm]⊢* ⟨6 * m + 4, 0, 6 * m + 4, 0, 0⟩ := by
    have h := e2c (6 * m + 4) (6 * m + 4) 0
    rwa [show 0 + (6 * m + 4) = 6 * m + 4 from by ring] at h
  have h2 : (⟨6 * m + 4, 0, 6 * m + 4, 0, 0⟩ : Q) [fm]⊢* ⟨1, 0, 2 * m + 2, 0, 0⟩ := by
    have h := grindA (2 * m + 1) 1 (2 * m + 2)
    rwa [show 3 * (2 * m + 1) + 1 = 6 * m + 4 from by ring,
         show 2 * (2 * m + 1) + (2 * m + 2) = 6 * m + 4 from by ring] at h
  have h3 : (⟨1, 0, 2 * m + 2, 0, 0⟩ : Q) [fm]⊢⁺ ⟨0, 2, 2 * m + 2, 0, 0⟩ := by
    step fm; step fm; finish
  have h4 : (⟨0, 2, 2 * m + 2, 0, 0⟩ : Q) [fm]⊢* ⟨0, 6 * m + 8, 0, 0, 0⟩ := by
    have h := grindB (2 * m + 2) 1
    rwa [show 1 + 1 + 3 * (2 * m + 2) = 6 * m + 8 from by ring] at h
  have h5 : (⟨0, 6 * m + 8, 0, 0, 0⟩ : Q) [fm]⊢* ⟨6 * m + 8, 0, 0, 0, 6 * m + 8⟩ := by
    have h := b2diag (6 * m + 8) 0 0
    rwa [show 0 + (6 * m + 8) = 6 * m + 8 from by ring] at h
  exact stepStar_stepPlus_stepPlus h1 (stepStar_stepPlus_stepPlus h2
    (stepPlus_stepStar_stepPlus h3 (stepStar_trans h4 h5)))

/-- Full canonical macro: `(6m+2,0,0,0,6m+2) ⊢⁺ (6(m+1)+2,0,0,0,6(m+1)+2)`. -/
theorem main_trans (m : ℕ) :
    (⟨6 * m + 2, 0, 0, 0, 6 * m + 2⟩ : Q) [fm]⊢⁺ ⟨6 * (m + 1) + 2, 0, 0, 0, 6 * (m + 1) + 2⟩ := by
  rw [show 6 * (m + 1) + 2 = 6 * m + 8 from by ring]
  exact stepPlus_trans (macroP m) (macroQ m)

theorem nonhalt : ¬halts fm c₀ := by
  have key : ¬halts fm (⟨2, 0, 0, 0, 2⟩ : Q) := by
    apply progress_nonhalt_simple (fm := fm) (A := ℕ)
      (fun m ↦ (⟨6 * m + 2, 0, 0, 0, 6 * m + 2⟩ : Q)) 0
    intro m
    exact ⟨m + 1, main_trans m⟩
  exact stepStar_not_halts_not_halts (c₂ := ⟨2, 0, 0, 0, 2⟩) (by execute fm 4) key

end Sz23_694_unofficial_65
