import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #127: [1/90, 6/77, 49/2, 5/7, 2662/5]

Vector representation:
```
-1 -2 -1  0  0
 1  1  0 -1 -1
-1  0  0  2  0
 0  0  1 -1  0
 1  0 -1  0  3
```

This Fractran program doesn't halt.

The reachable orbit visits canonical states of the form `(0,b,0,b+r,0)` with the
carry `r ∈ {1,2}`. Widening the family with this carry turns the (otherwise
Collatz-looking) index map into a clean piecewise `3/2`-odometer dispatched on
`(b mod 2, r)`. Writing `d = b + r`, each canonical state maps to the next by
transferring `d` into `c` (rule R4), pairing off `b` and `c` while pumping `e`
(rules R5,R1), a short residue-specific settling phase, and finally draining `e`
back into `a`/`b` and `a` into `d` (rules R3,R2). The four macros

* `b=2m, r=1 ⊢⁺ (0,3m+3,0,3m+5,0)`   (r'=2)
* `b=2m, r=2 ⊢⁺ (0,3m+1,0,3m+3,0)`   (r'=2)
* `b=2m+1, r=1 ⊢⁺ (0,3m+2,0,3m+3,0)` (r'=1)
* `b=2m+1, r=2 ⊢⁺ (0,3m,0,3m+1,0)`   (r'=1)

cover every residue class, so the family is closed and the machine steps forever.

Author: Claude Opus 4.8
Tokens used: 147136
-/

namespace Sz23_694_unofficial_127

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+2, c+1, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b, c, d+1, e+1⟩ => some ⟨a+1, b+1, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+2, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+1, b, c, d, e+3⟩
  | _ => none

/-- Phase 1: rule R4 transfers register `d` into `c`. -/
theorem phase1 : ∀ d b c, (⟨0, b, c, d, 0⟩ : Q) [fm]⊢* ⟨0, b, c + d, 0, 0⟩ := by
  intro d; induction d with
  | zero => intro b c; rw [show c + 0 = c from by ring]; finish
  | succ d ih =>
    intro b c
    step fm
    apply stepStar_trans (ih b (c + 1))
    rw [show (c + 1) + d = c + (d + 1) from by ring]; finish

/-- Phase 2: `m` rounds of (R5,R1) remove `2` from each of `b` and `c` and pump
`e` by `3`. -/
theorem pairs : ∀ m b c e, (⟨0, 2 * m + b, 2 * m + c, 0, e⟩ : Q) [fm]⊢* ⟨0, b, c, 0, e + 3 * m⟩ := by
  intro m; induction m with
  | zero =>
    intro b c e
    rw [show 2 * 0 + b = b from by ring, show 2 * 0 + c = c from by ring,
      show e + 3 * 0 = e from by ring]; finish
  | succ m ih =>
    intro b c e
    rw [show 2 * (m + 1) + b = (2 * m + b) + 1 + 1 from by ring,
      show 2 * (m + 1) + c = (2 * m + c) + 1 + 1 from by ring]
    step fm; step fm
    apply stepStar_trans (ih b c (e + 3))
    rw [show (e + 3) + 3 * m = e + 3 * (m + 1) from by ring]; finish

/-- Drain register `a` into `d` via rule R3. -/
theorem adrain : ∀ A b d, (⟨A, b, 0, d, 0⟩ : Q) [fm]⊢* ⟨0, b, 0, d + 2 * A, 0⟩ := by
  intro A; induction A with
  | zero => intro b d; rw [show d + 2 * 0 = d from by ring]; finish
  | succ A ih =>
    intro b d
    step fm
    apply stepStar_trans (ih b (d + 2))
    rw [show (d + 2) + 2 * A = d + 2 * (A + 1) from by ring]; finish

/-- Drain register `e` (rounds of R3,R2,R2) then finish with `adrain`. -/
theorem drain : ∀ F A b, (⟨A + 1, b, 0, 0, F⟩ : Q) [fm]⊢* ⟨0, b + F, 0, 2 * (A + 1) + F, 0⟩ := by
  intro F
  induction' F using Nat.strongRecOn with F ih
  intro A b
  rcases F with _ | _ | F
  · rw [show b + 0 = b from by ring, show 2 * (A + 1) + 0 = 0 + 2 * (A + 1) from by ring]
    exact adrain (A + 1) b 0
  · step fm; step fm
    rw [show 2 * (A + 1) + 1 = 1 + 2 * (A + 1) from by ring]
    exact adrain (A + 1) (b + 1) 1
  · step fm; step fm; step fm
    apply stepStar_trans (ih F (by omega) (A + 1) (b + 2))
    rw [show (b + 2) + F = b + (F + 1 + 1) from by ring,
      show 2 * (A + 1 + 1) + F = 2 * (A + 1) + (F + 1 + 1) from by ring]
    finish

/-- Settling tail for the odd `r=2` macro. -/
theorem tail2 : ∀ E, (⟨0, 0, 0, 1, E⟩ : Q) [fm]⊢* ⟨0, E, 0, E + 1, 0⟩ := by
  intro E; rcases E with _ | E
  · finish
  · step fm
    apply stepStar_trans (drain E 0 1)
    simp only [Nat.zero_add]
    rw [show 1 + E = E + 1 from by ring, show 2 * 1 + E = (E + 1) + 1 from by ring]; finish

/-- Macro `b=2m, r=1`. -/
theorem macro_e1 : ∀ m, (⟨0, 2 * m, 0, 2 * m + 1, 0⟩ : Q) [fm]⊢⁺ ⟨0, 3 * m + 3, 0, 3 * m + 5, 0⟩ := by
  intro m
  apply stepStar_stepPlus_stepPlus (phase1 (2 * m + 1) (2 * m) 0)
  simp only [Nat.zero_add]
  apply stepStar_stepPlus_stepPlus (pairs m 0 1 0)
  simp only [Nat.zero_add]
  step fm
  apply stepStar_trans (drain (3 * m + 3) 0 0)
  simp only [Nat.zero_add]
  rw [show 2 * 1 + (3 * m + 3) = 3 * m + 5 from by ring]; finish

/-- Macro `b=2m, r=2`. -/
theorem macro_e2 : ∀ m, (⟨0, 2 * m, 0, 2 * m + 2, 0⟩ : Q) [fm]⊢⁺ ⟨0, 3 * m + 1, 0, 3 * m + 3, 0⟩ := by
  intro m
  apply stepStar_stepPlus_stepPlus (phase1 (2 * m + 2) (2 * m) 0)
  simp only [Nat.zero_add]
  apply stepStar_stepPlus_stepPlus (pairs m 0 2 0)
  simp only [Nat.zero_add]
  step fm; step fm; step fm; step fm; step fm
  apply stepStar_trans (drain (3 * m + 1) 0 0)
  simp only [Nat.zero_add]
  rw [show 2 * 1 + (3 * m + 1) = 3 * m + 3 from by ring]; finish

/-- Macro `b=2m+1, r=1`. -/
theorem macro_o1 : ∀ m, (⟨0, 2 * m + 1, 0, 2 * m + 2, 0⟩ : Q) [fm]⊢⁺ ⟨0, 3 * m + 2, 0, 3 * m + 3, 0⟩ := by
  intro m
  apply stepStar_stepPlus_stepPlus (phase1 (2 * m + 2) (2 * m + 1) 0)
  simp only [Nat.zero_add]
  apply stepStar_stepPlus_stepPlus (pairs m 1 2 0)
  simp only [Nat.zero_add]
  step fm; step fm; step fm; step fm; step fm
  apply stepStar_trans (drain (3 * m + 1) 0 1)
  simp only [Nat.zero_add]
  rw [show 1 + (3 * m + 1) = 3 * m + 2 from by ring,
    show 2 * 1 + (3 * m + 1) = 3 * m + 3 from by ring]; finish

/-- Macro `b=2m+1, r=2`. -/
theorem macro_o2 : ∀ m, (⟨0, 2 * m + 1, 0, 2 * m + 3, 0⟩ : Q) [fm]⊢⁺ ⟨0, 3 * m, 0, 3 * m + 1, 0⟩ := by
  intro m
  apply stepStar_stepPlus_stepPlus (phase1 (2 * m + 3) (2 * m + 1) 0)
  simp only [Nat.zero_add]
  apply stepStar_stepPlus_stepPlus (pairs m 1 3 0)
  simp only [Nat.zero_add]
  step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm
  exact tail2 (3 * m)

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨0, 0, 0, 2, 0⟩ : Q)) (by execute fm 1)
  apply progress_nonhalt (P := fun q ↦ ∃ b,
    q = (⟨0, b, 0, b + 1, 0⟩ : Q) ∨ q = (⟨0, b, 0, b + 2, 0⟩ : Q))
  · rintro q ⟨b, rfl | rfl⟩
    · obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' b
      · exact ⟨⟨0, 3 * m + 3, 0, 3 * m + 5, 0⟩, ⟨3 * m + 3, Or.inr rfl⟩, macro_e1 m⟩
      · exact ⟨⟨0, 3 * m + 2, 0, 3 * m + 3, 0⟩, ⟨3 * m + 2, Or.inl rfl⟩, macro_o1 m⟩
    · obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' b
      · exact ⟨⟨0, 3 * m + 1, 0, 3 * m + 3, 0⟩, ⟨3 * m + 1, Or.inr rfl⟩, macro_e2 m⟩
      · exact ⟨⟨0, 3 * m, 0, 3 * m + 1, 0⟩, ⟨3 * m, Or.inl rfl⟩, macro_o2 m⟩
  · exact ⟨0, Or.inr rfl⟩

end Sz23_694_unofficial_127
