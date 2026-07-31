import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #406: [5/6, 49/33, 9/35, 22/7, 231/2]

Vector representation:
```
-1 -1  1  0  0
 0 -1  0  2 -1
 0  2 -1 -1  0
 1  0  0 -1  1
-1  1  0  1  1
```

This Fractran program doesn't halt.

The orbit conserves the invariant `3a + 4b + 7c + d - 2e = 3`, and it visits a
canonical family `(0,0,0, 2e+3, e)` indexed by the growing register `e`. From such a
state the orbit first empties `d` into `a` (giving `(2e+3, 0,0,0, 3e+3)`), then runs a
mod-4 "carry" phase that converts `a` into `c ≈ a/2` while nudging `e`, and finally
drains `c` back into `d` and `e`. The net effect is a clean parity-dispatched affine
map on `e`: if `e` is even then `e ↦ 3e/2 + 1`, and if `e` is odd then `e ↦ (3e+3)/2`.
Both branches strictly increase `e` and always land back on a canonical state (`d`
stays positive, so a step is always enabled), so the machine runs forever.

Author: Claude
Tokens used: 128825
-/

namespace Sz23_694_unofficial_406

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b+1, c, d, e+1⟩ => some ⟨a, b, c, d+2, e⟩
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a+1, b, c, d, e+1⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d+1, e+1⟩
  | _ => none

/-! ## Robust single-step lemmas (registers `c`,`d` may be symbolic). -/

theorem r5step (a c e : ℕ) : ((a+1, 0, c, 0, e) : Q) [fm]⊢ (a, 1, c, 1, e+1) := by
  rcases c with _ | c <;> rfl

theorem r2any (b c d e : ℕ) : ((0, b+1, c, d, e+1) : Q) [fm]⊢ (0, b, c, d+2, e) := by
  rcases c with _ | c <;> rcases d with _ | d <;> rfl

theorem r3step (c d e : ℕ) : ((0, 0, c+1, d+1, e) : Q) [fm]⊢ (0, 2, c, d, e) := by
  rfl

theorem r4step (a d e : ℕ) : ((a, 0, 0, d+1, e) : Q) [fm]⊢ (a+1, 0, 0, d, e+1) := by
  rcases a with _ | a <;> rfl

/-! ## Phase lemmas. -/

/-- Empty `d` into `a` via repeated `R4`. -/
theorem phaseA : ∀ j a e, ((a, 0, 0, j, e) : Q) [fm]⊢* (a+j, 0, 0, 0, e+j) := by
  intro j; induction' j with j ih <;> intro a e
  · finish
  · apply stepStar_trans (step_stepStar (r4step a j e))
    rw [show a+(j+1) = (a+1)+j from by ring, show e+(j+1) = (e+1)+j from by ring]
    exact ih (a+1) (e+1)

/-- One mod-4 carry round: consume 4 from `a`, add 2 to `c`, add 1 to `e`. -/
theorem b1round (a c e : ℕ) : ((a+4, 0, c, 0, e) : Q) [fm]⊢* (a, 0, c+2, 0, e+1) := by
  apply stepStar_trans (step_stepStar (r5step (a+3) c e))
  step fm
  step fm
  step fm
  step fm
  finish

/-- Iterated carry rounds. -/
theorem manyB1 : ∀ j a c e, ((a + 4*j, 0, c, 0, e) : Q) [fm]⊢* (a, 0, c + 2*j, 0, e + j) := by
  intro j; induction' j with j ih <;> intro a c e
  · simp only [Nat.mul_zero, Nat.add_zero]; finish
  · rw [show a + 4*(j+1) = (a+4*j)+4 from by ring,
        show c + 2*(j+1) = (c+2)+2*j from by ring,
        show e + (j+1) = (e+1)+j from by ring]
    exact stepStar_trans (b1round (a+4*j) c e) (ih a (c+2) (e+1))

/-- Carry-phase finish when the leftover is `a = 3` (i.e. `e` even). -/
theorem finish3 (c e : ℕ) : ((3, 0, c, 0, e) : Q) [fm]⊢* (0, 0, c+1, 2, e) := by
  apply stepStar_trans (step_stepStar (r5step 2 c e))
  step fm
  step fm
  step fm
  exact step_stepStar (r2any 0 (c+1) 0 e)

/-- Carry-phase finish when the leftover is `a = 1` (i.e. `e` odd). -/
theorem finish1 (c e : ℕ) : ((1, 0, c, 0, e) : Q) [fm]⊢* (0, 0, c, 3, e) := by
  apply stepStar_trans (step_stepStar (r5step 0 c e))
  exact step_stepStar (r2any 0 c 1 e)

/-- Drain `c` back into `d` and `e` via `R3,R2,R2` rounds. -/
theorem manyB2 : ∀ c d e, ((0, 0, c, d+1, e + 2*c) : Q) [fm]⊢* (0, 0, 0, d+1+3*c, e) := by
  intro c; induction' c with c ih <;> intro d e
  · simp only [Nat.mul_zero, Nat.add_zero]; finish
  · have h1 : ((0, 0, c+1, d+1, e + 2*(c+1)) : Q) [fm]⊢* (0, 0, c, d+4, e + 2*c) := by
      apply stepStar_trans (step_stepStar (r3step c d (e + 2*(c+1))))
      rw [show e + 2*(c+1) = (e + 2*c + 1) + 1 from by ring]
      apply stepStar_trans (step_stepStar (r2any 1 c d (e + 2*c + 1)))
      apply stepStar_trans (step_stepStar (r2any 0 c (d+2) (e + 2*c)))
      finish
    rw [show d+1+3*(c+1) = (d+3)+1+3*c from by ring]
    exact stepStar_trans h1 (ih (d+3) e)

/-! ## Canonical → canonical macros. -/

/-- `e = 2m` (even): `e ↦ 3m+1`. -/
theorem macroEven : ∀ m,
    ((0, 0, 0, 2*(2*m)+3, 2*m) : Q) [fm]⊢⁺ (0, 0, 0, 2*(3*m+1)+3, 3*m+1) := by
  intro m
  rw [show 2*(2*m)+3 = 4*m+3 from by ring, show 2*(3*m+1)+3 = 6*m+5 from by ring]
  apply stepStar_stepPlus_stepPlus (phaseA (4*m+3) 0 (2*m))
  simp only [Nat.zero_add]
  rw [show 2*m + (4*m+3) = 6*m+3 from by ring, show (4:ℕ)*m+3 = 3+4*m from by ring]
  apply stepStar_stepPlus_stepPlus (manyB1 m 3 0 (6*m+3))
  simp only [Nat.zero_add]
  rw [show (6*m+3) + m = 7*m+3 from by ring]
  apply stepStar_stepPlus_stepPlus (finish3 (2*m) (7*m+3))
  rw [show (7:ℕ)*m+3 = (3*m+1) + 2*(2*m+1) from by ring,
      show (6:ℕ)*m+5 = 1+1+3*(2*m+1) from by ring]
  exact stepStar_stepPlus (manyB2 (2*m+1) 1 (3*m+1))
    (by simp only [ne_eq, Prod.mk.injEq]; omega)

/-- `e = 2m+1` (odd): `e ↦ 3m+3`. -/
theorem macroOdd : ∀ m,
    ((0, 0, 0, 2*(2*m+1)+3, 2*m+1) : Q) [fm]⊢⁺ (0, 0, 0, 2*(3*m+3)+3, 3*m+3) := by
  intro m
  rw [show 2*(2*m+1)+3 = 4*m+5 from by ring, show 2*(3*m+3)+3 = 6*m+9 from by ring]
  apply stepStar_stepPlus_stepPlus (phaseA (4*m+5) 0 (2*m+1))
  simp only [Nat.zero_add]
  rw [show (2*m+1) + (4*m+5) = 6*m+6 from by ring, show (4:ℕ)*m+5 = 1+4*(m+1) from by ring]
  apply stepStar_stepPlus_stepPlus (manyB1 (m+1) 1 0 (6*m+6))
  simp only [Nat.zero_add]
  rw [show (6*m+6) + (m+1) = 7*m+7 from by ring]
  apply stepStar_stepPlus_stepPlus (finish1 (2*(m+1)) (7*m+7))
  rw [show (7:ℕ)*m+7 = (3*m+3) + 2*(2*(m+1)) from by ring,
      show (6:ℕ)*m+9 = 2+1+3*(2*(m+1)) from by ring]
  exact stepStar_stepPlus (manyB2 (2*(m+1)) 2 (3*m+3))
    (by simp only [ne_eq, Prod.mk.injEq]; omega)

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ((0, 0, 0, 3, 0) : Q)) (by execute fm 2)
  apply progress_nonhalt (P := fun q ↦ ∃ e, q = ((0, 0, 0, 2*e+3, e) : Q))
  · rintro q ⟨e, rfl⟩
    obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' e
    · exact ⟨(0, 0, 0, 2*(3*m+1)+3, 3*m+1), ⟨3*m+1, rfl⟩, macroEven m⟩
    · exact ⟨(0, 0, 0, 2*(3*m+3)+3, 3*m+3), ⟨3*m+3, rfl⟩, macroOdd m⟩
  · exact ⟨0, rfl⟩

end Sz23_694_unofficial_406
