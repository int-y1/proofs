import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #334: [4/15, 3/77, 49/2, 65/7, 11/13, 7/5]

Vector representation:
```
 2 -1 -1  0  0  0
 0  1  0 -1 -1  0
-1  0  0  2  0  0
 0  0  1 -1  0  1
 0  0  0  0  1 -1
 0  0 -1  1  0  0
```

This Fractran program doesn't halt.

Writing states as `(a,b,c,d,e,f)`, the orbit is recurrent on the canonical family
`C(n,F) = (0,0,0,2n+2,0,F)` (only the growing register `d` and the counter `f`
nonzero). One macro runs four phases: an `R4` fill `d → c,f`, an `R5` drain `f → e`,
a coupled `R6/R2/R1/R3` diagonal that turns `(c,e)` into `a` while draining `c`, and
a final `R3/R2/R4/R1` tail that rebuilds `d` and the counter, giving
`C(n,F) ⊢⁺ C(3n+2+F, F+1)`, i.e. `d ↦ 3d+2f`, `f ↦ f+1`. Register `d` stays even
and grows (`2,6,20,64,198,…`) while the invariant `d ≥ f+1` (equivalently
`2·a ≥ e+1` at the diagonal) is preserved, so the coupled drain never runs the size
register out and the machine never halts.

Author: Claude
Tokens used: 163208
-/

namespace Sz23_694_unofficial_334

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e, f⟩ => some ⟨a+2, b, c, d, e, f⟩
  | ⟨a, b, c, d+1, e+1, f⟩ => some ⟨a, b+1, c, d, e, f⟩
  | ⟨a+1, b, c, d, e, f⟩ => some ⟨a, b, c, d+2, e, f⟩
  | ⟨a, b, c, d+1, e, f⟩ => some ⟨a, b, c+1, d, e, f+1⟩
  | ⟨a, b, c, d, e, f+1⟩ => some ⟨a, b, c, d, e+1, f⟩
  | ⟨a, b, c+1, d, e, f⟩ => some ⟨a, b, c, d+1, e, f⟩
  | _ => none

/-- Phase A (`R4` fill): each step moves one unit of `d` into `c`, incrementing `f`. -/
theorem fill_r4 : ∀ d c f, (⟨0, 0, c, d, 0, f⟩ : Q) [fm]⊢* ⟨0, 0, c + d, 0, 0, f + d⟩ := by
  intro d
  induction d with
  | zero => intro c f; rw [show c + 0 = c from by ring, show f + 0 = f from by ring]; exists 0
  | succ d ih =>
    intro c f
    step fm
    apply stepStar_trans (ih (c + 1) (f + 1))
    rw [show (c + 1) + d = c + (d + 1) from by ring, show (f + 1) + d = f + (d + 1) from by ring]
    finish

/-- Phase B (`R5` drain): move all of `f` into `e`. -/
theorem fill_r5 : ∀ f c e, (⟨0, 0, c, 0, e, f⟩ : Q) [fm]⊢* ⟨0, 0, c, 0, e + f, 0⟩ := by
  intro f
  induction f with
  | zero => intro c e; rw [show e + 0 = e from by ring]; exists 0
  | succ f ih =>
    intro c e
    step fm
    apply stepStar_trans (ih c (e + 1))
    rw [show (e + 1) + f = e + (f + 1) from by ring]
    finish

/-- Diagonal opening round (`R6,R2,R1`). -/
theorem c1a : ∀ c e, (⟨0, 0, c + 2, 0, e + 1, 0⟩ : Q) [fm]⊢* ⟨2, 0, c, 0, e, 0⟩ := by
  intro c e
  step fm; step fm; step fm; finish

/-- Diagonal steady round (`R3,R2,R1,R2,R1`): removes 2 from `c`, 2 from `e`, adds 3 to `a`. -/
theorem round_c : ∀ a c e, (⟨a + 1, 0, c + 2, 0, e + 2, 0⟩ : Q) [fm]⊢* ⟨a + 4, 0, c, 0, e, 0⟩ := by
  intro a c e
  step fm; step fm; step fm; step fm; step fm; finish

/-- Iterated steady rounds draining all of `c` (which is `2k`). -/
theorem steady_chain : ∀ k a e,
    (⟨a + 1, 0, 2 * k, 0, e + 2 * k, 0⟩ : Q) [fm]⊢* ⟨a + 1 + 3 * k, 0, 0, 0, e, 0⟩ := by
  intro k
  induction k with
  | zero =>
    intro a e
    rw [show 2 * 0 = 0 from by ring, show e + 2 * 0 = e from by ring,
        show a + 1 + 3 * 0 = a + 1 from by ring]
    exists 0
  | succ k ih =>
    intro a e
    rw [show 2 * (k + 1) = 2 * k + 2 from by ring]
    rw [show e + (2 * k + 2) = (e + 2 * k) + 2 from by ring]
    apply stepStar_trans (round_c a (2 * k) (e + 2 * k))
    apply stepStar_trans (ih (a + 3) e)
    rw [show (a + 3) + 1 + 3 * k = a + 1 + 3 * (k + 1) from by ring]
    finish

/-- Tail round (`R3,R2,R2`): drains 2 from `e`, adds 2 to `b`, 1 removed from `a`. -/
theorem round_e : ∀ a b e, (⟨a + 1, b, 0, 0, e + 2, 0⟩ : Q) [fm]⊢* ⟨a, b + 2, 0, 0, e, 0⟩ := by
  intro a b e
  step fm; step fm; step fm; finish

/-- Tail last round (`R3,R2`) for the final unit of `e`. -/
theorem round_e_last : ∀ a b, (⟨a + 1, b, 0, 0, 1, 0⟩ : Q) [fm]⊢* ⟨a, b + 1, 0, 1, 0, 0⟩ := by
  intro a b
  step fm; step fm; finish

/-- Draining an even `e = 2m` into `b`. -/
theorem t1a_even : ∀ m a b, (⟨a + m, b, 0, 0, 2 * m, 0⟩ : Q) [fm]⊢* ⟨a, b + 2 * m, 0, 0, 0, 0⟩ := by
  intro m
  induction m with
  | zero =>
    intro a b
    rw [show a + 0 = a from by ring, show 2 * 0 = 0 from by ring, show b + 2 * 0 = b from by ring]
    exists 0
  | succ m ih =>
    intro a b
    rw [show a + (m + 1) = (a + m) + 1 from by ring, show 2 * (m + 1) = (2 * m) + 2 from by ring]
    apply stepStar_trans (round_e (a + m) b (2 * m))
    apply stepStar_trans (ih a (b + 2))
    rw [show (b + 2) + 2 * m = b + 2 * (m + 1) from by ring]
    finish

/-- Draining an odd `e = 2m+1` into `b`, leaving `d = 1`. -/
theorem t1a_odd : ∀ m a b,
    (⟨a + m + 1, b, 0, 0, 2 * m + 1, 0⟩ : Q) [fm]⊢* ⟨a, b + (2 * m + 1), 0, 1, 0, 0⟩ := by
  intro m
  induction m with
  | zero =>
    intro a b
    rw [show a + 0 + 1 = a + 1 from by ring, show 2 * 0 + 1 = 1 from by ring,
        show b + (2 * 0 + 1) = b + 1 from by ring]
    exact round_e_last a b
  | succ m ih =>
    intro a b
    rw [show a + (m + 1) + 1 = (a + m + 1) + 1 from by ring,
        show 2 * (m + 1) + 1 = (2 * m + 1) + 2 from by ring]
    apply stepStar_trans (round_e (a + m + 1) b (2 * m + 1))
    apply stepStar_trans (ih a (b + 2))
    rw [show (b + 2) + (2 * m + 1) = b + (2 * (m + 1) + 1) from by ring]
    finish

/-- Drain remaining `a` into `d` via `R3`. -/
theorem adrain : ∀ a b d, (⟨a, b, 0, d, 0, 0⟩ : Q) [fm]⊢* ⟨0, b, 0, d + 2 * a, 0, 0⟩ := by
  intro a
  induction a with
  | zero => intro b d; rw [show d + 2 * 0 = d from by ring]; exists 0
  | succ a ih =>
    intro b d
    step fm
    apply stepStar_trans (ih b (d + 2))
    rw [show (d + 2) + 2 * a = d + 2 * (a + 1) from by ring]
    finish

/-- Escalator (`R4,R1,R3,R3`): each round moves one unit of `b` to `d` (×3) and to `f`. -/
theorem t2 : ∀ B d f, (⟨0, B, 0, d + 1, 0, f⟩ : Q) [fm]⊢* ⟨0, 0, 0, d + 1 + 3 * B, 0, f + B⟩ := by
  intro B
  induction B with
  | zero => intro d f; rw [show d + 1 + 3 * 0 = d + 1 from by ring, show f + 0 = f from by ring]; exists 0
  | succ B ih =>
    intro d f
    step fm; step fm; step fm; step fm
    apply stepStar_trans (ih (d + 3) (f + 1))
    rw [show (d + 3) + 1 + 3 * B = d + 1 + 3 * (B + 1) from by ring,
        show (f + 1) + B = f + (B + 1) from by ring]
    finish

/-- Full tail: `(A,0,0,0,e,0) ⊢* (0,0,0,2A+2e,0,e)` provided `e + 1 ≤ 2A`. -/
theorem tfull : ∀ A e, e + 1 ≤ 2 * A →
    (⟨A, 0, 0, 0, e, 0⟩ : Q) [fm]⊢* ⟨0, 0, 0, 2 * A + 2 * e, 0, e⟩ := by
  intro A e hle
  obtain ⟨m, hm | hm⟩ : ∃ m, e = 2 * m ∨ e = 2 * m + 1 := ⟨e / 2, by omega⟩
  · subst hm
    obtain ⟨r, hr⟩ : ∃ r, A = m + 1 + r := ⟨A - (m + 1), by omega⟩
    subst hr
    have h1 := t1a_even m (r + 1) 0
    rw [show (r + 1) + m = m + 1 + r from by ring, show 0 + 2 * m = 2 * m from by ring] at h1
    have h2 := adrain (r + 1) (2 * m) 0
    rw [show 0 + 2 * (r + 1) = (2 * r + 1) + 1 from by ring] at h2
    have h3 := t2 (2 * m) (2 * r + 1) 0
    rw [show (2 * r + 1) + 1 + 3 * (2 * m) = 2 * (m + 1 + r) + 2 * (2 * m) from by ring,
        show 0 + 2 * m = 2 * m from by ring] at h3
    exact stepStar_trans h1 (stepStar_trans h2 h3)
  · subst hm
    obtain ⟨r, hr⟩ : ∃ r, A = m + 1 + r := ⟨A - (m + 1), by omega⟩
    subst hr
    have h1 := t1a_odd m r 0
    rw [show r + m + 1 = m + 1 + r from by ring, show 0 + (2 * m + 1) = 2 * m + 1 from by ring] at h1
    have h2 := adrain r (2 * m + 1) 1
    rw [show 1 + 2 * r = (2 * r) + 1 from by ring] at h2
    have h3 := t2 (2 * m + 1) (2 * r) 0
    rw [show (2 * r) + 1 + 3 * (2 * m + 1) = 2 * (m + 1 + r) + 2 * (2 * m + 1) from by ring,
        show 0 + (2 * m + 1) = 2 * m + 1 from by ring] at h3
    exact stepStar_trans h1 (stepStar_trans h2 h3)

/-- The canonical macro `C(n,F) ⊢⁺ C(3n+2+F, F+1)`. -/
theorem macroStep : ∀ n F, F ≤ 2 * n + 1 →
    (⟨0, 0, 0, 2 * n + 2, 0, F⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 6 * n + 6 + 2 * F, 0, F + 1⟩ := by
  intro n F hF
  have hA := fill_r4 (2 * n + 2) 0 F
  rw [show (0 : ℕ) + (2 * n + 2) = 2 * n + 2 from by ring,
      show F + (2 * n + 2) = 2 * n + 2 + F from by ring] at hA
  have hB := fill_r5 (2 * n + 2 + F) (2 * n + 2) 0
  rw [show (0 : ℕ) + (2 * n + 2 + F) = 2 * n + 2 + F from by ring] at hB
  have hC := c1a (2 * n) (2 * n + 1 + F)
  rw [show (2 * n) + 2 = 2 * n + 2 from by ring, show (2 * n + 1 + F) + 1 = 2 * n + 2 + F from by ring] at hC
  have hD := steady_chain n 1 (F + 1)
  rw [show 1 + 1 = 2 from by ring, show (F + 1) + 2 * n = 2 * n + 1 + F from by ring,
      show 1 + 1 + 3 * n = 3 * n + 2 from by ring] at hD
  have hT := tfull (3 * n + 2) (F + 1) (by omega)
  rw [show 2 * (3 * n + 2) + 2 * (F + 1) = 6 * n + 6 + 2 * F from by ring] at hT
  have hall := stepStar_trans hA (stepStar_trans hB (stepStar_trans hC (stepStar_trans hD hT)))
  refine stepStar_stepPlus hall (fun h => ?_)
  simp only [Prod.mk.injEq] at h
  omega

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨0, 0, 0, 2, 0, 0⟩) (by execute fm 1)
  apply progress_nonhalt (fm := fm)
    (P := fun q => ∃ n F : ℕ, q = ⟨0, 0, 0, 2 * n + 2, 0, F⟩ ∧ F ≤ 2 * n + 1)
  · intro c ⟨n, F, hq, hF⟩
    subst hq
    refine ⟨⟨0, 0, 0, 6 * n + 6 + 2 * F, 0, F + 1⟩, ⟨3 * n + 2 + F, F + 1, ?_, by omega⟩, macroStep n F hF⟩
    have : 2 * (3 * n + 2 + F) + 2 = 6 * n + 6 + 2 * F := by ring
    rw [this]
  · exact ⟨0, 0, by decide, by decide⟩

end Sz23_694_unofficial_334
