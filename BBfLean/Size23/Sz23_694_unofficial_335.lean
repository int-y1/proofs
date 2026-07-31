import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #335: [4/15, 3/77, 65/7, 49/2, 11/13, 7/5]

Vector representation:
```
 2 -1 -1  0  0  0
 0  1  0 -1 -1  0
 0  0  1 -1  0  1
-1  0  0  2  0  0
 0  0  0  0  1 -1
 0  0 -1  1  0  0
```

This Fractran program doesn't halt.

This is the priority-swapped sibling of #334 (`49/2` and `65/7` are exchanged), which
moves the growing register from `d` to `c`. Writing states as `(a,b,c,d,e,f)`, the
orbit is recurrent on the canonical family `C(n,F) = (0,0,2n+2,0,0,2n+2+F)` (only the
growing register `c` and the counter `f` nonzero). One macro runs four phases: an `R5`
drain `f → e`, a coupled `R6/R2/R1/R4` diagonal that turns `(c,e)` into `a` while
draining `c`, and a tail that drains `e` into `b`, folds the leftover through
`R4/R3/R1`, then repeatedly refills `c` and the counter via `R4/R3/R3`, giving
`C(n,F) ⊢⁺ C(3n+2+F, F+1)`, i.e. `c ↦ 3c+2F`, `F ↦ F+1`. Register `c` stays even and
grows (`2,6,20,64,198,…`) while the invariant `F ≤ 2n+1` (i.e. the tail precondition
`e+1 ≤ 2A` at the diagonal exit) is preserved, so the coupled drain never runs the size
register out and the machine never halts.

Author: Claude
Tokens used: 95625
-/

namespace Sz23_694_unofficial_335

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e, f⟩ => some ⟨a+2, b, c, d, e, f⟩
  | ⟨a, b, c, d+1, e+1, f⟩ => some ⟨a, b+1, c, d, e, f⟩
  | ⟨a, b, c, d+1, e, f⟩ => some ⟨a, b, c+1, d, e, f+1⟩
  | ⟨a+1, b, c, d, e, f⟩ => some ⟨a, b, c, d+2, e, f⟩
  | ⟨a, b, c, d, e, f+1⟩ => some ⟨a, b, c, d, e+1, f⟩
  | ⟨a, b, c+1, d, e, f⟩ => some ⟨a, b, c, d+1, e, f⟩
  | _ => none

/-- Phase 1 (`R5` drain): move all of `f` into `e`. -/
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

/-- Diagonal steady round (`R4,R2,R1,R2,R1`): removes 2 from `c`, 2 from `e`, adds 3 to `a`. -/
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

/-- Tail T1 round (`R4,R2,R2`): drains 2 from `e`, adds 2 to `b`, 1 removed from `a`. -/
theorem round_e : ∀ a b e, (⟨a + 1, b, 0, 0, e + 2, 0⟩ : Q) [fm]⊢* ⟨a, b + 2, 0, 0, e, 0⟩ := by
  intro a b e
  step fm; step fm; step fm; finish

/-- Tail T1 last round (`R4,R2`) for the final unit of `e`. -/
theorem round_e_last : ∀ a b, (⟨a + 1, b, 0, 0, 1, 0⟩ : Q) [fm]⊢* ⟨a, b + 1, 0, 1, 0, 0⟩ := by
  intro a b
  step fm; step fm; finish

/-- T1 draining an even `e = 2m` into `b`. -/
theorem drain_e_even : ∀ m a b, (⟨a + m, b, 0, 0, 2 * m, 0⟩ : Q) [fm]⊢* ⟨a, b + 2 * m, 0, 0, 0, 0⟩ := by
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

/-- T1 draining an odd `e = 2m+1` into `b`, leaving `d = 1`. -/
theorem drain_e_odd : ∀ m a b,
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

/-- T2 bridge (`R3,R1`): fold the leftover `d = 1` (odd case) through `c` into `a`. -/
theorem odd_bridge : ∀ a b, (⟨a, b + 1, 0, 1, 0, 0⟩ : Q) [fm]⊢* ⟨a + 2, b, 0, 0, 0, 1⟩ := by
  intro a b
  step fm; step fm; finish

/-- T2 (`R4,R3,R1,R3,R1` rounds): drain `b = 2m` into `a`, producing `f`. -/
theorem drain_b : ∀ m a f, (⟨a + 1, 2 * m, 0, 0, 0, f⟩ : Q) [fm]⊢* ⟨a + 1 + 3 * m, 0, 0, 0, 0, f + 2 * m⟩ := by
  intro m
  induction m with
  | zero =>
    intro a f
    rw [show 2 * 0 = 0 from by ring, show a + 1 + 3 * 0 = a + 1 from by ring,
        show f + 2 * 0 = f from by ring]
    exists 0
  | succ m ih =>
    intro a f
    rw [show 2 * (m + 1) = 2 * m + 2 from by ring]
    step fm; step fm; step fm; step fm; step fm
    apply stepStar_trans (ih (a + 3) (f + 2))
    rw [show (a + 3) + 1 + 3 * m = a + 1 + 3 * (m + 1) from by ring,
        show (f + 2) + 2 * m = f + 2 * (m + 1) from by ring]
    finish

/-- T3 (`R4,R3,R3` rounds): drain `a` into `c` (×2) and the counter `f` (×2). -/
theorem drain_a : ∀ a c f, (⟨a, 0, c, 0, 0, f⟩ : Q) [fm]⊢* ⟨0, 0, c + 2 * a, 0, 0, f + 2 * a⟩ := by
  intro a
  induction a with
  | zero =>
    intro c f
    rw [show c + 2 * 0 = c from by ring, show f + 2 * 0 = f from by ring]
    exists 0
  | succ a ih =>
    intro c f
    step fm; step fm; step fm
    apply stepStar_trans (ih (c + 2) (f + 2))
    rw [show (c + 2) + 2 * a = c + 2 * (a + 1) from by ring,
        show (f + 2) + 2 * a = f + 2 * (a + 1) from by ring]
    finish

/-- Full tail: `(A,0,0,0,e,0) ⊢* (0,0,2A+2e,0,0,2A+3e)` provided `e + 1 ≤ 2A`. -/
theorem tfull : ∀ A e, e + 1 ≤ 2 * A →
    (⟨A, 0, 0, 0, e, 0⟩ : Q) [fm]⊢* ⟨0, 0, 2 * A + 2 * e, 0, 0, 2 * A + 3 * e⟩ := by
  intro A e hle
  obtain ⟨m, hm | hm⟩ : ∃ m, e = 2 * m ∨ e = 2 * m + 1 := ⟨e / 2, by omega⟩
  · subst hm
    obtain ⟨r, hr⟩ : ∃ r, A = m + r + 1 := ⟨A - m - 1, by omega⟩
    subst hr
    have h1 := drain_e_even m (r + 1) 0
    rw [show (r + 1) + m = m + r + 1 from by ring, show 0 + 2 * m = 2 * m from by ring] at h1
    have h2 := drain_b m r 0
    rw [show (0 : ℕ) + 2 * m = 2 * m from by ring] at h2
    have h3 := drain_a (r + 1 + 3 * m) 0 (2 * m)
    rw [show (0 : ℕ) + 2 * (r + 1 + 3 * m) = 2 * (m + r + 1) + 2 * (2 * m) from by ring,
        show 2 * m + 2 * (r + 1 + 3 * m) = 2 * (m + r + 1) + 3 * (2 * m) from by ring] at h3
    exact stepStar_trans h1 (stepStar_trans h2 h3)
  · subst hm
    obtain ⟨r, hr⟩ : ∃ r, A = m + r + 1 := ⟨A - m - 1, by omega⟩
    subst hr
    have h1 := drain_e_odd m r 0
    rw [show r + m + 1 = m + r + 1 from by ring, show (0 : ℕ) + (2 * m + 1) = 2 * m + 1 from by ring] at h1
    have h2 := odd_bridge r (2 * m)
    rw [show (2 * m) + 1 = 2 * m + 1 from by ring] at h2
    have h3 := drain_b m (r + 1) 1
    rw [show (r + 1) + 1 = r + 2 from by ring, show (1 : ℕ) + 2 * m = 2 * m + 1 from by ring] at h3
    have h4 := drain_a (r + 2 + 3 * m) 0 (2 * m + 1)
    rw [show (0 : ℕ) + 2 * (r + 2 + 3 * m) = 2 * (m + r + 1) + 2 * (2 * m + 1) from by ring,
        show (2 * m + 1) + 2 * (r + 2 + 3 * m) = 2 * (m + r + 1) + 3 * (2 * m + 1) from by ring] at h4
    exact stepStar_trans h1 (stepStar_trans h2 (stepStar_trans h3 h4))

/-- The canonical macro `C(n,F) ⊢⁺ C(3n+2+F, F+1)`. -/
theorem macroStep : ∀ n F, F ≤ 2 * n + 1 →
    (⟨0, 0, 2 * n + 2, 0, 0, 2 * n + 2 + F⟩ : Q) [fm]⊢⁺ ⟨0, 0, 6 * n + 6 + 2 * F, 0, 0, 6 * n + 7 + 3 * F⟩ := by
  intro n F hF
  have hA := fill_r5 (2 * n + 2 + F) (2 * n + 2) 0
  rw [show (0 : ℕ) + (2 * n + 2 + F) = 2 * n + 2 + F from by ring] at hA
  have hB := c1a (2 * n) (2 * n + 1 + F)
  rw [show (2 * n) + 2 = 2 * n + 2 from by ring, show (2 * n + 1 + F) + 1 = 2 * n + 2 + F from by ring] at hB
  have hC := steady_chain n 1 (F + 1)
  rw [show 1 + 1 = 2 from by ring, show (F + 1) + 2 * n = 2 * n + 1 + F from by ring,
      show 1 + 1 + 3 * n = 3 * n + 2 from by ring] at hC
  have hT := tfull (3 * n + 2) (F + 1) (by omega)
  rw [show 2 * (3 * n + 2) + 2 * (F + 1) = 6 * n + 6 + 2 * F from by ring,
      show 2 * (3 * n + 2) + 3 * (F + 1) = 6 * n + 7 + 3 * F from by ring] at hT
  have hall := stepStar_trans hA (stepStar_trans hB (stepStar_trans hC hT))
  refine stepStar_stepPlus hall (fun h => ?_)
  simp only [Prod.mk.injEq] at h
  omega

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨0, 0, 2, 0, 0, 2⟩) (by execute fm 3)
  apply progress_nonhalt (fm := fm)
    (P := fun q => ∃ n F : ℕ, q = ⟨0, 0, 2 * n + 2, 0, 0, 2 * n + 2 + F⟩ ∧ F ≤ 2 * n + 1)
  · intro c ⟨n, F, hq, hF⟩
    subst hq
    refine ⟨⟨0, 0, 2 * (3 * n + 2 + F) + 2, 0, 0, 2 * (3 * n + 2 + F) + 2 + (F + 1)⟩,
      ⟨3 * n + 2 + F, F + 1, rfl, by omega⟩, ?_⟩
    have e1 : 2 * (3 * n + 2 + F) + 2 = 6 * n + 6 + 2 * F := by ring
    have e2 : 2 * (3 * n + 2 + F) + 2 + (F + 1) = 6 * n + 7 + 3 * F := by ring
    rw [e2, e1]
    exact macroStep n F hF
  · exact ⟨0, 0, by decide, by decide⟩

end Sz23_694_unofficial_335
