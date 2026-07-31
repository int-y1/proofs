import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #257: [28/15, 63/242, 35/2, 11/7, 3/11]

Vector representation:
```
 2 -1 -1  1  0
-1  2  0  1 -2
-1  0  1  1  0
 0  0  0 -1  1
 0  1  0  0 -1
```

This Fractran program doesn't halt.

The reachable orbit funnels into canonical states `(0,0,C,2k+1,0)` (so the `d` register
is always odd), and the induced map is a clean two-parameter recurrence
`(C,k) ↦ (C+k+1, 3k+1)`: `d` triples each round (`2k+1 ↦ 6k+3`) and `C` grows by `k+1`,
so both grow without bound.  The macro `(0,0,C,2k+1,0) ⊢⁺ (0,0,C+k+1,6k+3,0)` holds on
the region `k+2 ≤ 2C ≤ 2k+2`, which is closed under the map and contains the first
canonical state `(0,0,1,1,0)`.  Each round decomposes into: an R4 chain draining `d`
into `e`; an `R5,R1` kick; an `R2,R1,R1` odometer unit repeated to drain `c` two at a
time (with a short `R2,R1` tail when `c` is odd); an R2 chain draining the remaining `e`;
an `R3,R1` chain draining the leftover `b`; and a final R3 chain refilling `c` for the
next canonical state.

Author: Claude Code (Opus 4.8)
Tokens used: 177942
-/

namespace Sz23_694_unofficial_257

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+2, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e+2⟩ => some ⟨a, b+2, c, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+1, d+1, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b+1, c, d, e⟩
  | _ => none

/-! ## Single-step lemmas (robust to symbolic registers). -/

theorem sR1 : ∀ a b c d e, ((a, b+1, c+1, d, e) : Q) [fm]⊢ (a+2, b, c, d+1, e) := by
  intro a b c d e; rfl

theorem sR2b0 : ∀ a c d e, ((a+1, 0, c, d, e+2) : Q) [fm]⊢ (a, 2, c, d+1, e) := by
  intro a c d e; rfl

theorem sR2c0 : ∀ a b d e, ((a+1, b, 0, d, e+2) : Q) [fm]⊢ (a, b+2, 0, d+1, e) := by
  intro a b d e; rcases b with _ | b <;> rfl

theorem sR3b : ∀ a b d, ((a+1, b, 0, d, 0) : Q) [fm]⊢ (a, b, 1, d+1, 0) := by
  intro a b d; rcases b with _ | b <;> rfl

theorem sR3c : ∀ a c d, ((a+1, 0, c, d, 0) : Q) [fm]⊢ (a, 0, c+1, d+1, 0) := by
  intro a c d; rfl

theorem sR5 : ∀ c e, ((0, 0, c, 0, e+1) : Q) [fm]⊢ (0, 1, c, 0, e) := by
  intro c e; rcases c with _ | c <;> rcases e with _ | e <;> rfl

/-! ## Phase chains. -/

/-- R4 drains `d` into `e`. -/
theorem drainD : ∀ d c e, ((0, 0, c, d, e) : Q) [fm]⊢* (0, 0, c, 0, d + e) := by
  intro d; induction d with
  | zero => intro c e; rw [Nat.zero_add]; finish
  | succ d ih =>
    intro c e
    step fm
    rw [show d + 1 + e = d + (e + 1) from by ring]
    exact ih c (e + 1)

/-- The `R2,R1,R1` unit repeated `t` times: removes `2t` from `c`, `2t` from `e`,
adds `3t` to `a` and `d`. -/
theorem unit : ∀ t a c d e,
    ((a+1, 0, 2*t + c, d, 2*t + e) : Q) [fm]⊢* (a+1+3*t, 0, c, d+3*t, e) := by
  intro t; induction t with
  | zero => intro a c d e; simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero]; finish
  | succ t ih =>
    intro a c d e
    rw [show 2*(t+1) + c = (2*t + c) + 2 from by ring,
        show 2*(t+1) + e = (2*t + e) + 2 from by ring]
    step fm
    step fm
    step fm
    rw [show a+1+3*(t+1) = (a+3)+1+3*t from by ring,
        show d+3*(t+1) = (d+3)+3*t from by ring]
    exact ih (a+3) c (d+3) e

/-- R2 drains `e` (needs `a ≥ m`). -/
theorem edrain : ∀ m a b d, ((a + m, b, 0, d, 2*m) : Q) [fm]⊢* (a, b + 2*m, 0, d + m, 0) := by
  intro m; induction m with
  | zero => intro a b d; simp only [Nat.add_zero, Nat.mul_zero]; finish
  | succ m ih =>
    intro a b d
    rw [show 2*(m+1) = 2*m + 2 from by ring,
        show a + (m+1) = (a + m) + 1 from by ring]
    apply stepStar_trans (step_stepStar (sR2c0 (a+m) b d (2*m)))
    rw [show b + (2*m+2) = (b+2) + 2*m from by ring,
        show d + (m+1) = (d+1) + m from by ring]
    exact ih a (b+2) (d+1)

/-- `R3,R1` pairs drain `b` into `a` (×1) and `d` (×2) (needs `a ≥ 1`). -/
theorem bdrain : ∀ B a d, ((a+1, B, 0, d, 0) : Q) [fm]⊢* (a+1+B, 0, 0, d + 2*B, 0) := by
  intro B; induction B with
  | zero => intro a d; simp only [Nat.add_zero, Nat.mul_zero]; finish
  | succ B ih =>
    intro a d
    apply stepStar_trans (step_stepStar (sR3b a (B+1) d))
    apply stepStar_trans (step_stepStar (sR1 a B 0 (d+1) 0))
    rw [show a+1+(B+1) = (a+1)+1+B from by ring,
        show d + 2*(B+1) = (d+2) + 2*B from by ring]
    exact ih (a+1) (d+2)

/-- R3 drains `a` into `c` and `d`. -/
theorem adrain : ∀ A c d, ((A, 0, c, d, 0) : Q) [fm]⊢* (0, 0, c + A, d + A, 0) := by
  intro A; induction A with
  | zero => intro c d; simp only [Nat.add_zero]; finish
  | succ A ih =>
    intro c d
    apply stepStar_trans (step_stepStar (sR3c A c d))
    rw [show c + (A+1) = (c+1) + A from by ring,
        show d + (A+1) = (d+1) + A from by ring]
    exact ih (c+1) (d+1)

/-- The odd-`c` tail: `R2,R1` clears the last unit of `c`. -/
theorem oddTail : ∀ X d e, ((X+1, 0, 1, d, e+2) : Q) [fm]⊢* (X+2, 1, 0, d+2, e) := by
  intro X d e
  apply stepStar_trans (step_stepStar (sR2b0 X 1 d e))
  exact step_stepStar (sR1 X 1 0 (d+1) e)

/-- The canonical macro: `(0,0,C,2k+1,0) ⊢⁺ (0,0,C+k+1,6k+3,0)`, valid on the region
`k+2 ≤ 2C ≤ 2k+2`. -/
theorem macroStep (C k : ℕ) (h1 : k + 2 ≤ 2 * C) (h2 : C ≤ k + 1) :
    ((0, 0, C, 2*k+1, 0) : Q) [fm]⊢⁺ (0, 0, C + k + 1, 6*k + 3, 0) := by
  obtain ⟨Cp, rfl⟩ : ∃ Cp, C = Cp + 1 := ⟨C - 1, by omega⟩
  obtain ⟨t, ht⟩ := Nat.even_or_odd' Cp
  rcases ht with rfl | rfl
  · -- C = 2t+1
    refine stepStar_stepPlus ?_ (by intro he; simp only [Prod.mk.injEq] at he; omega)
    apply stepStar_trans (drainD (2*k+1) (2*t+1) 0)
    apply stepStar_trans (step_stepStar (sR5 (2*t+1) (2*k)))
    apply stepStar_trans (step_stepStar (sR1 0 0 (2*t) 0 (2*k)))
    rw [show (2:ℕ)*k = 2*t + 2*(k-t) from by omega]
    apply stepStar_trans (unit t 1 0 1 (2*(k-t)))
    rw [show (1:ℕ)+1+3*t = (2+4*t-k) + (k-t) from by omega]
    apply stepStar_trans (edrain (k-t) (2+4*t-k) 0 (1+3*t))
    rw [show (2:ℕ)+4*t-k = (1+4*t-k)+1 from by omega]
    apply stepStar_trans (bdrain (0+2*(k-t)) (1+4*t-k) ((1+3*t)+(k-t)))
    rw [show (1+4*t-k)+1+(0+2*(k-t)) = 2*t+k+2 from by omega,
        show ((1+3*t)+(k-t))+2*(0+2*(k-t)) = 1+3*k+2*(k-t) from by omega]
    apply stepStar_trans (adrain (2*t+k+2) 0 (1+3*k+2*(k-t)))
    rw [show (0:ℕ)+(2*t+k+2) = 2*t+1+k+1 from by omega,
        show (1+3*k+2*(k-t))+(2*t+k+2) = 6*k+3 from by omega]
    finish
  · -- C = 2t+2
    refine stepStar_stepPlus ?_ (by intro he; simp only [Prod.mk.injEq] at he; omega)
    apply stepStar_trans (drainD (2*k+1) (2*t+2) 0)
    apply stepStar_trans (step_stepStar (sR5 (2*t+2) (2*k)))
    apply stepStar_trans (step_stepStar (sR1 0 0 (2*t+1) 0 (2*k)))
    rw [show (2:ℕ)*k = 2*t + 2*(k-t) from by omega]
    apply stepStar_trans (unit t 1 1 1 (2*(k-t)))
    rw [show (2:ℕ)*(k-t) = 2*(k-t-1) + 2 from by omega,
        show (1:ℕ)+1+3*t = 1+3*t+1 from by ring]
    apply stepStar_trans (oddTail (1+3*t) (1+3*t) (2*(k-t-1)))
    nth_rewrite 1 [show (1+3*t)+2 = (4+4*t-k) + (k-t-1) from by omega]
    apply stepStar_trans (edrain (k-t-1) (4+4*t-k) 1 ((1+3*t)+2))
    rw [show (4:ℕ)+4*t-k = (3+4*t-k)+1 from by omega]
    apply stepStar_trans (bdrain (1+2*(k-t-1)) (3+4*t-k) (((1+3*t)+2)+(k-t-1)))
    rw [show (3+4*t-k)+1+(1+2*(k-t-1)) = 2*t+k+3 from by omega,
        show (((1+3*t)+2)+(k-t-1))+2*(1+2*(k-t-1)) = 3*k+2*(k-t) from by omega]
    apply stepStar_trans (adrain (2*t+k+3) 0 (3*k+2*(k-t)))
    rw [show (0:ℕ)+(2*t+k+3) = 2*t+2+k+1 from by omega,
        show (3*k+2*(k-t))+(2*t+k+3) = 6*k+3 from by omega]
    finish

/-- The reachable canonical family. -/
def P (q : Q) : Prop :=
  ∃ C k, q = (0, 0, C, 2*k+1, 0) ∧ k + 2 ≤ 2 * C ∧ C ≤ k + 1

theorem progress : ∀ q, P q → ∃ q', P q' ∧ q [fm]⊢⁺ q' := by
  intro q ⟨C, k, hq, h1, h2⟩
  subst hq
  refine ⟨(0, 0, C + k + 1, 6*k + 3, 0), ⟨C + k + 1, 3*k + 1, ?_, by omega, by omega⟩,
    macroStep C k h1 h2⟩
  rw [show (6*k+3:ℕ) = 2*(3*k+1)+1 from by ring]

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (0, 0, 1, 1, 0)) (by execute fm 1)
  exact progress_nonhalt (fm := fm) P progress ⟨1, 0, rfl, by omega, by omega⟩

end Sz23_694_unofficial_257
