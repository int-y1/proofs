import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #263: [28/15, 99/8, 1/33, 5/7, 21/2]

Vector representation:
```
 2 -1 -1  1  0
-3  2  0  0  1
 0 -1  0  0 -1
 0  0  1 -1  0
-1  1  0  1  0
```

This Fractran program doesn't halt.

The reachable orbit settles into two alternating canonical families,
`State1 n = (1,0,0,3n+1,n²-n)` and `State2 n = (2,0,0,3n+3,n²)`. From a canonical
state the `R4` rule transfers `d` into `c`; a short `R5,R1(,R4,R4,R5,R1),R2` setup
seeds the interleave; then an `R1,R1,R2` super-round runs `⌊c/2⌋` times, each round
moving `2` off `c`, adding `2` to `d`, and pushing one unit into `e` while `a`
counts up; a residue-1 leftover is absorbed by one more `R1`; the accumulated `a` is
folded by `R2` into `b` (mod 3) and finally `b` is drained against `e` by `R3`. The
net effect is `State1 n ⊢⁺ State2 n ⊢⁺ State1 (n+1)`, so `d` grows by `3` and `e`
grows quadratically each cycle; the machine runs forever.

Author: Claude Opus 4.8
Tokens used: 169137
-/

namespace Sz23_694_unofficial_263

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+2, b, c, d+1, e⟩
  | ⟨a+3, b, c, d, e⟩ => some ⟨a, b+2, c, d, e+1⟩
  | ⟨a, b+1, c, d, e+1⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d+1, e⟩
  | _ => none

/-- `R2` step with `c = 0` (used in the `a`-drain, where `b` is symbolic). -/
theorem stepR2z (a b d e : ℕ) : (⟨a+3, b, 0, d, e⟩ : Q) [fm]⊢ ⟨a, b+2, 0, d, e+1⟩ := by
  rcases b with _ | b <;> rfl

/-- Phase T (`R4` repeated), `a = 1`: transfer `d` into `c`. -/
theorem transfer1 : ∀ D c e, (⟨1, 0, c, D, e⟩ : Q) [fm]⊢* ⟨1, 0, c+D, 0, e⟩ := by
  intro D; induction D with
  | zero => intro c e; rw [show c+0 = c from by ring]; finish
  | succ D ih =>
    intro c e
    step fm
    apply stepStar_trans (ih (c+1) e)
    rw [show (c+1)+D = c+(D+1) from by ring]; finish

/-- Phase T (`R4` repeated), `a = 2`: transfer `d` into `c`. -/
theorem transfer2 : ∀ D c e, (⟨2, 0, c, D, e⟩ : Q) [fm]⊢* ⟨2, 0, c+D, 0, e⟩ := by
  intro D; induction D with
  | zero => intro c e; rw [show c+0 = c from by ring]; finish
  | succ D ih =>
    intro c e
    step fm
    apply stepStar_trans (ih (c+1) e)
    rw [show (c+1)+D = c+(D+1) from by ring]; finish

/-- `R1,R1,R2` super-rounds, even leftover: `⌊c/2⌋ = i` rounds ending with `c = 0`. -/
theorem roundsEven : ∀ i a d e, (⟨a, 2, 2*i, d, e⟩ : Q) [fm]⊢* ⟨a+i, 2, 0, d+2*i, e+i⟩ := by
  intro i; induction i with
  | zero => intro a d e; simp only [Nat.mul_zero, Nat.add_zero]; finish
  | succ i ih =>
    intro a d e
    rw [show 2*(i+1) = (2*i+1)+1 from by ring]
    step fm
    step fm
    step fm
    apply stepStar_trans (ih (a+1) (d+2) (e+1))
    rw [show (a+1)+i = a+(i+1) from by ring, show (d+2)+2*i = d+2*(i+1) from by ring,
        show (e+1)+i = e+(i+1) from by ring]; finish

/-- `R1,R1,R2` super-rounds, odd leftover: `i` rounds ending with `c = 1`. -/
theorem roundsOdd : ∀ i a d e, (⟨a, 2, 2*i+1, d, e⟩ : Q) [fm]⊢* ⟨a+i, 2, 1, d+2*i, e+i⟩ := by
  intro i; induction i with
  | zero => intro a d e; simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add]; finish
  | succ i ih =>
    intro a d e
    rw [show 2*(i+1)+1 = (2*i+1+1)+1 from by ring]
    step fm
    step fm
    step fm
    apply stepStar_trans (ih (a+1) (d+2) (e+1))
    rw [show (a+1)+i = a+(i+1) from by ring, show (d+2)+2*i = d+2*(i+1) from by ring,
        show (e+1)+i = e+(i+1) from by ring]; finish

/-- Phase drain-a (`R2` repeated), landing `a = 2`: fold `a` into `b`. -/
theorem r2drain2 : ∀ m b d e, (⟨3*m+2, b, 0, d, e⟩ : Q) [fm]⊢* ⟨2, b+2*m, 0, d, e+m⟩ := by
  intro m; induction m with
  | zero => intro b d e; simp only [Nat.mul_zero, Nat.add_zero]; finish
  | succ m ih =>
    intro b d e
    rw [show 3*(m+1)+2 = (3*m+2)+3 from by ring]
    apply stepStar_trans (step_stepStar (stepR2z (3*m+2) b d e))
    rw [show b+2*(m+1) = (b+2)+2*m from by ring, show e+(m+1) = (e+1)+m from by ring]
    exact ih (b+2) d (e+1)

/-- Phase drain-a (`R2` repeated), landing `a = 1`: fold `a` into `b`. -/
theorem r2drain1 : ∀ m b d e, (⟨3*m+1, b, 0, d, e⟩ : Q) [fm]⊢* ⟨1, b+2*m, 0, d, e+m⟩ := by
  intro m; induction m with
  | zero => intro b d e; simp only [Nat.mul_zero, Nat.add_zero]; finish
  | succ m ih =>
    intro b d e
    rw [show 3*(m+1)+1 = (3*m+1)+3 from by ring]
    apply stepStar_trans (step_stepStar (stepR2z (3*m+1) b d e))
    rw [show b+2*(m+1) = (b+2)+2*m from by ring, show e+(m+1) = (e+1)+m from by ring]
    exact ih (b+2) d (e+1)

/-- Phase drain-b (`R3` repeated), `a = 2`: drain `b` against `e`. -/
theorem r3drain2 : ∀ B d e, (⟨2, B, 0, d, e+B⟩ : Q) [fm]⊢* ⟨2, 0, 0, d, e⟩ := by
  intro B; induction B with
  | zero => intro d e; rw [show e+0 = e from by ring]; finish
  | succ B ih =>
    intro d e
    rw [show e+(B+1) = (e+B)+1 from by ring]
    step fm
    exact ih d e

/-- Phase drain-b (`R3` repeated), `a = 1`: drain `b` against `e`. -/
theorem r3drain1 : ∀ B d e, (⟨1, B, 0, d, e+B⟩ : Q) [fm]⊢* ⟨1, 0, 0, d, e⟩ := by
  intro B; induction B with
  | zero => intro d e; rw [show e+0 = e from by ring]; finish
  | succ B ih =>
    intro d e
    rw [show e+(B+1) = (e+B)+1 from by ring]
    step fm
    exact ih d e

/-- Macro A, odd branch (`n = 2m+1`): `State1 (2m+1) ⊢⁺ State2 (2m+1)`. -/
theorem macroA_odd : ∀ m, (⟨1, 0, 0, 6*m+4, 4*m*m+2*m⟩ : Q) [fm]⊢⁺
    ⟨2, 0, 0, 6*m+6, 4*m*m+4*m+1⟩ := by
  intro m
  step fm
  apply stepStar_trans (transfer1 (6*m+3) 1 (4*m*m+2*m))
  rw [show 1+(6*m+3) = 6*m+4 from by ring]
  step fm
  step fm
  step fm
  step fm
  step fm
  step fm
  step fm
  rw [show 6*m+4 = 2*(3*m+2) from by ring]
  apply stepStar_trans (roundsEven (3*m+2) 0 2 (4*m*m+2*m+1))
  rw [show 0+(3*m+2) = 3*m+2 from by ring, show 2+2*(3*m+2) = 6*m+6 from by ring,
      show (4*m*m+2*m+1)+(3*m+2) = 4*m*m+5*m+3 from by ring]
  apply stepStar_trans (r2drain2 m 2 (6*m+6) (4*m*m+5*m+3))
  rw [show (4*m*m+5*m+3)+m = (4*m*m+4*m+1)+(2+2*m) from by ring,
      show 2+2*m = 2+2*m from by ring]
  apply stepStar_trans (r3drain2 (2+2*m) (6*m+6) (4*m*m+4*m+1))
  finish

/-- Macro A, even branch (`n = 2m+2`): `State1 (2m+2) ⊢⁺ State2 (2m+2)`. -/
theorem macroA_even : ∀ m, (⟨1, 0, 0, 6*m+7, 4*m*m+6*m+2⟩ : Q) [fm]⊢⁺
    ⟨2, 0, 0, 6*m+9, 4*m*m+8*m+4⟩ := by
  intro m
  step fm
  apply stepStar_trans (transfer1 (6*m+6) 1 (4*m*m+6*m+2))
  rw [show 1+(6*m+6) = 6*m+7 from by ring]
  step fm
  step fm
  step fm
  step fm
  step fm
  step fm
  step fm
  rw [show 6*m+7 = 2*(3*m+3)+1 from by ring]
  apply stepStar_trans (roundsOdd (3*m+3) 0 2 (4*m*m+6*m+2+1))
  rw [show 0+(3*m+3) = 3*m+3 from by ring, show 2+2*(3*m+3) = 6*m+8 from by ring,
      show (4*m*m+6*m+2+1)+(3*m+3) = 4*m*m+9*m+6 from by ring]
  step fm
  rw [show 3*m+3+2 = 3*(m+1)+2 from by ring]
  apply stepStar_trans (r2drain2 (m+1) 1 (6*m+9) (4*m*m+9*m+6))
  rw [show 1+2*(m+1) = 3+2*m from by ring,
      show (4*m*m+9*m+6)+(m+1) = (4*m*m+8*m+4)+(3+2*m) from by ring]
  apply stepStar_trans (r3drain2 (3+2*m) (6*m+9) (4*m*m+8*m+4))
  finish

/-- Macro B, odd branch (`n = 2m+1`): `State2 (2m+1) ⊢⁺ State1 (2m+2)`. -/
theorem macroB_odd : ∀ m, (⟨2, 0, 0, 6*m+6, 4*m*m+4*m+1⟩ : Q) [fm]⊢⁺
    ⟨1, 0, 0, 6*m+7, 4*m*m+6*m+2⟩ := by
  intro m
  step fm
  apply stepStar_trans (transfer2 (6*m+5) 1 (4*m*m+4*m+1))
  rw [show 1+(6*m+5) = 6*m+6 from by ring]
  step fm
  step fm
  step fm
  rw [show 6*m+5 = 2*(3*m+2)+1 from by ring]
  apply stepStar_trans (roundsOdd (3*m+2) 0 2 (4*m*m+4*m+1+1))
  rw [show 0+(3*m+2) = 3*m+2 from by ring, show 2+2*(3*m+2) = 6*m+6 from by ring,
      show (4*m*m+4*m+1+1)+(3*m+2) = 4*m*m+7*m+4 from by ring]
  step fm
  rw [show 3*m+2+2 = 3*(m+1)+1 from by ring]
  apply stepStar_trans (r2drain1 (m+1) 1 (6*m+7) (4*m*m+7*m+4))
  rw [show 1+2*(m+1) = 3+2*m from by ring,
      show (4*m*m+7*m+4)+(m+1) = (4*m*m+6*m+2)+(3+2*m) from by ring]
  apply stepStar_trans (r3drain1 (3+2*m) (6*m+7) (4*m*m+6*m+2))
  finish

/-- Macro B, even branch (`n = 2m+2`): `State2 (2m+2) ⊢⁺ State1 (2m+3)`. -/
theorem macroB_even : ∀ m, (⟨2, 0, 0, 6*m+9, 4*m*m+8*m+4⟩ : Q) [fm]⊢⁺
    ⟨1, 0, 0, 6*m+10, 4*m*m+10*m+6⟩ := by
  intro m
  step fm
  apply stepStar_trans (transfer2 (6*m+8) 1 (4*m*m+8*m+4))
  rw [show 1+(6*m+8) = 6*m+9 from by ring]
  step fm
  step fm
  step fm
  rw [show 6*m+8 = 2*(3*m+4) from by ring]
  apply stepStar_trans (roundsEven (3*m+4) 0 2 (4*m*m+8*m+4+1))
  rw [show 0+(3*m+4) = 3*m+4 from by ring, show 2+2*(3*m+4) = 6*m+10 from by ring,
      show (4*m*m+8*m+4+1)+(3*m+4) = 4*m*m+11*m+9 from by ring]
  rw [show 3*m+4 = 3*(m+1)+1 from by ring]
  apply stepStar_trans (r2drain1 (m+1) 2 (6*m+10) (4*m*m+11*m+9))
  rw [show 2+2*(m+1) = 4+2*m from by ring,
      show (4*m*m+11*m+9)+(m+1) = (4*m*m+10*m+6)+(4+2*m) from by ring]
  apply stepStar_trans (r3drain1 (4+2*m) (6*m+10) (4*m*m+10*m+6))
  finish

/-- Canonical invariant: one of the two alternating canonical families. -/
def P : Q → Prop := fun q ↦
  (∃ k, q = (⟨1, 0, 0, 3*k+4, k*k+k⟩ : Q)) ∨ (∃ k, q = (⟨2, 0, 0, 3*k+6, k*k+2*k+1⟩ : Q))

theorem progress : ∀ q, P q → ∃ q', P q' ∧ q [fm]⊢⁺ q' := by
  intro q hq
  rcases hq with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' k
    · refine ⟨⟨2, 0, 0, 3*(2*m)+6, (2*m)*(2*m)+2*(2*m)+1⟩, Or.inr ⟨2*m, rfl⟩, ?_⟩
      rw [show 3*(2*m)+4 = 6*m+4 from by ring, show (2*m)*(2*m)+2*m = 4*m*m+2*m from by ring,
          show 3*(2*m)+6 = 6*m+6 from by ring,
          show (2*m)*(2*m)+2*(2*m)+1 = 4*m*m+4*m+1 from by ring]
      exact macroA_odd m
    · refine ⟨⟨2, 0, 0, 3*(2*m+1)+6, (2*m+1)*(2*m+1)+2*(2*m+1)+1⟩, Or.inr ⟨2*m+1, rfl⟩, ?_⟩
      rw [show 3*(2*m+1)+4 = 6*m+7 from by ring,
          show (2*m+1)*(2*m+1)+(2*m+1) = 4*m*m+6*m+2 from by ring,
          show 3*(2*m+1)+6 = 6*m+9 from by ring,
          show (2*m+1)*(2*m+1)+2*(2*m+1)+1 = 4*m*m+8*m+4 from by ring]
      exact macroA_even m
  · obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' k
    · refine ⟨⟨1, 0, 0, 3*(2*m+1)+4, (2*m+1)*(2*m+1)+(2*m+1)⟩, Or.inl ⟨2*m+1, rfl⟩, ?_⟩
      rw [show 3*(2*m)+6 = 6*m+6 from by ring,
          show (2*m)*(2*m)+2*(2*m)+1 = 4*m*m+4*m+1 from by ring,
          show 3*(2*m+1)+4 = 6*m+7 from by ring,
          show (2*m+1)*(2*m+1)+(2*m+1) = 4*m*m+6*m+2 from by ring]
      exact macroB_odd m
    · refine ⟨⟨1, 0, 0, 3*(2*m+2)+4, (2*m+2)*(2*m+2)+(2*m+2)⟩, Or.inl ⟨2*m+2, rfl⟩, ?_⟩
      rw [show 3*(2*m+1)+6 = 6*m+9 from by ring,
          show (2*m+1)*(2*m+1)+2*(2*m+1)+1 = 4*m*m+8*m+4 from by ring,
          show 3*(2*m+2)+4 = 6*m+10 from by ring,
          show (2*m+2)*(2*m+2)+(2*m+2) = 4*m*m+10*m+6 from by ring]
      exact macroB_even m

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨1, 0, 0, 4, 0⟩ : Q)) (by execute fm 28)
  exact progress_nonhalt P progress (Or.inl ⟨0, rfl⟩)

end Sz23_694_unofficial_263
