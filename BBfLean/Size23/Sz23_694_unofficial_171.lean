import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #171: [14/15, 63/22, 625/2, 11/7, 3/5]

Vector representation:
```
 1 -1 -1  1  0
-1  2  0  1 -1
-1  0  4  0  0
 0  0  0 -1  1
 0  1 -1  0  0
```

This Fractran program doesn't halt.

## Orbit structure

The registers correspond to primes `a=2, b=3, c=5, d=7, e=11`. From `c₀` the orbit
settles into the canonical family `(0, 0, c, 0, e)` (only `c` and `e` nonzero). One
macro-step of the machine maps `(c, e) ↦ (c + 2e + 2, 3e + 1)`: `e` triples (plus one)
while `c` grows linearly relative to `e`. The gap `c - e` increases by `1` each
macro-step, so it always stays `≥ 2`, which is exactly the condition the macro needs.
The orbit therefore grows without bound and never halts.

The macro is proved for both regimes of the internal `[R2,R1,R1]` block loop: when the
exponential register `e` runs out first (`e ≤ C`, `regime E`) and when the `c` register
runs out first (`e > C`, `regime C`, where a `b` buildup must then be drained). Both
regimes converge to the same next canonical state. The invariant `P` records that `c`
is even (`c = 2C+2`) with `e ≤ 2C`, which is preserved by the macro and guarantees the
gap stays large enough; `progress_nonhalt` closes the goal.

Author: Claude Opus 4.8
Tokens used: 161116
-/

namespace Sz23_694_unofficial_171

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+1, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e+1⟩ => some ⟨a, b+2, c, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+4, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b+1, c, d, e⟩
  | _ => none

/-- The `[R2,R1,R1]` block loop: `n` blocks each remove `2` from `c` and `1` from `e`,
adding `1` to `a` and `3` to `d`. -/
theorem BLOCK : ∀ n a c d e, (⟨a+1, 0, c+2*n, d, n+e⟩ : Q) [fm]⊢* ⟨a+1+n, 0, c, d+3*n, e⟩ := by
  intro n; induction n with
  | zero => intro a c d e; simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add]; finish
  | succ k ih =>
    intro a c d e
    rw [show c+2*(k+1) = (c+2*k+1)+1 from by ring, show (k+1)+e = (k+e)+1 from by ring]
    step fm
    step fm
    step fm
    apply stepStar_trans (ih (a+1) c (d+3) e)
    rw [show a+1+1+k = a+1+(k+1) from by ring, show (d+3)+3*k = d+3*(k+1) from by ring]
    finish

/-- `R3` drain: with `b = e = 0`, drain `a` into `c` (each `a` adds `4` to `c`). -/
theorem R3DRAIN : ∀ A c d, (⟨A, 0, c, d, 0⟩ : Q) [fm]⊢* ⟨0, 0, c+4*A, d, 0⟩ := by
  intro A; induction A with
  | zero => intro c d; simp only [Nat.mul_zero, Nat.add_zero]; finish
  | succ k ih =>
    intro c d
    step fm
    apply stepStar_trans (ih (c+4) d)
    rw [show (c+4)+4*k = c+4*(k+1) from by ring]
    finish

/-- `R4` drain: with `a = b = 0`, drain `d` into `e`. -/
theorem R4DRAIN : ∀ d c e, (⟨0, 0, c, d, e⟩ : Q) [fm]⊢* ⟨0, 0, c, 0, e+d⟩ := by
  intro d; induction d with
  | zero => intro c e; simp only [Nat.add_zero]; finish
  | succ k ih =>
    intro c e
    step fm
    apply stepStar_trans (ih c (e+1))
    rw [show (e+1)+k = e+(k+1) from by ring]
    finish

/-- `R2` buildup: with `c = 0`, drain `e` (= `m`) and `a`, doubling `e` into `b`. -/
theorem R2BUILD : ∀ m a b d, (⟨a+m, b, 0, d, m⟩ : Q) [fm]⊢* ⟨a, b+2*m, 0, d+m, 0⟩ := by
  intro m; induction m with
  | zero => intro a b d; simp only [Nat.add_zero, Nat.mul_zero]; finish
  | succ k ih =>
    intro a b d
    rw [show a+(k+1) = (a+k)+1 from by ring]
    step fm
    apply stepStar_trans (ih a (b+2) (d+1))
    rw [show (b+2)+2*k = b+2*(k+1) from by ring, show (d+1)+k = d+(k+1) from by ring]
    finish

/-- General `b`/`a` drain (`e = 0`): drain `a` and `b` into `c` and `d`, using `R3` to
refill `c` and `R1` to consume `b`. Proven by bound induction on `5*A+5*B+c`. -/
theorem GDRAIN : ∀ N A B c d, 5*A+5*B+c ≤ N → (B = 0 ∨ 1 ≤ A + c) →
    (⟨A, B, c, d, 0⟩ : Q) [fm]⊢* ⟨0, 0, c+4*A+3*B, d+B, 0⟩ := by
  intro N; induction N with
  | zero =>
    intro A B c d hN _
    have h : A = 0 ∧ B = 0 ∧ c = 0 := by omega
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp only [Nat.mul_zero, Nat.add_zero]
    finish
  | succ N ih =>
    intro A B c d hN hH
    rcases B with _ | B''
    · simp only [Nat.mul_zero, Nat.add_zero]
      exact R3DRAIN A c d
    · rcases c with _ | c''
      · have hA : 1 ≤ A := by rcases hH with h | h <;> omega
        obtain ⟨A'', rfl⟩ : ∃ A'', A = A'' + 1 := ⟨A-1, by omega⟩
        step fm
        apply stepStar_trans (ih A'' (B''+1) 4 d (by omega) (by omega))
        rw [show (4:ℕ)+4*A''+3*(B''+1) = 0+4*(A''+1)+3*(B''+1) from by ring]
        finish
      · step fm
        apply stepStar_trans (ih (A+1) B'' c'' (d+1) (by omega) (by omega))
        rw [show c''+4*(A+1)+3*B'' = (c''+1)+4*A+3*(B''+1) from by ring,
            show (d+1)+B'' = d+(B''+1) from by ring]
        finish

/-- Macro, regime E (`e ≤ C`, parametrized `C = e+k`): the exponential register `e`
runs out during the block loop. -/
theorem macroE : ∀ e k, (⟨0, 0, 2*k+2*e+2, 0, e⟩ : Q) [fm]⊢⁺ ⟨0, 0, 4*e+2*k+4, 0, 3*e+1⟩ := by
  intro e k
  rw [show 2*k+2*e+2 = (2*k+2*e+1)+1 from by ring]
  step fm
  step fm
  apply stepStar_trans (BLOCK e 0 (2*k) 1 0)
  apply stepStar_trans (R3DRAIN (0+1+e) (2*k) (1+3*e))
  apply stepStar_trans (R4DRAIN (1+3*e) (2*k+4*(0+1+e)) 0)
  rw [show 2*k+4*(0+1+e) = 4*e+2*k+4 from by ring, show 0+(1+3*e) = 3*e+1 from by ring]
  finish

/-- Macro, regime C (`e > C`, parametrized `C = t+1+s`, `e = 2t+s+2`): the `c` register
runs out first, leaving a `b` buildup that is drained. -/
theorem macroC : ∀ t s,
    (⟨0, 0, 2*t+2*s+4, 0, 2*t+s+2⟩ : Q) [fm]⊢⁺ ⟨0, 0, 6*t+4*s+10, 0, 6*t+3*s+7⟩ := by
  intro t s
  rw [show 2*t+2*s+4 = (2*t+2*s+3)+1 from by ring]
  step fm
  step fm
  rw [show (2*t+2*s+2 : ℕ) = 0+2*(t+1+s) from by ring,
      show (2*t+s+2 : ℕ) = (t+1+s)+(1+t) from by ring]
  apply stepStar_trans (BLOCK (t+1+s) 0 0 1 (1+t))
  rw [show 0+1+(t+1+s) = (s+1)+(1+t) from by ring]
  apply stepStar_trans (R2BUILD (1+t) (s+1) 0 (1+3*(t+1+s)))
  rw [show (0+2*(1+t) : ℕ) = 2*(1+t) from by ring]
  apply stepStar_trans (GDRAIN (5*(s+1)+5*(2*(1+t))+0) (s+1) (2*(1+t)) 0
    (1+3*(t+1+s)+(1+t)) (by omega) (by omega))
  apply stepStar_trans (R4DRAIN (1+3*(t+1+s)+(1+t)+2*(1+t)) (0+4*(s+1)+3*(2*(1+t))) 0)
  rw [show 0+4*(s+1)+3*(2*(1+t)) = 6*t+4*s+10 from by ring,
      show 0+(1+3*(t+1+s)+(1+t)+2*(1+t)) = 6*t+3*s+7 from by ring]
  finish

/-- Invariant: canonical `(0,0,2C+2,0,e)` with `e ≤ 2C` (so `c` is even and the
gap `c - e ≥ 2`). -/
def P (q : Q) : Prop := ∃ C e, q = (⟨0, 0, 2*C+2, 0, e⟩ : Q) ∧ e ≤ 2*C

theorem progress : ∀ q, P q → ∃ q', P q' ∧ q [fm]⊢⁺ q' := by
  intro q hq
  obtain ⟨C, e, rfl, hCe⟩ := hq
  refine ⟨⟨0, 0, 2*(C+e+1)+2, 0, 3*e+1⟩, ⟨C+e+1, 3*e+1, rfl, by omega⟩, ?_⟩
  rcases Nat.lt_or_ge C e with he | he
  · -- regime C: e > C, set e = C+1+t, C = t+1+s
    obtain ⟨t, rfl⟩ : ∃ t, e = C+1+t := ⟨e - C - 1, by omega⟩
    obtain ⟨s, rfl⟩ : ∃ s, C = t+1+s := ⟨C - t - 1, by omega⟩
    rw [show 2*(t+1+s)+2 = 2*t+2*s+4 from by ring,
        show (t+1+s)+1+t = 2*t+s+2 from by ring,
        show 2*(t+1+s+(2*t+s+2)+1)+2 = 6*t+4*s+10 from by ring,
        show 3*(2*t+s+2)+1 = 6*t+3*s+7 from by ring]
    exact macroC t s
  · -- regime E: e ≤ C, set C = e + k
    obtain ⟨k, rfl⟩ : ∃ k, C = e + k := ⟨C - e, by omega⟩
    rw [show 2*(e+k)+2 = 2*k+2*e+2 from by ring, show 2*(e+k+e+1)+2 = 4*e+2*k+4 from by ring]
    exact macroE e k

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨0, 0, 4, 0, 0⟩ : Q)) (by execute fm 1)
  exact progress_nonhalt P progress ⟨1, 0, rfl, by omega⟩

end Sz23_694_unofficial_171
