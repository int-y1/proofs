import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #185: [14/15, 9/22, 4375/2, 11/7, 3/11]

Vector representation:
```
 1 -1 -1  1  0
-1  2  0  0 -1
-1  0  4  1  0
 0  0  0 -1  1
 0  1  0  0 -1
```

This Fractran program doesn't halt.

## Orbit structure

The registers correspond to primes `a=2, b=3, c=5, d=7, e=11`. From `c₀` the orbit
reaches the canonical family `(0, 0, c, d, 0)` (only `c` and `d` nonzero) at
`(0,0,23,14,0)`. One macro-step maps `(c,d) ↦ (c + 2d + 1, 3d - 1)`: the register `d`
roughly triples (`d ↦ 3d-1`) while `c` grows by `2d + 1`. Throughout the reachable
orbit the gap `c - d` grows by `2` each macro-step (`3,5,7,9,…`), so `d + 1 ≤ c`
always, while `c ≤ 2d - 2` is preserved as well; the orbit grows without bound and
never halts.

Each round drains `d` into `e` (rule R4), opens with `R5,R1`, then runs a loop of
`[R2,R1,R1]` blocks (each removing `2` from `c` and `1` from `e`, adding `1` to `a`
and `2` to `d`). Because `c ≤ 2d - 2`, the `c` register runs out first (regime C):
after a short parity remainder the leftover `e` is banked into `b` by an `R2` drain,
and the resulting `a`,`b` are flushed back into `c`,`d` by an interleaved `R3`/`R1`
drain (here `R3` adds `4` to `c` and `1` to `d`). Both parities of `c` converge to the
same pre-drain state `(c+1-d, 2d-c-1, 0, c, 0)`, so the family `(d+1 ≤ c ≤ 2d-2)` is
closed under the macro and `progress_nonhalt` closes the goal.

Author: Claude Code (Opus 4.8)
Tokens used: 117115
-/

namespace Sz23_694_unofficial_185

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+1, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e+1⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+4, d+1, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b+1, c, d, e⟩
  | _ => none

/-- `R4` drain: with `a = b = 0`, move all of `d` into `e`. -/
theorem R4DRAIN : ∀ D C e, ((0, 0, C, D, e) : Q) [fm]⊢* (0, 0, C, 0, e+D) := by
  intro D
  induction D with
  | zero => intro C e; simp only [Nat.add_zero]; finish
  | succ k ih =>
    intro C e
    step fm
    apply stepStar_trans (ih C (e+1))
    rw [show (e+1)+k = e+(k+1) from by ring]
    finish

/-- `R5,R1` opener: consume one `e` (`R5`) then one `c` (`R1`) to prime the loop. -/
theorem SETUP : ∀ C E, ((0, 0, C+1, 0, E+1) : Q) [fm]⊢⁺ (1, 0, C, 1, E) := by
  intro C E
  step fm
  step fm
  finish

/-- The `[R2,R1,R1]` block loop: `n` blocks each remove `2` from `c` and `1` from
`e`, adding `1` to `a` and `2` to `d`. -/
theorem BLOCK : ∀ n a C D E,
    ((a+1, 0, 2*n+C, D, n+E) : Q) [fm]⊢* (a+1+n, 0, C, 2*n+D, E) := by
  intro n
  induction n with
  | zero => intro a C D E; simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero]; finish
  | succ k ih =>
    intro a C D E
    rw [show 2*(k+1)+C = ((2*k+C)+1)+1 from by ring, show (k+1)+E = (k+E)+1 from by ring]
    step fm
    step fm
    step fm
    apply stepStar_trans (ih (a+1) C (D+2) E)
    rw [show a+1+1+k = a+1+(k+1) from by ring, show 2*k+(D+2) = 2*(k+1)+D from by ring]
    finish

/-- Parity remainder (`c = 1` leftover): `R2,R1` consume the last unit of `c`. -/
theorem REM1 : ∀ a D E, ((a+1, 0, 1, D, E+1) : Q) [fm]⊢⁺ (a+1, 1, 0, D+1, E) := by
  intro a D E
  step fm
  step fm
  finish

/-- `R2` drain: with `c = 0`, drain the remaining `e` (`= E`), doubling it into `b`. -/
theorem R2DRAIN : ∀ E a B D, ((a+E, B, 0, D, E) : Q) [fm]⊢* (a, B+2*E, 0, D, 0) := by
  intro E
  induction E with
  | zero => intro a B D; simp only [Nat.add_zero, Nat.mul_zero]; finish
  | succ k ih =>
    intro a B D
    rw [show a+(k+1) = (a+k)+1 from by ring]
    step fm
    apply stepStar_trans (ih a (B+2) D)
    rw [show (B+2)+2*k = B+2*(k+1) from by ring]
    finish

/-- `R3` drain: with `b = e = 0`, drain `a` into `c` (each `a` adds `4` to `c`, `1`
to `d`). -/
theorem R3DRAIN : ∀ A C D, ((A, 0, C, D, 0) : Q) [fm]⊢* (0, 0, C+4*A, D+A, 0) := by
  intro A
  induction A with
  | zero => intro C D; simp only [Nat.mul_zero, Nat.add_zero]; finish
  | succ k ih =>
    intro C D
    step fm
    apply stepStar_trans (ih (C+4) (D+1))
    rw [show (C+4)+4*k = C+4*(k+1) from by ring, show (D+1)+k = D+(k+1) from by ring]
    finish

/-- Interleaved `R3`/`R1` drain (`c` small, `e = 0`): `R3` refills `c` and bumps `d`,
`R1` consumes `b` and bumps `d`, until `a = b = 0`. Proven by bound induction on
`5*A+5*B+C`. -/
theorem DRAIN : ∀ N A B C D, 5*A+5*B+C ≤ N → (1 ≤ A ∨ B = 0 ∨ 1 ≤ C) →
    ((A, B, C, D, 0) : Q) [fm]⊢* (0, 0, C+4*A+3*B, D+A+2*B, 0) := by
  intro N
  induction N with
  | zero =>
    intro A B C D hN _
    have h : A = 0 ∧ B = 0 ∧ C = 0 := by omega
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp only [Nat.mul_zero, Nat.add_zero]
    finish
  | succ N ih =>
    intro A B C D hN hH
    rcases B with _ | B'
    · simp only [Nat.mul_zero, Nat.add_zero]
      exact R3DRAIN A C D
    · rcases C with _ | C'
      · have hA : 1 ≤ A := by rcases hH with h | h | h <;> omega
        obtain ⟨A'', rfl⟩ : ∃ A'', A = A''+1 := ⟨A-1, by omega⟩
        step fm
        apply stepStar_trans (ih A'' (B'+1) 4 (D+1) (by omega) (by omega))
        rw [show (4:ℕ)+4*A''+3*(B'+1) = 0+4*(A''+1)+3*(B'+1) from by ring,
            show (D+1)+A''+2*(B'+1) = D+(A''+1)+2*(B'+1) from by ring]
        finish
      · step fm
        apply stepStar_trans (ih (A+1) B' C' (D+1) (by omega) (by omega))
        rw [show C'+4*(A+1)+3*B' = (C'+1)+4*A+3*(B'+1) from by ring,
            show (D+1)+(A+1)+2*B' = D+A+2*(B'+1) from by ring]
        finish

/-- Odd-`c` macro (`c = 2t+2u+5`, `d = 2t+u+4`). -/
theorem macroOdd : ∀ t u,
    ((0, 0, 2*t+2*u+5, 2*t+u+4, 0) : Q) [fm]⊢⁺ (0, 0, 6*t+4*u+14, 6*t+3*u+11, 0) := by
  intro t u
  apply stepStar_stepPlus_stepPlus (R4DRAIN (2*t+u+4) (2*t+2*u+5) 0)
  rw [show (0:ℕ)+(2*t+u+4) = 2*t+u+4 from by ring]
  apply stepPlus_stepStar_stepPlus (SETUP (2*t+2*u+4) (2*t+u+3))
  rw [show (2*t+2*u+4 : ℕ) = 2*(t+u+2) from by ring,
      show (2*t+u+3 : ℕ) = (t+u+2)+(t+1) from by ring]
  apply stepStar_trans (BLOCK (t+u+2) 0 0 1 (t+1))
  rw [show (0:ℕ)+1+(t+u+2) = (u+2)+(t+1) from by ring,
      show 2*(t+u+2)+1 = 2*t+2*u+5 from by ring]
  apply stepStar_trans (R2DRAIN (t+1) (u+2) 0 (2*t+2*u+5))
  apply stepStar_trans (DRAIN (5*(u+2)+5*(0+2*(t+1))+0) (u+2) (0+2*(t+1)) 0 (2*t+2*u+5)
    (by omega) (by omega))
  rw [show 0+4*(u+2)+3*(0+2*(t+1)) = 6*t+4*u+14 from by ring,
      show (2*t+2*u+5)+(u+2)+2*(0+2*(t+1)) = 6*t+3*u+11 from by ring]
  finish

/-- Even-`c` macro (`c = 2t+2u+4`, `d = 2t+u+3`). -/
theorem macroEven : ∀ t u,
    ((0, 0, 2*t+2*u+4, 2*t+u+3, 0) : Q) [fm]⊢⁺ (0, 0, 6*t+4*u+11, 6*t+3*u+8, 0) := by
  intro t u
  apply stepStar_stepPlus_stepPlus (R4DRAIN (2*t+u+3) (2*t+2*u+4) 0)
  rw [show (0:ℕ)+(2*t+u+3) = 2*t+u+3 from by ring]
  apply stepPlus_stepStar_stepPlus (SETUP (2*t+2*u+3) (2*t+u+2))
  rw [show (2*t+2*u+3 : ℕ) = 2*(t+u+1)+1 from by ring,
      show (2*t+u+2 : ℕ) = (t+u+1)+(t+1) from by ring]
  apply stepStar_trans (BLOCK (t+u+1) 0 1 1 (t+1))
  rw [show (0:ℕ)+1+(t+u+1) = (t+u+1)+1 from by ring,
      show 2*(t+u+1)+1 = 2*t+2*u+3 from by ring]
  apply stepStar_trans (stepPlus_stepStar (REM1 (t+u+1) (2*t+2*u+3) t))
  rw [show (t+u+1)+1 = (u+2)+t from by ring]
  apply stepStar_trans (R2DRAIN t (u+2) 1 (2*t+2*u+4))
  apply stepStar_trans (DRAIN (5*(u+2)+5*(1+2*t)+0) (u+2) (1+2*t) 0 (2*t+2*u+4)
    (by omega) (by omega))
  rw [show 0+4*(u+2)+3*(1+2*t) = 6*t+4*u+11 from by ring,
      show (2*t+2*u+4)+(u+2)+2*(1+2*t) = 6*t+3*u+8 from by ring]
  finish

/-- Canonical→canonical macro: `(c,d) ↦ (c+2d+1, 3d-1)` on the regime-C family. -/
theorem macroC : ∀ c d, 2 ≤ d → d+1 ≤ c → c ≤ 2*d-2 →
    ((0, 0, c, d, 0) : Q) [fm]⊢⁺ (0, 0, c+2*d+1, 3*d-1, 0) := by
  intro c d hd h1 h2
  rcases Nat.even_or_odd' c with ⟨k, hk | hk⟩
  · obtain ⟨t, ht⟩ : ∃ t, d = k+1+t := ⟨d-(k+1), by omega⟩
    obtain ⟨u, hu⟩ : ∃ u, k = t+2+u := ⟨k-(t+2), by omega⟩
    have hcv : c = 2*t+2*u+4 := by omega
    have hdv : d = 2*t+u+3 := by omega
    rw [hcv, hdv, show (2*t+2*u+4)+2*(2*t+u+3)+1 = 6*t+4*u+11 from by ring,
        show 3*(2*t+u+3)-1 = 6*t+3*u+8 from by omega]
    exact macroEven t u
  · obtain ⟨t, ht⟩ : ∃ t, d = k+2+t := ⟨d-(k+2), by omega⟩
    obtain ⟨u, hu⟩ : ∃ u, k = t+2+u := ⟨k-(t+2), by omega⟩
    have hcv : c = 2*t+2*u+5 := by omega
    have hdv : d = 2*t+u+4 := by omega
    rw [hcv, hdv, show (2*t+2*u+5)+2*(2*t+u+4)+1 = 6*t+4*u+14 from by ring,
        show 3*(2*t+u+4)-1 = 6*t+3*u+11 from by omega]
    exact macroOdd t u

/-- Invariant: canonical `(0,0,c,d,0)` with `2 ≤ d` and `d+1 ≤ c ≤ 2d-2`. -/
def P (q : Q) : Prop := ∃ c d, q = ((0, 0, c, d, 0) : Q) ∧ 2 ≤ d ∧ d+1 ≤ c ∧ c ≤ 2*d-2

theorem progress : ∀ q, P q → ∃ q', P q' ∧ q [fm]⊢⁺ q' := by
  intro q hq
  obtain ⟨c, d, rfl, hd, h1, h2⟩ := hq
  exact ⟨(0, 0, c+2*d+1, 3*d-1, 0), ⟨c+2*d+1, 3*d-1, rfl, by omega, by omega, by omega⟩,
    macroC c d hd h1 h2⟩

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ((0, 0, 23, 14, 0) : Q)) (by execute fm 38)
  exact progress_nonhalt P progress ⟨23, 14, rfl, by omega, by omega, by omega⟩

end Sz23_694_unofficial_185
