import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #101: [1/6, 385/2, 4/65, 3/25, 13/7, 5/11]

Vector representation:
```
-1 -1  0  0  0  0
-1  0  1  1  1  0
 2  0 -1  0  0 -1
 0  1 -2  0  0  0
 0  0  0 -1  0  1
 0  0  1  0 -1  0
```

This Fractran program doesn't halt.

## Orbit structure

The registers correspond to primes `a=2, b=3, c=5, d=7, e=11, f=13`. Starting from
`c₀`, the orbit settles into a canonical family `(0, b, 0, d, e, 0)` where `e` acts as
a pure accumulator (it never affects the dynamics, only grows), so the essential state
is the pair `(b, d)`. One macro-step of the machine drains `d` into `f`, uses `b` and
the copied `f` to run a `⌊b/2⌋`-fold `R6,R3,R1,R1` loop, then grows `c` via an
`R2,R2,R3` chain that is finally folded back into `b` by `R4`. The net map on `(b, d)`
is approximately `d ↦ 2d - b`, `b ↦ (d - b/2)/2` — asymptotically a rank-one map with
eigenvalues `7/4` and `0`, contracting every orbit onto the attracting line `b = d/4`
while growing by a factor `7/4` per macro-step. Hence the orbit grows without bound and
never halts.

## The proof

The exact macro-step depends on the parities of `b` and of `F = d - ⌊b/2⌋`, giving four
branches `LA, LB, LC, LD` that together form a *complete* canonical → canonical
transition table. The invariant `P` (`b ≤ d ≤ e` and `7 ≤ d`) is preserved by all four
branches (bootstrapping to `d ≥ 7` avoids the small-`d` edge cases `F ≤ 3`), and each
branch keeps the successor inside `P`. `progress` proves the invariant is inductive and
`progress_nonhalt` closes the goal. The macros are assembled from the reusable phase
lemmas `phaseA` (the `R5` drain of `d` into `f`), `phaseB` (the `R6,R3,R1,R1`
super-round), `phaseC` (the `R2,R2,R3` growth chain), `phaseD`/`phaseD1` (the `R4`
folding of `c` into `b`) and `trailing` (an `R5,R3,R1,R1` cleanup of a leftover `c = 1`).

Author: Claude Opus 4.8
Tokens used: 203645
-/

namespace Sz23_694_unofficial_101

def Q := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e, f⟩ => some ⟨a, b, c, d, e, f⟩
  | ⟨a+1, b, c, d, e, f⟩ => some ⟨a, b, c+1, d+1, e+1, f⟩
  | ⟨a, b, c+1, d, e, f+1⟩ => some ⟨a+2, b, c, d, e, f⟩
  | ⟨a, b, c+2, d, e, f⟩ => some ⟨a, b+1, c, d, e, f⟩
  | ⟨a, b, c, d+1, e, f⟩ => some ⟨a, b, c, d, e, f+1⟩
  | ⟨a, b, c, d, e+1, f⟩ => some ⟨a, b, c+1, d, e, f⟩
  | _ => none

/-- Phase A (`R5` repeated): with `a = c = 0`, drain `d` into `f`. -/
theorem phaseA : ∀ D b e f, (⟨0, b, 0, D, e, f⟩ : Q) [fm]⊢* ⟨0, b, 0, 0, e, f+D⟩ := by
  intro D; induction D with
  | zero => intro b e f; rw [show f+0 = f from by ring]; finish
  | succ D ih =>
    intro b e f
    step fm
    apply stepStar_trans (ih b e (f+1))
    rw [show (f+1)+D = f+(D+1) from by ring]; finish

/-- Phase B (`R6,R3,R1,R1` super-round repeated): drains `b` by `2` and `e`, `f` by
`1` each round, leaving `b`'s parity `r`. -/
theorem phaseB : ∀ m r e f, (⟨0, 2*m+r, 0, 0, m+e, m+f⟩ : Q) [fm]⊢* ⟨0, r, 0, 0, e, f⟩ := by
  intro m; induction m with
  | zero => intro r e f; simp only [Nat.mul_zero, Nat.zero_add]; finish
  | succ k ih =>
    intro r e f
    rw [show 2*(k+1)+r = (2*k+r+1)+1 from by ring,
        show (k+1)+e = (k+e)+1 from by ring,
        show (k+1)+f = (k+f)+1 from by ring]
    step fm
    step fm
    step fm
    step fm
    apply stepStar_trans (ih r e f)
    finish

/-- Phase C (`R2,R2,R3` chain, `a = 2`, `b = 0`): drain `f`, growing `c` by `1`,
`d` and `e` by `2` per unit of `f`. -/
theorem phaseC : ∀ f c d e, (⟨2, 0, c, d, e, f⟩ : Q) [fm]⊢* ⟨2, 0, c+f, d+2*f, e+2*f, 0⟩ := by
  intro f; induction f with
  | zero => intro c d e; simp only [Nat.mul_zero, Nat.add_zero]; finish
  | succ k ih =>
    intro c d e
    step fm
    step fm
    step fm
    apply stepStar_trans (ih (c+1) (d+2) (e+2))
    rw [show (c+1)+k = c+(k+1) from by ring, show (d+2)+2*k = d+2*(k+1) from by ring,
        show (e+2)+2*k = e+2*(k+1) from by ring]; finish

/-- Phase D (`R4` repeated): with `a = f = 0`, drain the even count `2*k` from `c`
into `b`. -/
theorem phaseD : ∀ k b D e, (⟨0, b, 2*k, D, e, 0⟩ : Q) [fm]⊢* ⟨0, b+k, 0, D, e, 0⟩ := by
  intro k; induction k with
  | zero => intro b D e; simp only [Nat.mul_zero, Nat.add_zero]; finish
  | succ j ih =>
    intro b D e
    rw [show 2*(j+1) = 2*j+2 from by ring]
    step fm
    apply stepStar_trans (ih (b+1) D e)
    rw [show (b+1)+j = b+(j+1) from by ring]; finish

/-- Phase D leftover variant (`R4` repeated): drains `2*k` from an odd `c = 2*k+1`
into `b`, leaving `c = 1`. -/
theorem phaseD1 : ∀ k b D e, (⟨0, b, 2*k+1, D, e, 0⟩ : Q) [fm]⊢* ⟨0, b+k, 1, D, e, 0⟩ := by
  intro k; induction k with
  | zero => intro b D e; simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero]; finish
  | succ j ih =>
    intro b D e
    rw [show 2*(j+1)+1 = (2*j+1)+2 from by ring]
    step fm
    apply stepStar_trans (ih (b+1) D e)
    rw [show (b+1)+j = b+(j+1) from by ring]; finish

/-- Trailing cleanup (`R5,R3,R1,R1`): consumes a leftover `c = 1`. -/
theorem trailing : ∀ t D e, (⟨0, t+2, 1, D+1, e, 0⟩ : Q) [fm]⊢⁺ ⟨0, t, 0, D, e, 0⟩ := by
  intro t D e
  step fm
  step fm
  step fm
  step fm
  finish

/-- Macro, branch C: `b` odd, `F = d - (b-1)/2` even. -/
theorem LC : ∀ m u s,
    (⟨0, 2*m+1, 0, m+2*u+4, m+2*u+4+s, 0⟩ : Q) [fm]⊢⁺ ⟨0, u+2, 0, 4*u+7, 6*u+10+s, 0⟩ := by
  intro m u s
  apply stepStar_stepPlus_stepPlus (phaseA (m+2*u+4) (2*m+1) (m+2*u+4+s) 0)
  rw [show m+2*u+4+s = m+(2*u+4+s) from by ring, show (0:ℕ)+(m+2*u+4) = m+(2*u+4) from by ring]
  apply stepStar_stepPlus_stepPlus (phaseB m 1 (2*u+4+s) (2*u+4))
  rw [show 2*u+4+s = (2*u+3+s)+1 from by ring]
  step fm
  rw [show 2*u+4 = (2*u+3)+1 from by ring]
  step fm
  step fm
  step fm
  rw [show 2*u+3 = (2*u+2)+1 from by ring]
  step fm
  rw [show 2*u+3+s+1 = 2*u+4+s from by ring]
  apply stepStar_trans (phaseC (2*u+2) 0 1 (2*u+4+s))
  rw [show (0:ℕ)+(2*u+2) = 2*u+2 from by ring, show 1+2*(2*u+2) = 4*u+5 from by ring,
      show (2*u+4+s)+2*(2*u+2) = 6*u+8+s from by ring]
  step fm
  step fm
  rw [show 2*u+2+1+1 = 2*(u+2) from by ring, show 4*u+5+1+1 = 4*u+7 from by ring,
      show 6*u+8+s+1+1 = 6*u+10+s from by ring]
  apply stepStar_trans (phaseD (u+2) 0 (4*u+7) (6*u+10+s))
  rw [show (0:ℕ)+(u+2) = u+2 from by ring]; finish

/-- Macro, branch A: `b` even, `F = d - b/2` odd. -/
theorem LA : ∀ m u s,
    (⟨0, 2*m, 0, m+2*u+5, m+2*u+5+s, 0⟩ : Q) [fm]⊢⁺ ⟨0, u+3, 0, 4*u+10, 6*u+14+s, 0⟩ := by
  intro m u s
  apply stepStar_stepPlus_stepPlus (phaseA (m+2*u+5) (2*m) (m+2*u+5+s) 0)
  rw [show m+2*u+5+s = m+(2*u+5+s) from by ring, show (0:ℕ)+(m+2*u+5) = m+(2*u+5) from by ring]
  apply stepStar_stepPlus_stepPlus (phaseB m 0 (2*u+5+s) (2*u+5))
  rw [show 2*u+5+s = (2*u+4+s)+1 from by ring]
  step fm
  rw [show 2*u+5 = (2*u+4)+1 from by ring]
  step fm
  apply stepStar_trans (phaseC (2*u+4) 0 0 (2*u+4+s))
  rw [show (0:ℕ)+(2*u+4) = 2*u+4 from by ring, show (0:ℕ)+2*(2*u+4) = 4*u+8 from by ring,
      show (2*u+4+s)+2*(2*u+4) = 6*u+12+s from by ring]
  step fm
  step fm
  rw [show 2*u+4+1+1 = 2*(u+3) from by ring, show 4*u+8+1+1 = 4*u+10 from by ring,
      show 6*u+12+s+1+1 = 6*u+14+s from by ring]
  apply stepStar_trans (phaseD (u+3) 0 (4*u+10) (6*u+14+s))
  rw [show (0:ℕ)+(u+3) = u+3 from by ring]; finish

/-- Macro, branch B: `b` even, `F = d - b/2` even. -/
theorem LB : ∀ m u s,
    (⟨0, 2*m, 0, m+2*u+4, m+2*u+4+s, 0⟩ : Q) [fm]⊢⁺ ⟨0, u, 0, 4*u+7, 6*u+11+s, 0⟩ := by
  intro m u s
  apply stepStar_stepPlus_stepPlus (phaseA (m+2*u+4) (2*m) (m+2*u+4+s) 0)
  rw [show m+2*u+4+s = m+(2*u+4+s) from by ring, show (0:ℕ)+(m+2*u+4) = m+(2*u+4) from by ring]
  apply stepStar_stepPlus_stepPlus (phaseB m 0 (2*u+4+s) (2*u+4))
  rw [show 2*u+4+s = (2*u+3+s)+1 from by ring]
  step fm
  rw [show 2*u+4 = (2*u+3)+1 from by ring]
  step fm
  apply stepStar_trans (phaseC (2*u+3) 0 0 (2*u+3+s))
  rw [show (0:ℕ)+(2*u+3) = 2*u+3 from by ring, show (0:ℕ)+2*(2*u+3) = 4*u+6 from by ring,
      show (2*u+3+s)+2*(2*u+3) = 6*u+9+s from by ring]
  step fm
  step fm
  rw [show 2*u+3+1+1 = 2*(u+2)+1 from by ring, show 4*u+6+1+1 = 4*u+8 from by ring,
      show 6*u+9+s+1+1 = 6*u+11+s from by ring]
  apply stepStar_trans (phaseD1 (u+2) 0 (4*u+8) (6*u+11+s))
  rw [show (0:ℕ)+(u+2) = u+2 from by ring, show 4*u+8 = (4*u+7)+1 from by ring]
  exact stepPlus_stepStar (trailing u (4*u+7) (6*u+11+s))

/-- Macro, branch D: `b` odd, `F = d - (b-1)/2` odd. -/
theorem LD : ∀ m u s,
    (⟨0, 2*m+1, 0, m+2*u+5, m+2*u+5+s, 0⟩ : Q) [fm]⊢⁺ ⟨0, u, 0, 4*u+8, 6*u+13+s, 0⟩ := by
  intro m u s
  apply stepStar_stepPlus_stepPlus (phaseA (m+2*u+5) (2*m+1) (m+2*u+5+s) 0)
  rw [show m+2*u+5+s = m+(2*u+5+s) from by ring, show (0:ℕ)+(m+2*u+5) = m+(2*u+5) from by ring]
  apply stepStar_stepPlus_stepPlus (phaseB m 1 (2*u+5+s) (2*u+5))
  rw [show 2*u+5+s = (2*u+4+s)+1 from by ring]
  step fm
  rw [show 2*u+5 = (2*u+4)+1 from by ring]
  step fm
  step fm
  step fm
  rw [show 2*u+4 = (2*u+3)+1 from by ring]
  step fm
  rw [show 2*u+4+s+1 = 2*u+5+s from by ring]
  apply stepStar_trans (phaseC (2*u+3) 0 1 (2*u+5+s))
  rw [show (0:ℕ)+(2*u+3) = 2*u+3 from by ring, show 1+2*(2*u+3) = 4*u+7 from by ring,
      show (2*u+5+s)+2*(2*u+3) = 6*u+11+s from by ring]
  step fm
  step fm
  rw [show 2*u+3+1+1 = 2*(u+2)+1 from by ring, show 4*u+7+1+1 = 4*u+9 from by ring,
      show 6*u+11+s+1+1 = 6*u+13+s from by ring]
  apply stepStar_trans (phaseD1 (u+2) 0 (4*u+9) (6*u+13+s))
  rw [show (0:ℕ)+(u+2) = u+2 from by ring, show 4*u+9 = (4*u+8)+1 from by ring]
  exact stepPlus_stepStar (trailing u (4*u+8) (6*u+13+s))

/-- Invariant predicate: a canonical state `(0,b,0,d,e,0)` with `b ≤ d ≤ e` and
`7 ≤ d`. -/
def P (q : Q) : Prop := ∃ b d e, q = (⟨0, b, 0, d, e, 0⟩ : Q) ∧ b ≤ d ∧ d ≤ e ∧ 7 ≤ d

/-- Every canonical state in the invariant reaches the next canonical state, still
in the invariant. This is the complete `canonical → canonical` transition table:
the four branches (by the parities of `b` and of `F = d - ⌊b/2⌋`) cover every case. -/
theorem progress : ∀ q, P q → ∃ q', P q' ∧ q [fm]⊢⁺ q' := by
  intro q hq
  obtain ⟨b, d, e, rfl, hbd, hde, hd7⟩ := hq
  obtain ⟨s, rfl⟩ : ∃ s, e = d + s := ⟨e - d, by omega⟩
  rcases Nat.even_or_odd b with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hmd : m ≤ d := by omega
    obtain ⟨F, hF⟩ := Nat.le.dest hmd
    rcases Nat.even_or_odd F with ⟨v, hv⟩ | ⟨v, hv⟩
    · obtain ⟨u, hu⟩ : ∃ u, v = u + 2 := ⟨v - 2, by omega⟩
      refine ⟨⟨0, u, 0, 4*u+7, 6*u+11+s, 0⟩,
        ⟨u, 4*u+7, 6*u+11+s, rfl, by omega, by omega, by omega⟩, ?_⟩
      have hb : b = 2*m := by omega
      have hd : d = m+2*u+4 := by omega
      rw [hb, hd]; exact LB m u s
    · obtain ⟨u, hu⟩ : ∃ u, v = u + 2 := ⟨v - 2, by omega⟩
      refine ⟨⟨0, u+3, 0, 4*u+10, 6*u+14+s, 0⟩,
        ⟨u+3, 4*u+10, 6*u+14+s, rfl, by omega, by omega, by omega⟩, ?_⟩
      have hb : b = 2*m := by omega
      have hd : d = m+2*u+5 := by omega
      rw [hb, hd]; exact LA m u s
  · have hmd : m ≤ d := by omega
    obtain ⟨F, hF⟩ := Nat.le.dest hmd
    rcases Nat.even_or_odd F with ⟨v, hv⟩ | ⟨v, hv⟩
    · obtain ⟨u, hu⟩ : ∃ u, v = u + 2 := ⟨v - 2, by omega⟩
      refine ⟨⟨0, u+2, 0, 4*u+7, 6*u+10+s, 0⟩,
        ⟨u+2, 4*u+7, 6*u+10+s, rfl, by omega, by omega, by omega⟩, ?_⟩
      have hd : d = m+2*u+4 := by omega
      rw [hm, hd]; exact LC m u s
    · obtain ⟨u, hu⟩ : ∃ u, v = u + 2 := ⟨v - 2, by omega⟩
      refine ⟨⟨0, u, 0, 4*u+8, 6*u+13+s, 0⟩,
        ⟨u, 4*u+8, 6*u+13+s, rfl, by omega, by omega, by omega⟩, ?_⟩
      have hd : d = m+2*u+5 := by omega
      rw [hm, hd]; exact LD m u s

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨0, 3, 0, 11, 22, 0⟩ : Q)) (by execute fm 67)
  exact progress_nonhalt P progress ⟨3, 11, 22, rfl, by omega, by omega, by omega⟩

end Sz23_694_unofficial_101
