import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #174: [14/15, 9/22, 125/2, 11/7, 12/5]

Vector representation:
```
 1 -1 -1  1  0
-1  2  0  0 -1
-1  0  3  0  0
 0  0  0 -1  1
 2  1 -1  0  0
```

This Fractran program doesn't halt.

## Orbit structure

The registers correspond to primes `a=2, b=3, c=5, d=7, e=11`. From `c₀` the orbit
reaches the canonical family `(0,0,c,d,0)` (only `c` and `d` nonzero) at `(0,0,10,1,0)`.
One macro-step maps `(c,d) ↦ (c + d + 7, 2d + 1)`: the register `d` roughly doubles
(`d ↦ 2d+1`) while `c` grows by `d + 7`. Throughout the reachable orbit `c` is even and
`d` is odd, and the gap `c - d` grows by `6` each macro-step (so `d < c` always). The
orbit grows without bound and never halts.

Each round drains `d` into `e` (rule R4), runs an `R5,R1` opener, then runs a loop of
`[R2,R1,R1]` blocks (each removing `2` from `c` and `1` from `e`, adding `1` to `a`,
`2` to `d`). Two regimes occur: when `c ≥ 2d+2` the fuel register `e = d` runs out first
(regime E) and the leftover `c` is flushed back by an `R3` drain; when `c ≤ 2d+2` the `c`
register runs out first (regime C), the leftover `e` is drained into `b` by `R2`, and the
resulting `a,b` are flushed into `c,d` by an interleaved `R3/R1` drain. Both regimes land
on the same next canonical state `(0,0,c+d+7,2d+1,0)`, so the family (`c` even, `d` odd,
`d < c`) is closed under the macro and `progress_nonhalt` closes the goal.

Author: Claude Code (Opus 4.8)
Tokens used: 129032
-/

namespace Sz23_694_unofficial_174

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+1, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e+1⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+3, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+2, b+1, c, d, e⟩
  | _ => none

/-! ## Phase lemmas -/

/-- `R4` drain: with `a = b = 0`, drain register `d` into register `e`. -/
theorem phaseA : ∀ D c e, ((0,0,c,D,e):Q) [fm]⊢* (0,0,c,0,e+D) := by
  intro D; induction' D with D ih <;> intro c e
  · finish
  · step fm
    rw [show e+(D+1) = (e+1)+D from by ring]
    exact ih c (e+1)

/-- One `[R2,R1,R1]` block: `-1` from `e`, `-2` from `c`, `+1` on `a`, `+2` on `d`.
`n` blocks chained. -/
theorem BLOCK : ∀ n a c d e, ((a+1,0,c+2*n,d,n+e):Q) [fm]⊢* (a+1+n,0,c,d+2*n,e) := by
  intro n; induction n with
  | zero => intro a c d e; simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add]; finish
  | succ k ih =>
    intro a c d e
    rw [show c+2*(k+1) = (c+2*k+1)+1 from by ring, show (k+1)+e = (k+e)+1 from by ring]
    step fm
    step fm
    step fm
    apply stepStar_trans (ih (a+1) c (d+2) e)
    rw [show a+1+1+k = a+1+(k+1) from by ring, show d+2+2*k = d+2*(k+1) from by ring]
    finish

/-- `R3` drain: with `b = e = 0`, drain register `a` into `c` (each `a` adds `3` to `c`). -/
theorem drainA : ∀ a c d, ((a,0,c,d,0):Q) [fm]⊢* (0,0,c+3*a,d,0) := by
  intro a; induction' a with a ih <;> intro c d
  · simp only [Nat.mul_zero, Nat.add_zero]; finish
  · step fm
    rw [show c+3*(a+1) = (c+3)+3*a from by ring]
    exact ih (c+3) d

/-- `R2` drain: with `c = 0`, drain register `e` (= `E`) into `b`, using `a`. -/
theorem r2drain : ∀ E a b d, ((a+E,b,0,d,E):Q) [fm]⊢* (a,b+2*E,0,d,0) := by
  intro E; induction E with
  | zero => intro a b d; simp only [Nat.add_zero, Nat.mul_zero]; finish
  | succ k ih =>
    intro a b d
    rw [show a+(k+1) = (a+k)+1 from by ring]
    step fm
    apply stepStar_trans (ih a (b+2) d)
    rw [show (b+2)+2*k = b+2*(k+1) from by ring]
    finish

/-- Combined `R3/R1` flush of `a`,`b` into `c`,`d` (with `c = e = 0`).
Result: `c ↦ 3(a+1)+2b`, `d ↦ d+b`. Proven by strong induction on `b`. -/
theorem drainAB : ∀ b a d, ((a+1,b,0,d,0):Q) [fm]⊢* (0,0,3*(a+1)+2*b,d+b,0) := by
  intro b; induction' b using Nat.strongRecOn with b ih; intro a d
  rcases b with _ | _ | _ | b
  · have h := drainA (a+1) 0 d
    rw [show (0:ℕ)+3*(a+1) = 3*(a+1)+2*0 from by ring] at h
    exact h
  · step fm; step fm
    have h := drainA (a+1) 2 (d+1)
    rw [show (2:ℕ)+3*(a+1) = 3*(a+1)+2*1 from by ring] at h
    exact h
  · step fm; step fm; step fm
    have h := drainA (a+2) 1 (d+2)
    rw [show (1:ℕ)+3*(a+2) = 3*(a+1)+2*2 from by ring] at h
    exact h
  · step fm; step fm; step fm; step fm
    have h := ih b (by omega) (a+2) (d+3)
    rw [show 3*((a+2)+1)+2*b = 3*(a+1)+2*(b+3) from by ring,
        show (d+3)+b = d+(b+3) from by ring] at h
    exact h

/-! ## Canonical → canonical macros -/

/-- Regime E (`c ≥ 2d+2`, parametrized `c = 2d+2+k`): the fuel register `e = d` runs out
during the block loop, leaving `c` to be flushed by an `R3` drain. -/
theorem macroE : ∀ d k, ((0,0,2*d+2+k,d,0):Q) [fm]⊢⁺ (0,0,3*d+9+k,2*d+1,0) := by
  intro d k
  refine stepStar_stepPlus_stepPlus (phaseA d (2*d+2+k) 0) ?_
  rw [show (0:ℕ)+d = d from by ring, show 2*d+2+k = (2*d+k)+2 from by ring]
  step fm
  step fm
  rw [show 2*d+k = k+2*d from by ring]
  apply stepStar_trans (BLOCK d 2 k 1 0)
  apply stepStar_trans (drainA (2+1+d) k (1+2*d))
  rw [show k+3*(2+1+d) = 3*d+9+k from by ring, show (1:ℕ)+2*d = 2*d+1 from by ring]
  finish

/-- Regime C (`c ≤ 2d+2`, parametrized `c = 2n+2`, `d = n+s`): the `c` register runs out
first; the leftover `e = s` is drained into `b` by `R2`, then `a,b` are flushed by an
`R3/R1` drain. -/
theorem macroC : ∀ n s, s ≤ n+2 →
    ((0,0,2*n+2,n+s,0):Q) [fm]⊢⁺ (0,0,3*n+s+9,2*n+2*s+1,0) := by
  intro n s hs
  obtain ⟨m, hm⟩ : ∃ m, m + s = n + 2 := ⟨n+2-s, by omega⟩
  refine stepStar_stepPlus_stepPlus (phaseA (n+s) (2*n+2) 0) ?_
  rw [show (0:ℕ)+(n+s) = n+s from by ring]
  step fm
  step fm
  nth_rewrite 1 [show (2*n:ℕ) = 0+2*n from by ring]
  apply stepStar_trans (BLOCK n 2 0 1 s)
  rw [show 2+1+n = (m+1)+s from by omega, show (1:ℕ)+2*n = 2*n+1 from by ring]
  apply stepStar_trans (r2drain s (m+1) 0 (2*n+1))
  rw [show (0:ℕ)+2*s = 2*s from by ring]
  apply stepStar_trans (drainAB (2*s) m (2*n+1))
  rw [show 3*(m+1)+2*(2*s) = 3*n+s+9 from by omega, show (2*n+1)+2*s = 2*n+2*s+1 from by ring]
  finish

/-! ## Invariant and main theorem -/

/-- Invariant: canonical `(0,0,c,d,0)` with `c` even, `d` odd, and `d < c`. -/
def P (q : Q) : Prop := ∃ c d, q = ((0,0,c,d,0):Q) ∧ c % 2 = 0 ∧ d % 2 = 1 ∧ d < c

theorem progress : ∀ q, P q → ∃ q', P q' ∧ q [fm]⊢⁺ q' := by
  intro q hq
  obtain ⟨c, d, rfl, hce, hdo, hdc⟩ := hq
  refine ⟨((0,0,c+d+7,2*d+1,0):Q), ⟨c+d+7, 2*d+1, rfl, by omega, by omega, by omega⟩, ?_⟩
  rcases Nat.lt_or_ge c (2*d+2) with hlt | hge
  · obtain ⟨n, rfl⟩ : ∃ n, c = 2*n+2 := ⟨c/2-1, by omega⟩
    obtain ⟨s, rfl⟩ : ∃ s, d = n+s := ⟨d-n, by omega⟩
    have h := macroC n s (by omega)
    rw [show 2*n+2+(n+s)+7 = 3*n+s+9 from by ring, show 2*(n+s)+1 = 2*n+2*s+1 from by ring]
    exact h
  · obtain ⟨k, rfl⟩ : ∃ k, c = 2*d+2+k := ⟨c-(2*d+2), by omega⟩
    have h := macroE d k
    rw [show 2*d+2+k+d+7 = 3*d+9+k from by ring]
    exact h

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ((0,0,10,1,0):Q)) (by execute fm 6)
  exact progress_nonhalt P progress ⟨10, 1, rfl, by omega, by omega, by omega⟩

end Sz23_694_unofficial_174
