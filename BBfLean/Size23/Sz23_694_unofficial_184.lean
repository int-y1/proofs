import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #184: [14/15, 9/22, 4375/2, 11/7, 2/5]

Vector representation:
```
 1 -1 -1  1  0
-1  2  0  0 -1
-1  0  4  1  0
 0  0  0 -1  1
 1  0 -1  0  0
```

This Fractran program doesn't halt.

## Orbit structure

The registers correspond to primes `a=2, b=3, c=5, d=7, e=11`. From `c₀` the orbit
reaches the canonical family `(0,0,c,d,0)` (only `c` and `d` nonzero) at `(0,0,20,13,0)`.
One macro-step maps `(c,d) ↦ (c + 2d + 3, 3d + 1)`: the register `d` triples
(`d ↦ 3d+1`) while `c` grows by `2d + 3`. The gap `c - d` grows by `2` each macro-step,
and throughout the reachable orbit `d < c ≤ 2d`, so the family is closed and grows
without bound; the machine never halts.

Each round drains `d` into `e` (rule R4), runs an `R5` opener, then runs a loop of
`[R2,R1,R1]` blocks (each removing `2` from `c`, `1` from `e`, adding `1` to `a` and `2`
to `d`). Because `c ≤ 2d` the `c` register runs out first (regime C); the leftover fuel
`e` is drained into `b` by `R2`, and the resulting `a,b` are flushed into `c,d` by an
interleaved `R3/R1` drain (each `R3` adds `4` to `c` and `1` to `d`). A parity split on
`c` (`c = 2m+1` or `c = 2m+2`) selects between two nearly identical paths; both land on
`(0,0,c+2d+3,3d+1,0)`, so `progress_nonhalt` closes the goal.

Author: Claude Code (Opus 4.8)
Tokens used: 122261
-/

namespace Sz23_694_unofficial_184

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+1, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e+1⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+4, d+1, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+1, b, c, d, e⟩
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

/-- `R3` drain: with `b = e = 0`, drain register `a` into `c`,`d`
(each `a` adds `4` to `c` and `1` to `d`). -/
theorem drainA : ∀ a c d, ((a,0,c,d,0):Q) [fm]⊢* (0,0,c+4*a,d+a,0) := by
  intro a; induction' a with a ih <;> intro c d
  · simp only [Nat.mul_zero, Nat.add_zero]; finish
  · step fm
    rw [show c+4*(a+1) = (c+4)+4*a from by ring, show d+(a+1) = (d+1)+a from by ring]
    exact ih (c+4) (d+1)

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
Result: `c ↦ 4(a+1)+3b`, `d ↦ d+(a+1)+2b`. Proven by strong induction on `b` (mod 4). -/
theorem drainAB : ∀ b a d, ((a+1,b,0,d,0):Q) [fm]⊢* (0,0,4*(a+1)+3*b, d+(a+1)+2*b, 0) := by
  intro b; induction' b using Nat.strongRecOn with b ih; intro a d
  rcases b with _ | _ | _ | _ | b
  · have h := drainA (a+1) 0 d
    rw [show (0:ℕ)+4*(a+1) = 4*(a+1)+3*0 from by ring,
        show d+(a+1) = d+(a+1)+2*0 from by ring] at h
    exact h
  · step fm; step fm
    have h := drainA (a+1) 3 (d+2)
    rw [show (3:ℕ)+4*(a+1) = 4*(a+1)+3*1 from by ring,
        show (d+2)+(a+1) = d+(a+1)+2*1 from by ring] at h
    exact h
  · step fm; step fm; step fm
    have h := drainA (a+2) 2 (d+3)
    rw [show (2:ℕ)+4*(a+2) = 4*(a+1)+3*2 from by ring,
        show (d+3)+(a+2) = d+(a+1)+2*2 from by ring] at h
    exact h
  · step fm; step fm; step fm; step fm
    have h := drainA (a+3) 1 (d+4)
    rw [show (1:ℕ)+4*(a+3) = 4*(a+1)+3*3 from by ring,
        show (d+4)+(a+3) = d+(a+1)+2*3 from by ring] at h
    exact h
  · step fm; step fm; step fm; step fm; step fm
    have h := ih b (by omega) (a+3) (d+5)
    rw [show 4*((a+3)+1)+3*b = 4*(a+1)+3*(b+4) from by ring,
        show (d+5)+((a+3)+1)+2*b = d+(a+1)+2*(b+4) from by ring] at h
    exact h

/-! ## Canonical → canonical macros (regime C, `d < c ≤ 2d`) -/

/-- Regime C, `c` odd (`c = 2(t+g)+1`, `d = (t+g)+t`). -/
theorem macroCodd : ∀ t g,
    ((0,0,2*(t+g)+1, (t+g)+t, 0):Q) [fm]⊢⁺ (0,0,6*t+4*g+4, 6*t+3*g+1, 0) := by
  intro t g
  refine stepStar_stepPlus_stepPlus (phaseA ((t+g)+t) (2*(t+g)+1) 0) ?_
  rw [show (0:ℕ)+((t+g)+t) = (t+g)+t from by ring]
  step fm
  rw [show 2*(t+g) = 0+2*(t+g) from by ring]
  apply stepStar_trans (BLOCK (t+g) 0 0 0 t)
  rw [show 0+1+(t+g) = (1+g)+t from by ring, show 0+2*(t+g) = 2*(t+g) from by ring]
  apply stepStar_trans (r2drain t (1+g) 0 (2*(t+g)))
  rw [show 1+g = g+1 from by omega, show (0:ℕ)+2*t = 2*t from by ring]
  apply stepStar_trans (drainAB (2*t) g (2*(t+g)))
  rw [show 4*(g+1)+3*(2*t) = 6*t+4*g+4 from by ring,
      show 2*(t+g)+(g+1)+2*(2*t) = 6*t+3*g+1 from by ring]
  finish

/-- Regime C, `c` even (`c = 2(s+g)+2`, `d = (s+g)+(s+1)`). -/
theorem macroCeven : ∀ s g,
    ((0,0,2*(s+g)+2, (s+g)+(s+1), 0):Q) [fm]⊢⁺ (0,0,6*s+4*g+7, 6*s+3*g+4, 0) := by
  intro s g
  refine stepStar_stepPlus_stepPlus (phaseA ((s+g)+(s+1)) (2*(s+g)+2) 0) ?_
  rw [show (0:ℕ)+((s+g)+(s+1)) = (s+g)+(s+1) from by ring]
  step fm
  rw [show 2*(s+g)+1 = 1+2*(s+g) from by ring]
  apply stepStar_trans (BLOCK (s+g) 0 1 0 (s+1))
  rw [show 0+1+(s+g) = (s+g)+1 from by ring, show 0+2*(s+g) = 2*(s+g) from by ring]
  step fm
  step fm
  rw [show (s+g)+1 = (g+1)+s from by ring]
  apply stepStar_trans (r2drain s (g+1) 1 (2*(s+g)+1))
  apply stepStar_trans (drainAB (1+2*s) g (2*(s+g)+1))
  rw [show 4*(g+1)+3*(1+2*s) = 6*s+4*g+7 from by ring,
      show (2*(s+g)+1)+(g+1)+2*(1+2*s) = 6*s+3*g+4 from by ring]
  finish

/-! ## Invariant and main theorem -/

/-- Invariant: canonical `(0,0,c,d,0)` with `d < c ≤ 2d`. -/
def P (q : Q) : Prop := ∃ c d, q = ((0,0,c,d,0):Q) ∧ d < c ∧ c ≤ 2*d

/-- The regime-C macro `(c,d) ↦ (c+2d+3, 3d+1)`. -/
theorem macroC (c d : ℕ) (hlt : d < c) (hle : c ≤ 2*d) :
    ((0,0,c,d,0):Q) [fm]⊢⁺ (0,0,c+2*d+3,3*d+1,0) := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' c
  · -- c = 2*m (even)
    obtain ⟨s, rfl⟩ : ∃ s, d = m + s := ⟨d - m, by omega⟩
    obtain ⟨g, rfl⟩ : ∃ g, m = s + g + 1 := ⟨m - s - 1, by omega⟩
    rw [show 2*(s+g+1) = 2*(s+g)+2 from by ring,
        show (s+g+1)+s = (s+g)+(s+1) from by ring]
    rw [show (2*(s+g)+2)+2*((s+g)+(s+1))+3 = 6*s+4*g+7 from by ring,
        show 3*((s+g)+(s+1))+1 = 6*s+3*g+4 from by ring]
    exact macroCeven s g
  · -- c = 2*m+1 (odd)
    obtain ⟨t, rfl⟩ : ∃ t, d = m + t := ⟨d - m, by omega⟩
    obtain ⟨g, rfl⟩ : ∃ g, m = t + g := ⟨m - t, by omega⟩
    rw [show (2*(t+g)+1)+2*((t+g)+t)+3 = 6*t+4*g+4 from by ring,
        show 3*((t+g)+t)+1 = 6*t+3*g+1 from by ring]
    exact macroCodd t g

theorem progress : ∀ q, P q → ∃ q', P q' ∧ q [fm]⊢⁺ q' := by
  intro q hq
  obtain ⟨c, d, rfl, hlt, hle⟩ := hq
  refine ⟨((0,0,c+2*d+3,3*d+1,0):Q), ⟨c+2*d+3, 3*d+1, rfl, by omega, by omega⟩, ?_⟩
  exact macroC c d hlt hle

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ((0,0,20,13,0):Q)) (by execute fm 30)
  exact progress_nonhalt P progress ⟨20, 13, rfl, by omega, by omega⟩

end Sz23_694_unofficial_184
