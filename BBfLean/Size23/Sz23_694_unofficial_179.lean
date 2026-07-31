import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #179: [14/15, 9/22, 1625/2, 11/7, 22/13]

Vector representation:
```
 1 -1 -1  1  0  0
-1  2  0  0 -1  0
-1  0  3  0  0  1
 0  0  0 -1  1  0
 1  0  0  0  1 -1
```

This Fractran program doesn't halt.

## Orbit structure

The registers correspond to primes `a=2, b=3, c=5, d=7, e=11, f=13`. From `c₀` the orbit
reaches the canonical family `(0,0,c,d,0,f)` (only `c`, `d`, `f` nonzero). One macro-step
maps `(c,d,f) ↦ (c+d+4, 2d+2, f+d+1)`: register `d` roughly doubles (`d ↦ 2d+2`), so the
orbit grows without bound. Throughout the reachable orbit `c` is odd, `d` is even and
`d < c < 2d`, which is preserved by the macro (`2d+2 < c+d+4` since `d < c`, and
`c+d+4 < 2(2d+2)` since `c < 2d`), so the family is closed.

Each round drains `d` into `e` (rule R4), runs an `R5,R2` opener, then a loop of
`[R1,R1,R2]` blocks (each removing `2` from `c` and `1` from `e`, adding `1` to `a` and `2`
to `d`). In the reachable regime `c = 2n+1 < 2d` the `c` register runs out first: after `n`
blocks `c` reaches `1`, one more `R1` clears it, the leftover fuel `e` is drained into `b` by
`R2`, and finally the accumulated `a,b` are flushed back into `c,d` by an interleaved `R3/R1`
drain (`c ↦ 3a+2b`, `d ↦ d+b`), landing on the next canonical state. The register `f`
(prime 13) only accumulates (`f ↦ f+d+1`), so it stays positive and the machine runs forever.

Author: Claude Code (Opus 4.8)
Tokens used: 118306
-/

namespace Sz23_694_unofficial_179

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e, f⟩ => some ⟨a+1, b, c, d+1, e, f⟩
  | ⟨a+1, b, c, d, e+1, f⟩ => some ⟨a, b+2, c, d, e, f⟩
  | ⟨a+1, b, c, d, e, f⟩ => some ⟨a, b, c+3, d, e, f+1⟩
  | ⟨a, b, c, d+1, e, f⟩ => some ⟨a, b, c, d, e+1, f⟩
  | ⟨a, b, c, d, e, f+1⟩ => some ⟨a+1, b, c, d, e+1, f⟩
  | _ => none

/-! ## Phase lemmas -/

/-- `R4` drain: with `a = b = 0`, drain register `d` into register `e`. -/
theorem phaseA : ∀ D c e f, ((0,0,c,D,e,f):Q) [fm]⊢* (0,0,c,0,e+D,f) := by
  intro D; induction' D with D ih <;> intro c e f
  · finish
  · step fm
    rw [show e+(D+1) = (e+1)+D from by ring]
    exact ih c (e+1) f

/-- `R4` drain specialized to `e = 0`. -/
theorem phaseA0 : ∀ D c f, ((0,0,c,D,0,f):Q) [fm]⊢* (0,0,c,0,D,f) := by
  intro D c f
  have h := phaseA D c 0 f
  rw [show (0:ℕ)+D = D from by ring] at h
  exact h

/-- One `[R1,R1,R2]` block: `-2` from `c`, `-1` from `e`, `+1` on `a`, `+2` on `d`;
`k` blocks chained. -/
theorem BLOCK : ∀ k a c d e f, ((a,2,c+2*k,d,e+k,f):Q) [fm]⊢* (a+k,2,c,d+2*k,e,f) := by
  intro k; induction k with
  | zero => intro a c d e f; simp only [Nat.mul_zero, Nat.add_zero]; finish
  | succ k ih =>
    intro a c d e f
    rw [show c+2*(k+1) = (c+2*k)+2 from by ring, show e+(k+1) = (e+k)+1 from by ring]
    step fm
    step fm
    step fm
    apply stepStar_trans (ih (a+1) c (d+2) e f)
    rw [show a+1+k = a+(k+1) from by ring, show d+2+2*k = d+2*(k+1) from by ring]
    finish

/-- `R2` drain: with `c = 0`, drain register `e` (= `E`) into `b`, using `a`. -/
theorem r2drain : ∀ E a b d f, ((a+E,b,0,d,E,f):Q) [fm]⊢* (a,b+2*E,0,d,0,f) := by
  intro E; induction E with
  | zero => intro a b d f; simp only [Nat.add_zero, Nat.mul_zero]; finish
  | succ k ih =>
    intro a b d f
    rw [show a+(k+1) = (a+k)+1 from by ring]
    step fm
    apply stepStar_trans (ih a (b+2) d f)
    rw [show (b+2)+2*k = b+2*(k+1) from by ring]
    finish

/-- `R3` drain: with `b = e = 0`, drain register `a` into `c` (each `a` adds `3` to `c` and
`1` to `f`). -/
theorem drainA : ∀ A c d f, ((A,0,c,d,0,f):Q) [fm]⊢* (0,0,c+3*A,d,0,f+A) := by
  intro A; induction' A with A ih <;> intro c d f
  · simp only [Nat.mul_zero, Nat.add_zero]; finish
  · step fm
    rw [show c+3*(A+1) = (c+3)+3*A from by ring, show f+(A+1) = (f+1)+A from by ring]
    exact ih (c+3) d (f+1)

/-- Combined `R3/R1` flush of `a`,`b` into `c`,`d` (with `c = e = 0`).
Result: `c ↦ 3(A+1)+2B`, `d ↦ d+B`, `f ↦ f+(A+1)+B`. Strong induction on `B`. -/
theorem drainAB : ∀ B A d f, ((A+1,B,0,d,0,f):Q) [fm]⊢* (0,0,3*(A+1)+2*B,d+B,0,f+(A+1)+B) := by
  intro B; induction' B using Nat.strongRecOn with B ih; intro A d f
  rcases B with _ | _ | _ | B
  · have h := drainA (A+1) 0 d f
    rw [show (0:ℕ)+3*(A+1) = 3*(A+1)+2*0 from by ring, show d = d+0 from by ring,
        show f+(A+1) = f+(A+1)+0 from by ring] at h
    exact h
  · step fm
    step fm
    have h := drainA (A+1) 2 (d+1) (f+1)
    rw [show (2:ℕ)+3*(A+1) = 3*(A+1)+2*1 from by ring, show d+1 = d+1 from by ring,
        show (f+1)+(A+1) = f+(A+1)+1 from by ring] at h
    exact h
  · step fm
    step fm
    step fm
    have h := drainA (A+2) 1 (d+2) (f+1)
    rw [show (1:ℕ)+3*(A+2) = 3*(A+1)+2*2 from by ring, show d+2 = d+2 from by ring,
        show (f+1)+(A+2) = f+(A+1)+2 from by ring] at h
    exact h
  · step fm
    step fm
    step fm
    step fm
    have h := ih B (by omega) (A+2) (d+3) (f+1)
    rw [show 3*((A+2)+1)+2*B = 3*(A+1)+2*(B+3) from by ring,
        show (d+3)+B = d+(B+3) from by ring,
        show (f+1)+((A+2)+1)+B = f+(A+1)+(B+3) from by ring] at h
    exact h

/-! ## Canonical → canonical macro -/

/-- Regime-C macro, parametrized `c = 2s+2t+3` (odd), `d = 2s+t+2` (even), `f = g+1`
(so `d < c < 2d`). One canonical step:
`(0,0,2s+2t+3,2s+t+2,0,g+1) ⊢⁺ (0,0,4s+3t+9,4s+2t+6,0,g+2s+t+4)`. -/
theorem macroC : ∀ s t g,
    ((0,0,2*s+2*t+3,2*s+t+2,0,g+1):Q) [fm]⊢⁺ (0,0,4*s+3*t+9,4*s+2*t+6,0,g+2*s+t+4) := by
  intro s t g
  refine stepStar_stepPlus_stepPlus (phaseA0 (2*s+t+2) (2*s+2*t+3) (g+1)) ?_
  step fm
  step fm
  rw [show (2*s+2*t+3:ℕ) = 1+2*(s+t+1) from by ring,
      show (2*s+t+2:ℕ) = (s+1)+(s+t+1) from by ring]
  apply stepStar_trans (BLOCK (s+t+1) 0 1 0 (s+1) g)
  rw [show (0:ℕ)+(s+t+1) = s+t+1 from by ring, show (0:ℕ)+2*(s+t+1) = 2*(s+t+1) from by ring]
  step fm
  rw [show (s+t+1+1:ℕ) = (t+1)+(s+1) from by ring]
  apply stepStar_trans (r2drain (s+1) (t+1) 1 (2*(s+t+1)+1) g)
  apply stepStar_trans (drainAB (1+2*(s+1)) t (2*(s+t+1)+1) g)
  ring_nf
  finish

/-! ## Invariant and main theorem -/

/-- Invariant: canonical `(0,0,c,d,0,f)` with `c` odd, `d` even, `d < c < 2d`, `f ≥ 1`. -/
def P (q : Q) : Prop :=
  ∃ c d f, q = ((0,0,c,d,0,f):Q) ∧ c % 2 = 1 ∧ d % 2 = 0 ∧ d < c ∧ c < 2*d ∧ f ≥ 1

theorem progress : ∀ q, P q → ∃ q', P q' ∧ q [fm]⊢⁺ q' := by
  intro q hq
  obtain ⟨c, d, f, rfl, hco, hde, hdc, hc2, hf⟩ := hq
  refine ⟨((0,0,c+d+4,2*d+2,0,f+d+1):Q),
    ⟨c+d+4, 2*d+2, f+d+1, rfl, by omega, by omega, by omega, by omega, by omega⟩, ?_⟩
  obtain ⟨g, rfl⟩ : ∃ g, f = g+1 := ⟨f-1, by omega⟩
  obtain ⟨t, rfl⟩ : ∃ t, c = d+1+t := ⟨c-d-1, by omega⟩
  obtain ⟨s, rfl⟩ : ∃ s, d = 2*s+t+2 := ⟨(d-t-2)/2, by omega⟩
  have h := macroC s t g
  rw [show (2*s+t+2)+1+t = 2*s+2*t+3 from by ring,
      show 2*s+2*t+3+(2*s+t+2)+4 = 4*s+3*t+9 from by ring,
      show 2*(2*s+t+2)+2 = 4*s+2*t+6 from by ring,
      show g+1+(2*s+t+2)+1 = g+2*s+t+4 from by ring]
  exact h

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ((0,0,23,14,0,12):Q)) (by execute fm 59)
  exact progress_nonhalt P progress ⟨23, 14, 12, rfl, by omega, by omega, by omega, by omega, by omega⟩

end Sz23_694_unofficial_179
