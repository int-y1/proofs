import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #301: [36/35, 25/33, 49/3, 11/2, 15/11]

Vector representation:
```
 2  2 -1 -1  0
 0 -1  2  0 -1
 0 -1  0  2  0
-1  0  0  0  1
 0  1  1  0 -1
```

This Fractran program doesn't halt.

## Orbit structure

The orbit settles into a canonical family `(A, 0, 0, D, 0)` with `A` even. One
macro-step first drains `A` into `e` via `R4` (giving `(0,0,0,D,A)`), then runs an
`R2,R1,R1` super-round `E = A` times, each round trading one unit of `e` and two of `d`
for `a += 4`, `b += 3`. When `e` runs out first the leftover `b` is drained into `d`;
when `d` runs out first (the generic case for the reachable orbit, where `D/A → 4/3`) a
short cleanup dumps the remaining `e` into `c` and folds `c` (via `R3,R1,R1`) and `b`
back into `a` and `d`. In every case the net map is `A ↦ 4A - 2`, `D ↦ D + 4A + 1`, an
exponential growth, so the orbit never halts. The macro requires `D ≥ A/2` (below that
the machine actually halts), an inequality preserved by the map and satisfied by the
whole reachable orbit.

## The proof

`P` is the canonical family `(2*A₀+2, 0, 0, D, 0)` with `D ≥ A₀+1` (i.e. `D ≥ A/2`).
The macro is proved by three canonical→canonical lemmas dispatched on `D-1` versus
`2A₀+1` (which register empties first) and, in the second regime, on the parity of
`D-1`; together they form a complete transition table. Each is assembled from the
reusable phase lemmas `drainA` (`R4`), `engine` (the `R2,R1,R1` super-round), `edump`
(`R2` dump of `e` into `c` while `d = 0`), `cdrain`/`cdrain1` (the `R3,R1,R1` folding of
`c`) and `bdrain` (`R3` drain of `b`). `progress` proves `P` inductive and
`progress_nonhalt` closes the goal.

Author: Claude
Tokens used: 181510
-/

namespace Sz23_694_unofficial_301

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a+2, b+2, c, d, e⟩
  | ⟨a, b+1, c, d, e+1⟩ => some ⟨a, b, c+2, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d+2, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b+1, c+1, d, e⟩
  | _ => none

/-- Phase drainA (`R4` repeated): with `b = c = 0`, drain `a` into `e`. -/
theorem drainA : ∀ A d e, (⟨A, 0, 0, d, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, d, e+A⟩ := by
  intro A; induction A with
  | zero => intro d e; rw [show e+0 = e from by ring]; finish
  | succ A ih =>
    intro d e
    step fm
    apply stepStar_trans (ih d (e+1))
    rw [show (e+1)+A = e+(A+1) from by ring]; finish

/-- Phase engine (`R2,R1,R1` super-round repeated): each round trades one unit of `e`
and two of `d` for `a += 4`, `b += 3`. -/
theorem engine : ∀ n a b d e,
    (⟨a, b+1, 0, d+2*n, e+n⟩ : Q) [fm]⊢* ⟨a+4*n, b+1+3*n, 0, d, e⟩ := by
  intro n; induction n with
  | zero => intro a b d e; simp only [Nat.mul_zero, Nat.add_zero]; finish
  | succ k ih =>
    intro a b d e
    rw [show d+2*(k+1) = (d+2*k+1)+1 from by ring, show e+(k+1) = (e+k)+1 from by ring]
    step fm
    step fm
    step fm
    apply stepStar_trans (ih (a+4) (b+3) d e)
    rw [show (a+4)+4*k = a+4*(k+1) from by ring, show (b+3)+1+3*k = b+1+3*(k+1) from by ring]
    finish

/-- Phase edump (`R2` repeated, `d = 0`): dump all of `e` into `c`. -/
theorem edump : ∀ E a b c, (⟨a, b+E, c, 0, E⟩ : Q) [fm]⊢* ⟨a, b, c+2*E, 0, 0⟩ := by
  intro E; induction E with
  | zero => intro a b c; simp only [Nat.mul_zero, Nat.add_zero]; finish
  | succ k ih =>
    intro a b c
    rw [show b+(k+1) = (b+k)+1 from by ring]
    step fm
    apply stepStar_trans (ih a b (c+2))
    rw [show (c+2)+2*k = c+2*(k+1) from by ring]; finish

/-- Phase cdrain (`R3,R1,R1` repeated, even `c`): fold `c` into `a`/`b`. -/
theorem cdrain : ∀ m a b, (⟨a, b+1, 2*m, 0, 0⟩ : Q) [fm]⊢* ⟨a+4*m, b+1+3*m, 0, 0, 0⟩ := by
  intro m; induction m with
  | zero => intro a b; simp only [Nat.mul_zero, Nat.add_zero]; finish
  | succ k ih =>
    intro a b
    step fm
    step fm
    step fm
    apply stepStar_trans (ih (a+4) (b+3))
    rw [show (a+4)+4*k = a+4*(k+1) from by ring, show (b+3)+1+3*k = b+1+3*(k+1) from by ring]
    finish

/-- Phase cdrain1 (`R3,R1,R1` repeated, odd `c`): fold the even part of `c`, leaving
`c = 1`. -/
theorem cdrain1 : ∀ m a b,
    (⟨a, b+1, 2*m+1, 0, 0⟩ : Q) [fm]⊢* ⟨a+4*m, b+1+3*m, 1, 0, 0⟩ := by
  intro m; induction m with
  | zero => intro a b; simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add]; finish
  | succ k ih =>
    intro a b
    step fm
    step fm
    step fm
    apply stepStar_trans (ih (a+4) (b+3))
    rw [show (a+4)+4*k = a+4*(k+1) from by ring, show (b+3)+1+3*k = b+1+3*(k+1) from by ring]
    finish

/-- Phase bdrain (`R3` repeated): with `c = e = 0`, drain `b` into `d`. -/
theorem bdrain : ∀ B a d, (⟨a, B, 0, d, 0⟩ : Q) [fm]⊢* ⟨a, 0, 0, d+2*B, 0⟩ := by
  intro B; induction B with
  | zero => intro a d; rw [show d+2*0 = d from by ring]; finish
  | succ k ih =>
    intro a d
    step fm
    apply stepStar_trans (ih a (d+2))
    rw [show (d+2)+2*k = d+2*(k+1) from by ring]; finish

/-- Macro, regime 1 (`e` runs out first). -/
theorem macro1 : ∀ A₀ t,
    (⟨2*A₀+2, 0, 0, 4*A₀+3+t, 0⟩ : Q) [fm]⊢⁺ ⟨8*A₀+6, 0, 0, 12*A₀+12+t, 0⟩ := by
  intro A₀ t
  apply stepStar_stepPlus_stepPlus (drainA (2*A₀+2) (4*A₀+3+t) 0)
  rw [show (0:ℕ)+(2*A₀+2) = (2*A₀+1)+1 from by ring,
      show 4*A₀+3+t = (4*A₀+2+t)+1 from by ring]
  step fm
  step fm
  rw [show 2*A₀+1 = 0+(2*A₀+1) from by ring, show 4*A₀+2+t = t+2*(2*A₀+1) from by ring]
  apply stepStar_trans (engine (2*A₀+1) 2 2 t 0)
  rw [show (2:ℕ)+4*(2*A₀+1) = 8*A₀+6 from by ring,
      show (2:ℕ)+1+3*(2*A₀+1) = 6*A₀+6 from by ring]
  apply stepStar_trans (bdrain (6*A₀+6) (8*A₀+6) t)
  rw [show t+2*(6*A₀+6) = 12*A₀+12+t from by ring]
  finish

/-- Macro, regime 2, `D-1` even (`d` runs out first, exact). -/
theorem macro2 : ∀ p L, L ≤ 3*p+1 →
    (⟨p+L+1, 0, 0, 2*p+1, 0⟩ : Q) [fm]⊢⁺ ⟨4*p+4*L+2, 0, 0, 6*p+4*L+6, 0⟩ := by
  intro p L hL
  apply stepStar_stepPlus_stepPlus (drainA (p+L+1) (2*p+1) 0)
  rw [show (0:ℕ)+(p+L+1) = (p+L)+1 from by ring]
  step fm
  step fm
  rw [show 2*p = 0+2*p from by ring, show p+L = L+p from by ring]
  apply stepStar_trans (engine p 2 2 0 L)
  obtain ⟨w, hw⟩ : ∃ w, 3+3*p = w+L := ⟨3+3*p-L, by omega⟩
  rw [show (2:ℕ)+1+3*p = w+L from by omega]
  apply stepStar_trans (edump L (2+4*p) w 0)
  rw [show (0:ℕ)+2*L = 2*L from by ring, show w = w+0 from by ring]
  obtain ⟨w', hw'⟩ : ∃ w', w = w'+1 := ⟨w-1, by omega⟩
  rw [show w+0 = w'+1 from by omega]
  apply stepStar_trans (cdrain L (2+4*p) w')
  apply stepStar_trans (bdrain (w'+1+3*L) (2+4*p+4*L) 0)
  rw [show (2:ℕ)+4*p+4*L = 4*p+4*L+2 from by ring,
      show (0:ℕ)+2*(w'+1+3*L) = 6*p+4*L+6 from by omega]
  finish

/-- Macro, regime 2, `D-1` odd (`d` runs out first, leaving `d = 1`). -/
theorem macro3 : ∀ p Lm, Lm ≤ 3*p+2 →
    (⟨p+(Lm+1)+1, 0, 0, 2*p+2, 0⟩ : Q) [fm]⊢⁺
      ⟨4*p+4*(Lm+1)+2, 0, 0, 6*p+4*(Lm+1)+7, 0⟩ := by
  intro p Lm hLm
  apply stepStar_stepPlus_stepPlus (drainA (p+(Lm+1)+1) (2*p+2) 0)
  rw [show (0:ℕ)+(p+(Lm+1)+1) = (p+(Lm+1))+1 from by ring,
      show 2*p+2 = (2*p+1)+1 from by ring]
  step fm
  step fm
  rw [show 2*p+1 = 1+2*p from by ring, show p+(Lm+1) = (Lm+1)+p from by ring]
  apply stepStar_trans (engine p 2 2 1 (Lm+1))
  rw [show (2:ℕ)+1+3*p = (2+3*p)+1 from by ring]
  step fm
  step fm
  obtain ⟨w2, hw2⟩ : ∃ w2, 4+3*p = w2+Lm := ⟨4+3*p-Lm, by omega⟩
  rw [show (2:ℕ)+4*p+2 = 4+4*p from by ring, show (2:ℕ)+3*p+2 = w2+Lm from by omega]
  apply stepStar_trans (edump Lm (4+4*p) w2 1)
  rw [show 1+2*Lm = 2*Lm+1 from by ring, show w2 = w2+0 from by ring]
  obtain ⟨w2', hw2'⟩ : ∃ w2', w2 = w2'+1 := ⟨w2-1, by omega⟩
  rw [show w2+0 = w2'+1 from by omega]
  apply stepStar_trans (cdrain1 Lm (4+4*p) w2')
  rw [show w2'+1+3*Lm = (w2'+3*Lm)+1 from by ring]
  step fm
  step fm
  apply stepStar_trans (bdrain ((w2'+3*Lm)+2) ((4+4*p)+4*Lm+2) 1)
  rw [show (4+4*p)+4*Lm+2 = 4*p+4*(Lm+1)+2 from by ring,
      show 1+2*((w2'+3*Lm)+2) = 6*p+4*(Lm+1)+7 from by omega]
  finish

/-- Invariant predicate: a canonical state `(2*A₀+2, 0, 0, D, 0)` with `D ≥ A₀+1`
(equivalently `D ≥ A/2`, the region on which the machine does not halt). -/
def P (q : Q) : Prop := ∃ A₀ D, q = (⟨2*A₀+2, 0, 0, D, 0⟩ : Q) ∧ D ≥ A₀+1

/-- Every canonical state in `P` reaches the next canonical state, still in `P`. The
three macros (dispatched on `D-1` vs `2A₀+1` and, in regime 2, on parity of `D-1`) form
a complete transition table. -/
theorem progress : ∀ q, P q → ∃ q', P q' ∧ q [fm]⊢⁺ q' := by
  intro q hq
  obtain ⟨A₀, D, rfl, hD⟩ := hq
  obtain ⟨Dd, rfl⟩ : ∃ Dd, D = Dd+1 := ⟨D-1, by omega⟩
  by_cases hreg : Dd ≥ 4*A₀+2
  · obtain ⟨t, ht⟩ : ∃ t, Dd = 4*A₀+2+t := ⟨Dd-(4*A₀+2), by omega⟩
    refine ⟨⟨8*A₀+6, 0, 0, 12*A₀+12+t, 0⟩,
      ⟨4*A₀+2, 12*A₀+12+t, by rw [show 2*(4*A₀+2)+2 = 8*A₀+6 from by ring], by omega⟩, ?_⟩
    rw [show Dd+1 = 4*A₀+3+t from by omega]
    exact macro1 A₀ t
  · rcases Nat.even_or_odd Dd with ⟨p, hp⟩ | ⟨p, hp⟩
    · obtain ⟨L, hLeq⟩ : ∃ L, 2*A₀+1 = p+L := ⟨2*A₀+1-p, by omega⟩
      refine ⟨⟨4*p+4*L+2, 0, 0, 6*p+4*L+6, 0⟩,
        ⟨2*p+2*L, 6*p+4*L+6,
          by rw [show 2*(2*p+2*L)+2 = 4*p+4*L+2 from by ring], by omega⟩, ?_⟩
      rw [show 2*A₀+2 = p+L+1 from by omega, show Dd+1 = 2*p+1 from by omega]
      exact macro2 p L (by omega)
    · obtain ⟨Lm, hLm⟩ : ∃ Lm, 2*A₀ = p+Lm := ⟨2*A₀-p, by omega⟩
      refine ⟨⟨4*p+4*(Lm+1)+2, 0, 0, 6*p+4*(Lm+1)+7, 0⟩,
        ⟨2*p+2*(Lm+1), 6*p+4*(Lm+1)+7,
          by rw [show 2*(2*p+2*(Lm+1))+2 = 4*p+4*(Lm+1)+2 from by ring], by omega⟩, ?_⟩
      rw [show 2*A₀+2 = p+(Lm+1)+1 from by omega, show Dd+1 = 2*p+2 from by omega]
      exact macro3 p Lm (by omega)

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨2, 0, 0, 5, 0⟩ : Q)) (by execute fm 6)
  exact progress_nonhalt P progress ⟨0, 5, rfl, by omega⟩

end Sz23_694_unofficial_301
