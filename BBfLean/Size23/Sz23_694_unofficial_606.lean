import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #606: [9/10, 22/21, 2401/2, 5/11, 3/49]

Vector representation:
```
-1  2 -1  0  0
 1 -1  0 -1  1
-1  0  0  4  0
 0  0  1  0 -1
 0  1  0 -2  0
```

This Fractran program doesn't halt. The registers correspond to primes
`a=2, b=3, c=5, d=7, e=11`. From `c₀` the orbit reaches the canonical family
`(0,0,0,D,E)` (only `d` and `E` nonzero) with `E ≥ 1` and `E + 3 ≤ D`, and one
macro-step maps `(D,E) ↦ (D + 2E + 1, 2E + 1)`. The `E` register doubles
(`E ↦ 2E+1`), so the orbit grows without bound. Each round first drains `E` into
`c` by rule R4 `(0,0,c,D,E) ↦ (0,0,c+E,D,0)`, opens with one `R5` (banking `2`
from `d` into `b`), then runs `E` interleaved `R2,R1` pairs (each moving `-1` from
`c`, `-1` from `d`, `+1` to `b`, `+1` to `e`) until `c` is exhausted, landing on
`(0, E+1, 0, D-E-2, E)`. The final drain uses `R2` to empty `b` (each firing moves
`b→a`, `d→e`) and `R3` to refill `d` (each `a` adds `4`), draining `a` and `b`
completely and landing on `(0,0,0, D+2E+1, 2E+1)`. This is the exact register
relabel of proven machine #186 (`σ : c↦d, d↦e, e↦c`), except the top two fractions
are swapped, flipping the R1/R2 priority; the doubling macro is identical but the
internal phase interleaving is re-derived here. The gap `D - E` satisfies
`D' - E' = D`, so `E + 3 ≤ D` is preserved and the family is closed. Only the first
canonical state `(0,0,0,8,3)` needs a 12-step bootstrap.

Author: Claude (Opus 4.8)
Tokens used: 92630
-/

namespace Sz23_694_unofficial_606

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b, c+1, d, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b+1, c, d+1, e⟩ => some ⟨a+1, b, c, d, e+1⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+4, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c, d+2, e⟩ => some ⟨a, b+1, c, d, e⟩
  | _ => none

/-! ## Phase lemmas -/

/-- Drain register `e` into register `c` (rule R4). -/
theorem drainE : ∀ E c d, ((0,0,c,d,E):Q) [fm]⊢* (0,0,c+E,d,0) := by
  intro E; induction' E with E ih <;> intro c d
  · simp only [Nat.add_zero]; finish
  · step fm
    rw [show c+(E+1) = (c+1)+E from by ring]
    exact ih (c+1) d

/-- One `R2,R1` pair repeated `n` times: `-1` from `c`, `-1` from `d`, `+1` on `b`,
`+1` on `e` per pair. -/
theorem PAIR : ∀ n b c d e,
    ((0,b+1,c+n,d+n,e):Q) [fm]⊢* (0,b+1+n,c,d,e+n) := by
  intro n; induction' n with n ih <;> intro b c d e
  · simp only [Nat.add_zero]; finish
  · rw [show c+(n+1) = (c+n)+1 from by ring, show d+(n+1) = (d+n)+1 from by ring]
    step fm; step fm
    apply stepStar_trans (ih (b+1) c d (e+1))
    rw [show b+1+1+n = b+1+(n+1) from by ring, show e+1+n = e+(n+1) from by ring]
    finish

/-- `R3` drain: with `b = c = 0`, drain `a` into `d` (each `a` adds `4` to `d`). -/
theorem R3DRAIN : ∀ A D E, ((A,0,0,D,E):Q) [fm]⊢* (0,0,0,D+4*A,E) := by
  intro A; induction' A with A ih <;> intro D E
  · simp only [Nat.mul_zero, Nat.add_zero]; finish
  · step fm
    apply stepStar_trans (ih (D+4) E)
    rw [show (D+4)+4*A = D+4*(A+1) from by ring]
    finish

/-- General drain (`c = 0`): drain `a` and `b` into `d` and `e`, using `R3` to
refill `d` and `R2` to consume `b`. Proven by bound induction on `5*A+5*B+D`. -/
theorem DRAIN : ∀ N A B D E, 5*A+5*B+D ≤ N → (B = 0 ∨ 1 ≤ A + D) →
    ((A,B,0,D,E):Q) [fm]⊢* (0,0,0,D+4*A+3*B,E+B) := by
  intro N; induction' N with N ih
  · intro A B D E hN _
    obtain ⟨rfl, rfl, rfl⟩ : A = 0 ∧ B = 0 ∧ D = 0 := by omega
    simp only [Nat.mul_zero, Nat.add_zero]; finish
  · intro A B D E hN hH
    rcases B with _ | B''
    · simp only [Nat.mul_zero, Nat.add_zero]
      exact R3DRAIN A D E
    · rcases D with _ | D''
      · have hA : 1 ≤ A := by rcases hH with h | h <;> omega
        obtain ⟨A'', rfl⟩ : ∃ A'', A = A'' + 1 := ⟨A-1, by omega⟩
        step fm
        apply stepStar_trans (ih A'' (B''+1) 4 E (by omega) (by omega))
        rw [show (4:ℕ)+4*A''+3*(B''+1) = 0+4*(A''+1)+3*(B''+1) from by ring]
        finish
      · step fm
        apply stepStar_trans (ih (A+1) B'' D'' (E+1) (by omega) (by omega))
        rw [show D''+4*(A+1)+3*B'' = (D''+1)+4*A+3*(B''+1) from by ring,
            show (E+1)+B'' = E+(B''+1) from by ring]
        finish

/-! ## Canonical → canonical macro -/

/-- The canonical → canonical macro on `1 ≤ E`, `E + 3 ≤ D`. -/
theorem macroStep : ∀ D E, 1 ≤ E → E + 3 ≤ D →
    ((0,0,0,D,E):Q) [fm]⊢⁺ (0,0,0,D+2*E+1,2*E+1) := by
  intro D E hE hED
  obtain ⟨d0, rfl⟩ : ∃ d0, D = d0+E+2 := ⟨D-E-2, by omega⟩
  refine stepStar_stepPlus ?_ (by intro heq; simp only [Prod.mk.injEq] at heq; omega)
  have h1 : ((0,0,0,d0+E+2,E):Q) [fm]⊢* (0,0,E,d0+E+2,0) := by
    have h := drainE E 0 (d0+E+2); rwa [Nat.zero_add] at h
  have h2 : ((0,0,E,d0+E+2,0):Q) [fm]⊢* (0,1,E,d0+E,0) := by
    rw [show d0+E+2 = (d0+E)+2 from by ring]; step fm; finish
  have h3 : ((0,1,E,d0+E,0):Q) [fm]⊢* (0,1+E,0,d0,E) := by
    have h := PAIR E 0 0 d0 0; simpa using h
  have h4 : ((0,1+E,0,d0,E):Q) [fm]⊢* (0,0,0,d0+3*(1+E),E+(1+E)) := by
    have h := DRAIN (5*(1+E)+d0) 0 (1+E) d0 E (by omega) (Or.inr (by omega))
    simpa using h
  have hfin : ((0,0,0,d0+3*(1+E),E+(1+E)):Q)
      = (0,0,0,(d0+E+2)+2*E+1,2*E+1) := by
    simp only [Prod.mk.injEq, true_and]; omega
  rw [hfin] at h4
  exact stepStar_trans h1 (stepStar_trans h2 (stepStar_trans h3 h4))

/-! ## Main theorem -/

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (0,0,0,8,3)) (by execute fm 12)
  apply progress_nonhalt (fm := fm)
    (P := fun q ↦ ∃ D E, q = ((0,0,0,D,E):Q) ∧ 1 ≤ E ∧ E + 3 ≤ D)
  · intro q hq
    obtain ⟨D, E, hq, hE, hED⟩ := hq
    subst hq
    exact ⟨(0,0,0,D+2*E+1,2*E+1),
      ⟨D+2*E+1, 2*E+1, rfl, by omega, by omega⟩, macroStep D E hE hED⟩
  · exact ⟨8, 3, rfl, by omega, by omega⟩

end Sz23_694_unofficial_606
