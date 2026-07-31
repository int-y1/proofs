import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #617: [9/10, 4/21, 77/2, 5/7, 42/55]

Vector representation:
```
-1  2 -1  0  0
 2 -1  0 -1  0
-1  0  0  1  1
 0  0  1 -1  0
 1  1 -1  1 -1
```

This Fractran program doesn't halt.

The reachable orbit passes through canonical states `(A, 0, 0, 0, E)` where the
"size" register `A` is always **odd**. One macro cycle maps `(A, 0, 0, 0, E)` to
`(A', 0, 0, 0, E + h)` with `A' = A + 2 + 2⌊A/4⌋`; since `A` is odd, `A'` is again
odd, so `A` never reaches a multiple of `4` — the only residue that would allow a
halting configuration. Each cycle decomposes into: an `R3` chain draining `a` into
`d` (raising `e`), an `R4` chain moving `d` into `c`, a `⌊A/4⌋`-fold "big round"
(`R5 R1 R2 R1 R1`, taking `4` off `c` and adding `6` to `b` per round), a
residue-specific closing round (`R5 R2` when `A ≡ 1 (mod 4)`, `R5 R1 R2 R1` when
`A ≡ 3 (mod 4)`), and an `R3/R2` drain of `b` back into `a`. Both mod-4 branches
strictly increase `A`, so the size register grows without bound and the machine
never halts. (This machine is the register-relabel of #339 with `c ↔ d` and the
`R1/R2` fraction priority swapped, so the macro table is identical but the internal
phase lemmas are re-derived.)

Author: Claude (Opus 4.8)
Tokens used: 81368
-/

namespace Sz23_694_unofficial_617

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b, c+1, d, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b+1, c, d+1, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+1, e+1⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c+1, d, e+1⟩ => some ⟨a+1, b+1, c, d+1, e⟩
  | _ => none

/-- Phase 1: `R3` chain draining `a` into `d` (each unit also bumps `e`). -/
theorem p1 : ∀ n c e, (⟨n, 0, 0, c, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, c+n, e+n⟩ := by
  intro n
  induction' n with n ih <;> intro c e
  · simp only [Nat.add_zero]; finish
  · step fm
    have t := ih (c+1) (e+1)
    rw [show c+1+n = c+(n+1) from by ring, show e+1+n = e+(n+1) from by ring] at t
    exact t

/-- Phase 2: `R4` chain moving `d` into `c`. -/
theorem p2 : ∀ n d e, (⟨0, 0, d, n, e⟩ : Q) [fm]⊢* ⟨0, 0, d+n, 0, e⟩ := by
  intro n
  induction' n with n ih <;> intro d e
  · simp only [Nat.add_zero]; finish
  · step fm
    have t := ih (d+1) e
    rw [show d+1+n = d+(n+1) from by ring] at t
    exact t

/-- One "big round": `R5 R1 R2 R1 R1`, taking `4` off `c` and adding `6` to `b`. -/
theorem bigRound : ∀ B C E, (⟨0, B, C+4, 0, E+1⟩ : Q) [fm]⊢* ⟨0, B+6, C, 0, E⟩ := by
  intro B C E
  have s1 : (⟨0, B, C+4, 0, E+1⟩ : Q) [fm]⊢ ⟨1, B+1, C+3, 1, E⟩ := by
    rcases B with _ | B <;> rfl
  apply stepStar_trans (step_stepStar s1)
  step fm; step fm; step fm; step fm; finish

/-- Repeated big rounds. -/
theorem bigChain : ∀ k B C E, (⟨0, B, C+4*k, 0, E+k⟩ : Q) [fm]⊢* ⟨0, B+6*k, C, 0, E⟩ := by
  intro k
  induction' k with k ih <;> intro B C E
  · simp only [Nat.mul_zero, Nat.add_zero]; finish
  · rw [show C+4*(k+1) = (C+4*k)+4 from by ring, show E+(k+1) = (E+k)+1 from by ring]
    apply stepStar_trans (bigRound B (C+4*k) (E+k))
    have t := ih (B+6) C E
    rw [show B+6+6*k = B+6*(k+1) from by ring] at t
    exact t

/-- Closing round for `A ≡ 1 (mod 4)`: `R5 R2`, from `c = 1`. -/
theorem close1 : ∀ B E, (⟨0, B, 1, 0, E+1⟩ : Q) [fm]⊢* ⟨3, B, 0, 0, E⟩ := by
  intro B E
  have s1 : (⟨0, B, 1, 0, E+1⟩ : Q) [fm]⊢ ⟨1, B+1, 0, 1, E⟩ := by
    rcases B with _ | B <;> rfl
  apply stepStar_trans (step_stepStar s1)
  step fm; finish

/-- Closing round for `A ≡ 3 (mod 4)`: `R5 R1 R2 R1`, from `c = 3`. -/
theorem close3 : ∀ B E, (⟨0, B, 3, 0, E+1⟩ : Q) [fm]⊢* ⟨1, B+4, 0, 0, E⟩ := by
  intro B E
  have s1 : (⟨0, B, 3, 0, E+1⟩ : Q) [fm]⊢ ⟨1, B+1, 2, 1, E⟩ := by
    rcases B with _ | B <;> rfl
  apply stepStar_trans (step_stepStar s1)
  step fm; step fm; step fm; finish

/-- Final drain: `R3/R2` pairs move all of `b` back onto `a`. -/
theorem bdrain : ∀ n a e, (⟨a+1, n, 0, 0, e⟩ : Q) [fm]⊢* ⟨a+1+n, 0, 0, 0, e+n⟩ := by
  intro n
  induction' n with n ih <;> intro a e
  · simp only [Nat.add_zero]; finish
  · step fm; step fm
    have t := ih (a+1) (e+1)
    rw [show a+1+1+n = a+1+(n+1) from by ring, show e+1+n = e+(n+1) from by ring] at t
    exact t

/-- Macro for `A = 4k+1`: `(4k+1,0,0,0,E) ⊢⁺ (6k+3,0,0,0,E+9k)`. -/
theorem macro1 : ∀ k E, (⟨4*k+1, 0, 0, 0, E⟩ : Q) [fm]⊢⁺ ⟨6*k+3, 0, 0, 0, E+9*k⟩ := by
  intro k E
  have h1 : (⟨4*k+1, 0, 0, 0, E⟩ : Q) [fm]⊢* ⟨0, 0, 0, 4*k+1, E+(4*k+1)⟩ := by
    have t := p1 (4*k+1) 0 E
    rw [show (0:ℕ)+(4*k+1) = 4*k+1 from by ring] at t
    exact t
  have h2 : (⟨0, 0, 0, 4*k+1, E+(4*k+1)⟩ : Q) [fm]⊢* ⟨0, 0, 4*k+1, 0, E+(4*k+1)⟩ := by
    have t := p2 (4*k+1) 0 (E+(4*k+1))
    rw [show (0:ℕ)+(4*k+1) = 4*k+1 from by ring] at t
    exact t
  have h3 : (⟨0, 0, 4*k+1, 0, E+(4*k+1)⟩ : Q) [fm]⊢* ⟨0, 6*k, 1, 0, E+3*k+1⟩ := by
    have t := bigChain k 0 1 (E+3*k+1)
    rw [show 1+4*k = 4*k+1 from by ring, show (E+3*k+1)+k = E+(4*k+1) from by ring,
        show (0:ℕ)+6*k = 6*k from by ring] at t
    exact t
  have h4 : (⟨0, 6*k, 1, 0, E+3*k+1⟩ : Q) [fm]⊢* ⟨3, 6*k, 0, 0, E+3*k⟩ := by
    have t := close1 (6*k) (E+3*k)
    rw [show E+3*k+1 = (E+3*k)+1 from by ring] at t
    exact t
  have h5 : (⟨3, 6*k, 0, 0, E+3*k⟩ : Q) [fm]⊢* ⟨6*k+3, 0, 0, 0, E+9*k⟩ := by
    have t := bdrain (6*k) 2 (E+3*k)
    rw [show 2+1+6*k = 6*k+3 from by ring, show (E+3*k)+6*k = E+9*k from by ring] at t
    exact t
  have hstar := stepStar_trans h1 (stepStar_trans h2 (stepStar_trans h3 (stepStar_trans h4 h5)))
  exact stepStar_stepPlus hstar (by intro heq; simp only [Prod.mk.injEq] at heq; omega)

/-- Macro for `A = 4k+3`: `(4k+3,0,0,0,E) ⊢⁺ (6k+5,0,0,0,E+9k+6)`. -/
theorem macro2 : ∀ k E, (⟨4*k+3, 0, 0, 0, E⟩ : Q) [fm]⊢⁺ ⟨6*k+5, 0, 0, 0, E+9*k+6⟩ := by
  intro k E
  have h1 : (⟨4*k+3, 0, 0, 0, E⟩ : Q) [fm]⊢* ⟨0, 0, 0, 4*k+3, E+(4*k+3)⟩ := by
    have t := p1 (4*k+3) 0 E
    rw [show (0:ℕ)+(4*k+3) = 4*k+3 from by ring] at t
    exact t
  have h2 : (⟨0, 0, 0, 4*k+3, E+(4*k+3)⟩ : Q) [fm]⊢* ⟨0, 0, 4*k+3, 0, E+(4*k+3)⟩ := by
    have t := p2 (4*k+3) 0 (E+(4*k+3))
    rw [show (0:ℕ)+(4*k+3) = 4*k+3 from by ring] at t
    exact t
  have h3 : (⟨0, 0, 4*k+3, 0, E+(4*k+3)⟩ : Q) [fm]⊢* ⟨0, 6*k, 3, 0, E+3*k+3⟩ := by
    have t := bigChain k 0 3 (E+3*k+3)
    rw [show 3+4*k = 4*k+3 from by ring, show (E+3*k+3)+k = E+(4*k+3) from by ring,
        show (0:ℕ)+6*k = 6*k from by ring] at t
    exact t
  have h4 : (⟨0, 6*k, 3, 0, E+3*k+3⟩ : Q) [fm]⊢* ⟨1, 6*k+4, 0, 0, E+3*k+2⟩ := by
    have t := close3 (6*k) (E+3*k+2)
    rw [show E+3*k+2+1 = E+3*k+3 from by ring] at t
    exact t
  have h5 : (⟨1, 6*k+4, 0, 0, E+3*k+2⟩ : Q) [fm]⊢* ⟨6*k+5, 0, 0, 0, E+9*k+6⟩ := by
    have t := bdrain (6*k+4) 0 (E+3*k+2)
    rw [show 0+1+(6*k+4) = 6*k+5 from by ring, show (E+3*k+2)+(6*k+4) = E+9*k+6 from by ring] at t
    exact t
  have hstar := stepStar_trans h1 (stepStar_trans h2 (stepStar_trans h3 (stepStar_trans h4 h5)))
  exact stepStar_stepPlus hstar (by intro heq; simp only [Prod.mk.injEq] at heq; omega)

theorem nonhalt : ¬halts fm c₀ := by
  apply progress_nonhalt (fun q ↦ ∃ m E, q = ⟨2*m+1, 0, 0, 0, E⟩)
  · rintro q ⟨m, E, rfl⟩
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · refine ⟨⟨6*k+3, 0, 0, 0, E+9*k⟩,
        ⟨3*k+1, E+9*k, by rw [show (6*k+3 : ℕ) = 2*(3*k+1)+1 from by ring]⟩, ?_⟩
      rw [show 2*(k+k)+1 = 4*k+1 from by ring]
      exact macro1 k E
    · refine ⟨⟨6*k+5, 0, 0, 0, E+9*k+6⟩,
        ⟨3*k+2, E+9*k+6, by rw [show (6*k+5 : ℕ) = 2*(3*k+2)+1 from by ring]⟩, ?_⟩
      rw [show 2*(2*k+1)+1 = 4*k+3 from by ring]
      exact macro2 k E
  · exact ⟨0, 0, rfl⟩
