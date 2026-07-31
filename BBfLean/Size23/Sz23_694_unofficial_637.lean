import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #637: [9/10, 77/2, 4/21, 5/7, 42/55]

Vector representation:
```
-1  2 -1  0  0
-1  0  0  1  1
 2 -1  0 -1  0
 0  0  1 -1  0
 1  1 -1  1 -1
```

This Fractran program doesn't halt.

The reachable orbit passes through canonical states `(0, 0, 0, d, e)` where the
"size" register `d` is always **odd** and `e ≥ ⌊d/4⌋ + 1`. One macro cycle maps
`(0,0,0,d,e)` to `(0,0,0,d',e')` with `d' = (3d+3)/2` when `d ≡ 1 (mod 4)` and
`d' = (3d+1)/2` when `d ≡ 3 (mod 4)`; in both branches `d'` is again odd, so `d`
never becomes even and the machine cannot reach the only kind of state (`e = 0`,
which drains to a dead configuration). Each cycle decomposes into: an `R4` chain
moving `d` into `c`, a `⌊d/4⌋`-fold "big round" (`R5 R1 R3 R1 R1`, taking `4` off
`c` and adding `6` to `b` per round while lowering `e` by `1`), a residue-specific
closing round (`R5 R2` when `d ≡ 1`, `R5 R1 R3 R1 R2` when `d ≡ 3`), and an
`R3 R2 R2` drain of `b` back into `d` (raising `e` by `2` per unit). Both mod-4
branches strictly increase `d` while keeping it odd and keep `e` above the
threshold, so the size register grows without bound and the machine never halts.
(This machine is #617/#339 with the `4/21` and `77/2` fractions swapped, i.e. an
`R2/R3` priority flip; the mod-4 macro table is identical to #617 but the internal
phase lemmas are re-derived because the priority swap changes the step sequence.)

Author: Claude (Opus 4.8)
Tokens used: 105807
-/

namespace Sz23_694_unofficial_637

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b, c+1, d, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+1, e+1⟩
  | ⟨a, b+1, c, d+1, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c+1, d, e+1⟩ => some ⟨a+1, b+1, c, d+1, e⟩
  | _ => none

/-- Phase A: `R4` chain moving `d` into `c`. -/
theorem pA : ∀ n c e, (⟨0, 0, c, n, e⟩ : Q) [fm]⊢* ⟨0, 0, c+n, 0, e⟩ := by
  intro n
  induction' n with n ih <;> intro c e
  · simp only [Nat.add_zero]; finish
  · step fm
    have t := ih (c+1) e
    rw [show c+1+n = c+(n+1) from by ring] at t
    exact t

/-- One "big round": `R5 R1 R3 R1 R1`, taking `4` off `c` and adding `6` to `b`. -/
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

/-- Closing round for `d ≡ 1 (mod 4)`: `R5 R2`, from `c = 1`. -/
theorem close1 : ∀ B E, (⟨0, B, 1, 0, E+1⟩ : Q) [fm]⊢* ⟨0, B+1, 0, 2, E+1⟩ := by
  intro B E
  have s1 : (⟨0, B, 1, 0, E+1⟩ : Q) [fm]⊢ ⟨1, B+1, 0, 1, E⟩ := by
    rcases B with _ | B <;> rfl
  apply stepStar_trans (step_stepStar s1)
  step fm; finish

/-- Closing round for `d ≡ 3 (mod 4)`: `R5 R1 R3 R1 R2`, from `c = 3`. -/
theorem close3 : ∀ B E, (⟨0, B, 3, 0, E+1⟩ : Q) [fm]⊢* ⟨0, B+4, 0, 1, E+1⟩ := by
  intro B E
  have s1 : (⟨0, B, 3, 0, E+1⟩ : Q) [fm]⊢ ⟨1, B+1, 2, 1, E⟩ := by
    rcases B with _ | B <;> rfl
  apply stepStar_trans (step_stepStar s1)
  step fm; step fm; step fm; step fm; finish

/-- Final drain: `R3 R2 R2` units move all of `b` back onto `d` (raising `e`). -/
theorem drain : ∀ B D E, (⟨0, B, 0, D+1, E⟩ : Q) [fm]⊢* ⟨0, 0, 0, D+1+B, E+2*B⟩ := by
  intro B
  induction' B with B ih <;> intro D E
  · simp only [Nat.mul_zero, Nat.add_zero]; finish
  · step fm; step fm; step fm
    have t := ih (D+1) (E+2)
    rw [show D+1+1+B = D+1+(B+1) from by ring, show E+2+2*B = E+2*(B+1) from by ring] at t
    exact t

/-- Macro for `d = 4k+1`: `(0,0,0,4k+1,k+1+g) ⊢⁺ (0,0,0,6k+3,12k+g+3)`. -/
theorem macro1 : ∀ k g,
    (⟨0, 0, 0, 4*k+1, k+1+g⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 6*k+3, 12*k+g+3⟩ := by
  intro k g
  have h1 : (⟨0, 0, 0, 4*k+1, k+1+g⟩ : Q) [fm]⊢* ⟨0, 0, 4*k+1, 0, k+1+g⟩ := by
    have t := pA (4*k+1) 0 (k+1+g)
    rw [show (0:ℕ)+(4*k+1) = 4*k+1 from by ring] at t
    exact t
  have h2 : (⟨0, 0, 4*k+1, 0, k+1+g⟩ : Q) [fm]⊢* ⟨0, 6*k, 1, 0, g+1⟩ := by
    have t := bigChain k 0 1 (g+1)
    rw [show 1+4*k = 4*k+1 from by ring, show (g+1)+k = k+1+g from by ring,
        show (0:ℕ)+6*k = 6*k from by ring] at t
    exact t
  have h3 : (⟨0, 6*k, 1, 0, g+1⟩ : Q) [fm]⊢* ⟨0, 6*k+1, 0, 2, g+1⟩ := close1 (6*k) g
  have h4 : (⟨0, 6*k+1, 0, 2, g+1⟩ : Q) [fm]⊢* ⟨0, 0, 0, 6*k+3, 12*k+g+3⟩ := by
    have t := drain (6*k+1) 1 (g+1)
    rw [show 1+1+(6*k+1) = 6*k+3 from by ring,
        show (g+1)+2*(6*k+1) = 12*k+g+3 from by ring] at t
    exact t
  have hstar := stepStar_trans h1 (stepStar_trans h2 (stepStar_trans h3 h4))
  exact stepStar_stepPlus hstar (by intro heq; simp only [Prod.mk.injEq] at heq; omega)

/-- Macro for `d = 4k+3`: `(0,0,0,4k+3,k+1+g) ⊢⁺ (0,0,0,6k+5,12k+g+9)`. -/
theorem macro2 : ∀ k g,
    (⟨0, 0, 0, 4*k+3, k+1+g⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 6*k+5, 12*k+g+9⟩ := by
  intro k g
  have h1 : (⟨0, 0, 0, 4*k+3, k+1+g⟩ : Q) [fm]⊢* ⟨0, 0, 4*k+3, 0, k+1+g⟩ := by
    have t := pA (4*k+3) 0 (k+1+g)
    rw [show (0:ℕ)+(4*k+3) = 4*k+3 from by ring] at t
    exact t
  have h2 : (⟨0, 0, 4*k+3, 0, k+1+g⟩ : Q) [fm]⊢* ⟨0, 6*k, 3, 0, g+1⟩ := by
    have t := bigChain k 0 3 (g+1)
    rw [show 3+4*k = 4*k+3 from by ring, show (g+1)+k = k+1+g from by ring,
        show (0:ℕ)+6*k = 6*k from by ring] at t
    exact t
  have h3 : (⟨0, 6*k, 3, 0, g+1⟩ : Q) [fm]⊢* ⟨0, 6*k+4, 0, 1, g+1⟩ := close3 (6*k) g
  have h4 : (⟨0, 6*k+4, 0, 1, g+1⟩ : Q) [fm]⊢* ⟨0, 0, 0, 6*k+5, 12*k+g+9⟩ := by
    have t := drain (6*k+4) 0 (g+1)
    rw [show 0+1+(6*k+4) = 6*k+5 from by ring,
        show (g+1)+2*(6*k+4) = 12*k+g+9 from by ring] at t
    exact t
  have hstar := stepStar_trans h1 (stepStar_trans h2 (stepStar_trans h3 h4))
  exact stepStar_stepPlus hstar (by intro heq; simp only [Prod.mk.injEq] at heq; omega)

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨0, 0, 0, 1, 1⟩) (by execute fm 1)
  apply progress_nonhalt
    (fun q ↦ ∃ k g, q = (⟨0, 0, 0, 4*k+1, k+1+g⟩ : Q) ∨ q = (⟨0, 0, 0, 4*k+3, k+1+g⟩ : Q))
  · rintro q ⟨k, g, (rfl | rfl)⟩
    · rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · refine ⟨⟨0, 0, 0, 6*(j+j)+3, 12*(j+j)+g+3⟩,
          ⟨3*j, 21*j+g+2, Or.inr (by
            rw [show 6*(j+j)+3 = 4*(3*j)+3 from by ring,
                show 12*(j+j)+g+3 = 3*j+1+(21*j+g+2) from by ring])⟩, ?_⟩
        exact macro1 (j+j) g
      · refine ⟨⟨0, 0, 0, 6*(2*j+1)+3, 12*(2*j+1)+g+3⟩,
          ⟨3*j+2, 21*j+12+g, Or.inl (by
            rw [show 6*(2*j+1)+3 = 4*(3*j+2)+1 from by ring,
                show 12*(2*j+1)+g+3 = 3*j+2+1+(21*j+12+g) from by ring])⟩, ?_⟩
        exact macro1 (2*j+1) g
    · rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · refine ⟨⟨0, 0, 0, 6*(j+j)+5, 12*(j+j)+g+9⟩,
          ⟨3*j+1, 21*j+g+7, Or.inl (by
            rw [show 6*(j+j)+5 = 4*(3*j+1)+1 from by ring,
                show 12*(j+j)+g+9 = 3*j+1+1+(21*j+g+7) from by ring])⟩, ?_⟩
        exact macro2 (j+j) g
      · refine ⟨⟨0, 0, 0, 6*(2*j+1)+5, 12*(2*j+1)+g+9⟩,
          ⟨3*j+2, 21*j+18+g, Or.inr (by
            rw [show 6*(2*j+1)+5 = 4*(3*j+2)+3 from by ring,
                show 12*(2*j+1)+g+9 = 3*j+2+1+(21*j+18+g) from by ring])⟩, ?_⟩
        exact macro2 (2*j+1) g
  · exact ⟨0, 0, Or.inl rfl⟩

end Sz23_694_unofficial_637
