import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #137: [11/105, 3/22, 20/3, 7/2, 726/7]

Vector representation:
```
 0 -1 -1 -1  1
-1  1  0  0 -1
 2 -1  1  0  0
-1  0  0  1  0
 1  1  0 -1  2
```

This Fractran program doesn't halt.

The orbit settles into a clean deterministic canonical family of states of the
form `(0, 0, c, d, 0)`, where `d` is always odd and never a multiple of `3`.
Indexing these states, `d` grows linearly and `c` grows quadratically, with the
per-period behaviour alternating according to the parity of the index (equivalently
`d mod 3`). Each period decomposes into five phases: a descending drain of `d`
(`R5,R1,R2,R1` blocks) that pumps register `e`, a `d mod 3`-dependent tail, a
growth phase (`R3,R2,R2` blocks) accumulating `b` and `c` while draining `e`, a
`b`-drain (`R3` chain) feeding `a` and `c`, and finally an `a`-drain (`R4` chain)
refilling `d`. We prove two canonical→canonical macros, one per parity class,
covering every reachable state, giving a complete non-halting proof.

Author: Claude (Opus 4.8)
Tokens used: 153349
-/

namespace Sz23_694_unofficial_137

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d+1, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a+1, b, c, d, e+1⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+2, b, c+1, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a+1, b+1, c, d, e+2⟩
  | _ => none

/-! ## Single-block phase lemmas -/

theorem blockL1 (c d e : ℕ) : (⟨0, 0, c+2, d+3, e⟩ : Q) [fm]⊢* ⟨0, 0, c, d, e+3⟩ := by
  step fm; step fm; step fm; step fm; finish

theorem blockL2 (b c e : ℕ) : (⟨0, b+1, c, 0, e+2⟩ : Q) [fm]⊢* ⟨0, b+2, c+1, 0, e⟩ := by
  step fm; step fm; step fm; finish

theorem blockL3 (a b c : ℕ) : (⟨a, b+1, c, 0, 0⟩ : Q) [fm]⊢* ⟨a+2, b, c+1, 0, 0⟩ := by
  step fm; finish

theorem blockL4 (a c d : ℕ) : (⟨a+1, 0, c, d, 0⟩ : Q) [fm]⊢* ⟨a, 0, c, d+1, 0⟩ := by
  step fm; finish

theorem tail_r2 (c e : ℕ) : (⟨0, 0, c+1, 2, e⟩ : Q) [fm]⊢* ⟨0, 1, c, 0, e+2⟩ := by
  step fm; step fm; step fm; finish

theorem tail_r1 (c e : ℕ) : (⟨0, 0, c, 1, e⟩ : Q) [fm]⊢* ⟨0, 2, c, 0, e+1⟩ := by
  step fm; step fm; finish

theorem p2tail (b c : ℕ) : (⟨0, b+1, c, 0, 1⟩ : Q) [fm]⊢* ⟨1, b+1, c+1, 0, 0⟩ := by
  step fm; step fm; finish

/-! ## Iterated phase lemmas -/

theorem L1 : ∀ k c e r, (⟨0, 0, c+2*k, r+3*k, e⟩ : Q) [fm]⊢* ⟨0, 0, c, r, e+3*k⟩ := by
  intro k; induction' k with k ih <;> intro c e r
  · simp only [Nat.mul_zero, Nat.add_zero]; finish
  · rw [show c+2*(k+1) = (c+2*k)+2 from by ring, show r+3*(k+1) = (r+3*k)+3 from by ring,
        show e+3*(k+1) = (e+3)+3*k from by ring]
    exact stepStar_trans (blockL1 (c+2*k) (r+3*k) e) (ih c (e+3) r)

theorem L2 : ∀ j B c E, (⟨0, B+1, c, 0, E+2*j⟩ : Q) [fm]⊢* ⟨0, B+1+j, c+j, 0, E⟩ := by
  intro j; induction' j with j ih <;> intro B c E
  · simp only [Nat.mul_zero, Nat.add_zero]; finish
  · rw [show E+2*(j+1) = (E+2*j)+2 from by ring, show B+1+(j+1) = (B+1)+1+j from by ring,
        show c+(j+1) = (c+1)+j from by ring]
    exact stepStar_trans (blockL2 B c (E+2*j)) (ih (B+1) (c+1) E)

theorem L3 : ∀ B a c, (⟨a, B, c, 0, 0⟩ : Q) [fm]⊢* ⟨a+2*B, 0, c+B, 0, 0⟩ := by
  intro B; induction' B with B ih <;> intro a c
  · simp only [Nat.mul_zero, Nat.add_zero]; finish
  · rw [show a+2*(B+1) = (a+2)+2*B from by ring, show c+(B+1) = (c+1)+B from by ring]
    exact stepStar_trans (blockL3 a B c) (ih (a+2) (c+1))

theorem L4 : ∀ A c d, (⟨A, 0, c, d, 0⟩ : Q) [fm]⊢* ⟨0, 0, c, A+d, 0⟩ := by
  intro A; induction' A with A ih <;> intro c d
  · simp only [Nat.zero_add]; finish
  · rw [show A+1+d = A+(d+1) from by ring]
    exact stepStar_trans (blockL4 A c d) (ih c (d+1))

/-! ## Canonical → canonical macros -/

theorem macroEven (m : ℕ) :
    (⟨0, 0, 2*m^2+6*m+3, 6*m+5, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 2*m^2+8*m+6, 6*m+7, 0⟩ := by
  refine stepStar_stepPlus ?_ (by intro h; simp only [Prod.mk.injEq] at h; omega)
  have h1 : (⟨0, 0, 2*m^2+6*m+3, 6*m+5, 0⟩ : Q) [fm]⊢* ⟨0, 0, 2*m^2+2*m+1, 2, 6*m+3⟩ := by
    rw [show (2*m^2+6*m+3 : ℕ) = (2*m^2+2*m+1)+2*(2*m+1) from by ring,
        show (6*m+5 : ℕ) = 2+3*(2*m+1) from by ring,
        show (6*m+3 : ℕ) = 0+3*(2*m+1) from by ring]
    exact L1 (2*m+1) (2*m^2+2*m+1) 0 2
  have h2 : (⟨0, 0, 2*m^2+2*m+1, 2, 6*m+3⟩ : Q) [fm]⊢* ⟨0, 1, 2*m^2+2*m, 0, 6*m+5⟩ := by
    rw [show (6*m+5 : ℕ) = (6*m+3)+2 from by ring]
    exact tail_r2 (2*m^2+2*m) (6*m+3)
  have h3 : (⟨0, 1, 2*m^2+2*m, 0, 6*m+5⟩ : Q) [fm]⊢* ⟨0, 3*m+3, 2*m^2+5*m+2, 0, 1⟩ := by
    rw [show (6*m+5 : ℕ) = 1+2*(3*m+2) from by ring, show (3*m+3 : ℕ) = 0+1+(3*m+2) from by ring,
        show (2*m^2+5*m+2 : ℕ) = (2*m^2+2*m)+(3*m+2) from by ring]
    exact L2 (3*m+2) 0 (2*m^2+2*m) 1
  have h4 : (⟨0, 3*m+3, 2*m^2+5*m+2, 0, 1⟩ : Q) [fm]⊢* ⟨1, 3*m+3, 2*m^2+5*m+3, 0, 0⟩ :=
    p2tail (3*m+2) (2*m^2+5*m+2)
  have h5 : (⟨1, 3*m+3, 2*m^2+5*m+3, 0, 0⟩ : Q) [fm]⊢* ⟨6*m+7, 0, 2*m^2+8*m+6, 0, 0⟩ := by
    rw [show (6*m+7 : ℕ) = 1+2*(3*m+3) from by ring,
        show (2*m^2+8*m+6 : ℕ) = (2*m^2+5*m+3)+(3*m+3) from by ring]
    exact L3 (3*m+3) 1 (2*m^2+5*m+3)
  have h6 : (⟨6*m+7, 0, 2*m^2+8*m+6, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, 2*m^2+8*m+6, 6*m+7, 0⟩ :=
    L4 (6*m+7) (2*m^2+8*m+6) 0
  exact stepStar_trans h1 (stepStar_trans h2 (stepStar_trans h3
    (stepStar_trans h4 (stepStar_trans h5 h6))))

theorem macroOdd (m : ℕ) :
    (⟨0, 0, 2*m^2+8*m+6, 6*m+7, 0⟩ : Q) [fm]⊢⁺
      ⟨0, 0, 2*(m+1)^2+6*(m+1)+3, 6*(m+1)+5, 0⟩ := by
  refine stepStar_stepPlus ?_ (by intro h; simp only [Prod.mk.injEq] at h; omega)
  have h1 : (⟨0, 0, 2*m^2+8*m+6, 6*m+7, 0⟩ : Q) [fm]⊢* ⟨0, 0, 2*m^2+4*m+2, 1, 6*m+6⟩ := by
    rw [show (2*m^2+8*m+6 : ℕ) = (2*m^2+4*m+2)+2*(2*m+2) from by ring,
        show (6*m+7 : ℕ) = 1+3*(2*m+2) from by ring,
        show (6*m+6 : ℕ) = 0+3*(2*m+2) from by ring]
    exact L1 (2*m+2) (2*m^2+4*m+2) 0 1
  have h2 : (⟨0, 0, 2*m^2+4*m+2, 1, 6*m+6⟩ : Q) [fm]⊢* ⟨0, 2, 2*m^2+4*m+2, 0, 6*m+7⟩ := by
    rw [show (6*m+7 : ℕ) = (6*m+6)+1 from by ring]
    exact tail_r1 (2*m^2+4*m+2) (6*m+6)
  have h3 : (⟨0, 2, 2*m^2+4*m+2, 0, 6*m+7⟩ : Q) [fm]⊢* ⟨0, 3*m+5, 2*m^2+7*m+5, 0, 1⟩ := by
    rw [show (6*m+7 : ℕ) = 1+2*(3*m+3) from by ring, show (3*m+5 : ℕ) = 1+1+(3*m+3) from by ring,
        show (2*m^2+7*m+5 : ℕ) = (2*m^2+4*m+2)+(3*m+3) from by ring]
    exact L2 (3*m+3) 1 (2*m^2+4*m+2) 1
  have h4 : (⟨0, 3*m+5, 2*m^2+7*m+5, 0, 1⟩ : Q) [fm]⊢* ⟨1, 3*m+5, 2*m^2+7*m+6, 0, 0⟩ :=
    p2tail (3*m+4) (2*m^2+7*m+5)
  have h5 : (⟨1, 3*m+5, 2*m^2+7*m+6, 0, 0⟩ : Q) [fm]⊢* ⟨6*m+11, 0, 2*m^2+10*m+11, 0, 0⟩ := by
    rw [show (6*m+11 : ℕ) = 1+2*(3*m+5) from by ring,
        show (2*m^2+10*m+11 : ℕ) = (2*m^2+7*m+6)+(3*m+5) from by ring]
    exact L3 (3*m+5) 1 (2*m^2+7*m+6)
  have h6 : (⟨6*m+11, 0, 2*m^2+10*m+11, 0, 0⟩ : Q) [fm]⊢*
      ⟨0, 0, 2*(m+1)^2+6*(m+1)+3, 6*(m+1)+5, 0⟩ := by
    rw [show (2*(m+1)^2+6*(m+1)+3 : ℕ) = 2*m^2+10*m+11 from by ring,
        show (6*(m+1)+5 : ℕ) = 6*m+11 from by ring]
    exact L4 (6*m+11) (2*m^2+10*m+11) 0
  exact stepStar_trans h1 (stepStar_trans h2 (stepStar_trans h3
    (stepStar_trans h4 (stepStar_trans h5 h6))))

/-! ## Non-halting -/

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨0, 0, 3, 5, 0⟩) (by execute fm 12)
  apply progress_nonhalt (fm := fm)
    (P := fun q ↦ ∃ n, q = (⟨0, 0, 2*n^2+6*n+3, 6*n+5, 0⟩ : Q) ∨
      q = ⟨0, 0, 2*n^2+8*n+6, 6*n+7, 0⟩)
  · rintro q ⟨n, rfl | rfl⟩
    · exact ⟨_, ⟨n, Or.inr rfl⟩, macroEven n⟩
    · exact ⟨_, ⟨n+1, Or.inl rfl⟩, macroOdd n⟩
  · exact ⟨0, Or.inl (by norm_num)⟩

end Sz23_694_unofficial_137
