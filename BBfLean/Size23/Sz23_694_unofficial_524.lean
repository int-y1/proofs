import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #524: [7/30, 3/77, 605/3, 2/11, 1617/2]

Vector representation:
```
-1 -1 -1  1  0
 0  1  0 -1 -1
 0 -1  1  0  2
 1  0  0  0 -1
-1  1  0  2  1
```

This Fractran program doesn't halt.

The orbit settles into a clean deterministic canonical family of states of the
form `(0, 0, c, 0, e)`, where `e` is always odd and grows linearly while `c` grows
quadratically. Indexing these states, the per-period behaviour alternates according
to the parity of the index. Each period decomposes into five phases: an `e`-drain
that refills `a` (`R4` chain), an interleaved `a,c`-drain into `d` (`R5,R1,R2,R1`
super-rounds plus a parity-dependent partial tail), a short entry, a `d`-drain
growth phase accumulating `b` and `c` (`R2,R2,R3` blocks), and finally a `b`-drain
(`R3` chain) refilling `c` and `e` for the next canonical state. This machine is
matrix-similar to #137 (same quadratic index map), but the fraction-order flips the
rule priorities, so the phases are re-derived here. We prove two canonical→canonical
macros, one per parity class, covering every reachable state, giving a complete
non-halting proof.

Author: Claude (Opus 4.8)
Tokens used: 111120
-/

namespace Sz23_694_unofficial_524

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c+1, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b, c, d+1, e+1⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e+2⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a+1, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d+2, e+1⟩
  | _ => none

/-! ## Single-block phase lemmas -/

/-- One `R4` step (drains `e`, grows `a`); `a` split to keep the match reducible. -/
theorem stepR4 (a c e : ℕ) : (⟨a, 0, c, 0, e+1⟩ : Q) [fm]⊢* ⟨a+1, 0, c, 0, e⟩ := by
  rcases a with _ | a <;> (step fm; finish)

/-- One super-round `R5,R1,R2,R1`: drains `a` by 3, `c` by 2, grows `d` by 3. -/
theorem blockSR (a c d : ℕ) : (⟨a+3, 0, c+2, d, 0⟩ : Q) [fm]⊢* ⟨a, 0, c, d+3, 0⟩ := by
  rcases d with _ | d <;> (step fm; step fm; step fm; step fm; finish)

/-- Even-parity partial tail (`R5,R1`) ending phase B with `a,c` drained. -/
theorem evenTail (c d : ℕ) : (⟨2, 0, c+1, d, 0⟩ : Q) [fm]⊢* ⟨0, 0, c, d+3, 1⟩ := by
  rcases d with _ | d <;> (step fm; step fm; finish)

/-- Odd-parity partial tail (`R5`) ending phase B with `a` drained. -/
theorem oddTail (c d : ℕ) : (⟨1, 0, c, d, 0⟩ : Q) [fm]⊢* ⟨0, 1, c, d+2, 1⟩ := by
  rcases d with _ | d <;> (step fm; finish)

/-- Even-parity entry into the growth phase (`R2,R3`). -/
theorem evenEntry (c d : ℕ) : (⟨0, 0, c, d+1, 1⟩ : Q) [fm]⊢* ⟨0, 0, c+1, d, 2⟩ := by
  rcases d with _ | d <;> (step fm; step fm; finish)

/-- Odd-parity entry into the growth phase (`R2,R3`). -/
theorem oddEntry (c d : ℕ) : (⟨0, 1, c, d+1, 1⟩ : Q) [fm]⊢* ⟨0, 1, c+1, d, 2⟩ := by
  rcases d with _ | d <;> (step fm; step fm; finish)

/-- One growth block `R2,R2,R3`: drains `d` by 2, grows `b` and `c` by 1. -/
theorem blockU (b c d : ℕ) : (⟨0, b, c, d+2, 2⟩ : Q) [fm]⊢* ⟨0, b+1, c+1, d, 2⟩ := by
  rcases d with _ | d <;> (step fm; step fm; step fm; finish)

/-- Final `R2` of the growth phase, draining the last unit of `d`. -/
theorem tailR2 (b c : ℕ) : (⟨0, b, c, 1, 2⟩ : Q) [fm]⊢* ⟨0, b+1, c, 0, 1⟩ := by
  step fm; finish

/-! ## Iterated phase lemmas -/

theorem phaseA : ∀ E a c, (⟨a, 0, c, 0, E⟩ : Q) [fm]⊢* ⟨a+E, 0, c, 0, 0⟩ := by
  intro E; induction' E with E ih <;> intro a c
  · simp only [Nat.add_zero]; finish
  · rw [show a+(E+1) = (a+1)+E from by ring]
    exact stepStar_trans (stepR4 a c E) (ih (a+1) c)

theorem SRchain : ∀ k a c d, (⟨a+3*k, 0, c+2*k, d, 0⟩ : Q) [fm]⊢* ⟨a, 0, c, d+3*k, 0⟩ := by
  intro k; induction' k with k ih <;> intro a c d
  · simp only [Nat.mul_zero, Nat.add_zero]; finish
  · rw [show a+3*(k+1) = (a+3*k)+3 from by ring, show c+2*(k+1) = (c+2*k)+2 from by ring,
        show d+3*(k+1) = (d+3)+3*k from by ring]
    exact stepStar_trans (blockSR (a+3*k) (c+2*k) d) (ih a c (d+3))

theorem Uchain : ∀ j b c d, (⟨0, b, c, d+2*j, 2⟩ : Q) [fm]⊢* ⟨0, b+j, c+j, d, 2⟩ := by
  intro j; induction' j with j ih <;> intro b c d
  · simp only [Nat.mul_zero, Nat.add_zero]; finish
  · rw [show d+2*(j+1) = (d+2*j)+2 from by ring, show b+(j+1) = (b+1)+j from by ring,
        show c+(j+1) = (c+1)+j from by ring]
    exact stepStar_trans (blockU b c (d+2*j)) (ih (b+1) (c+1) d)

theorem R3chain : ∀ B c e, (⟨0, B, c, 0, e⟩ : Q) [fm]⊢* ⟨0, 0, c+B, 0, e+2*B⟩ := by
  intro B; induction' B with B ih <;> intro c e
  · simp only [Nat.add_zero, Nat.mul_zero]; finish
  · step fm
    rw [show c+(B+1) = (c+1)+B from by ring, show e+2*(B+1) = (e+2)+2*B from by ring]
    exact ih (c+1) (e+2)

/-! ## Canonical → canonical macros -/

theorem macroEven (m : ℕ) :
    (⟨0, 0, 2*m^2+6*m+3, 0, 6*m+5⟩ : Q) [fm]⊢⁺ ⟨0, 0, 2*m^2+8*m+6, 0, 6*m+7⟩ := by
  refine stepStar_stepPlus ?_ (by intro h; simp only [Prod.mk.injEq] at h; omega)
  have h1 : (⟨0, 0, 2*m^2+6*m+3, 0, 6*m+5⟩ : Q) [fm]⊢* ⟨6*m+5, 0, 2*m^2+6*m+3, 0, 0⟩ := by
    have h := phaseA (6*m+5) 0 (2*m^2+6*m+3); rwa [Nat.zero_add] at h
  have h2 : (⟨6*m+5, 0, 2*m^2+6*m+3, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, 2*m^2+2*m, 6*m+6, 1⟩ := by
    have hSR : (⟨6*m+5, 0, 2*m^2+6*m+3, 0, 0⟩ : Q) [fm]⊢* ⟨2, 0, 2*m^2+2*m+1, 6*m+3, 0⟩ := by
      rw [show (6*m+5:ℕ) = 2+3*(2*m+1) from by ring,
          show (2*m^2+6*m+3:ℕ) = (2*m^2+2*m+1)+2*(2*m+1) from by ring,
          show (6*m+3:ℕ) = 0+3*(2*m+1) from by ring]
      exact SRchain (2*m+1) 2 (2*m^2+2*m+1) 0
    have hT : (⟨2, 0, 2*m^2+2*m+1, 6*m+3, 0⟩ : Q) [fm]⊢* ⟨0, 0, 2*m^2+2*m, 6*m+6, 1⟩ := by
      rw [show (6*m+6:ℕ) = (6*m+3)+3 from by ring]
      exact evenTail (2*m^2+2*m) (6*m+3)
    exact stepStar_trans hSR hT
  have h3 : (⟨0, 0, 2*m^2+2*m, 6*m+6, 1⟩ : Q) [fm]⊢* ⟨0, 0, 2*m^2+2*m+1, 6*m+5, 2⟩ := by
    rw [show (6*m+6:ℕ) = (6*m+5)+1 from by ring]
    exact evenEntry (2*m^2+2*m) (6*m+5)
  have h4 : (⟨0, 0, 2*m^2+2*m+1, 6*m+5, 2⟩ : Q) [fm]⊢* ⟨0, 3*m+2, 2*m^2+5*m+3, 1, 2⟩ := by
    have h := Uchain (3*m+2) 0 (2*m^2+2*m+1) 1
    rw [show (1:ℕ)+2*(3*m+2) = 6*m+5 from by ring, show (0:ℕ)+(3*m+2) = 3*m+2 from by ring,
        show (2*m^2+2*m+1)+(3*m+2) = 2*m^2+5*m+3 from by ring] at h
    exact h
  have h5 : (⟨0, 3*m+2, 2*m^2+5*m+3, 1, 2⟩ : Q) [fm]⊢* ⟨0, 3*m+3, 2*m^2+5*m+3, 0, 1⟩ := by
    have h := tailR2 (3*m+2) (2*m^2+5*m+3)
    rw [show (3*m+2:ℕ)+1 = 3*m+3 from by ring] at h
    exact h
  have h6 : (⟨0, 3*m+3, 2*m^2+5*m+3, 0, 1⟩ : Q) [fm]⊢* ⟨0, 0, 2*m^2+8*m+6, 0, 6*m+7⟩ := by
    have h := R3chain (3*m+3) (2*m^2+5*m+3) 1
    rw [show (2*m^2+5*m+3)+(3*m+3) = 2*m^2+8*m+6 from by ring,
        show (1:ℕ)+2*(3*m+3) = 6*m+7 from by ring] at h
    exact h
  exact stepStar_trans h1 (stepStar_trans h2 (stepStar_trans h3
    (stepStar_trans h4 (stepStar_trans h5 h6))))

theorem macroOdd (m : ℕ) :
    (⟨0, 0, 2*m^2+8*m+6, 0, 6*m+7⟩ : Q) [fm]⊢⁺
      ⟨0, 0, 2*(m+1)^2+6*(m+1)+3, 0, 6*(m+1)+5⟩ := by
  refine stepStar_stepPlus ?_ (by intro h; simp only [Prod.mk.injEq] at h; omega)
  have h1 : (⟨0, 0, 2*m^2+8*m+6, 0, 6*m+7⟩ : Q) [fm]⊢* ⟨6*m+7, 0, 2*m^2+8*m+6, 0, 0⟩ := by
    have h := phaseA (6*m+7) 0 (2*m^2+8*m+6); rwa [Nat.zero_add] at h
  have h2 : (⟨6*m+7, 0, 2*m^2+8*m+6, 0, 0⟩ : Q) [fm]⊢* ⟨0, 1, 2*m^2+4*m+2, 6*m+8, 1⟩ := by
    have hSR : (⟨6*m+7, 0, 2*m^2+8*m+6, 0, 0⟩ : Q) [fm]⊢* ⟨1, 0, 2*m^2+4*m+2, 6*m+6, 0⟩ := by
      rw [show (6*m+7:ℕ) = 1+3*(2*m+2) from by ring,
          show (2*m^2+8*m+6:ℕ) = (2*m^2+4*m+2)+2*(2*m+2) from by ring,
          show (6*m+6:ℕ) = 0+3*(2*m+2) from by ring]
      exact SRchain (2*m+2) 1 (2*m^2+4*m+2) 0
    have hT : (⟨1, 0, 2*m^2+4*m+2, 6*m+6, 0⟩ : Q) [fm]⊢* ⟨0, 1, 2*m^2+4*m+2, 6*m+8, 1⟩ := by
      rw [show (6*m+8:ℕ) = (6*m+6)+2 from by ring]
      exact oddTail (2*m^2+4*m+2) (6*m+6)
    exact stepStar_trans hSR hT
  have h3 : (⟨0, 1, 2*m^2+4*m+2, 6*m+8, 1⟩ : Q) [fm]⊢* ⟨0, 1, 2*m^2+4*m+3, 6*m+7, 2⟩ := by
    rw [show (6*m+8:ℕ) = (6*m+7)+1 from by ring]
    exact oddEntry (2*m^2+4*m+2) (6*m+7)
  have h4 : (⟨0, 1, 2*m^2+4*m+3, 6*m+7, 2⟩ : Q) [fm]⊢* ⟨0, 3*m+4, 2*m^2+7*m+6, 1, 2⟩ := by
    have h := Uchain (3*m+3) 1 (2*m^2+4*m+3) 1
    rw [show (1:ℕ)+2*(3*m+3) = 6*m+7 from by ring, show (1:ℕ)+(3*m+3) = 3*m+4 from by ring,
        show (2*m^2+4*m+3)+(3*m+3) = 2*m^2+7*m+6 from by ring] at h
    exact h
  have h5 : (⟨0, 3*m+4, 2*m^2+7*m+6, 1, 2⟩ : Q) [fm]⊢* ⟨0, 3*m+5, 2*m^2+7*m+6, 0, 1⟩ := by
    have h := tailR2 (3*m+4) (2*m^2+7*m+6)
    rw [show (3*m+4:ℕ)+1 = 3*m+5 from by ring] at h
    exact h
  have h6 : (⟨0, 3*m+5, 2*m^2+7*m+6, 0, 1⟩ : Q) [fm]⊢*
      ⟨0, 0, 2*(m+1)^2+6*(m+1)+3, 0, 6*(m+1)+5⟩ := by
    rw [show (2*(m+1)^2+6*(m+1)+3:ℕ) = (2*m^2+7*m+6)+(3*m+5) from by ring,
        show (6*(m+1)+5:ℕ) = 1+2*(3*m+5) from by ring]
    exact R3chain (3*m+5) (2*m^2+7*m+6) 1
  exact stepStar_trans h1 (stepStar_trans h2 (stepStar_trans h3
    (stepStar_trans h4 (stepStar_trans h5 h6))))

/-! ## Non-halting -/

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨0, 0, 3, 0, 5⟩) (by execute fm 6)
  apply progress_nonhalt (fm := fm)
    (P := fun q ↦ ∃ n, q = (⟨0, 0, 2*n^2+6*n+3, 0, 6*n+5⟩ : Q) ∨
      q = ⟨0, 0, 2*n^2+8*n+6, 0, 6*n+7⟩)
  · rintro q ⟨n, rfl | rfl⟩
    · exact ⟨_, ⟨n, Or.inr rfl⟩, macroEven n⟩
    · exact ⟨_, ⟨n+1, Or.inl rfl⟩, macroOdd n⟩
  · exact ⟨0, Or.inl (by norm_num)⟩

end Sz23_694_unofficial_524
