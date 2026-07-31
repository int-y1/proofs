import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #620: [9/10, 44/21, 5929/2, 5/11, 2/7]

Vector representation:
```
-1  2 -1  0  0
 2 -1  0 -1  1
-1  0  0  2  2
 0  0  1  0 -1
 1  0  0 -1  0
```

This Fractran program doesn't halt.

The reachable orbit visits canonical states of the form `(0,0,0,C,D)` (with `C` in
register `d` and the growing register `D` in `e`), where `D` is always even (`D = 2m`).
Tracking the pair `(C,D)` gives the clean two-parameter affine map
`(C,D) ↦ (C + 4D + 1, 8D + 2)`. Each macro step: (1) moves `e` into `c` (rule R4),
(2) frees one unit into `a` (R5) and pairs `c` down against `d` in `R1,(R2,R1,R1)`
super-rounds while pumping `b` and `e`, (3) once `c` empties, drains the remaining `d`
against `b` via an `R2` chain, (4) runs `R3,R2,R2` rounds pairing `b` down while pumping
`a` and `e`, and (5) drains `a` back into `c` and `e` (rule R3), landing on the next
canonical state. The residue of `C` mod 2 only changes a two-step settling tail. The
linear invariant `m + 3 ≤ C ≤ 4m + 5` (with `D = 2m`) is preserved and guarantees each
macro completes, so the family is closed and the machine steps forever. (Note: this
machine's fraction order flips a rule priority relative to the matrix-similar #258, so
the affine map matches but the phase lemmas are re-derived here.)

Author: Claude
Tokens used: 195161
-/

namespace Sz23_694_unofficial_620

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b, c+1, d, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b+1, c, d+1, e⟩ => some ⟨a+2, b, c, d, e+1⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+2, e+2⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a+1, b, c, d, e⟩
  | _ => none

/-! ## Single-step lemmas (robust against symbolic discriminants). -/

theorem sR1 (a b c d e : ℕ) : (⟨a+1, b, c+1, d, e⟩:Q) [fm]⊢ ⟨a, b+2, c, d, e⟩ := rfl
theorem sR2a (b c d e : ℕ) : (⟨0, b+1, c, d+1, e⟩:Q) [fm]⊢ ⟨2, b, c, d, e+1⟩ := rfl
theorem sR2c (a b d e : ℕ) : (⟨a, b+1, 0, d+1, e⟩:Q) [fm]⊢ ⟨a+2, b, 0, d, e+1⟩ := by
  rcases a with _ | a <;> rfl
theorem sR3 (a b e : ℕ) : (⟨a+1, b, 0, 0, e⟩:Q) [fm]⊢ ⟨a, b, 0, 2, e+2⟩ := rfl
theorem sR3d (a d e : ℕ) : (⟨a+1, 0, 0, d, e⟩:Q) [fm]⊢ ⟨a, 0, 0, d+2, e+2⟩ := by
  rcases d with _ | d <;> rfl
theorem sR4 (c d e : ℕ) : (⟨0, 0, c, d, e+1⟩:Q) [fm]⊢ ⟨0, 0, c+1, d, e⟩ := rfl
theorem sR5 (c d : ℕ) : (⟨0, 0, c, d+1, 0⟩:Q) [fm]⊢ ⟨1, 0, c, d, 0⟩ := rfl

/-! ## Phase lemmas. -/

/-- Phase 1: rule R4 transfers register `e` into `c`. -/
theorem drainR4 : ∀ D c d, (⟨0, 0, c, d, D⟩:Q) [fm]⊢* ⟨0, 0, c+D, d, 0⟩ := by
  intro D; induction D with
  | zero => intro c d; rw [Nat.add_zero]; finish
  | succ D ih =>
    intro c d
    refine stepStar_trans (step_stepStar (sR4 c d D)) ?_
    refine stepStar_trans (ih (c+1) d) ?_
    rw [show c + (D+1) = (c+1)+D from by ring]; finish

/-- Phase 2 super-round `R2,R1,R1`: removes `2` from `c` and `1` from `d`,
adding `3` to `b` and `1` to `e`. -/
theorem roundP3 : ∀ k b c d e, (⟨0, b+1, 2*k+c, d+k, e⟩:Q) [fm]⊢* ⟨0, b+1+3*k, c, d, e+k⟩ := by
  intro k; induction k with
  | zero =>
    intro b c d e
    rw [show 2*0+c = c from by ring, show d+0 = d from by ring,
      show b+1+3*0 = b+1 from by ring, show e+0 = e from by ring]; finish
  | succ k ih =>
    intro b c d e
    rw [show 2*(k+1)+c = (2*k+c)+1+1 from by ring, show d+(k+1) = (d+k)+1 from by ring]
    refine stepStar_trans (step_stepStar (sR2a b ((2*k+c)+1+1) (d+k) e)) ?_
    refine stepStar_trans (step_stepStar (sR1 1 b ((2*k+c)+1) (d+k) (e+1))) ?_
    refine stepStar_trans (step_stepStar (sR1 0 (b+2) (2*k+c) (d+k) (e+1))) ?_
    rw [show (b+2)+2 = (b+3)+1 from by ring]
    refine stepStar_trans (ih (b+3) c d (e+1)) ?_
    rw [show b+1+3*(k+1) = (b+3)+1+3*k from by ring, show e+(k+1) = (e+1)+k from by ring]; finish

/-- Phase 3: rule R2 drains register `d` (with `c = 0`, so R1 never fires). -/
theorem R2drain : ∀ D a b e, (⟨a+1, b+D, 0, D, e⟩:Q) [fm]⊢* ⟨a+1+2*D, b, 0, 0, e+D⟩ := by
  intro D; induction D with
  | zero =>
    intro a b e
    rw [show b+0 = b from by ring, show a+1+2*0 = a+1 from by ring, show e+0 = e from by ring]; finish
  | succ D ih =>
    intro a b e
    rw [show b+(D+1) = (b+D)+1 from by ring]
    refine stepStar_trans (step_stepStar (sR2c (a+1) (b+D) D e)) ?_
    rw [show (a+1)+2 = (a+2)+1 from by ring]
    refine stepStar_trans (ih (a+2) b (e+1)) ?_
    rw [show a+1+2*(D+1) = (a+2)+1+2*D from by ring, show e+(D+1) = (e+1)+D from by ring]; finish

/-- Phase 4 super-round `R3,R2,R2`: removes `2` from `b`, adding `3` to `a` and `4` to `e`. -/
theorem round4 : ∀ k a b e, (⟨a+1, b+2*k, 0, 0, e⟩:Q) [fm]⊢* ⟨a+1+3*k, b, 0, 0, e+4*k⟩ := by
  intro k; induction k with
  | zero =>
    intro a b e
    rw [show b+2*0 = b from by ring, show a+1+3*0 = a+1 from by ring, show e+4*0 = e from by ring]; finish
  | succ k ih =>
    intro a b e
    rw [show b+2*(k+1) = (b+2*k)+1+1 from by ring]
    refine stepStar_trans (step_stepStar (sR3 a ((b+2*k)+1+1) e)) ?_
    refine stepStar_trans (step_stepStar (sR2c a ((b+2*k)+1) 1 (e+2))) ?_
    refine stepStar_trans (step_stepStar (sR2c (a+2) (b+2*k) 0 (e+3))) ?_
    rw [show (a+2)+2 = (a+3)+1 from by ring]
    refine stepStar_trans (ih (a+3) b (e+4)) ?_
    rw [show a+1+3*(k+1) = (a+3)+1+3*k from by ring, show e+4*(k+1) = (e+4)+4*k from by ring]; finish

/-- Phase 5: rule R3 drains register `a` into `d` and `e`. -/
theorem R3drain : ∀ a d e, (⟨a, 0, 0, d, e⟩:Q) [fm]⊢* ⟨0, 0, 0, d+2*a, e+2*a⟩ := by
  intro a; induction a with
  | zero =>
    intro d e
    rw [show d+2*0 = d from by ring, show e+2*0 = e from by ring]; finish
  | succ a ih =>
    intro d e
    refine stepStar_trans (step_stepStar (sR3d a d e)) ?_
    refine stepStar_trans (ih (d+2) (e+2)) ?_
    rw [show d+2*(a+1) = (d+2)+2*a from by ring, show e+2*(a+1) = (e+2)+2*a from by ring]; finish

/-! ## Canonical macros. -/

/-- Macro for odd `C = 2n+1`. -/
theorem macroOdd (n m' : ℕ) (h1 : m'+2 ≤ 2*n) (h2 : 2*n ≤ 4*m'+4) :
    (⟨0, 0, 0, 2*n+1, 2*m'+2⟩:Q) [fm]⊢⁺ ⟨0, 0, 0, 2*n+8*m'+10, 2*(8*m'+8)+2⟩ := by
  apply stepStar_stepPlus_stepPlus (drainR4 (2*m'+2) 0 (2*n+1))
  rw [show (0+(2*m'+2) : ℕ) = 2*m'+2 from by ring]
  apply stepPlus_stepStar_stepPlus (step_stepPlus (sR5 (2*m'+2) (2*n)))
  refine stepStar_trans (step_stepStar (sR1 0 0 (2*m'+1) (2*n) 0)) ?_
  nth_rewrite 1 [show (2*n : ℕ) = (2*n-m')+m' from by omega]
  refine stepStar_trans (roundP3 m' 1 1 (2*n-m') 0) ?_
  rw [show (1+1+3*m' : ℕ) = (3*m'+1)+1 from by ring, show (2*n-m' : ℕ) = (2*n-m'-1)+1 from by omega]
  refine stepStar_trans (step_stepStar (sR2a (3*m'+1) 1 (2*n-m'-1) (0+m'))) ?_
  refine stepStar_trans (step_stepStar (sR1 1 (3*m'+1) 0 (2*n-m'-1) ((0+m')+1))) ?_
  rw [show ((3*m'+1)+2 : ℕ) = (4*m'+4-2*n)+(2*n-m'-1) from by omega]
  refine stepStar_trans (R2drain (2*n-m'-1) 0 (4*m'+4-2*n) ((0+m')+1)) ?_
  rw [show (0+1+2*(2*n-m'-1) : ℕ) = (4*n-2*m'-2)+1 from by omega,
    show (4*m'+4-2*n : ℕ) = 0+2*(2*m'+2-n) from by omega,
    show (((0+m')+1)+(2*n-m'-1) : ℕ) = 2*n from by omega]
  refine stepStar_trans (round4 (2*m'+2-n) (4*n-2*m'-2) 0 (2*n)) ?_
  rw [show ((4*n-2*m'-2)+1+3*(2*m'+2-n) : ℕ) = n+4*m'+5 from by omega,
    show (2*n+4*(2*m'+2-n) : ℕ) = 8*m'+8-2*n from by omega]
  refine stepStar_trans (R3drain (n+4*m'+5) 0 (8*m'+8-2*n)) ?_
  rw [show (0+2*(n+4*m'+5) : ℕ) = 2*n+8*m'+10 from by omega,
    show ((8*m'+8-2*n)+2*(n+4*m'+5) : ℕ) = 2*(8*m'+8)+2 from by omega]; finish

/-- Macro for even `C = 2n+2`. -/
theorem macroEven (n m' : ℕ) (h1 : m'+1 ≤ 2*n) (h2 : 2*n ≤ 4*m'+2) :
    (⟨0, 0, 0, 2*n+2, 2*m'+2⟩:Q) [fm]⊢⁺ ⟨0, 0, 0, 2*n+8*m'+11, 2*(8*m'+8)+2⟩ := by
  apply stepStar_stepPlus_stepPlus (drainR4 (2*m'+2) 0 (2*n+2))
  rw [show (0+(2*m'+2) : ℕ) = 2*m'+2 from by ring]
  apply stepPlus_stepStar_stepPlus (step_stepPlus (sR5 (2*m'+2) (2*n+1)))
  refine stepStar_trans (step_stepStar (sR1 0 0 (2*m'+1) (2*n+1) 0)) ?_
  rw [show (2*n+1 : ℕ) = (2*n+1-m')+m' from by omega]
  refine stepStar_trans (roundP3 m' 1 1 (2*n+1-m') 0) ?_
  rw [show (1+1+3*m' : ℕ) = (3*m'+1)+1 from by ring, show (2*n+1-m' : ℕ) = (2*n-m')+1 from by omega]
  refine stepStar_trans (step_stepStar (sR2a (3*m'+1) 1 (2*n-m') (0+m'))) ?_
  refine stepStar_trans (step_stepStar (sR1 1 (3*m'+1) 0 (2*n-m') ((0+m')+1))) ?_
  rw [show ((3*m'+1)+2 : ℕ) = (4*m'+3-2*n)+(2*n-m') from by omega]
  refine stepStar_trans (R2drain (2*n-m') 0 (4*m'+3-2*n) ((0+m')+1)) ?_
  rw [show (0+1+2*(2*n-m') : ℕ) = (4*n-2*m')+1 from by omega,
    show (4*m'+3-2*n : ℕ) = 1+2*(2*m'+1-n) from by omega,
    show (((0+m')+1)+(2*n-m') : ℕ) = 2*n+1 from by omega]
  refine stepStar_trans (round4 (2*m'+1-n) (4*n-2*m') 1 (2*n+1)) ?_
  rw [show ((4*n-2*m')+1+3*(2*m'+1-n) : ℕ) = n+4*m'+4 from by omega,
    show ((2*n+1)+4*(2*m'+1-n) : ℕ) = 8*m'+5-2*n from by omega]
  refine stepStar_trans (step_stepStar (sR3 (n+4*m'+3) 1 (8*m'+5-2*n))) ?_
  rw [show ((8*m'+5-2*n)+2 : ℕ) = 8*m'+7-2*n from by omega]
  refine stepStar_trans (step_stepStar (sR2c (n+4*m'+3) 0 1 (8*m'+7-2*n))) ?_
  rw [show ((n+4*m'+3)+2 : ℕ) = n+4*m'+5 from by ring,
    show ((8*m'+7-2*n)+1 : ℕ) = 8*m'+8-2*n from by omega]
  refine stepStar_trans (R3drain (n+4*m'+5) 1 (8*m'+8-2*n)) ?_
  rw [show (1+2*(n+4*m'+5) : ℕ) = 2*n+8*m'+11 from by omega,
    show ((8*m'+8-2*n)+2*(n+4*m'+5) : ℕ) = 2*(8*m'+8)+2 from by omega]; finish

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨0, 0, 0, 11, 18⟩:Q)) (by execute fm 17)
  apply progress_nonhalt (P := fun q ↦ ∃ C m',
    q = (⟨0, 0, 0, C, 2*m'+2⟩:Q) ∧ m'+3 ≤ C ∧ C ≤ 4*m'+5)
  · rintro q ⟨C, m', rfl, h1, h2⟩
    rcases Nat.even_or_odd' C with ⟨k, rfl | rfl⟩
    · rw [show (2*k : ℕ) = 2*(k-1)+2 from by omega]
      refine ⟨⟨0, 0, 0, 2*(k-1)+8*m'+11, 2*(8*m'+8)+2⟩,
        ⟨_, _, rfl, by omega, by omega⟩, ?_⟩
      exact macroEven (k-1) m' (by omega) (by omega)
    · refine ⟨⟨0, 0, 0, 2*k+8*m'+10, 2*(8*m'+8)+2⟩,
        ⟨_, _, rfl, by omega, by omega⟩, ?_⟩
      exact macroOdd k m' (by omega) (by omega)
  · exact ⟨11, 8, rfl, by omega, by omega⟩

end Sz23_694_unofficial_620
