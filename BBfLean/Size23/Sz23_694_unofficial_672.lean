import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #672: [9/35, 484/5, 275/6, 7/11, 5/2]

Vector representation:
```
 0  2 -1 -1  0
 2  0 -1  0  2
-1 -1  2  0  1
 0  0  0  1 -1
-1  0  1  0  0
```

This Fractran program doesn't halt.

The reachable orbit visits canonical states `(C,0,0,0,D)` (with `C` in register `a`
and the growing register `D` in `e`), where `D` is always even (`D = 2n+2`). Writing
`C = n+2+g` the family is closed under the clean two-parameter affine map
`(n,g) ↦ (8n+8, n+g+1)`, i.e. `(C,D) ↦ (C+4D+1, 8D+2)`. Each macro step: (1) rule R4
moves `e` into `d`; (2) one `R5,R1` frees a unit and starts an `R3,R1,R1` super-round
chain that pairs the size register down two-at-a-time while pumping `b` and `e`, ending
with one unit left; (3) a three-step `R3,R1,R2` settling tail clears that last unit;
(4) an `R3,R2,R2` drain empties `b` while pumping the size register and `e`, landing on
the next canonical state. Because the length of the drain is fixed by `n` (independent
of `C`), no residue split or invariant inequality is needed and the family is closed
for all parameters, so the machine steps forever. This machine is the register-relabel
`(a,b,c,d,e) ↦ (d,b,a,c,e)` of the already-proven matrix-similar #633 (a genuine total
conjugacy with identical rule priority), so its entire proof ports verbatim, only the
bootstrap being re-derived.

Author: Claude
Tokens used: 58237
-/

namespace Sz23_694_unofficial_672

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+2, b, c, d, e+2⟩
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c+2, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | _ => none

/-! ## Single-step lemmas (robust against symbolic discriminants). -/

theorem sR1 (a b c d e : ℕ) : (⟨d, b, a+1, c+1, e⟩:Q) [fm]⊢ ⟨d, b+2, a, c, e⟩ := rfl
theorem sR2 (a b d e : ℕ) : (⟨d, b, a+1, 0, e⟩:Q) [fm]⊢ ⟨d+2, b, a, 0, e+2⟩ := rfl
theorem sR3 (b c d e : ℕ) : (⟨d+1, b+1, 0, c, e⟩:Q) [fm]⊢ ⟨d, b, 2, c, e+1⟩ := rfl
theorem sR4 (c d e : ℕ) : (⟨d, 0, 0, c, e+1⟩:Q) [fm]⊢ ⟨d, 0, 0, c+1, e⟩ := rfl
theorem sR5 (c d : ℕ) : (⟨d+1, 0, 0, c, 0⟩:Q) [fm]⊢ ⟨d, 0, 1, c, 0⟩ := rfl

/-! ## Phase lemmas. -/

/-- Phase 1: rule R4 transfers register `e` into `d`. -/
theorem drainR4 : ∀ D c d, (⟨d, 0, 0, c, D⟩:Q) [fm]⊢* ⟨d, 0, 0, c+D, 0⟩ := by
  intro D; induction D with
  | zero => intro c d; rw [Nat.add_zero]; finish
  | succ D ih =>
    intro c d
    refine stepStar_trans (step_stepStar (sR4 c d D)) ?_
    refine stepStar_trans (ih (c+1) d) ?_
    rw [show c + (D+1) = (c+1)+D from by ring]; finish

/-- Phase 2 super-round `R3,R1,R1`: removes `2` from the size register `d` and `1` from
`a`, adding `3` to `b` and `1` to `e`. -/
theorem roundP3 : ∀ k b c d e, (⟨d+k, b+1, 0, 2*k+c, e⟩:Q) [fm]⊢* ⟨d, b+1+3*k, 0, c, e+k⟩ := by
  intro k; induction k with
  | zero =>
    intro b c d e
    rw [show 2*0+c = c from by ring, show d+0 = d from by ring,
      show b+1+3*0 = b+1 from by ring, show e+0 = e from by ring]; finish
  | succ k ih =>
    intro b c d e
    rw [show 2*(k+1)+c = (2*k+c)+1+1 from by ring, show d+(k+1) = (d+k)+1 from by ring]
    refine stepStar_trans (step_stepStar (sR3 b ((2*k+c)+1+1) (d+k) e)) ?_
    refine stepStar_trans (step_stepStar (sR1 1 b ((2*k+c)+1) (d+k) (e+1))) ?_
    refine stepStar_trans (step_stepStar (sR1 0 (b+2) (2*k+c) (d+k) (e+1))) ?_
    rw [show (b+2)+2 = (b+3)+1 from by ring]
    refine stepStar_trans (ih (b+3) c d (e+1)) ?_
    rw [show b+1+3*(k+1) = (b+3)+1+3*k from by ring, show e+(k+1) = (e+1)+k from by ring]; finish

/-- Phase 4 drain super-round `R3,R2,R2`: removes `1` from `b`, adding `3` to the size
register and `5` to `e` (with `c = 0`, so R1 never fires). -/
theorem mainDrain : ∀ B d e, (⟨d+1, B, 0, 0, e⟩:Q) [fm]⊢* ⟨d+1+3*B, 0, 0, 0, e+5*B⟩ := by
  intro B; induction B with
  | zero =>
    intro d e
    rw [show d+1+3*0 = d+1 from by ring, show e+5*0 = e from by ring]; finish
  | succ B ih =>
    intro d e
    refine stepStar_trans (step_stepStar (sR3 B 0 d e)) ?_
    refine stepStar_trans (step_stepStar (sR2 1 B d (e+1))) ?_
    refine stepStar_trans (step_stepStar (sR2 0 B (d+2) (e+3))) ?_
    rw [show d+4 = (d+3)+1 from by ring]
    refine stepStar_trans (ih (d+3) (e+5)) ?_
    rw [show d+1+3*(B+1) = (d+3)+1+3*B from by ring, show e+5*(B+1) = (e+5)+5*B from by ring]; finish

/-! ## Canonical macro. -/

/-- The single canonical→canonical macro, valid for all parameters `n, g`. -/
theorem macroStep (n g : ℕ) :
    (⟨n+2+g, 0, 0, 0, 2*n+2⟩:Q) [fm]⊢⁺ ⟨9*n+g+11, 0, 0, 0, 16*n+18⟩ := by
  -- Phase 1: move e (= 2n+2) into d.
  apply stepStar_stepPlus_stepPlus (drainR4 (2*n+2) 0 (n+2+g))
  rw [show (0+(2*n+2) : ℕ) = 2*n+2 from by ring, show (n+2+g : ℕ) = (n+1+g)+1 from by omega]
  -- Phase 2a: R5 frees one unit.
  apply stepPlus_stepStar_stepPlus (step_stepPlus (sR5 (2*n+2) (n+1+g)))
  -- Phase 2b: first R1.
  refine stepStar_trans (step_stepStar (sR1 0 0 (2*n+1) (n+1+g) 0)) ?_
  -- Phase 2c: R3,R1,R1 super-rounds drain the size register from 2n+1 down to 1.
  rw [show (n+1+g : ℕ) = (1+g)+n from by omega]
  refine stepStar_trans (roundP3 n 1 1 (1+g) 0) ?_
  rw [show (0+n : ℕ) = n from by ring, show (1+g : ℕ) = g+1 from by omega,
    show (1+1+3*n : ℕ) = (3*n+1)+1 from by ring]
  -- Phase 3: settling tail R3,R1,R2 clears the last unit.
  refine stepStar_trans (step_stepStar (sR3 (3*n+1) 1 g n)) ?_
  refine stepStar_trans (step_stepStar (sR1 1 (3*n+1) 0 g (n+1))) ?_
  refine stepStar_trans (step_stepStar (sR2 0 (3*n+1+2) g (n+1))) ?_
  -- Phase 4: R3,R2,R2 drain empties b.
  rw [show (g+2 : ℕ) = (g+1)+1 from by omega]
  refine stepStar_trans (mainDrain (3*n+1+2) (g+1) (n+1+2)) ?_
  rw [show (g+1)+1+3*(3*n+1+2) = 9*n+g+11 from by ring,
    show (n+1+2)+5*(3*n+1+2) = 16*n+18 from by ring]; finish

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨2, 0, 0, 0, 2⟩:Q)) (by execute fm 2)
  apply progress_nonhalt_simple (C := fun p : ℕ × ℕ ↦ (⟨p.1+2+p.2, 0, 0, 0, 2*p.1+2⟩:Q))
    (i₀ := (0, 0))
  intro i
  obtain ⟨n, g⟩ := i
  refine ⟨(8*n+8, n+g+1), ?_⟩
  show (⟨n+2+g, 0, 0, 0, 2*n+2⟩:Q) [fm]⊢⁺ ⟨(8*n+8)+2+(n+g+1), 0, 0, 0, 2*(8*n+8)+2⟩
  rw [show (8*n+8)+2+(n+g+1) = 9*n+g+11 from by ring, show 2*(8*n+8)+2 = 16*n+18 from by ring]
  exact macroStep n g

end Sz23_694_unofficial_672
