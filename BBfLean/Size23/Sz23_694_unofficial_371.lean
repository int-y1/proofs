import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #371: [5/6, 176/35, 77/2, 9/11, 5/3]

Vector representation:
```
-1 -1  1  0  0
 4  0 -1 -1  1
-1  0  0  1  1
 0  2  0  0 -1
 0 -1  1  0  0
```

This Fractran program doesn't halt.

## Orbit structure

From `c₀` the orbit reaches the canonical family `C = (0,0,0,d,e)` (only registers
`4` and `5` nonzero), with `e` always odd, so we write `e = 2f+1` and `d = f+g+1`
keeping the invariant `g ≤ 3f`. Each canonical macro cycle: R4 drains `e` fully into
`b` (`b = 2e`), R5 opens register `3`, then a block loop (`R2` then `R1×4`) sweeps `b`
into `c` while walking `d` down, a partial block empties `b`, an `R2` run drains the
rest of `d` into `a`/`e`, an `R3`/`R2` alternation drains `c` into `a`/`e`, and finally
`R3` drains `a` into `d`/`e`. This lands on `C` again with `f ↦ 8f+4`, `g ↦ f+g+1`,
i.e. the clean affine odometer `d ↦ d+4e+1`, `e ↦ 8e+1`. The invariant `g ≤ 3f` is
preserved and every intermediate register stays positive, so the orbit grows without
bound and the program never halts.

Author: Claude
Tokens used: 103821
-/

namespace Sz23_694_unofficial_371

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a+4, b, c, d, e+1⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+1, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | _ => none

/-- Phase 1: R4 loop draining `e` into `b` two-at-a-time. -/
theorem lR4 : ∀ e b d, (⟨0,b,0,d,e⟩ : Q) [fm]⊢* ⟨0,b+2*e,0,d,0⟩ := by
  intro e; induction e with
  | zero => intro b d; finish
  | succ e ih =>
    intro b d
    step fm
    apply stepStar_trans (ih (b+2) d); ring_nf; finish

/-- Phase 3: the block loop — `R2` then `R1×4`, `n` times, sweeping `b` into `c`
while walking `d` (`= D+n`) down to `D`. -/
theorem lBlock : ∀ n c D x, (⟨0,4*n+1,c+1,D+n,x⟩ : Q) [fm]⊢* ⟨0,1,c+3*n+1,D,x+n⟩ := by
  intro n; induction n with
  | zero => intro c D x; finish
  | succ n ih =>
    intro c D x
    rw [show 4*(n+1)+1 = 4*n+5 from by ring, show D+(n+1) = (D+n)+1 from by ring]
    step fm; step fm; step fm; step fm; step fm
    apply stepStar_trans (ih (c+3) D (x+1)); ring_nf; finish

/-- Phase 5: `R2` run draining the remaining `d` into `a`/`e` (consuming `c`). -/
theorem lR2drain : ∀ k a c x, (⟨a,0,c+k,k,x⟩ : Q) [fm]⊢* ⟨a+4*k,0,c,0,x+k⟩ := by
  intro k; induction k with
  | zero => intro a c x; finish
  | succ k ih =>
    intro a c x
    rw [show c+(k+1) = (c+k)+1 from by ring]
    step fm
    apply stepStar_trans (ih (a+4) c (x+1)); ring_nf; finish

/-- Phase 6: `R3`/`R2` alternation draining `c` into `a`/`e`. -/
theorem lAlt : ∀ k a x, (⟨a+1,0,k,0,x⟩ : Q) [fm]⊢* ⟨a+1+3*k,0,0,0,x+2*k⟩ := by
  intro k; induction k with
  | zero => intro a x; finish
  | succ k ih =>
    intro a x
    step fm; step fm
    apply stepStar_trans (ih (a+3) (x+2)); ring_nf; finish

/-- Phase 7: final `R3` drain of `a` into `d`/`e`. -/
theorem lR3drain : ∀ a D x, (⟨a,0,0,D,x⟩ : Q) [fm]⊢* ⟨0,0,0,D+a,x+a⟩ := by
  intro a; induction a with
  | zero => intro D x; finish
  | succ a ih =>
    intro D x
    step fm
    apply stepStar_trans (ih (D+1) (x+1)); ring_nf; finish

/-- The canonical macro `C(f,g) ⊢⁺ C(8f+4, f+g+1)`. -/
theorem macroStep (f g : ℕ) (hg : g ≤ 3*f) :
    (⟨0,0,0,f+g+1,2*f+1⟩ : Q) [fm]⊢⁺ ⟨0,0,0,9*f+g+6,16*f+9⟩ := by
  -- p1: R4 loop
  have p1 : (⟨0,0,0,f+g+1,2*f+1⟩ : Q) [fm]⊢* ⟨0,4*f+2,0,f+g+1,0⟩ := by
    have h := lR4 (2*f+1) 0 (f+g+1)
    rw [show (0:ℕ)+2*(2*f+1) = 4*f+2 from by ring] at h
    exact h
  -- p2: R5 opens register 3 (one step)
  have p2 : (⟨0,4*f+2,0,f+g+1,0⟩ : Q) [fm]⊢⁺ ⟨0,4*f+1,1,f+g+1,0⟩ := by
    rw [show 4*f+2 = (4*f+1)+1 from by ring]
    step fm; finish
  -- p3: block loop
  have p3 : (⟨0,4*f+1,1,f+g+1,0⟩ : Q) [fm]⊢* ⟨0,1,3*f+1,g+1,f⟩ := by
    have h := lBlock f 0 (g+1) 0
    rw [show (0:ℕ)+1 = 1 from by ring, show (g+1)+f = f+g+1 from by ring,
        show (0:ℕ)+3*f+1 = 3*f+1 from by ring, show (0:ℕ)+f = f from by ring] at h
    exact h
  -- p4: partial block (R2 then R1)
  have p4 : (⟨0,1,3*f+1,g+1,f⟩ : Q) [fm]⊢* ⟨3,0,3*f+1,g,f+1⟩ := by
    step fm; step fm; finish
  -- p5: R2 drain of the remaining d
  have p5 : (⟨3,0,3*f+1,g,f+1⟩ : Q) [fm]⊢* ⟨3+4*g,0,3*f+1-g,0,f+1+g⟩ := by
    have h := lR2drain g 3 (3*f+1-g) (f+1)
    rw [show (3*f+1-g)+g = 3*f+1 from by omega, show (f+1)+g = f+1+g from by ring] at h
    exact h
  -- p6: R3/R2 alternation draining c
  have p6 : (⟨3+4*g,0,3*f+1-g,0,f+1+g⟩ : Q) [fm]⊢* ⟨9*f+g+6,0,0,0,7*f-g+3⟩ := by
    have h := lAlt (3*f+1-g) (2+4*g) (f+1+g)
    rw [show (2+4*g)+1 = 3+4*g from by ring,
        show 3+4*g+3*(3*f+1-g) = 9*f+g+6 from by omega,
        show (f+1+g)+2*(3*f+1-g) = 7*f-g+3 from by omega] at h
    exact h
  -- p7: final R3 drain of a
  have p7 : (⟨9*f+g+6,0,0,0,7*f-g+3⟩ : Q) [fm]⊢* ⟨0,0,0,9*f+g+6,16*f+9⟩ := by
    have h := lR3drain (9*f+g+6) 0 (7*f-g+3)
    rw [show (0:ℕ)+(9*f+g+6) = 9*f+g+6 from by ring,
        show (7*f-g+3)+(9*f+g+6) = 16*f+9 from by omega] at h
    exact h
  exact stepStar_stepPlus_stepPlus p1
    (stepPlus_stepStar_stepPlus p2
      (stepStar_trans p3 (stepStar_trans p4 (stepStar_trans p5
        (stepStar_trans p6 p7)))))

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨0,0,0,1,1⟩ : Q)) (by execute fm 1)
  apply progress_nonhalt (fun q ↦ ∃ f g, q = (⟨0,0,0,f+g+1,2*f+1⟩ : Q) ∧ g ≤ 3*f)
  · rintro q ⟨f, g, rfl, hg⟩
    refine ⟨⟨0,0,0,9*f+g+6,16*f+9⟩, ⟨8*f+4, f+g+1, ?_, by omega⟩, macroStep f g hg⟩
    simp only [Prod.mk.injEq, true_and]
    omega
  · exact ⟨0, 0, rfl, by omega⟩
