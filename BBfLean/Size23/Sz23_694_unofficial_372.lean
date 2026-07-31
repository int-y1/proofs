import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #372: [5/6, 2/35, 3773/2, 3/7, 28/33]

Vector representation:
```
-1 -1  1  0  0
 1  0 -1 -1  0
-1  0  0  3  1
 0  1  0 -1  0
 2 -1  0  1 -1
```

This Fractran program doesn't halt. The orbit passes through canonical states
`(0,0,0,d,e)` whose `(d,e)` grow like triangular numbers: writing `d = 4k+3` (even
`k`) or `d = 4k+1` (odd `k`), one has `e = 1 + k(k+1)/2`. One macro step first pours
`d` into `b` (rule R4), then repeatedly runs the super-round `R5,R1,R1,R2,R1` which
converts `(b,e)` into a growing `c` while decrementing `e` (the `p/q`-style engine),
and finally drains `c` and `a` back into `(d,e)` via an `R2/R3` dance that preserves
the two invariants `a+c+e` and `a+d-2e`. The net effect is the clean odometer
`(4k+3,e) ↦ (4k+5,e+k+1)` and `(4k+1,e) ↦ (4k+7,e+k+1)`, so the canonical family is
closed and the machine runs forever.

Author: Claude
Tokens used: 140372
-/

namespace Sz23_694_unofficial_372

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a+1, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+3, e+1⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a, b+1, c, d, e+1⟩ => some ⟨a+2, b, c, d+1, e⟩
  | _ => none

/-- Drain register `a` via rule R3: `(a,0,0,d,e) ⊢* (0,0,0,d+3a,e+a)`. -/
theorem drainA : ∀ a d e, (⟨a,0,0,d,e⟩:Q) [fm]⊢* ⟨0,0,0,d+3*a,e+a⟩ := by
  intro a
  induction' a with a ih
  · intro d e; finish
  · intro d e
    step fm
    refine stepStar_trans (ih (d+3) (e+1)) ?_
    ring_nf; finish

/-- Pour register `d` into `b` via rule R4: `(0,b,0,D,e) ⊢* (0,b+D,0,0,e)`. -/
theorem fill : ∀ D b e, (⟨0,b,0,D,e⟩:Q) [fm]⊢* ⟨0,b+D,0,0,e⟩ := by
  intro D
  induction' D with D ih
  · intro b e; finish
  · intro b e
    step fm
    refine stepStar_trans (ih (b+1) e) ?_
    ring_nf; finish

/-- The super-round `R5,R1,R1,R2,R1` repeated `n` times:
`(0,b+4n,c,0,e+n) ⊢* (0,b,c+2n,0,e)`. -/
theorem roundRep : ∀ n b c e, (⟨0,b+4*n,c,0,e+n⟩:Q) [fm]⊢* ⟨0,b,c+2*n,0,e⟩ := by
  intro n
  induction' n with n ih
  · intro b c e; finish
  · intro b c e
    rw [show 4*(n+1) = 4*n+4 from by ring, show e+(n+1) = (e+n)+1 from by ring,
        show b+(4*n+4) = (b+4*n)+4 from by ring]
    step fm; step fm; step fm; step fm; step fm
    refine stepStar_trans (ih b (c+2) e) ?_
    ring_nf; finish

/-- The `R2/R3` dance draining `c` (with `d = 1`), landing on the next canonical state.
Both `a+c+e` and `a+d-2e` are preserved, giving
`(a,0,c,1,e) ⊢* (0,0,0,2c+3a+1,a+c+e)`. Proven by strong induction on `c` with a
period-3 super-step. -/
theorem drainC : ∀ c a e, (⟨a,0,c,1,e⟩:Q) [fm]⊢* ⟨0,0,0,2*c+3*a+1,a+c+e⟩ := by
  intro c
  induction' c using Nat.strongRecOn with c ih
  rcases c with _|_|_|n
  · intro a e
    refine stepStar_trans (drainA a 1 e) ?_
    ring_nf; finish
  · intro a e
    step fm; step fm
    refine stepStar_trans (drainA a 3 (e+1)) ?_
    ring_nf; finish
  · intro a e
    step fm; step fm; step fm
    refine stepStar_trans (drainA (a+1) 2 (e+1)) ?_
    ring_nf; finish
  · intro a e
    step fm; step fm; step fm; step fm
    refine stepStar_trans (ih n (by omega) (a+2) (e+1)) ?_
    ring_nf; finish

/-- Tail of phase 2 when `b ≡ 3 (mod 4)`: `(0,3,M,0,e+1) ⊢* (0,0,M+2,1,e)`. -/
theorem tailF : ∀ M e, (⟨0,3,M,0,e+1⟩:Q) [fm]⊢* ⟨0,0,M+2,1,e⟩ := by
  intro M e
  step fm; step fm; step fm
  ring_nf; finish

/-- Tail of phase 2 when `b ≡ 1 (mod 4)`: `(0,1,M,0,e+1) ⊢* (2,0,M,1,e)`. -/
theorem tailT : ∀ M e, (⟨0,1,M,0,e+1⟩:Q) [fm]⊢* ⟨2,0,M,1,e⟩ := by
  intro M e
  step fm; finish

/-- Macro from a `d ≡ 3 (mod 4)` canonical state to the next canonical state. -/
theorem macroF (m F : ℕ) :
    (⟨0,0,0,4*m+3,m+1+F⟩:Q) [fm]⊢⁺ ⟨0,0,0,4*(m+1)+1,(m+1)+1+(m+F)⟩ := by
  have key : (⟨0,0,0,4*m+3,m+1+F⟩:Q) [fm]⊢* ⟨0,0,0,4*(m+1)+1,(m+1)+1+(m+F)⟩ := by
    refine stepStar_trans (fill (4*m+3) 0 (m+1+F)) ?_
    rw [show (0+(4*m+3):ℕ) = 3+4*m from by ring, show (m+1+F:ℕ) = (F+1)+m from by ring]
    refine stepStar_trans (roundRep m 3 0 (F+1)) ?_
    refine stepStar_trans (tailF (0+2*m) F) ?_
    refine stepStar_trans (drainC ((0+2*m)+2) 0 F) ?_
    ring_nf; finish
  exact stepStar_stepPlus key (by simp only [ne_eq, Prod.mk.injEq]; omega)

/-- Macro from a `d ≡ 1 (mod 4)` canonical state to the next canonical state. -/
theorem macroT (m F : ℕ) :
    (⟨0,0,0,4*m+1,m+1+F⟩:Q) [fm]⊢⁺ ⟨0,0,0,4*(m+1)+3,(m+1)+1+(m+F)⟩ := by
  have key : (⟨0,0,0,4*m+1,m+1+F⟩:Q) [fm]⊢* ⟨0,0,0,4*(m+1)+3,(m+1)+1+(m+F)⟩ := by
    refine stepStar_trans (fill (4*m+1) 0 (m+1+F)) ?_
    rw [show (0+(4*m+1):ℕ) = 1+4*m from by ring, show (m+1+F:ℕ) = (F+1)+m from by ring]
    refine stepStar_trans (roundRep m 1 0 (F+1)) ?_
    refine stepStar_trans (tailT (0+2*m) F) ?_
    refine stepStar_trans (drainC (0+2*m) 2 F) ?_
    ring_nf; finish
  exact stepStar_stepPlus key (by simp only [ne_eq, Prod.mk.injEq]; omega)

/-- Canonical family, indexed by `(parity-of-index, m, slack)`. -/
def Cf : Bool × ℕ × ℕ → Q
  | (false, m, F) => ⟨0,0,0,4*m+3,m+1+F⟩
  | (true,  m, F) => ⟨0,0,0,4*m+1,m+1+F⟩

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨0,0,0,3,1⟩) (by execute fm 1)
  apply progress_nonhalt_simple (fm := fm) Cf (false, 0, 0)
  rintro ⟨bo, m, F⟩
  cases bo
  · exact ⟨(true, m+1, m+F), macroF m F⟩
  · exact ⟨(false, m+1, m+F), macroT m F⟩

end Sz23_694_unofficial_372
