import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #246: [27/175, 1210/3, 1/20, 7/11, 3/2]

Vector representation:
```
 0  3 -2 -1  0
 1 -1  1  0  2
-2  0 -1  0  0
 0  0  0  1 -1
-1  1  0  0  0
```

This Fractran program doesn't halt.

This machine is matrix-similar to the already-proven holdout #149 (`[126/5, 125/539,
1/28, 11/3, 5/2]`) under the register relabeling that carries the growing register into
`d`; the R1/R2 priority swap only reorders the micro-trajectory. The orbit funnels into
the single-parameter canonical family `(1,0,0,D,0)` with `D` even, and each cycle
multiplies the size register by roughly `7`: the macro `(1,0,0,D,0) ⊢⁺ (1,0,0,7D+12,0)`.
One cycle is a fixed 6-step bootstrap to `(1,0,2,D+2,2)`, a growth loop
`(a,b,2,n,e) ⊢* (a+2n,b+n,2,0,e+4n)` that consumes `d` while pumping `a,b,e`, a drain of
`b` into `a,c,e` via R2, a drain of `c` via R3 (halving `a`), a transfer of `e` into `d`
via R4, and a small R5/R2/R3/R4 loop bringing `a` back down to `1`. Since the family is
closed under this deterministic macro and `c₀ = (1,0,0,0,0)` reaches `(1,0,0,96,0)`, the
machine never halts.

Author: Claude (Opus 4.8)
Tokens used: 96929
-/

namespace Sz23_694_unofficial_246

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b, c+2, d+1, e⟩ => some ⟨a, b+3, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+1, b, c+1, d, e+2⟩
  | ⟨a+2, b, c+1, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d, e⟩
  | _ => none

def C : ℕ → Q := fun m ↦ ⟨1, 0, 0, 2*m+2, 0⟩

/-- 6-step bootstrap into the growth loop. -/
theorem boot : ∀ m, ((1, 0, 0, 2*m+2, 0) : Q) [fm]⊢* (1, 0, 2, 2*m+4, 2) := by
  intro m
  execute fm 6

/-- Growth loop: each round consumes one from `d` and pumps `a,b,e`. -/
theorem growth : ∀ n a b e, ((a, b, 2, n, e) : Q) [fm]⊢* (a+2*n, b+n, 2, 0, e+4*n) := by
  intro n
  induction n with
  | zero => intro a b e; simp only [Nat.mul_zero, Nat.add_zero]; finish
  | succ n ih =>
    intro a b e
    step fm; step fm; step fm
    apply stepStar_trans (ih (a+2) (b+1) (e+4))
    ring_nf; finish

/-- Drain `b` into `a,c,e` via R2 (with `d = 0`, so R1 never fires). -/
theorem drainb : ∀ k a c e, ((a, k, c, 0, e) : Q) [fm]⊢* (a+k, 0, c+k, 0, e+2*k) := by
  intro k
  induction k with
  | zero => intro a c e; simp only [Nat.add_zero, Nat.mul_zero]; finish
  | succ k ih =>
    intro a c e
    step fm
    apply stepStar_trans (ih (a+1) (c+1) (e+2))
    ring_nf; finish

/-- Explicit R3 step (needed because the matcher stalls on the symbolic `c` register). -/
theorem stepR3 : ∀ a c e, ((a+2, 0, c+1, 0, e) : Q) [fm]⊢ (a, 0, c, 0, e) := by
  intro a c e; cases c <;> rfl

/-- Drain `c` via R3, each step subtracting `2` from `a` and `1` from `c`. -/
theorem drainc : ∀ k a c e, ((a + 2*k, 0, c+k, 0, e) : Q) [fm]⊢* (a, 0, c, 0, e) := by
  intro k
  induction k with
  | zero => intro a c e; simp only [Nat.mul_zero, Nat.add_zero]; finish
  | succ k ih =>
    intro a c e
    rw [show a + 2*(k+1) = (a + 2*k) + 2 from by ring,
        show c + (k+1) = (c + k) + 1 from by ring]
    apply stepStar_trans (step_stepStar (stepR3 (a+2*k) (c+k) e))
    exact ih a c e

/-- Transfer `e` into `d` via R4. -/
theorem transfer : ∀ k a d, ((a, 0, 0, d, k) : Q) [fm]⊢* (a, 0, 0, d+k, 0) := by
  intro k
  induction k with
  | zero => intro a d; simp only [Nat.add_zero]; finish
  | succ k ih =>
    intro a d
    step fm
    apply stepStar_trans (ih a (d+1))
    ring_nf; finish

/-- One return-loop block: `R5,R2,R3,R4,R4` brings `a` down by `2`, `d` up by `2`. -/
theorem block : ∀ a d, ((a+2, 0, 0, d, 0) : Q) [fm]⊢* (a, 0, 0, d+2, 0) := by
  intro a d
  execute fm 5

/-- Return loop bringing an odd `a` down to `1` while adding to `d`. -/
theorem retloop : ∀ k d, ((2*k+1, 0, 0, d, 0) : Q) [fm]⊢* (1, 0, 0, d+2*k, 0) := by
  intro k
  induction k with
  | zero => intro d; simp only [Nat.mul_zero, Nat.add_zero]; finish
  | succ k ih =>
    intro d
    rw [show 2*(k+1)+1 = (2*k+1)+2 from by ring]
    apply stepStar_trans (block (2*k+1) d)
    have h := ih (d+2)
    rw [show (d+2)+2*k = d+2*(k+1) from by ring] at h
    exact h

/-- Full canonical→canonical macro, as a `⊢*`. -/
theorem macroStep : ∀ m, ((1, 0, 0, 2*m+2, 0) : Q) [fm]⊢* (1, 0, 0, 14*m+26, 0) := by
  intro m
  have h1 := boot m
  have h2 : ((1, 0, 2, 2*m+4, 2) : Q) [fm]⊢* (4*m+9, 2*m+4, 2, 0, 8*m+18) := by
    have h := growth (2*m+4) 1 0 2
    rw [show (1:ℕ)+2*(2*m+4) = 4*m+9 from by ring,
        show (0:ℕ)+(2*m+4) = 2*m+4 from by ring,
        show (2:ℕ)+4*(2*m+4) = 8*m+18 from by ring] at h
    exact h
  have h3 : ((4*m+9, 2*m+4, 2, 0, 8*m+18) : Q) [fm]⊢* (6*m+13, 0, 2*m+6, 0, 12*m+26) := by
    have h := drainb (2*m+4) (4*m+9) 2 (8*m+18)
    rw [show (4*m+9)+(2*m+4) = 6*m+13 from by ring,
        show (2:ℕ)+(2*m+4) = 2*m+6 from by ring,
        show (8*m+18)+2*(2*m+4) = 12*m+26 from by ring] at h
    exact h
  have h4 : ((6*m+13, 0, 2*m+6, 0, 12*m+26) : Q) [fm]⊢* (2*m+1, 0, 0, 0, 12*m+26) := by
    have h := drainc (2*m+6) (2*m+1) 0 (12*m+26)
    rw [show (2*m+1) + 2*(2*m+6) = 6*m+13 from by ring,
        show (0:ℕ)+(2*m+6) = 2*m+6 from by ring] at h
    exact h
  have h5 : ((2*m+1, 0, 0, 0, 12*m+26) : Q) [fm]⊢* (2*m+1, 0, 0, 12*m+26, 0) := by
    have h := transfer (12*m+26) (2*m+1) 0
    rw [show (0:ℕ)+(12*m+26) = 12*m+26 from by ring] at h
    exact h
  have h6 : ((2*m+1, 0, 0, 12*m+26, 0) : Q) [fm]⊢* (1, 0, 0, 14*m+26, 0) := by
    have h := retloop m (12*m+26)
    rw [show (12*m+26)+2*m = 14*m+26 from by ring] at h
    exact h
  exact stepStar_trans h1 (stepStar_trans h2 (stepStar_trans h3
    (stepStar_trans h4 (stepStar_trans h5 h6))))

/-- The macro as a `⊢⁺`. -/
theorem macroStepPlus : ∀ m, ((1, 0, 0, 2*m+2, 0) : Q) [fm]⊢⁺ (1, 0, 0, 14*m+26, 0) := by
  intro m
  apply stepStar_stepPlus (macroStep m)
  simp only [ne_eq, Prod.mk.injEq]
  omega

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := C 47) (by execute fm 216)
  apply progress_nonhalt_simple (fm := fm) C 47
  intro m
  refine ⟨7*m+12, ?_⟩
  show ((1, 0, 0, 2*m+2, 0) : Q) [fm]⊢⁺ (1, 0, 0, 2*(7*m+12)+2, 0)
  rw [show 2*(7*m+12)+2 = 14*m+26 from by ring]
  exact macroStepPlus m

end Sz23_694_unofficial_246
