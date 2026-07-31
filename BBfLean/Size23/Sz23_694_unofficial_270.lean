import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #270: [315/2, 8/275, 1/245, 11/3, 2/7]

Vector representation:
```
-1  2  1  1  0
 3  0 -2  0 -1
 0  0 -1 -2  0
 0 -1  0  0  1
 1  0  0 -1  0
```

This Fractran program doesn't halt.

This machine is matrix-similar to the already-proven holdout #149 (`[126/5, 125/539,
1/28, 11/3, 5/2]`) under the register 3-cycle `a→d→c→a` (with `b,e` fixed), which carries
the whole dynamics across in exact lock-step. The orbit funnels into the single-parameter
canonical family `(0,0,0,1,E)` with `E` even, and each cycle multiplies the size register
by roughly `7`: the macro `(0,0,0,1,E) ⊢⁺ (0,0,0,1,7E+12)`. One cycle decomposes into a
fixed 10-step bootstrap to `(0,8,3,4,E+1)`, a growth loop
`(0,b,c+2,d,n) ⊢* (0,b+6n,c+2+n,d+3n,0)` that consumes `e` while pumping `b,c,d`, a drain
of `c` via R3, a drain of `b` into `e` via R4, and a small R5/R1/R3/R4 loop that brings
`d` back down to `1`. Since the family is closed under this deterministic macro and
`c₀ = (1,0,0,0,0)` reaches `(0,0,0,1,96)`, the machine never halts.

Author: Claude (Opus 4.8)
Tokens used: 65819
-/

namespace Sz23_694_unofficial_270

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+2, c+1, d+1, e⟩
  | ⟨a, b, c+2, d, e+1⟩ => some ⟨a+3, b, c, d, e⟩
  | ⟨a, b, c+1, d+2, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a+1, b, c, d, e⟩
  | _ => none

def C : ℕ → Q := fun m ↦ ⟨0, 0, 0, 1, 2*m+2⟩

/-- 10-step bootstrap into the growth loop. -/
theorem boot : ∀ m, ((0, 0, 0, 1, 2*m+2) : Q) [fm]⊢* (0, 8, 3, 4, 2*m+3) := by
  intro m
  execute fm 10

/-- Growth loop: each round consumes one from `e` and pumps `b,c,d`. -/
theorem growth : ∀ n b c d, ((0, b, c+2, d, n) : Q) [fm]⊢* (0, b+6*n, c+2+n, d+3*n, 0) := by
  intro n
  induction n with
  | zero => intro b c d; simp only [Nat.mul_zero, Nat.add_zero]; finish
  | succ n ih =>
    intro b c d
    step fm; step fm; step fm; step fm
    apply stepStar_trans (ih (b+6) (c+1) (d+3))
    ring_nf; finish

/-- Explicit R3 step (needed because the matcher stalls on the symbolic `c` register). -/
theorem stepR3 : ∀ b c d, ((0, b, c+1, d+2, 0) : Q) [fm]⊢ (0, b, c, d, 0) := by
  intro b c d; cases c <;> rfl

/-- Drain `c` down to `0` via R3, each step subtracting `1` from `c` and `2` from `d`. -/
theorem drainc : ∀ k b d, ((0, b, k, d + 2*k, 0) : Q) [fm]⊢* (0, b, 0, d, 0) := by
  intro k
  induction k with
  | zero => intro b d; simp only [Nat.mul_zero, Nat.add_zero]; finish
  | succ k ih =>
    intro b d
    rw [show d + 2*(k+1) = (d + 2*k) + 2 from by ring]
    apply stepStar_trans (step_stepStar (stepR3 b k (d+2*k)))
    exact ih b d

/-- Drain `b` into `e` via R4. -/
theorem drainb : ∀ k d e, ((0, k, 0, d, e) : Q) [fm]⊢* (0, 0, 0, d, e+k) := by
  intro k
  induction k with
  | zero => intro d e; simp only [Nat.add_zero]; finish
  | succ k ih =>
    intro d e
    step fm
    apply stepStar_trans (ih d (e+1))
    ring_nf; finish

/-- Small loop bringing an odd `d` down to `1` while adding to `e`. -/
theorem loop : ∀ k e, ((0, 0, 0, 2*k+1, e) : Q) [fm]⊢* (0, 0, 0, 1, e+2*k) := by
  intro k
  induction k with
  | zero => intro e; simp only [Nat.mul_zero, Nat.add_zero]; finish
  | succ k ih =>
    intro e
    rw [show 2*(k+1)+1 = (2*k+1)+2 from by ring]
    step fm; step fm; step fm; step fm; step fm
    apply stepStar_trans (ih (e+2))
    ring_nf; finish

/-- Full canonical→canonical macro, as a `⊢*`. -/
theorem macroStep : ∀ m, ((0, 0, 0, 1, 2*m+2) : Q) [fm]⊢* (0, 0, 0, 1, 14*m+26) := by
  intro m
  have h1 := boot m
  have h2 : ((0, 8, 3, 4, 2*m+3) : Q) [fm]⊢* (0, 12*m+26, 2*m+6, 6*m+13, 0) := by
    have h := growth (2*m+3) 8 1 4
    rw [show (8:ℕ)+6*(2*m+3) = 12*m+26 from by ring,
        show (1:ℕ)+2+(2*m+3) = 2*m+6 from by ring,
        show (4:ℕ)+3*(2*m+3) = 6*m+13 from by ring] at h
    exact h
  have h3 : ((0, 12*m+26, 2*m+6, 6*m+13, 0) : Q) [fm]⊢* (0, 12*m+26, 0, 2*m+1, 0) := by
    have h := drainc (2*m+6) (12*m+26) (2*m+1)
    rw [show (2*m+1) + 2*(2*m+6) = 6*m+13 from by ring] at h
    exact h
  have h4 : ((0, 12*m+26, 0, 2*m+1, 0) : Q) [fm]⊢* (0, 0, 0, 2*m+1, 12*m+26) := by
    have h := drainb (12*m+26) (2*m+1) 0
    rw [show (0:ℕ)+(12*m+26) = 12*m+26 from by ring] at h
    exact h
  have h5 : ((0, 0, 0, 2*m+1, 12*m+26) : Q) [fm]⊢* (0, 0, 0, 1, 14*m+26) := by
    have h := loop m (12*m+26)
    rw [show (12*m+26)+2*m = 14*m+26 from by ring] at h
    exact h
  exact stepStar_trans h1 (stepStar_trans h2 (stepStar_trans h3 (stepStar_trans h4 h5)))

/-- The macro as a `⊢⁺`. -/
theorem macroStepPlus : ∀ m, ((0, 0, 0, 1, 2*m+2) : Q) [fm]⊢⁺ (0, 0, 0, 1, 14*m+26) := by
  intro m
  apply stepStar_stepPlus (macroStep m)
  simp only [ne_eq, Prod.mk.injEq]
  omega

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := C 47) (by execute fm 215)
  apply progress_nonhalt_simple (fm := fm) C 47
  intro m
  refine ⟨7*m+12, ?_⟩
  show ((0, 0, 0, 1, 2*m+2) : Q) [fm]⊢⁺ (0, 0, 0, 1, 2*(7*m+12)+2)
  rw [show 2*(7*m+12)+2 = 14*m+26 from by ring]
  exact macroStepPlus m

end Sz23_694_unofficial_270
