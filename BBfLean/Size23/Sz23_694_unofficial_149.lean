import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #149: [126/5, 125/539, 1/28, 11/3, 5/2]

Vector representation:
```
 1  2 -1  1  0
 0  0  3 -2 -1
-2  0  0 -1  0
 0 -1  0  0  1
-1  0  1  0  0
```

This Fractran program doesn't halt.

The orbit funnels into the single-parameter canonical family `(1,0,0,0,E)` with `E`
even, and each cycle multiplies the size register by roughly `7`: the macro
`(1,0,0,0,E) ⊢⁺ (1,0,0,0,7E+12)`. One cycle decomposes into a fixed 10-step
bootstrap to `(4,8,0,3,E+1)`, a growth loop
`(a,b,0,d+2,n) ⊢* (a+3n,b+6n,0,d+2+n,0)` that consumes `e` while pumping `a,b,d`, a
drain of `d` via R3, a drain of `b` into `e` via R4, and a small R5/R1/R3/R4 loop that
brings `a` back down to `1`. Since the family is closed under this deterministic macro
and `c₀ = (1,0,0,0,0)` reaches `(1,0,0,0,96)`, the machine never halts.

Author: Claude (Opus 4.8)
Tokens used: 113745
-/

namespace Sz23_694_unofficial_149

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+1, b+2, c, d+1, e⟩
  | ⟨a, b, c, d+2, e+1⟩ => some ⟨a, b, c+3, d, e⟩
  | ⟨a+2, b, c, d+1, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | _ => none

def C : ℕ → Q := fun m ↦ ⟨1, 0, 0, 0, 2*m+2⟩

/-- 10-step bootstrap into the growth loop. -/
theorem boot : ∀ m, ((1, 0, 0, 0, 2*m+2) : Q) [fm]⊢* (4, 8, 0, 3, 2*m+3) := by
  intro m
  execute fm 10

/-- Growth loop: each round consumes one from `e` and pumps `a,b,d`. -/
theorem growth : ∀ n a b d, ((a, b, 0, d+2, n) : Q) [fm]⊢* (a+3*n, b+6*n, 0, d+2+n, 0) := by
  intro n
  induction n with
  | zero => intro a b d; simp only [Nat.mul_zero, Nat.add_zero]; finish
  | succ n ih =>
    intro a b d
    step fm; step fm; step fm; step fm
    apply stepStar_trans (ih (a+3) (b+6) (d+1))
    ring_nf; finish

/-- Drain `d` down to `0` via R3, each step subtracting `2` from `a` and `1` from `d`. -/
theorem drain_d : ∀ k a b, ((a + 2*k, b, 0, k, 0) : Q) [fm]⊢* (a, b, 0, 0, 0) := by
  intro k
  induction k with
  | zero => intro a b; simp only [Nat.mul_zero, Nat.add_zero]; finish
  | succ k ih =>
    intro a b
    rw [show a + 2*(k+1) = (a + 2*k) + 2 from by ring]
    step fm
    exact ih a b

/-- Drain `b` into `e` via R4. -/
theorem drain_b : ∀ k a e, ((a, k, 0, 0, e) : Q) [fm]⊢* (a, 0, 0, 0, e+k) := by
  intro k
  induction k with
  | zero => intro a e; simp only [Nat.add_zero]; finish
  | succ k ih =>
    intro a e
    step fm
    apply stepStar_trans (ih a (e+1))
    ring_nf; finish

/-- Small loop bringing an odd `a` down to `1` while adding to `e`. -/
theorem loop : ∀ k e, ((2*k+1, 0, 0, 0, e) : Q) [fm]⊢* (1, 0, 0, 0, e+2*k) := by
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
theorem macroStep : ∀ m, ((1, 0, 0, 0, 2*m+2) : Q) [fm]⊢* (1, 0, 0, 0, 14*m+26) := by
  intro m
  have h1 := boot m
  have h2 : ((4, 8, 0, 3, 2*m+3) : Q) [fm]⊢* (6*m+13, 12*m+26, 0, 2*m+6, 0) := by
    have h := growth (2*m+3) 4 8 1
    rw [show (4:ℕ)+3*(2*m+3) = 6*m+13 from by ring,
        show (8:ℕ)+6*(2*m+3) = 12*m+26 from by ring,
        show (1:ℕ)+2+(2*m+3) = 2*m+6 from by ring] at h
    exact h
  have h3 : ((6*m+13, 12*m+26, 0, 2*m+6, 0) : Q) [fm]⊢* (2*m+1, 12*m+26, 0, 0, 0) := by
    have h := drain_d (2*m+6) (2*m+1) (12*m+26)
    rw [show (2*m+1) + 2*(2*m+6) = 6*m+13 from by ring] at h
    exact h
  have h4 : ((2*m+1, 12*m+26, 0, 0, 0) : Q) [fm]⊢* (2*m+1, 0, 0, 0, 12*m+26) := by
    have h := drain_b (12*m+26) (2*m+1) 0
    rw [show (0:ℕ)+(12*m+26) = 12*m+26 from by ring] at h
    exact h
  have h5 : ((2*m+1, 0, 0, 0, 12*m+26) : Q) [fm]⊢* (1, 0, 0, 0, 14*m+26) := by
    have h := loop m (12*m+26)
    rw [show (12*m+26)+2*m = 14*m+26 from by ring] at h
    exact h
  exact stepStar_trans h1 (stepStar_trans h2 (stepStar_trans h3 (stepStar_trans h4 h5)))

/-- The macro as a `⊢⁺`. -/
theorem macroStepPlus : ∀ m, ((1, 0, 0, 0, 2*m+2) : Q) [fm]⊢⁺ (1, 0, 0, 0, 14*m+26) := by
  intro m
  apply stepStar_stepPlus (macroStep m)
  simp only [ne_eq, Prod.mk.injEq]
  omega

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := C 47) (by execute fm 216)
  apply progress_nonhalt_simple (fm := fm) C 47
  intro m
  refine ⟨7*m+12, ?_⟩
  show ((1, 0, 0, 0, 2*m+2) : Q) [fm]⊢⁺ (1, 0, 0, 0, 2*(7*m+12)+2)
  rw [show 2*(7*m+12)+2 = 14*m+26 from by ring]
  exact macroStepPlus m

end Sz23_694_unofficial_149
