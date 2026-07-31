import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #585: [8/45, 1617/2, 1/363, 5/7, 2/11]

Vector representation:
```
 3 -2 -1  0  0
-1  1  0  2  1
 0 -1  0  0 -2
 0  0  1 -1  0
 1  0  0  0 -1
```

This Fractran program doesn't halt.

The orbit funnels into the single-parameter canonical family `(0,0,0,12m+26,2m+1)`
(equivalently `(0,0,0,d,e)` with `e` odd and `d = 6e+20`), and each cycle sends the
counter `m ↦ 7m+12`, i.e. multiplies the size register roughly by `7`. One cycle
decomposes into five phases: (A) drain `d` into `c` via R4; (B) a pre-loop
`(0,0,c,0,e) ⊢* (0,0,c+2,0,e-2)` (R5,R2,R3,R4,R4) that shrinks the odd `e` down to `1`
while growing `c`; (C) a 7-step finalizer to `(3,0,c+1,2,1)`; (D) a growth loop
`(a+2,0,c+1,d,e) ⊢³ (a+3,0,c,d+4,e+2)` (R2,R2,R1) that consumes `c` while pumping
`a,d,e`; (E) a drain of `a` into `b,d,e` via R2; and (F) a drain of `b` via R3 that
lands on the next canonical state. Since the family is closed under this deterministic
macro and `c₀ = (1,0,0,0,0)` reaches `(0,0,0,86,11)`, the machine never halts.

Author: Claude (Opus 4.8)
Tokens used: 70364
-/

namespace Sz23_694_unofficial_585

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+2, c+1, d, e⟩ => some ⟨a+3, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d+2, e+1⟩
  | ⟨a, b+1, c, d, e+2⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a+1, b, c, d, e⟩
  | _ => none

def C : ℕ → Q := fun m ↦ ⟨0, 0, 0, 12*m+26, 2*m+1⟩

/-- Phase A: drain `d` into `c` via R4 (`a=b=0`). -/
theorem phaseA : ∀ k c d e, ((0, 0, c, d+k, e) : Q) [fm]⊢* (0, 0, c+k, d, e) := by
  intro k
  induction k with
  | zero => intro c d e; simp only [Nat.add_zero]; finish
  | succ k ih =>
    intro c d e
    rw [show d + (k+1) = (d+k) + 1 from by ring]
    step fm
    apply stepStar_trans (ih (c+1) d e)
    rw [show c + 1 + k = c + (k+1) from by ring]
    finish

/-- Phase B: pre-loop shrinking odd `e` to `1` while growing `c` (R5,R2,R3,R4,R4). -/
theorem preloop : ∀ k c, ((0, 0, c, 0, 2*k+1) : Q) [fm]⊢* (0, 0, c+2*k, 0, 1) := by
  intro k
  induction k with
  | zero => intro c; simp only [Nat.mul_zero, Nat.add_zero]; finish
  | succ k ih =>
    intro c
    rw [show 2*(k+1)+1 = (2*k+1)+2 from by ring]
    step fm; step fm; step fm; step fm; step fm
    apply stepStar_trans (ih (c+2))
    rw [show c + 2 + 2*k = c + 2*(k+1) from by ring]
    finish

/-- Phase C: 7-step finalizer into the growth loop. -/
theorem finalizer : ∀ c, ((0, 0, c, 0, 1) : Q) [fm]⊢* (3, 0, c+1, 2, 1) := by
  intro c
  step fm; step fm; step fm; step fm; step fm; step fm; step fm
  finish

/-- Phase D: growth loop consuming `c`, pumping `a,d,e` (R2,R2,R1 per round). -/
theorem growth : ∀ k a d e, ((a+2, 0, k, d, e) : Q) [fm]⊢* (a+2+k, 0, 0, d+4*k, e+2*k) := by
  intro k
  induction k with
  | zero => intro a d e; simp only [Nat.mul_zero, Nat.add_zero]; finish
  | succ k ih =>
    intro a d e
    step fm; step fm; step fm
    apply stepStar_trans (ih (a+1) (d+4) (e+2))
    rw [show a + 1 + 2 + k = a + 2 + (k+1) from by ring,
        show d + 4 + 4*k = d + 4*(k+1) from by ring,
        show e + 2 + 2*k = e + 2*(k+1) from by ring]
    finish

/-- Phase E: drain `a` into `b,d,e` via R2. -/
theorem drainA : ∀ k b d e, ((k, b, 0, d, e) : Q) [fm]⊢* (0, k+b, 0, d+2*k, e+k) := by
  intro k
  induction k with
  | zero => intro b d e; simp only [Nat.zero_add, Nat.mul_zero, Nat.add_zero]; finish
  | succ k ih =>
    intro b d e
    step fm
    apply stepStar_trans (ih (b+1) (d+2) (e+1))
    rw [show k + (b+1) = (k+1) + b from by ring,
        show d + 2 + 2*k = d + 2*(k+1) from by ring,
        show e + 1 + k = e + (k+1) from by ring]
    finish

/-- Phase F: drain `b` via R3, landing on the next canonical state. -/
theorem drainB : ∀ k d e, ((0, k, 0, d, e+2*k) : Q) [fm]⊢* (0, 0, 0, d, e) := by
  intro k
  induction k with
  | zero => intro d e; simp only [Nat.mul_zero, Nat.add_zero]; finish
  | succ k ih =>
    intro d e
    rw [show e + 2*(k+1) = (e+2*k) + 2 from by ring]
    step fm
    exact ih d e

/-- Full canonical→canonical macro, as a `⊢*`. -/
theorem macroStep : ∀ m, ((0, 0, 0, 12*m+26, 2*m+1) : Q) [fm]⊢* (0, 0, 0, 84*m+170, 14*m+25) := by
  intro m
  have h1 : ((0, 0, 0, 12*m+26, 2*m+1) : Q) [fm]⊢* (0, 0, 12*m+26, 0, 2*m+1) := by
    have h := phaseA (12*m+26) 0 0 (2*m+1)
    simpa only [Nat.zero_add] using h
  have h2 : ((0, 0, 12*m+26, 0, 2*m+1) : Q) [fm]⊢* (0, 0, 14*m+26, 0, 1) := by
    have h := preloop m (12*m+26)
    rw [show 12*m+26+2*m = 14*m+26 from by ring] at h
    exact h
  have h3 : ((0, 0, 14*m+26, 0, 1) : Q) [fm]⊢* (3, 0, 14*m+27, 2, 1) := by
    have h := finalizer (14*m+26)
    rw [show 14*m+26+1 = 14*m+27 from by ring] at h
    exact h
  have h4 : ((3, 0, 14*m+27, 2, 1) : Q) [fm]⊢* (14*m+30, 0, 0, 56*m+110, 28*m+55) := by
    have h := growth (14*m+27) 1 2 1
    rw [show 1+2+(14*m+27) = 14*m+30 from by ring,
        show 2+4*(14*m+27) = 56*m+110 from by ring,
        show 1+2*(14*m+27) = 28*m+55 from by ring] at h
    exact h
  have h5 : ((14*m+30, 0, 0, 56*m+110, 28*m+55) : Q) [fm]⊢* (0, 14*m+30, 0, 84*m+170, 42*m+85) := by
    have h := drainA (14*m+30) 0 (56*m+110) (28*m+55)
    rw [show (14*m+30)+0 = 14*m+30 from by ring,
        show (56*m+110)+2*(14*m+30) = 84*m+170 from by ring,
        show (28*m+55)+(14*m+30) = 42*m+85 from by ring] at h
    exact h
  have h6 : ((0, 14*m+30, 0, 84*m+170, 42*m+85) : Q) [fm]⊢* (0, 0, 0, 84*m+170, 14*m+25) := by
    have h := drainB (14*m+30) (84*m+170) (14*m+25)
    rw [show (14*m+25)+2*(14*m+30) = 42*m+85 from by ring] at h
    exact h
  exact stepStar_trans h1 (stepStar_trans h2 (stepStar_trans h3
    (stepStar_trans h4 (stepStar_trans h5 h6))))

/-- The macro as a `⊢⁺`. -/
theorem macroStepPlus : ∀ m, ((0, 0, 0, 12*m+26, 2*m+1) : Q) [fm]⊢⁺ (0, 0, 0, 84*m+170, 14*m+25) := by
  intro m
  apply stepStar_stepPlus (macroStep m)
  simp only [ne_eq, Prod.mk.injEq]
  omega

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := C 5) (by execute fm 104)
  apply progress_nonhalt_simple (fm := fm) C 5
  intro m
  refine ⟨7*m+12, ?_⟩
  show ((0, 0, 0, 12*m+26, 2*m+1) : Q) [fm]⊢⁺ (0, 0, 0, 12*(7*m+12)+26, 2*(7*m+12)+1)
  rw [show 12*(7*m+12)+26 = 84*m+170 from by ring,
      show 2*(7*m+12)+1 = 14*m+25 from by ring]
  exact macroStepPlus m

end Sz23_694_unofficial_585
