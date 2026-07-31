import BBfLean.FM
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# sz23_694_unofficial #252: [27/35, 5/66, 14/3, 11/7, 245/2]

Vector representation:
```
 0  3 -1 -1  0
-1 -1  1  0 -1
 1 -1  0  1  0
 0  0  0 -1  1
-1  0  1  2  0
```

This Fractran program doesn't halt.

The reachable canonical states have the form `⟨A, 0, 0, D, 0⟩` with `D ≥ 6` and
`A ≥ 7⌊D/6⌋ + 6`.  Each macro first pours `d` into `e` (`R4`), then runs
`⌊D/6⌋` descent super-rounds (`R5,R1,R1,R2×6`) that consume `(7,6)` from `(a,e)`
while building `c` by `5` per round, a short `R5,R1,R1,R2×r` tail (`r = D mod 6`)
that finishes draining `e` and seeds `b = 6`, an escalator (`R3,R1` per unit)
that pours `c` into `b`, and a final `R3` drain of `b` into `a` and `d`.  Writing
`D = 6t+r`, the successor is `⟨A+8t+r+2, 0, 0, 10t+r+4, 0⟩`, so both `A` and `D`
grow without bound and the invariant `A ≥ 7⌊D/6⌋+6` is preserved; the family is
closed, hence the machine never halts.

Author: Claude
Tokens used: 191697
-/

namespace Sz23_694_unofficial_252

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a, b+3, c, d, e⟩
  | ⟨a+1, b+1, c, d, e+1⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+1, b, c, d+1, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+1, d+2, e⟩
  | _ => none

/-!
## Phase primitives
-/

/-- Pour `d` into `e` via `R4`. -/
theorem drainD : ∀ D a e, (⟨a, 0, 0, D, e⟩ : Q) [fm]⊢* ⟨a, 0, 0, 0, e+D⟩ := by
  intro D; induction' D with D ih <;> intro a e
  · exists 0
  · step fm
    rw [show e+(D+1) = (e+1)+D from by ring]
    exact ih a (e+1)

/-- First descent round (starting from `c = 0`): `R5,R1,R2,R1,R2×5`. -/
theorem descentFirst (a e : ℕ) : (⟨a+7, 0, 0, 0, e+6⟩ : Q) [fm]⊢⁺ ⟨a, 0, 5, 0, e⟩ := by
  step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm
  finish

/-- A descent super-round (with `c ≥ 1`): `R5,R1,R1,R2×6`, `(a,e) ↦ (a-7,e-6)`, `c += 5`. -/
theorem descentUnit (a c e : ℕ) : (⟨a+7, 0, c+1, 0, e+6⟩ : Q) [fm]⊢* ⟨a, 0, c+6, 0, e⟩ := by
  step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm; step fm
  finish

/-- Chain of `n` descent super-rounds. -/
theorem descentChain : ∀ n a c e,
    (⟨a+7*n, 0, c+1, 0, e+6*n⟩ : Q) [fm]⊢* ⟨a, 0, c+1+5*n, 0, e⟩ := by
  intro n; induction' n with n ih <;> intro a c e
  · rw [show a+7*0 = a from by ring, show e+6*0 = e from by ring,
        show c+1+5*0 = c+1 from by ring]; exists 0
  · rw [show a+7*(n+1) = (a+7*n)+7 from by ring,
        show e+6*(n+1) = (e+6*n)+6 from by ring]
    apply stepStar_trans (descentUnit (a+7*n) c (e+6*n))
    rw [show c+6 = (c+5)+1 from by ring, show c+1+5*(n+1) = (c+5)+1+5*n from by ring]
    exact ih a (c+5) e

/-- Full descent: `⌊D/6⌋ = t+1` super-rounds. -/
theorem descentFull : ∀ s a e,
    (⟨a+7*(s+1), 0, 0, 0, e+6*(s+1)⟩ : Q) [fm]⊢⁺ ⟨a, 0, 5*(s+1), 0, e⟩ := by
  intro s a e
  have hf := descentFirst (a+7*s) (e+6*s)
  rw [show (a+7*s)+7 = a+7*(s+1) from by ring,
      show (e+6*s)+6 = e+6*(s+1) from by ring] at hf
  have hc := descentChain s a 4 e
  rw [show (4:ℕ)+1 = 5 from by ring, show (4:ℕ)+1+5*s = 5*(s+1) from by ring] at hc
  exact stepPlus_stepStar_stepPlus hf hc

/-- Tail opening: `R5,R1,R1` seeds `b = 6` while shifting one unit of `c`. -/
theorem tailOpen (a C e : ℕ) : (⟨a+1, 0, C+1, 0, e⟩ : Q) [fm]⊢* ⟨a, 6, C, 0, e⟩ := by
  step fm; step fm; step fm; finish

/-- Drain the residual `e` via `R2` (used only for `r` steps, `r < 6`). -/
theorem r2chain : ∀ r a b C, (⟨a+r, b+r, C, 0, r⟩ : Q) [fm]⊢* ⟨a, b, C+r, 0, 0⟩ := by
  intro r; induction' r with r ih <;> intro a b C
  · rw [show a+0 = a from by ring, show b+0 = b from by ring, show C+0 = C from by ring]
    exists 0
  · rw [show a+(r+1) = (a+r)+1 from by ring, show b+(r+1) = (b+r)+1 from by ring]
    step fm
    rw [show C+(r+1) = (C+1)+r from by ring]
    exact ih a b (C+1)

/-- Escalator: `R3,R1` per unit pours `c` into `b` (and one into `a`). -/
theorem escalator : ∀ C a b, (⟨a, b+1, C, 0, 0⟩ : Q) [fm]⊢* ⟨a+C, b+1+2*C, 0, 0, 0⟩ := by
  intro C; induction' C with C ih <;> intro a b
  · rw [show a+0 = a from by ring, show b+1+2*0 = b+1 from by ring]; exists 0
  · step fm; step fm
    rw [show a+(C+1) = (a+1)+C from by ring, show b+1+2*(C+1) = (b+2)+1+2*C from by ring]
    exact ih (a+1) (b+2)

/-- Final drain: `R3` pours `b` into `a` and `d`. -/
theorem finalDrain : ∀ B a d, (⟨a, B, 0, d, 0⟩ : Q) [fm]⊢* ⟨a+B, 0, 0, d+B, 0⟩ := by
  intro B; induction' B with B ih <;> intro a d
  · rw [show a+0 = a from by ring, show d+0 = d from by ring]; exists 0
  · step fm
    rw [show a+(B+1) = (a+1)+B from by ring, show d+(B+1) = (d+1)+B from by ring]
    exact ih (a+1) (d+1)

/-- Escalator followed by final drain, from a `⟨a, b+1, C, 0, 0⟩` state. -/
theorem escFinal (a b C : ℕ) :
    (⟨a, b+1, C, 0, 0⟩ : Q) [fm]⊢* ⟨a+b+1+3*C, 0, 0, b+1+2*C, 0⟩ := by
  have e1 := escalator C a b
  have e2 := finalDrain (b+1+2*C) (a+C) 0
  rw [show (0:ℕ)+(b+1+2*C) = b+1+2*C from by ring,
      show (a+C)+(b+1+2*C) = a+b+1+3*C from by ring] at e2
  exact stepStar_trans e1 e2

/-!
## Canonical macro transition
-/

/-- One canonical step: `⟨A,0,0,D,0⟩ ⊢⁺ ⟨A+8t+r+2,0,0,10t+r+4,0⟩`, with `D = 6(s+1)+r`,
    `A = 7(s+1)+6+g` and `t = s+1`. -/
theorem macroStep (s g r : ℕ) (hr : r < 6) :
    (⟨7*s+13+g, 0, 0, 6*s+6+r, 0⟩ : Q) [fm]⊢⁺ ⟨15*s+g+r+23, 0, 0, 10*s+r+14, 0⟩ := by
  -- drain d into e
  have h0 : (⟨7*s+13+g, 0, 0, 6*s+6+r, 0⟩ : Q) [fm]⊢* ⟨7*s+13+g, 0, 0, 0, 6*s+6+r⟩ := by
    have := drainD (6*s+6+r) (7*s+13+g) 0
    rwa [show (0:ℕ)+(6*s+6+r) = 6*s+6+r from by ring] at this
  -- descent
  have h1 : (⟨7*s+13+g, 0, 0, 0, 6*s+6+r⟩ : Q) [fm]⊢⁺ ⟨6+g, 0, 5*s+5, 0, r⟩ := by
    have := descentFull s (6+g) r
    rwa [show (6+g)+7*(s+1) = 7*s+13+g from by ring,
         show r+6*(s+1) = 6*s+6+r from by ring,
         show 5*(s+1) = 5*s+5 from by ring] at this
  -- tail opening
  have h2 : (⟨6+g, 0, 5*s+5, 0, r⟩ : Q) [fm]⊢* ⟨5+g, 6, 5*s+4, 0, r⟩ := by
    have := tailOpen (5+g) (5*s+4) r
    rwa [show (5+g)+1 = 6+g from by ring, show (5*s+4)+1 = 5*s+5 from by ring] at this
  have hmid : (⟨7*s+13+g, 0, 0, 6*s+6+r, 0⟩ : Q) [fm]⊢⁺ ⟨5+g, 6, 5*s+4, 0, r⟩ :=
    stepPlus_stepStar_stepPlus (stepStar_stepPlus_stepPlus h0 h1) h2
  refine stepPlus_stepStar_stepPlus hmid ?_
  -- finish, dispatched on r
  interval_cases r
  · -- r = 0
    have h := escFinal (5+g) 5 (5*s+4)
    rwa [show (5+g)+5+1+3*(5*s+4) = 15*s+g+23 from by ring,
         show (5:ℕ)+1+2*(5*s+4) = 10*s+14 from by ring] at h
  · -- r = 1
    have t := r2chain 1 (4+g) 5 (5*s+4)
    rw [show (4+g)+1 = 5+g from by ring, show (5:ℕ)+1 = 6 from by ring,
        show (5*s+4)+1 = 5*s+5 from by ring] at t
    apply stepStar_trans t
    have h := escFinal (4+g) 4 (5*s+5)
    rwa [show (4+g)+4+1+3*(5*s+5) = 15*s+g+24 from by ring,
         show (4:ℕ)+1+2*(5*s+5) = 10*s+15 from by ring] at h
  · -- r = 2
    have t := r2chain 2 (3+g) 4 (5*s+4)
    rw [show (3+g)+2 = 5+g from by ring, show (4:ℕ)+2 = 6 from by ring,
        show (5*s+4)+2 = 5*s+6 from by ring] at t
    apply stepStar_trans t
    have h := escFinal (3+g) 3 (5*s+6)
    rwa [show (3+g)+3+1+3*(5*s+6) = 15*s+g+25 from by ring,
         show (3:ℕ)+1+2*(5*s+6) = 10*s+16 from by ring] at h
  · -- r = 3
    have t := r2chain 3 (2+g) 3 (5*s+4)
    rw [show (2+g)+3 = 5+g from by ring, show (3:ℕ)+3 = 6 from by ring,
        show (5*s+4)+3 = 5*s+7 from by ring] at t
    apply stepStar_trans t
    have h := escFinal (2+g) 2 (5*s+7)
    rwa [show (2+g)+2+1+3*(5*s+7) = 15*s+g+26 from by ring,
         show (2:ℕ)+1+2*(5*s+7) = 10*s+17 from by ring] at h
  · -- r = 4
    have t := r2chain 4 (1+g) 2 (5*s+4)
    rw [show (1+g)+4 = 5+g from by ring, show (2:ℕ)+4 = 6 from by ring,
        show (5*s+4)+4 = 5*s+8 from by ring] at t
    apply stepStar_trans t
    have h := escFinal (1+g) 1 (5*s+8)
    rwa [show (1+g)+1+1+3*(5*s+8) = 15*s+g+27 from by ring,
         show (1:ℕ)+1+2*(5*s+8) = 10*s+18 from by ring] at h
  · -- r = 5
    have t := r2chain 5 g 1 (5*s+4)
    rw [show g+5 = 5+g from by ring, show (1:ℕ)+5 = 6 from by ring,
        show (5*s+4)+5 = 5*s+9 from by ring] at t
    apply stepStar_trans t
    have h := escFinal g 0 (5*s+9)
    rwa [show g+0+1+3*(5*s+9) = 15*s+g+28 from by ring,
         show (0:ℕ)+1+2*(5*s+9) = 10*s+19 from by ring] at h

/-!
## Non-halting
-/

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨21, 0, 0, 16, 0⟩ : Q)) (by unfold c₀; execute fm 80)
  apply progress_nonhalt (fun q => ∃ A D, q = (⟨A, 0, 0, D, 0⟩ : Q) ∧ 6 ≤ D ∧ A ≥ 7*(D/6)+6)
  · rintro q ⟨A, D, rfl, hD, hA⟩
    obtain ⟨s, r, hr, rfl⟩ : ∃ s r, r < 6 ∧ D = 6*s+6+r :=
      ⟨D/6-1, D%6, by omega, by omega⟩
    obtain ⟨g, rfl⟩ : ∃ g, A = 7*s+13+g := ⟨A-(7*s+13), by omega⟩
    exact ⟨⟨15*s+g+r+23, 0, 0, 10*s+r+14, 0⟩,
      ⟨15*s+g+r+23, 10*s+r+14, rfl, by omega, by omega⟩, macroStep s g r hr⟩
  · exact ⟨21, 16, rfl, by omega, by omega⟩

end Sz23_694_unofficial_252
