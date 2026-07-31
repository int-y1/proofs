import BBfLean.FM
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# sz23_694_unofficial #169: [14/15, 27/22, 625/2, 11/7, 3/5]

Vector representation:
```
 1 -1 -1  1  0
-1  3  0  0 -1
-1  0  4  0  0
 0  0  0 -1  1
 0  1 -1  0  0
```

This Fractran program doesn't halt. The reachable orbit passes through canonical
states `(0,0,c,d,0)` with `d+2 ≤ c ≤ 3d+2`, and each such state reaches the next
canonical state via a clean macro `(c,d) ↦ (c+5d+2, 3d+1)`. The `d` register
triples (`d ↦ 3d+1`), so the orbit grows without bound. Each round drains `d` into
`e` (rule R4), opens with `R5,R1`, then runs `⌊(c-2)/3⌋` interleaved `R2,R1,R1,R1`
blocks (each moving `-3` from `c`, `+3` to `d`, `-1` from `e`, `+2` to `a`), a short
`c`-remainder tail dispatched on `c mod 3`, an `R2` drain of the leftover `e`, and a
final `R3/R1` flush (`c += 4a+3b`, `d += b`). The invariant `d+2 ≤ c ≤ 3d+2` is
preserved (`c+5d+2 ≥ 3d+3 = d'+2` and `c+5d+2 ≤ 4d+3 ≤ 9d+5 = 3d'+2`), so the family
is closed and the machine never halts. Only the very first canonical state `(6,1)`
lies outside the family, so the bootstrap runs 14 steps to reach `(13,4)`.

Author: Claude Code (Opus 4.8)
Tokens used: 158922
-/

namespace Sz23_694_unofficial_169

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+1, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e+1⟩ => some ⟨a, b+3, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+4, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b+1, c, d, e⟩
  | _ => none

/-! ## Phase lemmas -/

/-- Phase A: drain register `d` into register `e` (rule R4). -/
theorem phaseA : ∀ D c e, ((0,0,c,D,e):Q) [fm]⊢* (0,0,c,0,e+D) := by
  intro D; induction' D with D ih <;> intro c e
  · finish
  · step fm
    rw [show e+(D+1) = (e+1)+D from by ring]
    exact ih c (e+1)

/-- Opener: `R5` then `R1` seeds the first block. -/
theorem opener : ∀ C E, ((0,0,C+2,0,E):Q) [fm]⊢* (1,0,C,1,E) := by
  intro C E; step fm; step fm; finish

/-- One `R2,R1,R1,R1` block: `-1` from `e`, `-3` from `c`, `+3` on `d`, `+2` on `a`. -/
theorem blockOne : ∀ a C d E, ((a+1,0,C+3,d,E+1):Q) [fm]⊢* (a+3,0,C,d+3,E) := by
  intro a C d E; step fm; step fm; step fm; step fm; finish

/-- `k` blocks of `R2,R1,R1,R1`. -/
theorem blockChain : ∀ k a C d E,
    ((a+1,0,C+3*k,d,E+k):Q) [fm]⊢* (a+2*k+1,0,C,d+3*k,E) := by
  intro k; induction' k with k ih <;> intro a C d E
  · finish
  · rw [show C+3*(k+1) = (C+3*k)+3 from by ring, show E+(k+1) = (E+k)+1 from by ring,
        show a+2*(k+1)+1 = (a+2)+2*k+1 from by ring, show d+3*(k+1) = (d+3)+3*k from by ring]
    exact stepStar_trans (blockOne a (C+3*k) d (E+k)) (ih (a+2) C (d+3) E)

/-- One R2 step with `c = 0` (the R2 tail). -/
theorem r2step : ∀ a b d e, ((a+1,b,0,d,e+1):Q) [fm]⊢ (a,b+3,0,d,e) := by
  intro a b d e; rcases b with _|b <;> rfl

/-- `E` R2 steps with `c = 0`: drain `e` into `b`. -/
theorem r2Chain0 : ∀ E a b d, ((a+E,b,0,d,E):Q) [fm]⊢* (a,b+3*E,0,d,0) := by
  intro E; induction' E with E ih <;> intro a b d
  · finish
  · rw [show a+(E+1) = (a+E)+1 from by ring, show b+3*(E+1) = (b+3)+3*E from by ring]
    exact stepStar_trans (step_stepStar (r2step (a+E) b d E)) (ih a (b+3) d)

/-- Drain of register `a` alone (rule R3), with `b = e = 0`. -/
theorem drainA : ∀ a c d, ((a,0,c,d,0):Q) [fm]⊢* (0,0,c+4*a,d,0) := by
  intro a; induction' a with a ih <;> intro c d
  · finish
  · step fm
    rw [show c+4*(a+1) = (c+4)+4*a from by ring]
    exact ih (c+4) d

/-- Combined drain of `a` and `b` into `c`, `d` (R3/R1 flush).
Result: `c ↦ 4(a+1)+3b`, `d ↦ d+b`. -/
theorem drainAB : ∀ b a d,
    ((a+1,b,0,d,0):Q) [fm]⊢* (0,0,4*(a+1)+3*b,d+b,0) := by
  intro b; induction' b using Nat.strongRecOn with b ih; intro a d
  rcases b with _ | _ | _ | _ | b
  · have h := drainA (a+1) 0 d
    rw [show (0:ℕ)+4*(a+1) = 4*(a+1)+3*0 from by ring] at h
    exact h
  · step fm; step fm
    have h := drainA (a+1) 3 (d+1)
    rw [show (3:ℕ)+4*(a+1) = 4*(a+1)+3*1 from by ring] at h
    exact h
  · step fm; step fm; step fm
    have h := drainA (a+2) 2 (d+2)
    rw [show (2:ℕ)+4*(a+2) = 4*(a+1)+3*2 from by ring, show d+2 = d+2 from rfl] at h
    exact h
  · step fm; step fm; step fm; step fm
    have h := drainA (a+3) 1 (d+3)
    rw [show (1:ℕ)+4*(a+3) = 4*(a+1)+3*3 from by ring] at h
    exact h
  · step fm; step fm; step fm; step fm; step fm
    have h := ih b (by omega) (a+3) (d+4)
    rw [show 4*((a+3)+1)+3*b = 4*(a+1)+3*(b+4) from by ring,
        show (d+4)+b = d+(b+4) from by ring] at h
    exact h

/-- Combined tail: drain leftover `e` via R2 (`c=0`), then flush `a,b` via R3/R1. -/
theorem tail : ∀ E b A D,
    ((A+E+1,b,0,D,E):Q) [fm]⊢* (0,0,4*A+4+3*b+9*E,D+b+3*E,0) := by
  intro E b A D
  rw [show A+E+1 = (A+1)+E from by ring]
  refine stepStar_trans (r2Chain0 E (A+1) b D) ?_
  have h := drainAB (b+3*E) A D
  rw [show 4*(A+1)+3*(b+3*E) = 4*A+4+3*b+9*E from by ring,
      show D+(b+3*E) = D+b+3*E from by ring] at h
  exact h

/-! ## Canonical → canonical macros (dispatched on `c mod 3`) -/

/-- Macro for `c = 3k+2`. -/
theorem macro0 : ∀ k j, j ≤ 2*k →
    ((0,0,3*k+2,k+j,0):Q) [fm]⊢⁺ (0,0,(3*k+2)+5*(k+j)+2,3*(k+j)+1,0) := by
  intro k j hj
  obtain ⟨A, hA⟩ : ∃ A, 2*k = A + j := ⟨2*k-j, by omega⟩
  have hpa : ((0,0,3*k+2,k+j,0):Q) [fm]⊢* (0,0,3*k+2,0,k+j) := by
    have h := phaseA (k+j) (3*k+2) 0
    rwa [show (0:ℕ)+(k+j) = k+j from by ring] at h
  have hop : ((0,0,3*k+2,0,k+j):Q) [fm]⊢* (1,0,3*k,1,k+j) := opener (3*k) (k+j)
  have hbc : ((1,0,3*k,1,k+j):Q) [fm]⊢* (2*k+1,0,0,3*k+1,j) := by
    have h := blockChain k 0 0 1 j
    rw [show (0:ℕ)+3*k = 3*k from by ring, show j+k = k+j from by ring,
        show (0:ℕ)+2*k+1 = 2*k+1 from by ring, show (1:ℕ)+3*k = 3*k+1 from by ring] at h
    exact h
  have htl : ((2*k+1,0,0,3*k+1,j):Q) [fm]⊢* (0,0,(3*k+2)+5*(k+j)+2,3*(k+j)+1,0) := by
    have h := tail j 0 A (3*k+1)
    rw [show A+j+1 = 2*k+1 from by omega,
        show 4*A+4+3*0+9*j = (3*k+2)+5*(k+j)+2 from by omega,
        show (3*k+1)+0+3*j = 3*(k+j)+1 from by ring] at h
    exact h
  refine stepStar_stepPlus (stepStar_trans hpa (stepStar_trans hop (stepStar_trans hbc htl))) ?_
  intro heq; simp only [Prod.mk.injEq] at heq; omega

/-- Macro for `c = 3k+3`. -/
theorem macro1 : ∀ k j, j ≤ 2*k →
    ((0,0,3*k+3,k+1+j,0):Q) [fm]⊢⁺ (0,0,(3*k+3)+5*(k+1+j)+2,3*(k+1+j)+1,0) := by
  intro k j hj
  obtain ⟨A, hA⟩ : ∃ A, 2*k = A + j := ⟨2*k-j, by omega⟩
  have hpa : ((0,0,3*k+3,k+1+j,0):Q) [fm]⊢* (0,0,3*k+3,0,k+1+j) := by
    have h := phaseA (k+1+j) (3*k+3) 0
    rwa [show (0:ℕ)+(k+1+j) = k+1+j from by ring] at h
  have hop : ((0,0,3*k+3,0,k+1+j):Q) [fm]⊢* (1,0,3*k+1,1,k+1+j) := by
    have h := opener (3*k+1) (k+1+j)
    rwa [show (3*k+1)+2 = 3*k+3 from by ring] at h
  have hbc : ((1,0,3*k+1,1,k+1+j):Q) [fm]⊢* (2*k+1,0,1,3*k+1,j+1) := by
    have h := blockChain k 0 1 1 (j+1)
    rw [show (1:ℕ)+3*k = 3*k+1 from by ring, show (j+1)+k = k+1+j from by ring,
        show (0:ℕ)+2*k+1 = 2*k+1 from by ring] at h
    exact h
  have hrem : ((2*k+1,0,1,3*k+1,j+1):Q) [fm]⊢* (2*k+1,2,0,3*k+2,j) := by
    step fm; step fm; finish
  have htl : ((2*k+1,2,0,3*k+2,j):Q) [fm]⊢* (0,0,(3*k+3)+5*(k+1+j)+2,3*(k+1+j)+1,0) := by
    have h := tail j 2 A (3*k+2)
    rw [show A+j+1 = 2*k+1 from by omega,
        show 4*A+4+3*2+9*j = (3*k+3)+5*(k+1+j)+2 from by omega,
        show (3*k+2)+2+3*j = 3*(k+1+j)+1 from by ring] at h
    exact h
  refine stepStar_stepPlus (stepStar_trans hpa (stepStar_trans hop (stepStar_trans hbc
    (stepStar_trans hrem htl)))) ?_
  intro heq; simp only [Prod.mk.injEq] at heq; omega

/-- Macro for `c = 3k+4`. -/
theorem macro2 : ∀ k j, j ≤ 2*k+1 →
    ((0,0,3*k+4,k+1+j,0):Q) [fm]⊢⁺ (0,0,(3*k+4)+5*(k+1+j)+2,3*(k+1+j)+1,0) := by
  intro k j hj
  obtain ⟨A, hA⟩ : ∃ A, 2*k+1 = A + j := ⟨2*k+1-j, by omega⟩
  have hpa : ((0,0,3*k+4,k+1+j,0):Q) [fm]⊢* (0,0,3*k+4,0,k+1+j) := by
    have h := phaseA (k+1+j) (3*k+4) 0
    rwa [show (0:ℕ)+(k+1+j) = k+1+j from by ring] at h
  have hop : ((0,0,3*k+4,0,k+1+j):Q) [fm]⊢* (1,0,3*k+2,1,k+1+j) := by
    have h := opener (3*k+2) (k+1+j)
    rwa [show (3*k+2)+2 = 3*k+4 from by ring] at h
  have hbc : ((1,0,3*k+2,1,k+1+j):Q) [fm]⊢* (2*k+1,0,2,3*k+1,j+1) := by
    have h := blockChain k 0 2 1 (j+1)
    rw [show (2:ℕ)+3*k = 3*k+2 from by ring, show (1:ℕ)+3*k = 3*k+1 from by ring,
        show (j+1)+k = k+1+j from by ring, show (0:ℕ)+2*k+1 = 2*k+1 from by ring] at h
    exact h
  have hrem : ((2*k+1,0,2,3*k+1,j+1):Q) [fm]⊢* (2*k+2,1,0,3*k+3,j) := by
    step fm; step fm; step fm; finish
  have htl : ((2*k+2,1,0,3*k+3,j):Q) [fm]⊢* (0,0,(3*k+4)+5*(k+1+j)+2,3*(k+1+j)+1,0) := by
    have h := tail j 1 A (3*k+3)
    rw [show A+j+1 = 2*k+2 from by omega,
        show 4*A+4+3*1+9*j = (3*k+4)+5*(k+1+j)+2 from by omega,
        show (3*k+3)+1+3*j = 3*(k+1+j)+1 from by ring] at h
    exact h
  refine stepStar_stepPlus (stepStar_trans hpa (stepStar_trans hop (stepStar_trans hbc
    (stepStar_trans hrem htl)))) ?_
  intro heq; simp only [Prod.mk.injEq] at heq; omega

/-- The unified canonical → canonical macro on `d+2 ≤ c ≤ 3d+2`. -/
theorem macroStep : ∀ c d, d+2 ≤ c → c ≤ 3*d+2 →
    ((0,0,c,d,0):Q) [fm]⊢⁺ (0,0,c+5*d+2,3*d+1,0) := by
  intro c d hlo hhi
  obtain ⟨k, r, hr, hck⟩ : ∃ k r, r < 3 ∧ c = 3*k + 2 + r :=
    ⟨(c-2)/3, (c-2)%3, by omega, by omega⟩
  interval_cases r
  · obtain ⟨j, hj⟩ : ∃ j, d = k+j := ⟨d-k, by omega⟩
    subst hck hj
    have h := macro0 k j (by omega)
    simpa only [Nat.add_zero] using h
  · obtain ⟨j, hj⟩ : ∃ j, d = k+1+j := ⟨d-k-1, by omega⟩
    subst hck hj
    exact macro1 k j (by omega)
  · obtain ⟨j, hj⟩ : ∃ j, d = k+1+j := ⟨d-k-1, by omega⟩
    subst hck hj
    exact macro2 k j (by omega)

/-! ## Main theorem -/

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (0,0,13,4,0)) (by execute fm 14)
  apply progress_nonhalt (fm := fm)
    (P := fun q ↦ ∃ c d, q = ((0,0,c,d,0):Q) ∧ d+2 ≤ c ∧ c ≤ 3*d+2)
  · intro q hq
    obtain ⟨c, d, hq, hlo, hhi⟩ := hq
    subst hq
    exact ⟨(0,0,c+5*d+2,3*d+1,0), ⟨c+5*d+2, 3*d+1, rfl, by omega, by omega⟩, macroStep c d hlo hhi⟩
  · exact ⟨13, 4, rfl, by omega, by omega⟩

end Sz23_694_unofficial_169
