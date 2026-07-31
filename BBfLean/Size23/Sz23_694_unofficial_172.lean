import BBfLean.FM
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# sz23_694_unofficial #172: [14/15, 81/22, 125/2, 11/7, 3/5]

Vector representation:
```
 1 -1 -1  1  0
-1  4  0  0 -1
-1  0  3  0  0
 0  0  0 -1  1
 0  1 -1  0  0
```

This Fractran program doesn't halt. The reachable orbit passes through canonical
states `(0,0,c,d,0)` with `d+2 ≤ c ≤ 4d+2`, and each such state reaches the next
canonical state via a clean macro `(c,d) ↦ (c+5d+1, 4d+1)`. The `d` register
quadruples (`d ↦ 4d+1`), so the orbit grows without bound. Each round drains `d`
into `e` (rule R4), opens with `R5,R1`, then runs `⌊(c-2)/4⌋` interleaved
`R2,R1,R1,R1,R1` blocks (each moving `-4` from `c`, `+4` to `d`, `-1` from `e`,
`+3` to `a`), a short `c`-remainder tail dispatched on `c mod 4`, an `R2` drain of
the leftover `e`, and a final `R3/R1` flush (`c += 3a+2b`, `d += b`). The invariant
`d+2 ≤ c ≤ 4d+2` is preserved (`c+5d+1 ≥ 4d+3 = d'+2` and `c+5d+1 ≤ 9d+3 ≤ 16d+6 =
4d'+2`), so the family is closed and the machine never halts. Only the very first
canonical state `(3,0)` lies outside the family, so the bootstrap runs 4 steps to
reach `(4,1)`. (The upper bound matters: for `c > 4d+2` the fuel register `e = d`
runs out early and the machine actually halts, so this family is exactly the
non-halting region reached from the start.)

Author: Claude Code (Opus 4.8)
Tokens used: 113126
-/

namespace Sz23_694_unofficial_172

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+1, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e+1⟩ => some ⟨a, b+4, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+3, d, e⟩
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

/-- One `R2,R1,R1,R1,R1` block: `-1` from `e`, `-4` from `c`, `+4` on `d`, `+3` on `a`. -/
theorem blockOne : ∀ a C d E, ((a+1,0,C+4,d,E+1):Q) [fm]⊢* (a+4,0,C,d+4,E) := by
  intro a C d E; step fm; step fm; step fm; step fm; step fm; finish

/-- `k` blocks of `R2,R1,R1,R1,R1`. -/
theorem blockChain : ∀ k a C d E,
    ((a+1,0,C+4*k,d,E+k):Q) [fm]⊢* (a+3*k+1,0,C,d+4*k,E) := by
  intro k; induction' k with k ih <;> intro a C d E
  · finish
  · rw [show C+4*(k+1) = (C+4*k)+4 from by ring, show E+(k+1) = (E+k)+1 from by ring,
        show a+3*(k+1)+1 = (a+3)+3*k+1 from by ring, show d+4*(k+1) = (d+4)+4*k from by ring]
    exact stepStar_trans (blockOne a (C+4*k) d (E+k)) (ih (a+3) C (d+4) E)

/-- One R2 step with `c = 0` (the R2 tail). -/
theorem r2step : ∀ a b d e, ((a+1,b,0,d,e+1):Q) [fm]⊢ (a,b+4,0,d,e) := by
  intro a b d e; rcases b with _|b <;> rfl

/-- `E` R2 steps with `c = 0`: drain `e` into `b`. -/
theorem r2Chain0 : ∀ E a b d, ((a+E,b,0,d,E):Q) [fm]⊢* (a,b+4*E,0,d,0) := by
  intro E; induction' E with E ih <;> intro a b d
  · finish
  · rw [show a+(E+1) = (a+E)+1 from by ring, show b+4*(E+1) = (b+4)+4*E from by ring]
    exact stepStar_trans (step_stepStar (r2step (a+E) b d E)) (ih a (b+4) d)

/-- Drain of register `a` alone (rule R3), with `b = e = 0`. -/
theorem drainA : ∀ a c d, ((a,0,c,d,0):Q) [fm]⊢* (0,0,c+3*a,d,0) := by
  intro a; induction' a with a ih <;> intro c d
  · finish
  · step fm
    rw [show c+3*(a+1) = (c+3)+3*a from by ring]
    exact ih (c+3) d

/-- Combined drain of `a` and `b` into `c`, `d` (R3/R1 flush).
Result: `c ↦ 3(a+1)+2b`, `d ↦ d+b`. -/
theorem drainAB : ∀ b a d,
    ((a+1,b,0,d,0):Q) [fm]⊢* (0,0,3*(a+1)+2*b,d+b,0) := by
  intro b; induction' b using Nat.strongRecOn with b ih; intro a d
  rcases b with _ | _ | _ | b
  · have h := drainA (a+1) 0 d
    rw [show (0:ℕ)+3*(a+1) = 3*(a+1)+2*0 from by ring] at h
    exact h
  · step fm; step fm
    have h := drainA (a+1) 2 (d+1)
    rw [show (2:ℕ)+3*(a+1) = 3*(a+1)+2*1 from by ring] at h
    exact h
  · step fm; step fm; step fm
    have h := drainA (a+2) 1 (d+2)
    rw [show (1:ℕ)+3*(a+2) = 3*(a+1)+2*2 from by ring] at h
    exact h
  · step fm; step fm; step fm; step fm
    have h := ih b (by omega) (a+2) (d+3)
    rw [show 3*((a+2)+1)+2*b = 3*(a+1)+2*(b+3) from by ring,
        show (d+3)+b = d+(b+3) from by ring] at h
    exact h

/-- Combined tail: drain leftover `e` via R2 (`c=0`), then flush `a,b` via R3/R1. -/
theorem tail : ∀ E b A D,
    ((A+E+1,b,0,D,E):Q) [fm]⊢* (0,0,3*(A+1)+2*b+8*E,D+b+4*E,0) := by
  intro E b A D
  rw [show A+E+1 = (A+1)+E from by ring]
  refine stepStar_trans (r2Chain0 E (A+1) b D) ?_
  have h := drainAB (b+4*E) A D
  rw [show 3*(A+1)+2*(b+4*E) = 3*(A+1)+2*b+8*E from by ring,
      show D+(b+4*E) = D+b+4*E from by ring] at h
  exact h

/-- `c mod 4 = 1` remainder tail: one `R2` then one `R1`. -/
theorem hrem1 : ∀ a d e, ((a+1,0,1,d,e+1):Q) [fm]⊢* (a+1,3,0,d+1,e) := by
  intro a d e; step fm; step fm; finish

/-- `c mod 4 = 2` remainder tail: one `R2` then two `R1`. -/
theorem hrem2 : ∀ a d e, ((a+1,0,2,d,e+1):Q) [fm]⊢* (a+2,2,0,d+2,e) := by
  intro a d e; step fm; step fm; step fm; finish

/-- `c mod 4 = 3` remainder tail: one `R2` then three `R1`. -/
theorem hrem3 : ∀ a d e, ((a+1,0,3,d,e+1):Q) [fm]⊢* (a+3,1,0,d+3,e) := by
  intro a d e; step fm; step fm; step fm; step fm; finish

/-! ## Canonical → canonical macros (dispatched on `c mod 4`) -/

/-- Macro for `c = 4k+2`. -/
theorem macro0 : ∀ k j, j ≤ 3*k →
    ((0,0,4*k+2,k+j,0):Q) [fm]⊢⁺ (0,0,(4*k+2)+5*(k+j)+1,4*(k+j)+1,0) := by
  intro k j hj
  have hpa : ((0,0,4*k+2,k+j,0):Q) [fm]⊢* (0,0,4*k+2,0,k+j) := by
    have h := phaseA (k+j) (4*k+2) 0
    rwa [show (0:ℕ)+(k+j) = k+j from by ring] at h
  have hop : ((0,0,4*k+2,0,k+j):Q) [fm]⊢* (1,0,4*k,1,k+j) := opener (4*k) (k+j)
  have hbc : ((1,0,4*k,1,k+j):Q) [fm]⊢* (3*k+1,0,0,4*k+1,j) := by
    have h := blockChain k 0 0 1 j
    rw [show (0:ℕ)+4*k = 4*k from by ring, show j+k = k+j from by ring,
        show (0:ℕ)+3*k+1 = 3*k+1 from by ring, show (1:ℕ)+4*k = 4*k+1 from by ring] at h
    exact h
  have htl : ((3*k+1,0,0,4*k+1,j):Q) [fm]⊢* (0,0,(4*k+2)+5*(k+j)+1,4*(k+j)+1,0) := by
    have h := tail j 0 (3*k-j) (4*k+1)
    rw [show (3*k-j)+j+1 = 3*k+1 from by omega,
        show 3*((3*k-j)+1)+2*0+8*j = (4*k+2)+5*(k+j)+1 from by omega,
        show (4*k+1)+0+4*j = 4*(k+j)+1 from by ring] at h
    exact h
  refine stepStar_stepPlus (stepStar_trans hpa (stepStar_trans hop (stepStar_trans hbc htl))) ?_
  intro heq; simp only [Prod.mk.injEq] at heq; omega

/-- Macro for `c = 4k+3`. -/
theorem macro1 : ∀ k j, j ≤ 3*k →
    ((0,0,4*k+3,k+1+j,0):Q) [fm]⊢⁺ (0,0,(4*k+3)+5*(k+1+j)+1,4*(k+1+j)+1,0) := by
  intro k j hj
  have hpa : ((0,0,4*k+3,k+1+j,0):Q) [fm]⊢* (0,0,4*k+3,0,k+1+j) := by
    have h := phaseA (k+1+j) (4*k+3) 0
    rwa [show (0:ℕ)+(k+1+j) = k+1+j from by ring] at h
  have hop : ((0,0,4*k+3,0,k+1+j):Q) [fm]⊢* (1,0,4*k+1,1,k+1+j) := by
    have h := opener (4*k+1) (k+1+j)
    rwa [show (4*k+1)+2 = 4*k+3 from by ring] at h
  have hbc : ((1,0,4*k+1,1,k+1+j):Q) [fm]⊢* (3*k+1,0,1,4*k+1,j+1) := by
    have h := blockChain k 0 1 1 (j+1)
    rw [show (1:ℕ)+4*k = 4*k+1 from by ring, show (j+1)+k = k+1+j from by ring,
        show (0:ℕ)+3*k+1 = 3*k+1 from by ring] at h
    exact h
  have hr : ((3*k+1,0,1,4*k+1,j+1):Q) [fm]⊢* (3*k+1,3,0,4*k+2,j) := hrem1 (3*k) (4*k+1) j
  have htl : ((3*k+1,3,0,4*k+2,j):Q) [fm]⊢* (0,0,(4*k+3)+5*(k+1+j)+1,4*(k+1+j)+1,0) := by
    have h := tail j 3 (3*k-j) (4*k+2)
    rw [show (3*k-j)+j+1 = 3*k+1 from by omega,
        show 3*((3*k-j)+1)+2*3+8*j = (4*k+3)+5*(k+1+j)+1 from by omega,
        show (4*k+2)+3+4*j = 4*(k+1+j)+1 from by ring] at h
    exact h
  refine stepStar_stepPlus (stepStar_trans hpa (stepStar_trans hop (stepStar_trans hbc
    (stepStar_trans hr htl)))) ?_
  intro heq; simp only [Prod.mk.injEq] at heq; omega

/-- Macro for `c = 4k+4`. -/
theorem macro2 : ∀ k j, j ≤ 3*k+1 →
    ((0,0,4*k+4,k+1+j,0):Q) [fm]⊢⁺ (0,0,(4*k+4)+5*(k+1+j)+1,4*(k+1+j)+1,0) := by
  intro k j hj
  have hpa : ((0,0,4*k+4,k+1+j,0):Q) [fm]⊢* (0,0,4*k+4,0,k+1+j) := by
    have h := phaseA (k+1+j) (4*k+4) 0
    rwa [show (0:ℕ)+(k+1+j) = k+1+j from by ring] at h
  have hop : ((0,0,4*k+4,0,k+1+j):Q) [fm]⊢* (1,0,4*k+2,1,k+1+j) := by
    have h := opener (4*k+2) (k+1+j)
    rwa [show (4*k+2)+2 = 4*k+4 from by ring] at h
  have hbc : ((1,0,4*k+2,1,k+1+j):Q) [fm]⊢* (3*k+1,0,2,4*k+1,j+1) := by
    have h := blockChain k 0 2 1 (j+1)
    rw [show (2:ℕ)+4*k = 4*k+2 from by ring, show (1:ℕ)+4*k = 4*k+1 from by ring,
        show (j+1)+k = k+1+j from by ring, show (0:ℕ)+3*k+1 = 3*k+1 from by ring] at h
    exact h
  have hr : ((3*k+1,0,2,4*k+1,j+1):Q) [fm]⊢* (3*k+2,2,0,4*k+3,j) := hrem2 (3*k) (4*k+1) j
  have htl : ((3*k+2,2,0,4*k+3,j):Q) [fm]⊢* (0,0,(4*k+4)+5*(k+1+j)+1,4*(k+1+j)+1,0) := by
    have h := tail j 2 (3*k+1-j) (4*k+3)
    rw [show (3*k+1-j)+j+1 = 3*k+2 from by omega,
        show 3*((3*k+1-j)+1)+2*2+8*j = (4*k+4)+5*(k+1+j)+1 from by omega,
        show (4*k+3)+2+4*j = 4*(k+1+j)+1 from by ring] at h
    exact h
  refine stepStar_stepPlus (stepStar_trans hpa (stepStar_trans hop (stepStar_trans hbc
    (stepStar_trans hr htl)))) ?_
  intro heq; simp only [Prod.mk.injEq] at heq; omega

/-- Macro for `c = 4k+5`. -/
theorem macro3 : ∀ k j, j ≤ 3*k+2 →
    ((0,0,4*k+5,k+1+j,0):Q) [fm]⊢⁺ (0,0,(4*k+5)+5*(k+1+j)+1,4*(k+1+j)+1,0) := by
  intro k j hj
  have hpa : ((0,0,4*k+5,k+1+j,0):Q) [fm]⊢* (0,0,4*k+5,0,k+1+j) := by
    have h := phaseA (k+1+j) (4*k+5) 0
    rwa [show (0:ℕ)+(k+1+j) = k+1+j from by ring] at h
  have hop : ((0,0,4*k+5,0,k+1+j):Q) [fm]⊢* (1,0,4*k+3,1,k+1+j) := by
    have h := opener (4*k+3) (k+1+j)
    rwa [show (4*k+3)+2 = 4*k+5 from by ring] at h
  have hbc : ((1,0,4*k+3,1,k+1+j):Q) [fm]⊢* (3*k+1,0,3,4*k+1,j+1) := by
    have h := blockChain k 0 3 1 (j+1)
    rw [show (3:ℕ)+4*k = 4*k+3 from by ring, show (1:ℕ)+4*k = 4*k+1 from by ring,
        show (j+1)+k = k+1+j from by ring, show (0:ℕ)+3*k+1 = 3*k+1 from by ring] at h
    exact h
  have hr : ((3*k+1,0,3,4*k+1,j+1):Q) [fm]⊢* (3*k+3,1,0,4*k+4,j) := hrem3 (3*k) (4*k+1) j
  have htl : ((3*k+3,1,0,4*k+4,j):Q) [fm]⊢* (0,0,(4*k+5)+5*(k+1+j)+1,4*(k+1+j)+1,0) := by
    have h := tail j 1 (3*k+2-j) (4*k+4)
    rw [show (3*k+2-j)+j+1 = 3*k+3 from by omega,
        show 3*((3*k+2-j)+1)+2*1+8*j = (4*k+5)+5*(k+1+j)+1 from by omega,
        show (4*k+4)+1+4*j = 4*(k+1+j)+1 from by ring] at h
    exact h
  refine stepStar_stepPlus (stepStar_trans hpa (stepStar_trans hop (stepStar_trans hbc
    (stepStar_trans hr htl)))) ?_
  intro heq; simp only [Prod.mk.injEq] at heq; omega

/-- The unified canonical → canonical macro on `d+2 ≤ c ≤ 4d+2`. -/
theorem macroStep : ∀ c d, d+2 ≤ c → c ≤ 4*d+2 →
    ((0,0,c,d,0):Q) [fm]⊢⁺ (0,0,c+5*d+1,4*d+1,0) := by
  intro c d hlo hhi
  obtain ⟨k, r, hr, hck⟩ : ∃ k r, r < 4 ∧ c = 4*k + 2 + r :=
    ⟨(c-2)/4, (c-2)%4, by omega, by omega⟩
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
  · obtain ⟨j, hj⟩ : ∃ j, d = k+1+j := ⟨d-k-1, by omega⟩
    subst hck hj
    exact macro3 k j (by omega)

/-! ## Main theorem -/

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (0,0,4,1,0)) (by execute fm 4)
  apply progress_nonhalt (fm := fm)
    (P := fun q ↦ ∃ c d, q = ((0,0,c,d,0):Q) ∧ d+2 ≤ c ∧ c ≤ 4*d+2)
  · intro q hq
    obtain ⟨c, d, hq, hlo, hhi⟩ := hq
    subst hq
    exact ⟨(0,0,c+5*d+1,4*d+1,0), ⟨c+5*d+1, 4*d+1, rfl, by omega, by omega⟩, macroStep c d hlo hhi⟩
  · exact ⟨4, 1, rfl, by omega, by omega⟩

end Sz23_694_unofficial_172
