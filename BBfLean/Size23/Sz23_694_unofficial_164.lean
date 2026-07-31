import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #164: [14/15, 117/22, 1625/2, 11/7, 3/13]

Vector representation:
```
 1 -1 -1  1  0  0
-1  2  0  0 -1  1
-1  0  3  0  0  1
 0  0  0 -1  1  0
 0  1  0  0  0 -1
```

This Fractran program doesn't halt. The reachable orbit passes through canonical
states `(0,0,c,d,0,f)` with `d+1 ≤ c ≤ 2d`, and each such state reaches the next
canonical state via a clean macro that maps `(c,d,f) ↦ (c+d+2, 2d+1, f+2d)`. The
`d` register doubles (`d ↦ 2d+1`), so the orbit grows without bound. Each round
drains `d` into `e` (rule R4), then interleaves R2/R1 blocks that halve `c` while
doubling `d`, drains the remaining `e` through R2, and finally flushes the carry
registers into `c` and `f` through an R3/R1 drain. The invariant `d+1 ≤ c ≤ 2d`
is preserved (`d'+1 = 2d+2 ≤ c+d+2 = c'` and `c' = c+d+2 ≤ 3d+2 ≤ 4d+2 = 2d'`),
so the family is closed and the machine never halts. The dead state has `f = 0`
with all other registers unable to fire, which the strictly growing orbit avoids.

Author: Claude Code (Opus 4.8)
Tokens used: 169190
-/

namespace Sz23_694_unofficial_164

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e, f⟩ => some ⟨a+1, b, c, d+1, e, f⟩
  | ⟨a+1, b, c, d, e+1, f⟩ => some ⟨a, b+2, c, d, e, f+1⟩
  | ⟨a+1, b, c, d, e, f⟩ => some ⟨a, b, c+3, d, e, f+1⟩
  | ⟨a, b, c, d+1, e, f⟩ => some ⟨a, b, c, d, e+1, f⟩
  | ⟨a, b, c, d, e, f+1⟩ => some ⟨a, b+1, c, d, e, f⟩
  | _ => none

/-! ## Phase lemmas -/

/-- Phase A: drain register `d` into register `e` (rule R4). -/
theorem phaseA : ∀ D c e f, ((0,0,c,D,e,f):Q) [fm]⊢* (0,0,c,0,e+D,f) := by
  intro D; induction' D with D ih <;> intro c e f
  · finish
  · step fm
    rw [show e+(D+1) = (e+1)+D from by ring]
    exact ih c (e+1) f

/-- Opener: `R5` then `R1` seeds the first block. -/
theorem opener : ∀ c d f, ((0,0,c+1,0,d,f+1):Q) [fm]⊢* (1,0,c,1,d,f) := by
  intro c d f; step fm; step fm; finish

/-- One R2,R1,R1 block: `-1` from `e`, `-2` from `c`, `+2` on `d`, `+1` on `a` and `f`. -/
theorem blockOne : ∀ a c d e f, ((a+1,0,c+2,d,e+1,f):Q) [fm]⊢* (a+2,0,c,d+2,e,f+1) := by
  intro a c d e f; step fm; step fm; step fm; finish

/-- `k` R2,R1,R1 blocks. -/
theorem blockChain : ∀ k a c d e f,
    ((a+1,0,c+2*k,d,e+k,f):Q) [fm]⊢* (a+1+k,0,c,d+2*k,e,f+k) := by
  intro k; induction' k with k ih <;> intro a c d e f
  · finish
  · rw [show c+2*(k+1) = (c+2*k)+2 from by ring, show e+(k+1) = (e+k)+1 from by ring,
        show a+1+(k+1) = (a+1)+1+k from by ring, show d+2*(k+1) = (d+2)+2*k from by ring,
        show f+(k+1) = (f+1)+k from by ring]
    exact stepStar_trans (blockOne a (c+2*k) d (e+k) f) (ih (a+1) c (d+2) e (f+1))

/-- One R2 step with `c = 0` (the R2 tail). -/
theorem r2One : ∀ a b d e f, ((a+1,b,0,d,e+1,f):Q) [fm]⊢ (a,b+2,0,d,e,f+1) := by
  intro a b d e f; rcases b with _|b <;> rfl

/-- `k` R2 steps with `c = 0`: drain `e` into `b`. -/
theorem r2Chain : ∀ k a b d e f,
    ((a+k,b,0,d,e+k,f):Q) [fm]⊢* (a,b+2*k,0,d,e,f+k) := by
  intro k; induction' k with k ih <;> intro a b d e f
  · finish
  · rw [show a+(k+1) = (a+k)+1 from by ring, show e+(k+1) = (e+k)+1 from by ring,
        show b+2*(k+1) = (b+2)+2*k from by ring, show f+(k+1) = (f+1)+k from by ring]
    exact stepStar_trans (step_stepStar (r2One (a+k) b d (e+k) f)) (ih a (b+2) d e (f+1))

/-- Drain of register `a` alone (rule R3), with `b = e = 0`. -/
theorem drainA : ∀ a c d f, ((a,0,c,d,0,f):Q) [fm]⊢* (0,0,c+3*a,d,0,f+a) := by
  intro a; induction' a with a ih <;> intro c d f
  · finish
  · step fm
    rw [show c+3*(a+1) = (c+3)+3*a from by ring, show f+(a+1) = (f+1)+a from by ring]
    exact ih (c+3) d (f+1)

/-- Combined drain of `a` and `b` into `c`, `d`, `f` (R3/R1 flush).
Result: `c ↦ 3(a+1)+2b`, `d ↦ d+b`, `f ↦ f+(a+1)+b`. -/
theorem drainAB : ∀ b a d f,
    ((a+1,b,0,d,0,f):Q) [fm]⊢* (0,0,3*(a+1)+2*b,d+b,0,f+(a+1)+b) := by
  intro b; induction' b using Nat.strongRecOn with b ih; intro a d f
  rcases b with _ | _ | _ | b
  · have h := drainA (a+1) 0 d f
    rw [show 3*(a+1)+2*0 = 0+3*(a+1) from by ring, show d+0 = d from by ring,
        show f+(a+1)+0 = f+(a+1) from by ring]
    exact h
  · step fm; step fm
    have h := drainA (a+1) 2 (d+1) (f+1)
    rw [show (2:ℕ)+3*(a+1) = 3*(a+1)+2*1 from by ring,
        show (f+1)+(a+1) = f+(a+1)+1 from by ring] at h
    exact h
  · step fm; step fm; step fm
    have h := drainA (a+2) 1 (d+2) (f+1)
    rw [show (1:ℕ)+3*(a+2) = 3*(a+1)+2*2 from by ring,
        show (f+1)+(a+2) = f+(a+1)+2 from by ring] at h
    exact h
  · step fm; step fm; step fm; step fm
    have h := ih b (by omega) (a+2) (d+3) (f+1)
    rw [show 3*((a+2)+1)+2*b = 3*(a+1)+2*(b+3) from by ring,
        show (d+3)+b = d+(b+3) from by ring,
        show (f+1)+((a+2)+1)+b = f+(a+1)+(b+3) from by ring] at h
    exact h

/-! ## Canonical → canonical macros -/

/-- Macro for odd `c`: canonical `(0,0,2g+2h+1,2g+h,0,f+1)` with `g ≥ 1`. -/
theorem macroOdd : ∀ g h f,
    ((0,0,2*g+2*h+1,2*g+h,0,f+1):Q) [fm]⊢⁺ (0,0,4*g+3*h+3,4*g+2*h+1,0,f+4*g+2*h+1) := by
  intro g h f
  have hA : ((0,0,2*g+2*h+1,2*g+h,0,f+1):Q) [fm]⊢* (0,0,2*g+2*h+1,0,2*g+h,f+1) := by
    have hL := phaseA (2*g+h) (2*g+2*h+1) 0 (f+1)
    rw [show (0:ℕ)+(2*g+h) = 2*g+h from by ring] at hL; exact hL
  have hO : ((0,0,2*g+2*h+1,0,2*g+h,f+1):Q) [fm]⊢* (1,0,2*g+2*h,1,2*g+h,f) := by
    have hL := opener (2*g+2*h) (2*g+h) f
    rw [show (2*g+2*h)+1 = 2*g+2*h+1 from by ring] at hL; exact hL
  have hB : ((1,0,2*g+2*h,1,2*g+h,f):Q) [fm]⊢* (g+h+1,0,0,2*g+2*h+1,g,f+g+h) := by
    have hL := blockChain (g+h) 0 0 1 g f
    rw [show (0:ℕ)+2*(g+h) = 2*g+2*h from by ring, show g+(g+h) = 2*g+h from by ring,
        show 0+1+(g+h) = g+h+1 from by ring, show 1+2*(g+h) = 2*g+2*h+1 from by ring,
        show f+(g+h) = f+g+h from by ring] at hL
    exact hL
  have hR : ((g+h+1,0,0,2*g+2*h+1,g,f+g+h):Q) [fm]⊢* (h+1,2*g,0,2*g+2*h+1,0,f+2*g+h) := by
    have hL := r2Chain g (h+1) 0 (2*g+2*h+1) 0 (f+g+h)
    rw [show (h+1)+g = g+h+1 from by ring, show (0:ℕ)+g = g from by ring,
        show (0:ℕ)+2*g = 2*g from by ring, show (f+g+h)+g = f+2*g+h from by ring] at hL
    exact hL
  have hD : ((h+1,2*g,0,2*g+2*h+1,0,f+2*g+h):Q) [fm]⊢*
      (0,0,4*g+3*h+3,4*g+2*h+1,0,f+4*g+2*h+1) := by
    have hL := drainAB (2*g) h (2*g+2*h+1) (f+2*g+h)
    rw [show 3*(h+1)+2*(2*g) = 4*g+3*h+3 from by ring,
        show (2*g+2*h+1)+2*g = 4*g+2*h+1 from by ring,
        show (f+2*g+h)+(h+1)+2*g = f+4*g+2*h+1 from by ring] at hL
    exact hL
  refine stepStar_stepPlus (stepStar_trans hA (stepStar_trans hO (stepStar_trans hB
    (stepStar_trans hR hD)))) ?_
  intro heq; simp only [Prod.mk.injEq] at heq; omega

/-- Macro for even `c`: canonical `(0,0,2g+2h+2,2g+h+1,0,f+1)`. -/
theorem macroEven : ∀ g h f,
    ((0,0,2*g+2*h+2,2*g+h+1,0,f+1):Q) [fm]⊢⁺ (0,0,4*g+3*h+5,4*g+2*h+3,0,f+4*g+2*h+3) := by
  intro g h f
  have hA : ((0,0,2*g+2*h+2,2*g+h+1,0,f+1):Q) [fm]⊢* (0,0,2*g+2*h+2,0,2*g+h+1,f+1) := by
    have hL := phaseA (2*g+h+1) (2*g+2*h+2) 0 (f+1)
    rw [show (0:ℕ)+(2*g+h+1) = 2*g+h+1 from by ring] at hL; exact hL
  have hO : ((0,0,2*g+2*h+2,0,2*g+h+1,f+1):Q) [fm]⊢* (1,0,2*g+2*h+1,1,2*g+h+1,f) := by
    have hL := opener (2*g+2*h+1) (2*g+h+1) f
    rw [show (2*g+2*h+1)+1 = 2*g+2*h+2 from by ring] at hL; exact hL
  have hB : ((1,0,2*g+2*h+1,1,2*g+h+1,f):Q) [fm]⊢* (g+h+1,0,1,2*g+2*h+1,g+1,f+g+h) := by
    have hL := blockChain (g+h) 0 1 1 (g+1) f
    rw [show (1:ℕ)+2*(g+h) = 2*g+2*h+1 from by ring, show (g+1)+(g+h) = 2*g+h+1 from by ring,
        show 0+1+(g+h) = g+h+1 from by ring,
        show f+(g+h) = f+g+h from by ring] at hL
    exact hL
  have hP : ((g+h+1,0,1,2*g+2*h+1,g+1,f+g+h):Q) [fm]⊢* (g+h+1,1,0,2*g+2*h+2,g,f+g+h+1) := by
    step fm; step fm; finish
  have hR : ((g+h+1,1,0,2*g+2*h+2,g,f+g+h+1):Q) [fm]⊢*
      (h+1,2*g+1,0,2*g+2*h+2,0,f+2*g+h+1) := by
    have hL := r2Chain g (h+1) 1 (2*g+2*h+2) 0 (f+g+h+1)
    rw [show (h+1)+g = g+h+1 from by ring, show (0:ℕ)+g = g from by ring,
        show (1:ℕ)+2*g = 2*g+1 from by ring, show (f+g+h+1)+g = f+2*g+h+1 from by ring] at hL
    exact hL
  have hD : ((h+1,2*g+1,0,2*g+2*h+2,0,f+2*g+h+1):Q) [fm]⊢*
      (0,0,4*g+3*h+5,4*g+2*h+3,0,f+4*g+2*h+3) := by
    have hL := drainAB (2*g+1) h (2*g+2*h+2) (f+2*g+h+1)
    rw [show 3*(h+1)+2*(2*g+1) = 4*g+3*h+5 from by ring,
        show (2*g+2*h+2)+(2*g+1) = 4*g+2*h+3 from by ring,
        show (f+2*g+h+1)+(h+1)+(2*g+1) = f+4*g+2*h+3 from by ring] at hL
    exact hL
  refine stepStar_stepPlus (stepStar_trans hA (stepStar_trans hO (stepStar_trans hB
    (stepStar_trans hP (stepStar_trans hR hD))))) ?_
  intro heq; simp only [Prod.mk.injEq] at heq; omega

/-! ## Main theorem -/

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (0,0,13,7,0,9)) (by execute fm 30)
  apply progress_nonhalt (fm := fm)
    (P := fun q ↦ ∃ c d f, q = ((0,0,c,d,0,f):Q) ∧ d+1 ≤ c ∧ c ≤ 2*d ∧ 1 ≤ f)
  · intro q hq
    obtain ⟨c, d, f, hq, hcd1, hcd2, hf⟩ := hq
    subst hq
    obtain ⟨f, rfl⟩ : ∃ f', f = f'+1 := ⟨f-1, by omega⟩
    rcases Nat.even_or_odd c with ⟨m, hm⟩ | ⟨m, hm⟩
    · -- c even: c = 2m, so c = 2g+2h+2 with g = d-m, h = m-d-1
      obtain ⟨g, h, hg, hh⟩ : ∃ g h, c = 2*g+2*h+2 ∧ d = 2*g+h+1 :=
        ⟨d-m, 2*m-d-1, by omega, by omega⟩
      subst hg hh
      exact ⟨(0,0,4*g+3*h+5,4*g+2*h+3,0,f+4*g+2*h+3),
        ⟨4*g+3*h+5, 4*g+2*h+3, f+4*g+2*h+3, rfl, by omega, by omega, by omega⟩,
        macroEven g h f⟩
    · -- c odd: c = 2m+1, so c = 2g+2h+1 with g = d-m, h = m-d
      obtain ⟨g, h, hg, hh⟩ : ∃ g h, c = 2*g+2*h+1 ∧ d = 2*g+h :=
        ⟨d-m, 2*m-d, by omega, by omega⟩
      subst hg hh
      exact ⟨(0,0,4*g+3*h+3,4*g+2*h+1,0,f+4*g+2*h+1),
        ⟨4*g+3*h+3, 4*g+2*h+1, f+4*g+2*h+1, rfl, by omega, by omega, by omega⟩,
        macroOdd g h f⟩
  · exact ⟨13, 7, 9, rfl, by omega, by omega, by omega⟩

end Sz23_694_unofficial_164
