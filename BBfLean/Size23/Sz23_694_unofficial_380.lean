import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #380: [5/6, 297/35, 88/5, 7/11, 5/2]

Vector representation:
```
-1 -1  1  0  0
 0  3 -1 -1  1
 3  0 -1  0  1
 0  0  0  1 -1
-1  0  1  0  0
```

This Fractran program doesn't halt. It is the register-permuted twin of machine #223
(swap registers `a` and `c`): the rule matrix is identical up to that column swap and
the rule order is preserved, so priorities match. The reachable orbit passes through
canonical states `(A,0,0,0,E)` (only the primes for `a` and `e` loaded) obeying the
clean affine recurrence `E ↦ 3E+1`, `A ↦ A+3E+2`; the starting canonical state is
`(3,0,0,0,1)`. Each round first drains `E` into register `d`, then runs an interleaved
excursion (a base-3 style shuffle between registers, decomposed here into
`blockB`/`tailB` and `blockC`/`R3chain`) that lands on the next canonical state. The
macro is proven for every residue `A mod 3` over the closed region `E+1 ≤ A ≤ 3E`,
which is closed under the recurrence and contains the initial state, so the machine
loops forever with `A`,`E` growing without bound.

Author: Claude (Opus 4.8)
Tokens used: 67355
-/

namespace Sz23_694_unofficial_380

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a, b+3, c, d, e+1⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+3, b, c, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | _ => none

/-- One R2 step with the leading register `= 0` (so R1 cannot fire regardless of `b`). -/
theorem R2step_c0 : ∀ a b d e, ( 0, b,a+1, d+1, e) [fm]⊢ ( 0, b+3,a, d, e+1) := by
  intro a b d e; rcases b with _ | b <;> rfl

/-- Phase A: drain `e` into `d`. -/
theorem R4chain : ∀ n c d e, ( c, 0,(0:ℕ), d, e+n) [fm]⊢* ( c, 0,0, d+n, e) := by
  intro n; induction' n with n ih <;> intro c d e
  · simp only [Nat.add_zero]; finish
  · rw [show e+(n+1) = (e+n)+1 from by ring]
    step fm
    rw [show d+(n+1) = (d+1)+n from by ring]
    exact ih c (d+1) e

/-- Phase B head: `j` blocks of `R2,R1,R1,R1`, moving `2` to the size register per
block while draining `3` from the drained register and `1` from `d`. -/
theorem blockB : ∀ k A c d e, ( c+3*k, 0,A+1, d+k, e) [fm]⊢* ( c, 0,A+2*k+1, d, e+k) := by
  intro k; induction' k with k ih <;> intro A c d e
  · simp only [Nat.mul_zero, Nat.add_zero]; finish
  · rw [show c+3*(k+1) = (c+3*k)+3 from by ring, show d+(k+1) = (d+k)+1 from by ring]
    step fm; step fm; step fm; step fm
    rw [show A+2*(k+1)+1 = (A+2)+2*k+1 from by ring, show e+(k+1) = (e+1)+k from by ring]
    exact ih (A+2) c d (e+1)

/-- Phase B tail: pure `R2` chain with the leading register `= 0`, piling `b` while
draining `d`. -/
theorem tailB : ∀ D a b e, ( 0, b,a+D, D, e) [fm]⊢* ( 0, b+3*D,a, 0, e+D) := by
  intro D; induction' D with D ih <;> intro a b e
  · simp only [Nat.add_zero, Nat.mul_zero]; finish
  · rw [show a+(D+1) = (a+D)+1 from by ring]
    apply stepStar_trans (step_stepStar (R2step_c0 (a+D) b D e))
    rw [show b+3*(D+1) = (b+3)+3*D from by ring, show e+(D+1) = (e+1)+D from by ring]
    exact ih a (b+3) (e+1)

/-- Phase C head: `k` blocks of `R3,R1,R1,R1`, converting `b` back into the size register. -/
theorem blockC : ∀ k A b e, ( 0, b+3*k,A+1, 0, e) [fm]⊢* ( 0, b,A+2*k+1, 0, e+k) := by
  intro k; induction' k with k ih <;> intro A b e
  · simp only [Nat.add_zero, Nat.mul_zero]; finish
  · rw [show b+3*(k+1) = (b+3*k)+3 from by ring]
    step fm; step fm; step fm; step fm
    rw [show A+2*(k+1)+1 = (A+2)+2*k+1 from by ring, show e+(k+1) = (e+1)+k from by ring]
    exact ih (A+2) b (e+1)

/-- Phase C tail: pure `R3` chain refilling the size register (tripling) while growing `e`. -/
theorem R3chain : ∀ n a c e, ( c, 0,a+n, 0, e) [fm]⊢* ( c+3*n, 0,a, 0, e+n) := by
  intro n; induction' n with n ih <;> intro a c e
  · simp only [Nat.add_zero, Nat.mul_zero]; finish
  · rw [show a+(n+1) = (a+n)+1 from by ring]
    step fm
    rw [show c+3*(n+1) = (c+3)+3*n from by ring, show e+(n+1) = (e+1)+n from by ring]
    exact ih a (c+3) (e+1)

/-- The canonical macro-step, valid for the closed region `E+1 ≤ C ≤ 3E`. -/
theorem macro_round : ∀ C E, E+1 ≤ C → C ≤ 3*E →
    ( C, 0,0, 0, E) [fm]⊢⁺ ( C+3*E+2, 0,0, 0, 3*E+1) := by
  intro C E hCE hC3
  obtain ⟨j, hC | hC | hC⟩ : ∃ j, C = 3*j+1 ∨ C = 3*j+2 ∨ C = 3*j+3 :=
    ⟨(C-1)/3, by omega⟩
  · -- C = 3j+1  (residue 0)
    subst hC
    obtain ⟨t, rfl⟩ : ∃ t, E = j+1+t := ⟨E-(j+1), by omega⟩
    have pA : ( 3*j+1, 0,(0:ℕ), 0, j+1+t) [fm]⊢* ( 3*j+1, 0,0, j+1+t, 0) := by
      have := R4chain (j+1+t) (3*j+1) 0 0; simpa using this
    have pR5 : ( 3*j+1, 0,(0:ℕ), j+1+t, 0) [fm]⊢* ( 3*j, 0,1, j+1+t, 0) := by step fm; finish
    have pB : ( 3*j, 0,(1:ℕ), j+1+t, 0) [fm]⊢* ( 0, 0,2*j+1, t+1, j) := by
      have hb := blockB j 0 0 (t+1) 0
      simp only [Nat.zero_add] at hb
      rw [show (t+1)+j = j+1+t from by ring] at hb
      exact hb
    have pTail : ( 0, 0,(2:ℕ)*j+1, t+1, j) [fm]⊢* ( 0, 3*(t+1),2*j-t, 0, j+1+t) := by
      have ht := tailB (t+1) (2*j-t) 0 j
      rw [show (2*j-t)+(t+1) = 2*j+1 from by omega, show j+(t+1) = j+1+t from by ring] at ht
      simpa using ht
    have pC : ( 0, 3*(t+1),(2:ℕ)*j-t, 0, j+1+t) [fm]⊢* ( 0, 0,2*j+t+2, 0, j+2*t+2) := by
      have hc := blockC (t+1) (2*j-t-1) 0 (j+1+t)
      simp only [Nat.zero_add] at hc
      rw [show 2*j-t-1+1 = 2*j-t from by omega,
          show 2*j-t-1+2*(t+1)+1 = 2*j+t+2 from by omega,
          show (j+1+t)+(t+1) = j+2*t+2 from by ring] at hc
      exact hc
    have pFin : ( 0, 0,(2:ℕ)*j+t+2, 0, j+2*t+2) [fm]⊢* ( 6*j+3*t+6, 0,0, 0, 3*j+3*t+4) := by
      have hf := R3chain (2*j+t+2) 0 0 (j+2*t+2)
      simp only [Nat.zero_add] at hf
      rw [show 3*(2*j+t+2) = 6*j+3*t+6 from by ring,
          show (j+2*t+2)+(2*j+t+2) = 3*j+3*t+4 from by ring] at hf
      exact hf
    have hStar : ( 3*j+1, 0,(0:ℕ), 0, j+1+t) [fm]⊢* ( 6*j+3*t+6, 0,0, 0, 3*j+3*t+4) :=
      stepStar_trans pA (stepStar_trans pR5 (stepStar_trans pB
        (stepStar_trans pTail (stepStar_trans pC pFin))))
    rw [show 3*j+1+3*(j+1+t)+2 = 6*j+3*t+6 from by ring,
        show 3*(j+1+t)+1 = 3*j+3*t+4 from by ring]
    exact stepStar_stepPlus hStar (by intro h; simp only [Prod.mk.injEq] at h; omega)
  · -- C = 3j+2  (residue 1)
    subst hC
    obtain ⟨t, rfl⟩ : ∃ t, E = j+1+t := ⟨E-(j+1), by omega⟩
    have pA : ( 3*j+2, 0,(0:ℕ), 0, j+1+t) [fm]⊢* ( 3*j+2, 0,0, j+1+t, 0) := by
      have := R4chain (j+1+t) (3*j+2) 0 0; simpa using this
    have pR5 : ( 3*j+2, 0,(0:ℕ), j+1+t, 0) [fm]⊢* ( 3*j+1, 0,1, j+1+t, 0) := by step fm; finish
    have pB : ( 3*j+1, 0,(1:ℕ), j+1+t, 0) [fm]⊢* ( 1, 0,2*j+1, t+1, j) := by
      have hb := blockB j 0 1 (t+1) 0
      simp only [Nat.zero_add] at hb
      rw [show (1:ℕ)+3*j = 3*j+1 from by ring, show (t+1)+j = j+1+t from by ring] at hb
      exact hb
    have pX1 : ( 1, 0,(2:ℕ)*j+1, t+1, j) [fm]⊢* ( 0, 2,2*j+1, t, j+1) := ⟨2, rfl⟩
    have pTail : ( 0, 2,(2:ℕ)*j+1, t, j+1) [fm]⊢* ( 0, 3*t+2,2*j+1-t, 0, j+1+t) := by
      have ht := tailB t (2*j+1-t) 2 (j+1)
      rw [show (2*j+1-t)+t = 2*j+1 from by omega, show 2+3*t = 3*t+2 from by ring,
          show (j+1)+t = j+1+t from by ring] at ht
      exact ht
    have pC : ( 0, 3*t+2,(2:ℕ)*j+1-t, 0, j+1+t) [fm]⊢* ( 0, 2,2*j+t+1, 0, j+1+2*t) := by
      have hc := blockC t (2*j-t) 2 (j+1+t)
      rw [show 2*j-t+1 = 2*j+1-t from by omega, show 2+3*t = 3*t+2 from by ring,
          show 2*j-t+2*t+1 = 2*j+t+1 from by omega, show (j+1+t)+t = j+1+2*t from by ring] at hc
      exact hc
    have pX2 : ( 0, 2,(2:ℕ)*j+t+1, 0, j+1+2*t) [fm]⊢* ( 1, 0,2*j+t+2, 0, j+2+2*t) := by
      step fm; step fm; step fm
      rw [show j+2+2*t = j+1+2*t+1 from by ring]; finish
    have pFin : ( 1, 0,(2:ℕ)*j+t+2, 0, j+2+2*t) [fm]⊢* ( 6*j+3*t+7, 0,0, 0, 3*j+3*t+4) := by
      have hf := R3chain (2*j+t+2) 0 1 (j+2+2*t)
      simp only [Nat.zero_add] at hf
      rw [show 1+3*(2*j+t+2) = 6*j+3*t+7 from by ring,
          show (j+2+2*t)+(2*j+t+2) = 3*j+3*t+4 from by ring] at hf
      exact hf
    have hStar : ( 3*j+2, 0,(0:ℕ), 0, j+1+t) [fm]⊢* ( 6*j+3*t+7, 0,0, 0, 3*j+3*t+4) :=
      stepStar_trans pA (stepStar_trans pR5 (stepStar_trans pB (stepStar_trans pX1
        (stepStar_trans pTail (stepStar_trans pC (stepStar_trans pX2 pFin))))))
    rw [show 3*j+2+3*(j+1+t)+2 = 6*j+3*t+7 from by ring,
        show 3*(j+1+t)+1 = 3*j+3*t+4 from by ring]
    exact stepStar_stepPlus hStar (by intro h; simp only [Prod.mk.injEq] at h; omega)
  · -- C = 3j+3  (residue 2)
    subst hC
    obtain ⟨t, rfl⟩ : ∃ t, E = j+1+t := ⟨E-(j+1), by omega⟩
    have pA : ( 3*j+3, 0,(0:ℕ), 0, j+1+t) [fm]⊢* ( 3*j+3, 0,0, j+1+t, 0) := by
      have := R4chain (j+1+t) (3*j+3) 0 0; simpa using this
    have pR5 : ( 3*j+3, 0,(0:ℕ), j+1+t, 0) [fm]⊢* ( 3*j+2, 0,1, j+1+t, 0) := by step fm; finish
    have pB : ( 3*j+2, 0,(1:ℕ), j+1+t, 0) [fm]⊢* ( 2, 0,2*j+1, t+1, j) := by
      have hb := blockB j 0 2 (t+1) 0
      simp only [Nat.zero_add] at hb
      rw [show (2:ℕ)+3*j = 3*j+2 from by ring, show (t+1)+j = j+1+t from by ring] at hb
      exact hb
    have pX1 : ( 2, 0,(2:ℕ)*j+1, t+1, j) [fm]⊢* ( 0, 1,2*j+2, t, j+1) := ⟨3, rfl⟩
    have pTail : ( 0, 1,(2:ℕ)*j+2, t, j+1) [fm]⊢* ( 0, 3*t+1,2*j+2-t, 0, j+1+t) := by
      have ht := tailB t (2*j+2-t) 1 (j+1)
      rw [show (2*j+2-t)+t = 2*j+2 from by omega, show 1+3*t = 3*t+1 from by ring,
          show (j+1)+t = j+1+t from by ring] at ht
      exact ht
    have pC : ( 0, 3*t+1,(2:ℕ)*j+2-t, 0, j+1+t) [fm]⊢* ( 0, 1,2*j+t+2, 0, j+1+2*t) := by
      have hc := blockC t (2*j+1-t) 1 (j+1+t)
      rw [show 2*j+1-t+1 = 2*j+2-t from by omega, show 1+3*t = 3*t+1 from by ring,
          show 2*j+1-t+2*t+1 = 2*j+t+2 from by omega, show (j+1+t)+t = j+1+2*t from by ring] at hc
      exact hc
    have pX2 : ( 0, 1,(2:ℕ)*j+t+2, 0, j+1+2*t) [fm]⊢* ( 2, 0,2*j+t+2, 0, j+2+2*t) := by
      step fm; step fm
      rw [show j+2+2*t = j+1+2*t+1 from by ring]; finish
    have pFin : ( 2, 0,(2:ℕ)*j+t+2, 0, j+2+2*t) [fm]⊢* ( 6*j+3*t+8, 0,0, 0, 3*j+3*t+4) := by
      have hf := R3chain (2*j+t+2) 0 2 (j+2+2*t)
      simp only [Nat.zero_add] at hf
      rw [show 2+3*(2*j+t+2) = 6*j+3*t+8 from by ring,
          show (j+2+2*t)+(2*j+t+2) = 3*j+3*t+4 from by ring] at hf
      exact hf
    have hStar : ( 3*j+3, 0,(0:ℕ), 0, j+1+t) [fm]⊢* ( 6*j+3*t+8, 0,0, 0, 3*j+3*t+4) :=
      stepStar_trans pA (stepStar_trans pR5 (stepStar_trans pB (stepStar_trans pX1
        (stepStar_trans pTail (stepStar_trans pC (stepStar_trans pX2 pFin))))))
    rw [show 3*j+3+3*(j+1+t)+2 = 6*j+3*t+8 from by ring,
        show 3*(j+1+t)+1 = 3*j+3*t+4 from by ring]
    exact stepStar_stepPlus hStar (by intro h; simp only [Prod.mk.injEq] at h; omega)

theorem nonhalt : ¬halts fm c₀ := by
  have hboot : c₀ [fm]⊢* ((3:ℕ), 0, 0, 0, 1) := ⟨2, rfl⟩
  apply stepStar_not_halts_not_halts hboot
  apply progress_nonhalt (P := fun q ↦ ∃ C E, q = ((C, 0, 0, 0, E) : Q) ∧ E+1 ≤ C ∧ C ≤ 3*E)
  · rintro q ⟨C, E, rfl, hCE, hC3⟩
    exact ⟨(C+3*E+2, 0, 0, 0, 3*E+1), ⟨C+3*E+2, 3*E+1, rfl, by omega, by omega⟩,
      macro_round C E hCE hC3⟩
  · exact ⟨3, 1, rfl, by omega, by omega⟩

end Sz23_694_unofficial_380
