import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #614: [9/10, 3773/5, 55/21, 2/11, 25/2]

Vector representation:
```
-1  2 -1  0  0
 0  0 -1  3  1
 0 -1  1 -1  1
 1  0  0  0 -1
-1  0  2  0  0
```

This Fractran program doesn't halt. It belongs to the same cluster as #613/#607: the
induced high-level map on canonical states `(0,0,0,d,e)` (with `d,e ≥ 1`) is numerically
identical to #613, but the machine is NOT a register-relabel of #613 (the a↔c swap fails
on rule `R3`, which increments `c` in both machines), so every internal phase is different.
Each round first pumps the counter `e` back into `a` via `R4`, opens with `R5,R1,R1`, then
runs an interleaved `R3,R1` alternation that shifts the working register into `d` while
growing `a`/`b`. In the shallow regime (`e ≤ d+2`) register `a` drains first and the round
finishes with an `R2,R3` alternation, landing with `e ≡ 2 (mod 3)`. In the deep regime
(`e > d+2`, always reached with `e ≡ 2 (mod 3)`) the working register `d` drains first;
`R4` then refills `a` from `e`, a base-3 `R5,R1,R1` loop burns `a` down, and a final
`R2,R3` alternation lands on the next canonical state `(0,0,0,2d+8M+15,2d+8M+13)`. The
invariant `P = (0,0,0,d,e)` with `d,e ≥ 1` and `(e ≤ d+2 ∨ e ≡ 2 mod 3)` is closed under
one round and contains the orbit; only the 3-step bootstrap `(1,0,0,0,0) ⊢³ (0,0,0,6,2)`
is needed.

Author: Claude (Opus 4.8)
Tokens used: 141818
-/

namespace Sz23_694_unofficial_614

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b, c+1, d, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b, c, d+3, e+1⟩
  | ⟨a, b+1, c, d+1, e⟩ => some ⟨a, b, c+1, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a+1, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+2, d, e⟩
  | _ => none

/-! ## Single-step rule lemmas -/

/-- `R1` (`a≥1, c≥1`): `a-1, b+2, c-1`. -/
theorem sR1 : ∀ a b c d e, ((a+1,b,c+1,d,e):Q) [fm]⊢ (a,b+2,c,d,e) := by
  intro a b c d e; rfl

/-- `R2` (`a=0, c≥1`): `c-1, d+3, e+1`. -/
theorem sR2 : ∀ b c d e, ((0,b,c+1,d,e):Q) [fm]⊢ (0,b,c,d+3,e+1) := by
  intro b c d e; rcases b with _|b <;> rfl

/-- `R3` (`c=0, b≥1, d≥1`): `b-1, c+1, d-1, e+1`. -/
theorem sR3 : ∀ a b d e, ((a,b+1,0,d+1,e):Q) [fm]⊢ (a,b,1,d,e+1) := by
  intro a b d e; rcases a with _|a <;> rfl

/-- `R4` (`c=0, b=0, e≥1`): `a+1, e-1`. -/
theorem sR4b0 : ∀ a d e, ((a,0,0,d,e+1):Q) [fm]⊢ (a+1,0,0,d,e) := by
  intro a d e; rcases a with _|a <;> rcases d with _|d <;> rfl

/-- `R4` (`c=0, d=0, e≥1`): `a+1, e-1`. -/
theorem sR4d0 : ∀ a b e, ((a,b,0,0,e+1):Q) [fm]⊢ (a+1,b,0,0,e) := by
  intro a b e; rcases a with _|a <;> rcases b with _|b <;> rfl

/-- `R5` (`a≥1, c=0, e=0, b=0`): `a-1, c+2`. -/
theorem sR5b0 : ∀ a d, ((a+1,0,0,d,0):Q) [fm]⊢ (a,0,2,d,0) := by
  intro a d; rcases d with _|d <;> rfl

/-- `R5` (`a≥1, c=0, e=0, d=0`): `a-1, c+2`. -/
theorem sR5d0 : ∀ a b, ((a+1,b,0,0,0):Q) [fm]⊢ (a,b,2,0,0) := by
  intro a b; rcases b with _|b <;> rfl

/-! ## Phase lemmas -/

/-- `R4` chain (`b=0`): pump all of `e` into `a`. -/
theorem eToA_b0 : ∀ e a d, ((a,0,0,d,e):Q) [fm]⊢* (a+e,0,0,d,0) := by
  intro e; induction' e with e ih <;> intro a d
  · simp only [Nat.add_zero]; finish
  · have h := ih (a+1) d
    rw [show (a+1)+e = a+(e+1) from by ring] at h
    exact stepStar_trans (step_stepStar (sR4b0 a d e)) h

/-- `R4` chain (`d=0`): pump all of `e` into `a` (any `b`). -/
theorem eToA_d0 : ∀ e a b, ((a,b,0,0,e):Q) [fm]⊢* (a+e,b,0,0,0) := by
  intro e; induction' e with e ih <;> intro a b
  · simp only [Nat.add_zero]; finish
  · have h := ih (a+1) b
    rw [show (a+1)+e = a+(e+1) from by ring] at h
    exact stepStar_trans (step_stepStar (sR4d0 a b e)) h

/-- Opening `R5,R1,R1` block (`b=0`). -/
theorem SPIN0 : ∀ a d, ((a+3,0,0,d,0):Q) [fm]⊢* (a,4,0,d,0) := by
  intro a d
  exact stepStar_trans (step_stepStar (sR5b0 (a+2) d))
    (stepStar_trans (step_stepStar (sR1 (a+1) 0 1 d 0)) (step_stepStar (sR1 a 2 0 d 0)))

/-- Base-loop `R5,R1,R1` block (`d=0`). -/
theorem SPINd0 : ∀ a b, ((a+3,b,0,0,0):Q) [fm]⊢* (a,b+4,0,0,0) := by
  intro a b
  exact stepStar_trans (step_stepStar (sR5d0 (a+2) b))
    (stepStar_trans (step_stepStar (sR1 (a+1) b 1 0 0)) (step_stepStar (sR1 a (b+2) 0 0 0)))

/-- Base-3 loop on `a` with `d=0`: `R5,R1,R1` block repeated `q` times, `b += 4`, `a -= 3`. -/
theorem BASEq : ∀ q a b, ((a+3*q,b,0,0,0):Q) [fm]⊢* (a,b+4*q,0,0,0) := by
  intro q; induction' q with q ih <;> intro a b
  · simp only [Nat.mul_zero, Nat.add_zero]; finish
  · have hspin := SPINd0 (a+3*q) b
    rw [show (a+3*q)+3 = a+3*(q+1) from by ring] at hspin
    have h := ih a (b+4)
    rw [show (b+4)+4*q = b+4*(q+1) from by ring] at h
    exact stepStar_trans hspin h

/-- Interleaved `R3,R1` pairs (`c=0`): shift `k` from `a`,`d` while growing `b`,`e`. -/
theorem ALT13 : ∀ k a b d e, ((a+k,b+1,0,d+k,e):Q) [fm]⊢* (a,b+1+k,0,d,e+k) := by
  intro k; induction' k with k ih <;> intro a b d e
  · simp only [Nat.add_zero]; finish
  · rw [show a+(k+1) = (a+k)+1 from by ring, show d+(k+1) = (d+k)+1 from by ring]
    have h := ih a (b+1) d (e+1)
    rw [show (b+1)+1+k = b+1+(k+1) from by ring, show (e+1)+k = e+(k+1) from by ring] at h
    exact stepStar_trans (step_stepStar (sR3 ((a+k)+1) b (d+k) e))
      (stepStar_trans (step_stepStar (sR1 (a+k) b 0 (d+k) (e+1))) h)

/-- Interleaved `R2,R3` pairs then a final `R2` (`a=0`): drain `b`, growing `d`,`e`. -/
theorem ALT23 : ∀ k d e, ((0,k,1,d,e):Q) [fm]⊢* (0,0,0,d+3+2*k,e+1+2*k) := by
  intro k; induction' k with k ih <;> intro d e
  · simp only [Nat.mul_zero, Nat.add_zero]
    exact step_stepStar (sR2 0 0 d e)
  · have h := ih (d+2) (e+2)
    rw [show (d+2)+3+2*k = d+3+2*(k+1) from by ring,
        show (e+2)+1+2*k = e+1+2*(k+1) from by ring] at h
    exact stepStar_trans (step_stepStar (sR2 (k+1) 0 d e))
      (stepStar_trans (step_stepStar (sR3 0 k (d+2) (e+1))) h)

/-! ## Canonical → canonical macros -/

/-- Shallow round, `e = 1`. -/
theorem macroSh1 : ∀ d, ((0,0,0,d,1):Q) [fm]⊢⁺ (0,0,0,d+6,2) := by
  intro d
  refine stepStar_stepPlus ?_ (by intro heq; simp only [Prod.mk.injEq] at heq; omega)
  have h1 : ((0,0,0,d,1):Q) [fm]⊢* (1,0,0,d,0) := by
    have := eToA_b0 1 0 d; simpa using this
  exact stepStar_trans h1 (stepStar_trans (step_stepStar (sR5b0 0 d))
    (stepStar_trans (step_stepStar (sR2 0 1 d 0)) (step_stepStar (sR2 0 0 (d+3) 1))))

/-- Shallow round, `e = 2`. -/
theorem macroSh2 : ∀ d, ((0,0,0,d,2):Q) [fm]⊢⁺ (0,0,0,d+7,5) := by
  intro d
  refine stepStar_stepPlus ?_ (by intro heq; simp only [Prod.mk.injEq] at heq; omega)
  have h1 : ((0,0,0,d,2):Q) [fm]⊢* (2,0,0,d,0) := by
    have := eToA_b0 2 0 d; simpa using this
  have h23 := ALT23 2 d 0
  rw [show d+3+2*2 = d+7 from by ring, show (0:ℕ)+1+2*2 = 5 from by ring] at h23
  exact stepStar_trans h1 (stepStar_trans (step_stepStar (sR5b0 1 d))
    (stepStar_trans (step_stepStar (sR1 0 0 1 d 0)) h23))

/-- Shallow round, `e = f+3 ≤ d+2` (`d = f+1+g`). -/
theorem macroSh3 : ∀ f g, ((0,0,0,f+1+g,f+3):Q) [fm]⊢⁺ (0,0,0,2*f+g+9,3*f+8) := by
  intro f g
  refine stepStar_stepPlus ?_ (by intro heq; simp only [Prod.mk.injEq] at heq; omega)
  have h1 : ((0,0,0,f+1+g,f+3):Q) [fm]⊢* (f+3,0,0,f+1+g,0) := by
    have := eToA_b0 (f+3) 0 (f+1+g); simpa using this
  have h2 : ((f+3,0,0,f+1+g,0):Q) [fm]⊢* (f,4,0,f+1+g,0) := SPIN0 f (f+1+g)
  have h3 : ((f,4,0,f+1+g,0):Q) [fm]⊢* (0,f+4,0,g+1,f) := by
    have h := ALT13 f 0 3 (g+1) 0
    simp only [Nat.zero_add] at h
    rw [show (g+1)+f = f+1+g from by ring, show 3+1+f = f+4 from by ring] at h
    exact h
  have h5 : ((0,f+3,1,g,f+1):Q) [fm]⊢* (0,0,0,2*f+g+9,3*f+8) := by
    have h := ALT23 (f+3) g (f+1)
    rw [show g+3+2*(f+3) = 2*f+g+9 from by ring,
        show (f+1)+1+2*(f+3) = 3*f+8 from by ring] at h
    exact h
  exact stepStar_trans h1 (stepStar_trans h2 (stepStar_trans h3
    (stepStar_trans (step_stepStar (sR3 0 (f+3) g f)) h5)))

/-- Deep round, `e = 3M+5 > d+2`. -/
theorem macroDeep : ∀ d M, d ≤ 3*M+2 →
    ((0,0,0,d,3*M+5):Q) [fm]⊢⁺ (0,0,0,2*d+8*M+15,2*d+8*M+13) := by
  intro d M hd
  refine stepStar_stepPlus ?_ (by intro heq; simp only [Prod.mk.injEq] at heq; omega)
  obtain ⟨s, hs⟩ : ∃ s, 3*M+2 = d + s := ⟨3*M+2-d, by omega⟩
  have h1 : ((0,0,0,d,3*M+5):Q) [fm]⊢* (3*M+5,0,0,d,0) := by
    have := eToA_b0 (3*M+5) 0 d; simpa using this
  have h2 : ((3*M+5,0,0,d,0):Q) [fm]⊢* (3*M+2,4,0,d,0) := by
    have h := SPIN0 (3*M+2) d
    rw [show (3*M+2)+3 = 3*M+5 from by ring] at h
    exact h
  have h3 : ((3*M+2,4,0,d,0):Q) [fm]⊢* (s,d+4,0,0,d) := by
    have h := ALT13 d s 3 0 0
    simp only [Nat.zero_add] at h
    rw [show s+d = 3*M+2 from by omega, show 3+1+d = d+4 from by ring] at h
    exact h
  have h4 : ((s,d+4,0,0,d):Q) [fm]⊢* (3*M+2,d+4,0,0,0) := by
    have h := eToA_d0 d s (d+4)
    rw [show s+d = 3*M+2 from by omega] at h
    exact h
  have h5 : ((3*M+2,d+4,0,0,0):Q) [fm]⊢* (2,d+4+4*M,0,0,0) := by
    have h := BASEq M 2 (d+4)
    rw [show 2+3*M = 3*M+2 from by ring, show (d+4)+4*M = d+4+4*M from by ring] at h
    exact h
  have h6 : ((2,d+4+4*M,0,0,0):Q) [fm]⊢* (0,d+6+4*M,1,0,0) := by
    have hr1 := sR1 0 (d+4+4*M) 1 0 0
    rw [show (d+4+4*M)+2 = d+6+4*M from by ring] at hr1
    exact stepStar_trans (step_stepStar (sR5d0 1 (d+4+4*M))) (step_stepStar hr1)
  have h7 : ((0,d+6+4*M,1,0,0):Q) [fm]⊢* (0,0,0,2*d+8*M+15,2*d+8*M+13) := by
    have h := ALT23 (d+6+4*M) 0 0
    rw [show (0:ℕ)+3+2*(d+6+4*M) = 2*d+8*M+15 from by ring,
        show (0:ℕ)+1+2*(d+6+4*M) = 2*d+8*M+13 from by ring] at h
    exact h
  exact stepStar_trans h1 (stepStar_trans h2 (stepStar_trans h3
    (stepStar_trans h4 (stepStar_trans h5 (stepStar_trans h6 h7)))))

/-! ## Invariant and main theorem -/

def P (q : Q) : Prop :=
  ∃ d e, q = ((0,0,0,d,e):Q) ∧ 1 ≤ d ∧ 1 ≤ e ∧ (e ≤ d+2 ∨ e % 3 = 2)

theorem progress : ∀ q, P q → ∃ q', P q' ∧ q [fm]⊢⁺ q' := by
  intro q hq
  obtain ⟨d, e, rfl, hd, he, hP⟩ := hq
  by_cases hsh : e ≤ d+2
  · rcases e with _ | e
    · omega
    · rcases e with _ | e
      · exact ⟨_, ⟨d+6, 2, rfl, by omega, by omega, by omega⟩, macroSh1 d⟩
      · rcases e with _ | e
        · exact ⟨_, ⟨d+7, 5, rfl, by omega, by omega, by omega⟩, macroSh2 d⟩
        · obtain ⟨g, rfl⟩ : ∃ g, d = e+1+g := ⟨d-(e+1), by omega⟩
          exact ⟨_, ⟨2*e+g+9, 3*e+8, rfl, by omega, by omega, by omega⟩, macroSh3 e g⟩
  · have hmod : e % 3 = 2 := by rcases hP with h | h <;> omega
    obtain ⟨M, rfl⟩ : ∃ M, e = 3*M+5 := ⟨(e-5)/3, by omega⟩
    exact ⟨_, ⟨2*d+8*M+15, 2*d+8*M+13, rfl, by omega, by omega, by omega⟩,
      macroDeep d M (by omega)⟩

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (0,0,0,6,2)) (by execute fm 3)
  exact progress_nonhalt P progress ⟨6, 2, rfl, by omega, by omega, by omega⟩

end Sz23_694_unofficial_614
