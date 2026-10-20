import BBfLean.FM
import Mathlib.Tactic.Ring
import BBfLean.Size23.Conjugacy
import BBfLean.Size23.Sz23_694_unofficial_17

/-!
# sz23_694_unofficial #25: [1/15, 49/3, 27/77, 10/49, 33/2]

Vector representation:
```
 0 -1 -1  0  0
 0 -1  0  2  0
 0  3  0 -1 -1
 1  0  1 -2  0
-1  1  0  0  1
```

This Fractran program may be a Cryptid.

It is proven equivalent to #17: `halts_iff_17 : halts fm c₀ ↔ halts fm17 c17₀`.  The two
machines have the same high-level macro table, so this one halts exactly when #17 does and
carries no independent open question.  The analysis of the family — canonical form, growth
engine, and the Collatz-like positivity invariant that is the reason it is a Cryptid —
belongs to #17.

The phase and macro lemmas below are retained only because the equivalence proof needs them
on this side; the `Equivalence with #17` section further down assembles them into a shared
driver.

Author: Claude Opus 4.8, Claude Opus 5
-/

namespace Sz23_694_unofficial_25

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d+2, e⟩
  | ⟨a, b, c, d+1, e+1⟩ => some ⟨a, b+3, c, d, e⟩
  | ⟨a, b, c, d+2, e⟩ => some ⟨a+1, b, c+1, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d, e+1⟩
  | _ => none

/-- Growth super-round (`R3,R2,R2,R2` repeated): with `b = c = 0` and `d ≥ 1`, every
unit of `e` moves into `d` as five units. -/
theorem phaseA : ∀ e a d, (⟨a, 0, 0, d+1, e⟩ : Q) [fm]⊢* ⟨a, 0, 0, d+1+5*e, 0⟩ := by
  intro e; induction e with
  | zero => intro a d; rw [show d+1+5*0 = d+1 from by ring]; finish
  | succ e ih =>
    intro a d
    step fm; step fm; step fm; step fm
    apply stepStar_trans (ih a (d+5))
    rw [show (d+5)+1+5*e = d+1+5*(e+1) from by ring]; finish

/-- Register-transfer drain (`R4` repeated): with `b = e = 0`, every two units of
`d` are moved, adding one to `a` and one to `c`. -/
theorem r4drain : ∀ k a c d, (⟨a, 0, c, d+2*k, 0⟩ : Q) [fm]⊢* ⟨a+k, 0, c+k, d, 0⟩ := by
  intro k; induction k with
  | zero => intro a c d; rw [show d+2*0 = d from by ring, show a+0 = a from by ring,
      show c+0 = c from by ring]; finish
  | succ k ih =>
    intro a c d
    rw [show d+2*(k+1) = (d+2*k)+2 from by ring]
    step fm
    apply stepStar_trans (ih (a+1) (c+1) d)
    rw [show (a+1)+k = a+(k+1) from by ring, show (c+1)+k = c+(k+1) from by ring]; finish

/-- Register-transfer drain (`R5,R1` repeated): with `b = d = 0`, every unit of `c`
is moved into `e`, decrementing `a`. -/
theorem r51drain : ∀ k a e, (⟨a+k, 0, k, 0, e⟩ : Q) [fm]⊢* ⟨a, 0, 0, 0, e+k⟩ := by
  intro k; induction k with
  | zero => intro a e; rw [show a+0 = a from by ring, show e+0 = e from by ring]; finish
  | succ k ih =>
    intro a e
    step fm; step fm
    apply stepStar_trans (ih a (e+1))
    rw [show (e+1)+k = e+(k+1) from by ring]; finish

/-- Balancing drain (`R1` repeated): with `d = e = 0`, `b` units are cancelled
against `c`. -/
theorem bcdrain : ∀ n a c, (⟨a, n, c+n, 0, 0⟩ : Q) [fm]⊢* ⟨a, 0, c, 0, 0⟩ := by
  intro n; induction n with
  | zero => intro a c; rw [show c+0 = c from by ring]; finish
  | succ n ih =>
    intro a c
    rw [show c+(n+1) = (c+n)+1 from by ring]
    step fm
    exact ih a c

/-- Macro-step for `e` odd (`e = 2f+1`): `(a,0,0,2,2f+1) ⊢⁺ (a+2,0,0,2,5f)`. -/
theorem oddmacro : ∀ a f, (⟨a, 0, 0, 2, 2*f+1⟩ : Q) [fm]⊢⁺ ⟨a+2, 0, 0, 2, 5*f⟩ := by
  intro a f
  rcases f with _ | f'
  · -- f = 0
    apply stepStar_stepPlus_stepPlus (phaseA (2*0+1) a 1)
    rw [show 1+1+5*(2*0+1) = 1+2*3 from by ring]
    apply stepStar_stepPlus_stepPlus (r4drain 3 a 0 1)
    rw [show a+3 = (a+2)+1 from by ring]
    step fm; step fm; step fm; step fm; step fm; step fm
    rw [show 5*0 = 0 from by ring]; finish
  · -- f = f'+1
    apply stepStar_stepPlus_stepPlus (phaseA (2*(f'+1)+1) a 1)
    rw [show 1+1+5*(2*(f'+1)+1) = 1+2*(8+5*f') from by ring]
    apply stepStar_stepPlus_stepPlus (r4drain (8+5*f') a 0 1)
    rw [show (0:ℕ)+(8+5*f') = 8+5*f' from by ring, show a+(8+5*f') = (a+7+5*f')+1 from by ring]
    step fm
    rw [show 8+5*f' = (7+5*f')+1 from by ring]
    step fm; step fm
    rw [show 7+5*f' = (4+5*f')+3 from by ring]
    apply stepStar_trans (bcdrain 3 (a+7+5*f') (4+5*f'))
    rw [show a+7+5*f' = (a+3)+(4+5*f') from by ring]
    apply stepStar_trans (r51drain (4+5*f') (a+3) 0)
    rw [show (0:ℕ)+(4+5*f') = 4+5*f' from by ring]
    step fm; step fm
    rw [show 5*(f'+1) = (4+5*f')+1 from by ring]; finish

/-- Macro-step for `e` even (`e = 2f`): `(a+1,0,0,2,2f) ⊢⁺ (a,0,0,2,2+5f)`.
This is the only rule that decreases `a`, hence the only way the machine can halt. -/
theorem evenmacro : ∀ A f, (⟨A+1, 0, 0, 2, 2*f⟩ : Q) [fm]⊢⁺ ⟨A, 0, 0, 2, 2+5*f⟩ := by
  intro A f
  apply stepStar_stepPlus_stepPlus (phaseA (2*f) (A+1) 1)
  rw [show 1+1+5*(2*f) = 0+2*(1+5*f) from by ring]
  apply stepStar_stepPlus_stepPlus (r4drain (1+5*f) (A+1) 0 0)
  rw [show (0:ℕ)+(1+5*f) = 1+5*f from by ring]
  apply stepStar_stepPlus_stepPlus (r51drain (1+5*f) (A+1) 0)
  rw [show (0:ℕ)+(1+5*f) = 1+5*f from by ring]
  step fm; step fm
  rw [show 2+5*f = (1+5*f)+1 from by ring]; finish

/-- Opening: `c₀` reaches the first canonical state `(0,0,0,2,1)` via `R5`, `R2`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 0, 2, 1⟩ : Q) := by
  execute fm 2

/-!
## Equivalence with #17

#25 is not a register relabeling of #17 — no permutation conjugates the two step
functions. But the proven macro tables are the same abstract map after the linear change
of size variable `d₁₇ = 5·e₂₅ + 2`, so the two can be compared with a shared driver
(see `BBfLean/Size23/Conjugacy.lean`).

The driver state `(a, E)` stands for carry `a`, size `E + 2` in #25 and size `5E + 12` in
#17.  Keeping `e ≥ 2` is what makes both macro-steps applicable at both parities: at
`e = 1` the #17 size would be `7`, below the `d = 2n+9` covered by `oddmacro`.  The set
`e ≥ 2` is closed because every macro output is `≥ 5`, and both orbits reach
`(a, E) = (1, 0)` shortly after their bootstrap.
-/

/-- Machine #17. -/
abbrev fm17 := Sz23_694_unofficial_17.fm

/-- The start configuration of #17. -/
abbrev c17₀ := Sz23_694_unofficial_17.c₀

/-- The halting route for #25: carry `a = 0` with the size even. -/
theorem halts_even : ∀ j, halts fm (⟨0, 0, 0, 2, 2*j+2⟩ : Q) := by
  intro j
  have h₁ := phaseA (2*j+2) 0 1
  rw [show (1:ℕ)+1 = 2 from by ring, show (1:ℕ)+1+5*(2*j+2) = 0+2*(5*j+6) from by ring] at h₁
  have h₂ := r4drain (5*j+6) 0 0 0
  rw [show (0:ℕ)+(5*j+6) = 5*j+6 from by ring] at h₂
  have h₃ := r51drain (5*j+6) 0 0
  rw [show (0:ℕ)+(5*j+6) = 5*j+6 from by ring] at h₃
  exact stepStar_halts (stepStar_trans h₁ (stepStar_trans h₂ h₃)) (halted_halts (by rfl))

/-- The shared abstract driver: carry `a`, size `E + 2` here and `5E + 12` in #17. -/
def dstep : ℕ × ℕ → ℕ × ℕ := fun p ↦
  if p.2 % 2 = 0 then (p.1 - 1, 5*(p.2/2) + 5) else (p.1 + 2, 5*(p.2/2) + 3)

/-- The driver is dead exactly when the carry has hit `0` on an even size. -/
def Dead : ℕ × ℕ → Prop := fun p ↦ p.2 % 2 = 0 ∧ p.1 = 0

/-- The driver state as a canonical state of #25. -/
def emb : ℕ × ℕ → Q := fun p ↦ ⟨p.1, 0, 0, 2, p.2 + 2⟩

/-- The driver state as a canonical state of #17. -/
def emb17 : ℕ × ℕ → Sz23_694_unofficial_17.Q := fun p ↦ ⟨p.1, 0, 0, 5*p.2 + 12, 0⟩

theorem dstep_even (A j : ℕ) : dstep (A+1, 2*j) = (A, 5*j+5) := by
  simp only [dstep]; rw [ite_eq_left (by omega)]; simp only [Prod.mk.injEq]; omega

theorem dstep_odd (a j : ℕ) : dstep (a, 2*j+1) = (a+2, 5*j+3) := by
  simp only [dstep]; rw [ite_eq_right (by omega)]; simp only [Prod.mk.injEq, true_and]; omega

theorem drive : ∀ p, ¬ Dead p → (emb p) [fm]⊢⁺ (emb (dstep p)) := by
  rintro ⟨a, E⟩ hD
  obtain ⟨j, hj | hj⟩ : ∃ j, E = 2*j ∨ E = 2*j+1 := ⟨E/2, by omega⟩
  · obtain ⟨A, rfl⟩ : ∃ A, a = A+1 := ⟨a-1, by simp only [Dead, hj] at hD; omega⟩
    subst hj
    have h := evenmacro A (j+1)
    rw [show 2*(j+1) = 2*j+2 from by ring, show 2+5*(j+1) = (5*j+5)+2 from by ring] at h
    rw [dstep_even]; simp only [emb]; exact h
  · subst hj
    have h := oddmacro a (j+1)
    rw [show 2*(j+1)+1 = (2*j+1)+2 from by ring, show 5*(j+1) = (5*j+3)+2 from by ring] at h
    rw [dstep_odd]; simp only [emb]; exact h

theorem drive17 : ∀ p, ¬ Dead p → (emb17 p) [fm17]⊢⁺ (emb17 (dstep p)) := by
  rintro ⟨a, E⟩ hD
  obtain ⟨j, hj | hj⟩ : ∃ j, E = 2*j ∨ E = 2*j+1 := ⟨E/2, by omega⟩
  · obtain ⟨A, rfl⟩ : ∃ A, a = A+1 := ⟨a-1, by simp only [Dead, hj] at hD; omega⟩
    subst hj
    have h := Sz23_694_unofficial_17.evenmacro A (5*j+5)
    rw [show 2*(5*j+5)+2 = 5*(2*j)+12 from by ring,
        show 5*(5*j+5)+12 = 5*(5*j+5)+12 from by ring] at h
    rw [dstep_even]; simp only [emb17]; exact h
  · subst hj
    have h := Sz23_694_unofficial_17.oddmacro a (5*j+4)
    rw [show 2*(5*j+4)+9 = 5*(2*j+1)+12 from by ring,
        show 5*(5*j+4)+7 = 5*(5*j+3)+12 from by ring] at h
    rw [dstep_odd]; simp only [emb17]; exact h

theorem dead_halts : ∀ p, Dead p → halts fm (emb p) := by
  rintro ⟨a, E⟩ ⟨hE, ha⟩
  simp only at hE ha
  subst ha
  obtain ⟨j, rfl⟩ : ∃ j, E = 2*j := ⟨E/2, by omega⟩
  have h := halts_even j
  simpa only [emb] using h

theorem dead_halts17 : ∀ p, Dead p → halts fm17 (emb17 p) := by
  rintro ⟨a, E⟩ ⟨hE, ha⟩
  simp only at hE ha
  subst ha
  obtain ⟨j, rfl⟩ : ∃ j, E = 2*j := ⟨E/2, by omega⟩
  have h := Sz23_694_unofficial_17.halts_even (5*j+5)
  rw [show 2*(5*j+5)+2 = 5*(2*j)+12 from by ring] at h
  simpa only [emb17] using h

/-- **#25 halts iff #17 halts.** -/
theorem halts_iff_17 : halts fm c₀ ↔ halts fm17 c17₀ := by
  have p25 : c₀ [fm]⊢* (emb (1, 0)) := by
    have h₁ := oddmacro 0 0
    rw [show 2*0+1 = 1 from by ring, show 5*0 = 0 from by ring] at h₁
    have h₂ := evenmacro 1 0
    rw [show 2*0 = 0 from by ring, show 2+5*0 = 0+2 from by ring] at h₂
    refine stepStar_trans bootstrap (stepPlus_stepStar (stepPlus_trans h₁ ?_))
    simpa only [emb] using h₂
  have p17 : c17₀ [fm17]⊢* (emb17 (1, 0)) := by
    refine stepStar_trans Sz23_694_unofficial_17.bootstrap (stepPlus_stepStar ?_)
    have h := Sz23_694_unofficial_17.evenmacro 1 0
    rw [show 2*0+2 = 2 from by ring, show 5*0+12 = 5*0+12 from by ring] at h
    simpa only [emb17] using h
  exact (Conj.halts_iff_of_stepStar p25).trans
    ((Conj.halts_iff_of_driver drive drive17 dead_halts dead_halts17 (1, 0)).trans
      (Conj.halts_iff_of_stepStar p17).symm)

end Sz23_694_unofficial_25
