import BBfLean.FM
import Mathlib.Tactic.Ring
import BBfLean.Size23.Conjugacy
import BBfLean.Size23.Sz23_694_unofficial_17

/-!
# sz23_694_unofficial #247: [27/35, 1/33, 25/3, 22/25, 21/2]

Vector representation:
```
 0  3 -1 -1  0
 0 -1  0  0 -1
 0 -1  2  0  0
 1  0 -2  0  1
-1  1  0  1  0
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

namespace Sz23_694_unofficial_247

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a, b+3, c, d, e⟩
  | ⟨a, b+1, c, d, e+1⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c+2, d, e⟩
  | ⟨a, b, c+2, d, e⟩ => some ⟨a+1, b, c, d, e+1⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d+1, e⟩
  | _ => none

/-- Register-transfer drain (`A4` repeated): with `b = d = 0`, every two units of
`c` are moved, adding one to `a` and one to `e`. -/
theorem a4drain : ∀ k a c e, (⟨a, 0, c+2*k, 0, e⟩ : Q) [fm]⊢* ⟨a+k, 0, c, 0, e+k⟩ := by
  intro k; induction k with
  | zero => intro a c e; rw [show c+2*0 = c from by ring, show a+0 = a from by ring, show e+0 = e from by ring]; finish
  | succ k ih =>
    intro a c e
    rw [show c+2*(k+1) = (c+2*k)+2 from by ring]
    step fm
    apply stepStar_trans (ih (a+1) c (e+1))
    rw [show (a+1)+k = a+(k+1) from by ring, show (e+1)+k = e+(k+1) from by ring]; finish

/-- Drain (`A3` repeated): with `d = e = 0`, every unit of `b` is moved into `c`,
adding two to `c`. -/
theorem a3drain : ∀ b a c, (⟨a, b, c, 0, 0⟩ : Q) [fm]⊢* ⟨a, 0, c+2*b, 0, 0⟩ := by
  intro b; induction b with
  | zero => intro a c; rw [show c+2*0 = c from by ring]; finish
  | succ b ih =>
    intro a c
    step fm
    apply stepStar_trans (ih a (c+2))
    rw [show (c+2)+2*b = c+2*(b+1) from by ring]; finish

/-- Drain (`A2` repeated): with `c = d = 0`, every unit of `e` cancels one unit of
`b`. -/
theorem a2drain : ∀ k a b e, (⟨a, b+k, 0, 0, e+k⟩ : Q) [fm]⊢* ⟨a, b, 0, 0, e⟩ := by
  intro k; induction k with
  | zero => intro a b e; rw [show b+0 = b from by ring, show e+0 = e from by ring]; finish
  | succ k ih =>
    intro a b e
    rw [show b+(k+1) = (b+k)+1 from by ring, show e+(k+1) = (e+k)+1 from by ring]
    step fm
    exact ih a b e

/-- Super-round (`A5,A2` repeated): with `b = c = 0`, every unit of `e` moves one
unit of `a` into `d`. -/
theorem a5a2drain : ∀ k a d, (⟨a+k, 0, 0, d, k⟩ : Q) [fm]⊢* ⟨a, 0, 0, d+k, 0⟩ := by
  intro k; induction k with
  | zero => intro a d; rw [show a+0 = a from by ring, show d+0 = d from by ring]; finish
  | succ k ih =>
    intro a d
    rw [show a+(k+1) = (a+k)+1 from by ring]
    step fm; step fm
    apply stepStar_trans (ih a (d+1))
    rw [show (d+1)+k = d+(k+1) from by ring]; finish

/-- Growth loop (`A3,A1,A1` repeated): with `c = e = 0` and `b ≥ 1`, the quantity
`2b + c + 5d` is preserved, so the loop drains `d` and `b` and finishes (via
`a3drain`) at `c = 2(b+1)+5d`. -/
theorem loopd : ∀ d a b, (⟨a, b+1, 0, d, 0⟩ : Q) [fm]⊢* ⟨a, 0, 2*(b+1)+5*d, 0, 0⟩ := by
  intro d
  induction' d using Nat.strongRecOn with d ih
  intro a b
  rcases d with _ | _ | d''
  · apply stepStar_trans (a3drain (b+1) a 0)
    rw [show (0:ℕ)+2*(b+1) = 2*(b+1)+5*0 from by ring]; finish
  · step fm; step fm
    apply stepStar_trans (a3drain (b+3) a 1)
    rw [show 1+2*(b+3) = 2*(b+1)+5*1 from by ring]; finish
  · step fm; step fm; step fm
    apply stepStar_trans (ih d'' (by omega) a (b+5))
    rw [show 2*((b+5)+1)+5*d'' = 2*(b+1)+5*(d''+2) from by ring]; finish

/-- Loop entry: from `(a,0,2,d+2,0)` the growth loop reaches `(a,0,5(d+2)+2,0,0)`. -/
theorem loopentry : ∀ d a, (⟨a, 0, 2, d+2, 0⟩ : Q) [fm]⊢* ⟨a, 0, 5*(d+2)+2, 0, 0⟩ := by
  intro d a
  step fm; step fm
  apply stepStar_trans (loopd d a 5)
  rw [show 2*(5+1)+5*d = 5*(d+2)+2 from by ring]; finish

/-- Macro-step for `c` odd (`c = 2n+11`): `(a,0,2n+11,0,0) ⊢⁺ (a+2,0,5n+12,0,0)`. -/
theorem oddmacro : ∀ A n, (⟨A, 0, 2*n+11, 0, 0⟩ : Q) [fm]⊢⁺ ⟨A+2, 0, 5*n+12, 0, 0⟩ := by
  intro A n
  rw [show 2*n+11 = 1+2*(n+5) from by ring]
  apply stepStar_stepPlus_stepPlus (a4drain (n+5) A 1 0)
  rw [show (0:ℕ)+(n+5) = n+5 from by ring]
  step fm; step fm
  rw [show (n+5:ℕ) = (n+1)+4 from by ring]
  apply stepStar_trans (a2drain 4 (A+(n+4)) 0 (n+1))
  rw [show A+(n+4) = (A+3)+(n+1) from by ring]
  apply stepStar_trans (a5a2drain (n+1) (A+3) 0)
  rw [show (0:ℕ)+(n+1) = n+1 from by ring]
  step fm; step fm
  apply stepStar_trans (loopentry n (A+2))
  rw [show 5*(n+2)+2 = 5*n+12 from by ring]; finish

/-- Macro-step for `c` even (`c = 2m+2`): `(a+1,0,2m+2,0,0) ⊢⁺ (a,0,5m+12,0,0)`. -/
theorem evenmacro : ∀ A m, (⟨A+1, 0, 2*m+2, 0, 0⟩ : Q) [fm]⊢⁺ ⟨A, 0, 5*m+12, 0, 0⟩ := by
  intro A m
  rw [show 2*m+2 = 0+2*(m+1) from by ring]
  apply stepStar_stepPlus_stepPlus (a4drain (m+1) (A+1) 0 0)
  rw [show (0:ℕ)+(m+1) = m+1 from by ring]
  apply stepStar_stepPlus_stepPlus (a5a2drain (m+1) (A+1) 0)
  rw [show (0:ℕ)+(m+1) = m+1 from by ring]
  step fm; step fm
  apply stepStar_trans (loopentry m A)
  rw [show 5*(m+2)+2 = 5*m+12 from by ring]; finish

/-- Opening: `c₀` reaches the first canonical state `(2,0,2,0,0)`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨2, 0, 2, 0, 0⟩ : Q) := by
  execute fm 15

/-!
## Equivalence with #17

#17 and #247 are *not* register relabelings: the docstring's relabel
`c₁₇↦e, d₁₇↦c, e₁₇↦d` swaps the priority of two rules whose guards overlap, and the
resulting conjugacy genuinely fails (on states with `b,c,d,e ≥ 1`, which the orbit does
visit). But their proven macro tables are the *same* abstract map, so they can be
compared with a shared driver instead — see `BBfLean/Size23/Conjugacy.lean`.

The driver state `(a, X)` stands for carry `a` and size `X + 12`; `X + 12 ≥ 12` is exactly
what makes both machines' macro-steps applicable at both parities (`#17` covers odd sizes
`≥ 9`, `#247` odd sizes `≥ 11`), and the driver is closed because every macro output is
`≥ 12`.  Both orbits reach `(a, X) = (1, 0)` after their bootstrap plus one even macro.
-/

/-- Machine #17. -/
abbrev fm17 := Sz23_694_unofficial_17.fm

/-- The start configuration of #17. -/
abbrev c17₀ := Sz23_694_unofficial_17.c₀

/-- The halting route for #247: carry `a = 0` with the size even. -/
theorem halts_even : ∀ m, halts fm (⟨0, 0, 2*m+2, 0, 0⟩ : Q) := by
  intro m
  have h₁ := a4drain (m+1) 0 0 0
  rw [show (0:ℕ)+2*(m+1) = 2*m+2 from by ring, show (0:ℕ)+(m+1) = m+1 from by ring] at h₁
  have h₂ := a5a2drain (m+1) 0 0
  rw [show (0:ℕ)+(m+1) = m+1 from by ring] at h₂
  exact stepStar_halts (stepStar_trans h₁ h₂) (halted_halts (by rfl))

/-- The shared abstract driver: carry `a`, size `X + 12`. -/
def dstep : ℕ × ℕ → ℕ × ℕ := fun p ↦
  if p.2 % 2 = 0 then (p.1 - 1, 5*(p.2/2) + 25) else (p.1 + 2, 5*(p.2/2) + 5)

/-- The driver is dead exactly when the carry has hit `0` on an even size. -/
def Dead : ℕ × ℕ → Prop := fun p ↦ p.2 % 2 = 0 ∧ p.1 = 0

/-- The driver state as a canonical state of #247. -/
def emb : ℕ × ℕ → Q := fun p ↦ ⟨p.1, 0, p.2 + 12, 0, 0⟩

/-- The driver state as a canonical state of #17. -/
def emb17 : ℕ × ℕ → Sz23_694_unofficial_17.Q := fun p ↦ ⟨p.1, 0, 0, p.2 + 12, 0⟩

theorem dstep_even (A j : ℕ) : dstep (A+1, 2*j) = (A, 5*j+25) := by
  simp only [dstep]; rw [ite_eq_left (by omega)]; simp only [Prod.mk.injEq]; omega

theorem dstep_odd (a j : ℕ) : dstep (a, 2*j+1) = (a+2, 5*j+5) := by
  simp only [dstep]; rw [ite_eq_right (by omega)]; simp only [Prod.mk.injEq, true_and]; omega

theorem drive : ∀ p, ¬ Dead p → (emb p) [fm]⊢⁺ (emb (dstep p)) := by
  rintro ⟨a, X⟩ hD
  obtain ⟨j, hj | hj⟩ : ∃ j, X = 2*j ∨ X = 2*j+1 := ⟨X/2, by omega⟩
  · obtain ⟨A, rfl⟩ : ∃ A, a = A+1 := ⟨a-1, by simp only [Dead, hj] at hD; omega⟩
    subst hj
    have h := evenmacro A (j+5)
    rw [show 2*(j+5)+2 = 2*j+12 from by ring, show 5*(j+5)+12 = 5*j+25+12 from by ring] at h
    rw [dstep_even]; simp only [emb]; exact h
  · subst hj
    have h := oddmacro a (j+1)
    rw [show 2*(j+1)+11 = (2*j+1)+12 from by ring,
        show 5*(j+1)+12 = (5*j+5)+12 from by ring] at h
    rw [dstep_odd]; simp only [emb]; exact h

theorem drive17 : ∀ p, ¬ Dead p → (emb17 p) [fm17]⊢⁺ (emb17 (dstep p)) := by
  rintro ⟨a, X⟩ hD
  obtain ⟨j, hj | hj⟩ : ∃ j, X = 2*j ∨ X = 2*j+1 := ⟨X/2, by omega⟩
  · obtain ⟨A, rfl⟩ : ∃ A, a = A+1 := ⟨a-1, by simp only [Dead, hj] at hD; omega⟩
    subst hj
    have h := Sz23_694_unofficial_17.evenmacro A (j+5)
    rw [show 2*(j+5)+2 = 2*j+12 from by ring, show 5*(j+5)+12 = 5*j+25+12 from by ring] at h
    rw [dstep_even]; simp only [emb17]; exact h
  · subst hj
    have h := Sz23_694_unofficial_17.oddmacro a (j+2)
    rw [show 2*(j+2)+9 = (2*j+1)+12 from by ring,
        show 5*(j+2)+7 = (5*j+5)+12 from by ring] at h
    rw [dstep_odd]; simp only [emb17]; exact h

theorem dead_halts : ∀ p, Dead p → halts fm (emb p) := by
  rintro ⟨a, X⟩ ⟨hX, ha⟩
  simp only at hX ha
  subst ha
  obtain ⟨j, rfl⟩ : ∃ j, X = 2*j := ⟨X/2, by omega⟩
  have h := halts_even (j+5)
  rw [show 2*(j+5)+2 = 2*j+12 from by ring] at h
  simpa only [emb] using h

theorem dead_halts17 : ∀ p, Dead p → halts fm17 (emb17 p) := by
  rintro ⟨a, X⟩ ⟨hX, ha⟩
  simp only at hX ha
  subst ha
  obtain ⟨j, rfl⟩ : ∃ j, X = 2*j := ⟨X/2, by omega⟩
  have h := Sz23_694_unofficial_17.halts_even (j+5)
  rw [show 2*(j+5)+2 = 2*j+12 from by ring] at h
  simpa only [emb17] using h

/-- **#247 halts iff #17 halts.** -/
theorem halts_iff_17 : halts fm c₀ ↔ halts fm17 c17₀ := by
  have p247 : c₀ [fm]⊢* (emb (1, 0)) := by
    refine stepStar_trans bootstrap (stepPlus_stepStar ?_)
    have h := evenmacro 1 0
    rw [show 2*0+2 = 2 from by ring, show 5*0+12 = 12 from by ring] at h
    simpa only [emb] using h
  have p17 : c17₀ [fm17]⊢* (emb17 (1, 0)) := by
    refine stepStar_trans Sz23_694_unofficial_17.bootstrap (stepPlus_stepStar ?_)
    have h := Sz23_694_unofficial_17.evenmacro 1 0
    rw [show 2*0+2 = 2 from by ring, show 5*0+12 = 12 from by ring] at h
    simpa only [emb17] using h
  exact (Conj.halts_iff_of_stepStar p247).trans
    ((Conj.halts_iff_of_driver drive drive17 dead_halts dead_halts17 (1, 0)).trans
      (Conj.halts_iff_of_stepStar p17).symm)

end Sz23_694_unofficial_247
