import BBfLean.FM
import Mathlib.Tactic.Ring
import BBfLean.Size23.Conjugacy
import BBfLean.Size23.Sz23_694_unofficial_10

/-!
# sz23_694_unofficial #587: [9/10, 1/12, 14/3, 121/2, 5/7, 3/11]

Vector representation:
```
-1  2 -1  0  0
-2 -1  0  0  0
 1 -1  0  1  0
-1  0  0  0  2
 0  0  1 -1  0
 0  1  0  0 -1
```

This Fractran program may be a Cryptid.

It is proven equivalent to #10: `halts_iff_10 : halts fm c₀ ↔ halts fm10 c10₀`.  The two
machines have the same high-level macro table, so this one halts exactly when #10 does and
carries no independent open question.  The analysis of the family — canonical form, growth
engine, and the Collatz-like positivity invariant that is the reason it is a Cryptid —
belongs to #10.

The phase and macro lemmas below are retained only because the equivalence proof needs them
on this side; the `Equivalence with #10` section further down assembles them into a shared
driver.

Author: Claude, Claude Opus 5
-/

namespace Sz23_694_unofficial_587

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b, c+1, d, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a+2, b+1, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+1, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d, e+2⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b+1, c, d, e⟩
  | _ => none

/-- Opening: `c₀` reaches the first canonical state `(0,0,0,0,2)` (index `c = 0`,
counter `e = 2`) via a single `R4`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 0, 0, 2⟩ : Q) := by
  execute fm 1

/-- Growth chain (`R1` then `R3` repeated): with `a = 1`, each unit of register
`c` is moved into `b` and `d` while `a` returns to `1`. -/
theorem chainB : ∀ N B D e, (⟨1, B, N, D, e⟩ : Q) [fm]⊢* ⟨1, B+N, 0, D+N, e⟩ := by
  intro N; induction N with
  | zero => intro B D e; rw [show B+0 = B from by ring, show D+0 = D from by ring]; finish
  | succ N ih =>
    intro B D e
    step fm; step fm
    apply stepStar_trans (ih (B+1) (D+1) e)
    rw [show B+1+N = B+(N+1) from by ring, show D+1+N = D+(N+1) from by ring]; finish

/-- Drain super-round (`R3`, `R2`, `R3`): with the `c` register empty, every three
units of `b` are consumed, adding `2` to `d`, while `a` returns to `1`. -/
theorem bdrain : ∀ q b D e, (⟨1, b+3*q, 0, D, e⟩ : Q) [fm]⊢* ⟨1, b, 0, D+2*q, e⟩ := by
  intro q; induction q with
  | zero => intro b D e; rw [show b+3*0 = b from by ring, show D+2*0 = D from by ring]; finish
  | succ q ih =>
    intro b D e
    rw [show b+3*(q+1) = (b+3*q)+3 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih b (D+2) e)
    rw [show (D+2)+2*q = D+2*(q+1) from by ring]; finish

/-- Register-transfer drain (`R5` repeated): move register `d` into `c`. -/
theorem ddrain : ∀ D C e, (⟨0, 0, C, D, e⟩ : Q) [fm]⊢* ⟨0, 0, C+D, 0, e⟩ := by
  intro D; induction D with
  | zero => intro C e; rw [show C+0 = C from by ring]; finish
  | succ D ih =>
    intro C e
    step fm
    apply stepStar_trans (ih (C+1) e)
    rw [show (C+1)+D = C+(D+1) from by ring]; finish

/-- Macro-step for `c ≡ 0 (mod 3)`: `(0,0,3q,0,e+1) ⊢⁺ (0,0,5q+1,0,e+2)`. -/
theorem macro0 : ∀ q e, (⟨0, 0, 3*q, 0, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 5*q+1, 0, e+2⟩ := by
  intro q e
  step fm; step fm
  apply stepStar_trans (chainB (3*q) 0 1 e)
  apply stepStar_trans (bdrain q 0 (1+3*q) e)
  step fm
  apply stepStar_trans (ddrain ((1+3*q)+2*q) 0 (e+2))
  rw [show (0:ℕ)+((1+3*q)+2*q) = 5*q+1 from by ring]; finish

/-- Macro-step for `c ≡ 1 (mod 3)`: `(0,0,3q+1,0,e+1) ⊢⁺ (0,0,5q+3,0,e+4)`. -/
theorem macro1 : ∀ q e, (⟨0, 0, 3*q+1, 0, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 5*q+3, 0, e+4⟩ := by
  intro q e
  step fm; step fm
  apply stepStar_trans (chainB (3*q+1) 0 1 e)
  rw [show (0:ℕ)+(3*q+1) = 1+3*q from by ring]
  apply stepStar_trans (bdrain q 1 (1+(3*q+1)) e)
  step fm; step fm; step fm
  apply stepStar_trans (ddrain ((1+(3*q+1))+2*q+1) 0 (e+4))
  rw [show (0:ℕ)+((1+(3*q+1))+2*q+1) = 5*q+3 from by ring]; finish

/-- Macro-step for `c ≡ 2 (mod 3)`: `(0,0,3q+2,0,e+1) ⊢⁺ (0,0,5q+4,0,e)`. -/
theorem macro2 : ∀ q e, (⟨0, 0, 3*q+2, 0, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 5*q+4, 0, e⟩ := by
  intro q e
  step fm; step fm
  apply stepStar_trans (chainB (3*q+2) 0 1 e)
  rw [show (0:ℕ)+(3*q+2) = 2+3*q from by ring]
  apply stepStar_trans (bdrain q 2 (1+(3*q+2)) e)
  step fm; step fm
  apply stepStar_trans (ddrain ((1+(3*q+2))+2*q+1) 0 e)
  rw [show (0:ℕ)+((1+(3*q+2))+2*q+1) = 5*q+4 from by ring]; finish

/-!
## Equivalence with #10

#587 and #10 are not register relabelings, but their proven macro tables are the *same*
abstract map on `(size, counter)` and their bootstraps land on the same driver state
`(S, C) = (0, 2)`, so a shared driver compares them (see
`BBfLean/Size23/Conjugacy.lean`).  The counter is the register that can die, and a
canonical state with counter `0` is immediately dead in both machines.
-/

/-- Machine #10. -/
abbrev fm10 := Sz23_694_unofficial_10.fm

/-- The start configuration of #10. -/
abbrev c10₀ := Sz23_694_unofficial_10.c₀

/-- The shared abstract driver: `(S, C)` is the size `S` and the counter `C`.  The macro
table is keyed by `S % 3`; the counter is the register that can die. -/
def dstep : ℕ × ℕ → ℕ × ℕ := fun p ↦
  if p.1 % 3 = 0 then (5*(p.1/3)+1, p.2 + 1)
  else if p.1 % 3 = 1 then (5*(p.1/3)+3, p.2 + 3)
  else (5*(p.1/3)+4, p.2 - 1)

/-- The driver is dead exactly when the counter has hit `0`. -/
def Dead : ℕ × ℕ → Prop := fun p ↦ p.2 = 0

/-- The driver state as a canonical state of #587. -/
def emb : ℕ × ℕ → Q := fun p ↦ ⟨0, 0, p.1, 0, p.2⟩

/-- The driver state as a canonical state of #10. -/
def emb10 : ℕ × ℕ → Sz23_694_unofficial_10.Q := fun p ↦ ⟨0, 0, p.1, 0, p.2⟩

theorem dstep0 (q C : ℕ) : dstep (3*q, C+1) = (5*q+1, C+2) := by
  simp only [dstep]; rw [ite_eq_left (by omega)]; congr 1
  omega

theorem dstep1 (q C : ℕ) : dstep (3*q+1, C+1) = (5*q+3, C+4) := by
  simp only [dstep]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; congr 1
  omega

theorem dstep2 (q C : ℕ) : dstep (3*q+2, C+1) = (5*q+4, C) := by
  simp only [dstep]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; congr 1
  omega

theorem drive : ∀ p, ¬ Dead p → (emb p) [fm]⊢⁺ (emb (dstep p)) := by
  rintro ⟨S, C⟩ hD
  obtain ⟨C, rfl⟩ : ∃ C', C = C'+1 := ⟨C-1, by simp only [Dead] at hD; omega⟩
  obtain ⟨q, h0 | h1 | h2 ⟩ : ∃ q, S = 3*q ∨ S = 3*q+1 ∨ S = 3*q+2 := ⟨S/3, by omega⟩
  · subst h0; rw [dstep0]; simp only [emb]; exact macro0 q C
  · subst h1; rw [dstep1]; simp only [emb]; exact macro1 q C
  · subst h2; rw [dstep2]; simp only [emb]; exact macro2 q C

theorem drive10 : ∀ p, ¬ Dead p → (emb10 p) [fm10]⊢⁺ (emb10 (dstep p)) := by
  rintro ⟨S, C⟩ hD
  obtain ⟨C, rfl⟩ : ∃ C', C = C'+1 := ⟨C-1, by simp only [Dead] at hD; omega⟩
  obtain ⟨q, h0 | h1 | h2 ⟩ : ∃ q, S = 3*q ∨ S = 3*q+1 ∨ S = 3*q+2 := ⟨S/3, by omega⟩
  · subst h0; rw [dstep0]; simp only [emb10]; exact Sz23_694_unofficial_10.macro0 q C
  · subst h1; rw [dstep1]; simp only [emb10]; exact Sz23_694_unofficial_10.macro1 q C
  · subst h2; rw [dstep2]; simp only [emb10]; exact Sz23_694_unofficial_10.macro2 q C

theorem dead_halts : ∀ p, Dead p → halts fm (emb p) := by
  rintro ⟨S, C⟩ hD
  simp only [Dead] at hD
  subst hD
  simp only [emb]
  exact halted_halts (by rcases S with _ | S <;> rfl)

theorem dead_halts10 : ∀ p, Dead p → halts fm10 (emb10 p) := by
  rintro ⟨S, C⟩ hD
  simp only [Dead] at hD
  subst hD
  simp only [emb10]
  exact halted_halts (by rcases S with _ | S <;> rfl)

/-- **#587 halts iff #10 halts.** -/
theorem halts_iff_10 : halts fm c₀ ↔ halts fm10 c10₀ :=
  (Conj.halts_iff_of_stepStar bootstrap).trans
    ((Conj.halts_iff_of_driver drive drive10 dead_halts dead_halts10 (0, 2)).trans
      (Conj.halts_iff_of_stepStar Sz23_694_unofficial_10.bootstrap).symm)

end Sz23_694_unofficial_587
