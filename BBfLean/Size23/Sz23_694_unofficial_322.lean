import BBfLean.FM
import Mathlib.Tactic.Ring
import BBfLean.Size23.Conjugacy
import BBfLean.Size23.Sz23_694_unofficial_77

/-!
# sz23_694_unofficial #322: [4/15, 1/54, 21/2, 11/3, 5/7, 3/11]

Vector representation:
```
 2 -1 -1  0  0
-1 -3  0  0  0
-1  1  0  1  0
 0 -1  0  0  1
 0  0  1 -1  0
 0  1  0  0 -1
```

This Fractran program may be a Cryptid.

It is proven equivalent to #77: `halts_iff_77 : halts fm c₀ ↔ halts fm77 c77₀`.  The two
machines have the same high-level macro table, so this one halts exactly when #77 does and
carries no independent open question.  The analysis of the family — canonical form, growth
engine, and the Collatz-like positivity invariant that is the reason it is a Cryptid —
belongs to #77.

The phase and macro lemmas below are retained only because the equivalence proof needs them
on this side; the `Equivalence with #77` section further down assembles them into a shared
driver.

Author: Claude, Claude Opus 5
-/

namespace Sz23_694_unofficial_322

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b+3, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d+1, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b+1, c, d, e⟩
  | _ => none

/-- Opening: `c₀` reaches the first canonical state `(0,0,1,0,1)` (index `c = 1`,
counter `e = 1`) via `R3`, `R4`, `R5`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 1, 0, 1⟩ : Q) := by
  execute fm 3

/-- Growth chain (`R3` then `Move` repeated): with `a ≥ 1`, each unit of register
`c` is moved into `d` while `a` grows by `1` and `b` returns to `0`. -/
theorem openChain : ∀ N a d e, (⟨a+1, 0, N, d, e⟩ : Q) [fm]⊢* ⟨a+1+N, 0, 0, d+N, e⟩ := by
  intro N; induction N with
  | zero =>
    intro a d e
    rw [show a+1+0 = a+1 from by ring, show d+0 = d from by ring]; finish
  | succ N ih =>
    intro a d e
    step fm; step fm
    apply stepStar_trans (ih (a+1) (d+1) e)
    rw [show a+1+1+N = a+1+(N+1) from by ring, show d+1+N = d+(N+1) from by ring]; finish

/-- Drain super-round (`R3`, `R3`, `R3`, `Bdrain`): with `c` and `b` empty, every four
units of `a` are consumed, adding `3` to `d`. -/
theorem acycle : ∀ q a d e, (⟨4*q+a, 0, 0, d, e⟩ : Q) [fm]⊢* ⟨a, 0, 0, d+3*q, e⟩ := by
  intro q; induction q with
  | zero =>
    intro a d e
    rw [show 4*0+a = a from by ring, show d+3*0 = d from by ring]; finish
  | succ q ih =>
    intro a d e
    rw [show 4*(q+1)+a = 4*q+a+4 from by ring]
    step fm; step fm; step fm; step fm
    apply stepStar_trans (ih a (d+3) e)
    rw [show d+3+3*q = d+3*(q+1) from by ring]; finish

/-- Register-transfer drain (`R5` repeated): move register `d` into `c`. -/
theorem ddrain : ∀ D C e, (⟨0, 0, C, D, e⟩ : Q) [fm]⊢* ⟨0, 0, C+D, 0, e⟩ := by
  intro D; induction D with
  | zero => intro C e; rw [show C+0 = C from by ring]; finish
  | succ D ih =>
    intro C e
    step fm
    apply stepStar_trans (ih (C+1) e)
    rw [show C+1+D = C+(D+1) from by ring]; finish

/-- Macro-step for `c ≡ 1 (mod 4)`: `(0,0,4q+1,0,e+1) ⊢⁺ (0,0,7q+2,0,e+2)`. -/
theorem macro1 : ∀ q e, (⟨0, 0, 4*q+1, 0, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 7*q+2, 0, e+2⟩ := by
  intro q e
  step fm; step fm
  apply stepStar_trans (openChain (4*q) 1 0 e)
  rw [show 1+1+4*q = 4*q+2 from by ring, show 0+4*q = 4*q from by ring]
  apply stepStar_trans (acycle q 2 (4*q) e)
  rw [show 4*q+3*q = 7*q from by ring]
  step fm; step fm; step fm; step fm
  apply stepStar_trans (ddrain (7*q+2) 0 (e+2))
  rw [show 0+(7*q+2) = 7*q+2 from by ring]; finish

/-- Macro-step for `c ≡ 2 (mod 4)`: `(0,0,4q+2,0,e+1) ⊢⁺ (0,0,7q+4,0,e+3)`. -/
theorem macro2 : ∀ q e, (⟨0, 0, 4*q+2, 0, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 7*q+4, 0, e+3⟩ := by
  intro q e
  step fm; step fm
  apply stepStar_trans (openChain (4*q+1) 1 0 e)
  rw [show 1+1+(4*q+1) = 4*q+3 from by ring, show 0+(4*q+1) = 4*q+1 from by ring]
  apply stepStar_trans (acycle q 3 (4*q+1) e)
  rw [show 4*q+1+3*q = 7*q+1 from by ring]
  step fm; step fm; step fm; step fm; step fm; step fm
  apply stepStar_trans (ddrain (7*q+4) 0 (e+3))
  rw [show 0+(7*q+4) = 7*q+4 from by ring]; finish

/-- Macro-step for `c ≡ 3 (mod 4)`: `(0,0,4q+3,0,e+1) ⊢⁺ (0,0,7q+5,0,e)`. -/
theorem macro3 : ∀ q e, (⟨0, 0, 4*q+3, 0, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 7*q+5, 0, e⟩ := by
  intro q e
  step fm; step fm
  apply stepStar_trans (openChain (4*q+2) 1 0 e)
  rw [show 1+1+(4*q+2) = 4*(q+1)+0 from by ring, show 0+(4*q+2) = 4*q+2 from by ring]
  apply stepStar_trans (acycle (q+1) 0 (4*q+2) e)
  rw [show 4*q+2+3*(q+1) = 7*q+5 from by ring]
  apply stepStar_trans (ddrain (7*q+5) 0 e)
  rw [show 0+(7*q+5) = 7*q+5 from by ring]; finish

/-- Macro-step for `c ≡ 0 (mod 4)` (with `c ≥ 4`): `(0,0,4q+4,0,e+1) ⊢⁺
(0,0,7q+7,0,e+1)`. -/
theorem macro0 : ∀ q e, (⟨0, 0, 4*q+4, 0, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 7*q+7, 0, e+1⟩ := by
  intro q e
  step fm; step fm
  apply stepStar_trans (openChain (4*q+3) 1 0 e)
  rw [show 1+1+(4*q+3) = 4*(q+1)+1 from by ring, show 0+(4*q+3) = 4*q+3 from by ring]
  apply stepStar_trans (acycle (q+1) 1 (4*q+3) e)
  rw [show 4*q+3+3*(q+1) = 7*q+6 from by ring]
  step fm; step fm
  apply stepStar_trans (ddrain (7*q+7) 0 (e+1))
  rw [show 0+(7*q+7) = 7*q+7 from by ring]; finish

/-!
## Equivalence with #77

#322 and #77 are not register relabelings, but their proven macro tables are the *same*
abstract map on `(size, counter)` and their bootstraps land on the same driver state, so a
shared driver compares them (see `BBfLean/Size23/Conjugacy.lean`).  The counter is the
register that can die, and a canonical state with counter `0` is immediately dead in both
machines.
-/

/-- Machine #77. -/
abbrev fm77 := Sz23_694_unofficial_77.fm

/-- The start configuration of #77. -/
abbrev c77₀ := Sz23_694_unofficial_77.c₀

/-- The shared abstract driver: `(V, C)` stands for the size `V + 1` together with the
counter `C`.  Writing the size this way is what keeps every macro-step applicable, and the
driver is closed because every macro output has the same shape. -/
def dstep : ℕ × ℕ → ℕ × ℕ := fun p ↦
  if p.1 % 4 = 0 then (7*(p.1/4)+1, p.2 + 1)
  else if p.1 % 4 = 1 then (7*(p.1/4)+3, p.2 + 2)
  else if p.1 % 4 = 2 then (7*(p.1/4)+4, p.2 - 1)
  else (7*(p.1/4)+6, p.2)

/-- The driver is dead exactly when the counter has hit `0`. -/
def Dead : ℕ × ℕ → Prop := fun p ↦ p.2 = 0

/-- The driver state as a canonical state of #322. -/
def emb : ℕ × ℕ → Q := fun p ↦ ⟨0, 0, p.1 + 1, 0, p.2⟩

/-- The driver state as a canonical state of #77. -/
def emb77 : ℕ × ℕ → Sz23_694_unofficial_77.Q := fun p ↦ ⟨0, 0, p.1 + 1, 0, p.2⟩

theorem dstep0 (q C : ℕ) : dstep (4*q, C+1) = (7*q+1, C+2) := by
  simp only [dstep]; rw [ite_eq_left (by omega)]
  congr 1
  omega

theorem dstep1 (q C : ℕ) : dstep (4*q+1, C+1) = (7*q+3, C+3) := by
  simp only [dstep]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  congr 1
  omega

theorem dstep2 (q C : ℕ) : dstep (4*q+2, C+1) = (7*q+4, C) := by
  simp only [dstep]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  congr 1
  omega

theorem dstep3 (q C : ℕ) : dstep (4*q+3, C+1) = (7*q+6, C+1) := by
  simp only [dstep]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  congr 1
  omega

theorem drive : ∀ p, ¬ Dead p → (emb p) [fm]⊢⁺ (emb (dstep p)) := by
  rintro ⟨V, C⟩ hD
  obtain ⟨C, rfl⟩ : ∃ C', C = C'+1 := ⟨C-1, by simp only [Dead] at hD; omega⟩
  obtain ⟨q, h0 | h1 | h2 | h3 ⟩ : ∃ q, V = 4*q ∨ V = 4*q+1 ∨ V = 4*q+2 ∨ V = 4*q+3 := ⟨V/4, by omega⟩
  · subst h0
    have h := macro1 q C
    rw [show 4*q+1 = 4*q+1 from by ring, show 7*q+2 = 7*q+1+1 from by ring] at h
    rw [dstep0]
    simpa only [emb] using h
  · subst h1
    have h := macro2 q C
    rw [show 4*q+2 = 4*q+1+1 from by ring, show 7*q+4 = 7*q+3+1 from by ring] at h
    rw [dstep1]
    simpa only [emb] using h
  · subst h2
    have h := macro3 q C
    rw [show 4*q+3 = 4*q+2+1 from by ring, show 7*q+5 = 7*q+4+1 from by ring] at h
    rw [dstep2]
    simpa only [emb] using h
  · subst h3
    have h := macro0 q C
    rw [show 4*q+4 = 4*q+3+1 from by ring, show 7*q+7 = 7*q+6+1 from by ring] at h
    rw [dstep3]
    simpa only [emb] using h

theorem drive77 : ∀ p, ¬ Dead p → (emb77 p) [fm77]⊢⁺ (emb77 (dstep p)) := by
  rintro ⟨V, C⟩ hD
  obtain ⟨C, rfl⟩ : ∃ C', C = C'+1 := ⟨C-1, by simp only [Dead] at hD; omega⟩
  obtain ⟨q, h0 | h1 | h2 | h3 ⟩ : ∃ q, V = 4*q ∨ V = 4*q+1 ∨ V = 4*q+2 ∨ V = 4*q+3 := ⟨V/4, by omega⟩
  · subst h0
    have h := Sz23_694_unofficial_77.macro1 q C
    rw [show 4*q+1 = 4*q+1 from by ring, show 7*q+2 = 7*q+1+1 from by ring] at h
    rw [dstep0]
    simpa only [emb77] using h
  · subst h1
    have h := Sz23_694_unofficial_77.macro2 q C
    rw [show 4*q+2 = 4*q+1+1 from by ring, show 7*q+4 = 7*q+3+1 from by ring] at h
    rw [dstep1]
    simpa only [emb77] using h
  · subst h2
    have h := Sz23_694_unofficial_77.macro3 q C
    rw [show 4*q+3 = 4*q+2+1 from by ring, show 7*q+5 = 7*q+4+1 from by ring] at h
    rw [dstep2]
    simpa only [emb77] using h
  · subst h3
    have h := Sz23_694_unofficial_77.macro0 q C
    rw [show 4*q+4 = 4*q+3+1 from by ring, show 7*q+7 = 7*q+6+1 from by ring] at h
    rw [dstep3]
    simpa only [emb77] using h

theorem dead_halts : ∀ p, Dead p → halts fm (emb p) := by
  rintro ⟨V, C⟩ hD
  simp only [Dead] at hD
  subst hD
  simp only [emb]
  exact halted_halts (by rcases V with _ | V <;> rfl)

theorem dead_halts77 : ∀ p, Dead p → halts fm77 (emb77 p) := by
  rintro ⟨V, C⟩ hD
  simp only [Dead] at hD
  subst hD
  simp only [emb77]
  exact halted_halts (by rcases V with _ | V <;> rfl)

/-- **#322 halts iff #77 halts.** -/
theorem halts_iff_77 : halts fm c₀ ↔ halts fm77 c77₀ :=
  (Conj.halts_iff_of_stepStar bootstrap).trans
    ((Conj.halts_iff_of_driver drive drive77 dead_halts dead_halts77 (0, 1)).trans
      (Conj.halts_iff_of_stepStar Sz23_694_unofficial_77.bootstrap).symm)

end Sz23_694_unofficial_322
