import BBfLean.FM
import Mathlib.Tactic.Ring
import BBfLean.Size23.Conjugacy
import BBfLean.Size23.Sz23_694_unofficial_47

/-!
# sz23_694_unofficial #315: [4/15, 1/18, 21/2, 121/3, 5/7, 2/11]

Vector representation:
```
 2 -1 -1  0  0
-1 -2  0  0  0
-1  1  0  1  0
 0 -1  0  0  2
 0  0  1 -1  0
 1  0  0  0 -1
```

This Fractran program may be a Cryptid.

It is proven equivalent to #47: `halts_iff_47 : halts fm c₀ ↔ halts fm47 c47₀`.  The two
machines have the same high-level macro table, so this one halts exactly when #47 does and
carries no independent open question.  The analysis of the family — canonical form, growth
engine, and the Collatz-like positivity invariant that is the reason it is a Cryptid —
belongs to #47.

The phase and macro lemmas below are retained only because the equivalence proof needs them
on this side; the `Equivalence with #47` section further down assembles them into a shared
driver.

Author: Claude Opus 4.8, Claude Opus 5
-/

namespace Sz23_694_unofficial_315

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b+2, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d+1, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d, e+2⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a+1, b, c, d, e⟩
  | _ => none

/-- Opening: `c₀` reaches the first canonical state `(0,0,1,0,2)` (index `c = 1`,
counter `e = 2`) via `R3`, `R4`, `R5`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 1, 0, 2⟩ : Q) := by
  execute fm 3

/-- Growth chain (`R3` then `R1` repeated): with `a ≥ 1` and the `c` register
nonempty, every unit of `c` is moved into `d` while `a` is inflated by one. -/
theorem chainG : ∀ N a D e, (⟨a+1, 0, N, D, e⟩ : Q) [fm]⊢* ⟨a+1+N, 0, 0, D+N, e⟩ := by
  intro N; induction N with
  | zero => intro a D e; rw [show a+1+0 = a+1 from by ring, show D+0 = D from by ring]; finish
  | succ N ih =>
    intro a D e
    step fm; step fm
    apply stepStar_trans (ih (a+1) (D+1) e)
    rw [show a+1+1+N = a+1+(N+1) from by ring, show D+1+N = D+(N+1) from by ring]; finish

/-- Drain super-round (`R3`, `R3`, `R2`): with `c` and `d`-growth done, every three
units of `a` are consumed, adding `2` to `d`, while `b` returns to `0`. -/
theorem adrain : ∀ q a D e, (⟨a+3*q, 0, 0, D, e⟩ : Q) [fm]⊢* ⟨a, 0, 0, D+2*q, e⟩ := by
  intro q; induction q with
  | zero => intro a D e; rw [show a+3*0 = a from by ring, show D+2*0 = D from by ring]; finish
  | succ q ih =>
    intro a D e
    rw [show a+3*(q+1) = (a+3*q)+3 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih a (D+2) e)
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
  step fm
  apply stepStar_trans (chainG (3*q) 0 0 e)
  rw [show (0:ℕ)+1+3*q = 1+3*q from by ring, show (0:ℕ)+3*q = 3*q from by ring]
  apply stepStar_trans (adrain q 1 (3*q) e)
  step fm; step fm
  rw [show 3*q+2*q+1 = 5*q+1 from by ring]
  apply stepStar_trans (ddrain (5*q+1) 0 (e+2))
  rw [show (0:ℕ)+(5*q+1) = 5*q+1 from by ring]; finish

/-- Macro-step for `c ≡ 1 (mod 3)`: `(0,0,3q+1,0,e+1) ⊢⁺ (0,0,5q+3,0,e+4)`. -/
theorem macro1 : ∀ q e, (⟨0, 0, 3*q+1, 0, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 5*q+3, 0, e+4⟩ := by
  intro q e
  step fm
  apply stepStar_trans (chainG (3*q+1) 0 0 e)
  rw [show (0:ℕ)+1+(3*q+1) = 2+3*q from by ring, show (0:ℕ)+(3*q+1) = 3*q+1 from by ring]
  apply stepStar_trans (adrain q 2 (3*q+1) e)
  step fm; step fm; step fm; step fm
  rw [show 3*q+1+2*q+1+1 = 5*q+3 from by ring]
  apply stepStar_trans (ddrain (5*q+3) 0 (e+4))
  rw [show (0:ℕ)+(5*q+3) = 5*q+3 from by ring]; finish

/-- Macro-step for `c ≡ 2 (mod 3)`: `(0,0,3q+2,0,e+1) ⊢⁺ (0,0,5q+4,0,e)`. -/
theorem macro2 : ∀ q e, (⟨0, 0, 3*q+2, 0, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 5*q+4, 0, e⟩ := by
  intro q e
  step fm
  apply stepStar_trans (chainG (3*q+2) 0 0 e)
  rw [show (0:ℕ)+1+(3*q+2) = 0+3*(q+1) from by ring, show (0:ℕ)+(3*q+2) = 3*q+2 from by ring]
  apply stepStar_trans (adrain (q+1) 0 (3*q+2) e)
  rw [show (3*q+2)+2*(q+1) = 5*q+4 from by ring]
  apply stepStar_trans (ddrain (5*q+4) 0 e)
  rw [show (0:ℕ)+(5*q+4) = 5*q+4 from by ring]; finish

/-!
## Equivalence with #47

#315 and #47 are not register relabelings, but their proven macro tables are the *same*
abstract map on `(size, counter)` and their bootstraps land on the same driver state, so a
shared driver compares them (see `BBfLean/Size23/Conjugacy.lean`).  A canonical state with
counter `0` simply drains the size register and dies, on both sides.
-/

/-- Machine #47. -/
abbrev fm47 := Sz23_694_unofficial_47.fm

/-- The start configuration of #47. -/
abbrev c47₀ := Sz23_694_unofficial_47.c₀

/-- The shared abstract driver: `(V, C)` stands for the size `V` together with the
counter `C`, which is the register that can die. -/
def dstep : ℕ × ℕ → ℕ × ℕ := fun p ↦
  if p.1 % 3 = 0 then (5*(p.1/3)+1, p.2 + 1)
  else if p.1 % 3 = 1 then (5*(p.1/3)+3, p.2 + 3)
  else (5*(p.1/3)+4, p.2 - 1)

/-- The driver is dead exactly when the counter has hit `0`. -/
def Dead : ℕ × ℕ → Prop := fun p ↦ p.2 = 0

/-- The driver state as a canonical state of #315. -/
def emb : ℕ × ℕ → Q := fun p ↦ ⟨0, 0, p.1, 0, p.2⟩

/-- The driver state as a canonical state of #47. -/
def emb47 : ℕ × ℕ → Sz23_694_unofficial_47.Q := fun p ↦ ⟨0, 0, 0, p.1, p.2⟩

theorem dstep0 (q C : ℕ) : dstep (3*q, C+1) = (5*q+1, C+2) := by
  simp only [dstep]; rw [ite_eq_left (by omega)]
  congr 1
  omega

theorem dstep1 (q C : ℕ) : dstep (3*q+1, C+1) = (5*q+3, C+4) := by
  simp only [dstep]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  congr 1
  omega

theorem dstep2 (q C : ℕ) : dstep (3*q+2, C+1) = (5*q+4, C) := by
  simp only [dstep]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  congr 1
  omega

theorem drive : ∀ p, ¬ Dead p → (emb p) [fm]⊢⁺ (emb (dstep p)) := by
  rintro ⟨V, C⟩ hD
  obtain ⟨C, rfl⟩ : ∃ C', C = C'+1 := ⟨C-1, by simp only [Dead] at hD; omega⟩
  obtain ⟨q, h0 | h1 | h2 ⟩ : ∃ q, V = 3*q ∨ V = 3*q+1 ∨ V = 3*q+2 := ⟨V/3, by omega⟩
  · subst h0
    have h := macro0 q C
    rw [dstep0]
    simpa only [emb] using h
  · subst h1
    have h := macro1 q C
    rw [dstep1]
    simpa only [emb] using h
  · subst h2
    have h := macro2 q C
    rw [dstep2]
    simpa only [emb] using h

theorem drive47 : ∀ p, ¬ Dead p → (emb47 p) [fm47]⊢⁺ (emb47 (dstep p)) := by
  rintro ⟨V, C⟩ hD
  obtain ⟨C, rfl⟩ : ∃ C', C = C'+1 := ⟨C-1, by simp only [Dead] at hD; omega⟩
  obtain ⟨q, h0 | h1 | h2 ⟩ : ∃ q, V = 3*q ∨ V = 3*q+1 ∨ V = 3*q+2 := ⟨V/3, by omega⟩
  · subst h0
    have h := Sz23_694_unofficial_47.macro0 q C
    rw [dstep0]
    simpa only [emb47] using h
  · subst h1
    have h := Sz23_694_unofficial_47.macro1 q C
    rw [dstep1]
    simpa only [emb47] using h
  · subst h2
    have h := Sz23_694_unofficial_47.macro2 q C
    rw [dstep2]
    simpa only [emb47] using h

theorem dead_halts : ∀ p, Dead p → halts fm (emb p) := by
  rintro ⟨V, C⟩ hD
  simp only [Dead] at hD
  subst hD
  simp only [emb]
  exact halted_halts (by rcases V with _ | V <;> rfl)

theorem dead_halts47 : ∀ p, Dead p → halts fm47 (emb47 p) := by
  rintro ⟨V, C⟩ hD
  simp only [Dead] at hD
  subst hD
  simp only [emb47]
  have h := Sz23_694_unofficial_47.drain5 (V) 0 0
  rw [show (0:ℕ)+(V) = (V) from by ring] at h
  exact stepStar_halts h (halted_halts (by rcases V with _ | V <;> rfl))

/-- **#315 halts iff #47 halts.** -/
theorem halts_iff_47 : halts fm c₀ ↔ halts fm47 c47₀ :=
  (Conj.halts_iff_of_stepStar bootstrap).trans
    ((Conj.halts_iff_of_driver drive drive47 dead_halts dead_halts47 (1, 2)).trans
      (Conj.halts_iff_of_stepStar Sz23_694_unofficial_47.bootstrap).symm)

end Sz23_694_unofficial_315
