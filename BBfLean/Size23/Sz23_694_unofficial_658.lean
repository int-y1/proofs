import BBfLean.FM
import Mathlib.Tactic.Ring
import BBfLean.Size23.Conjugacy
import BBfLean.Size23.Sz23_694_unofficial_47

/-!
# sz23_694_unofficial #658: [9/35, 1/75, 55/3, 4/5, 7/11, 3/2]

Vector representation:
```
 0  2 -1 -1  0
 0 -1 -2  0  0
 0 -1  1  0  1
 2  0 -1  0  0
 0  0  0  1 -1
-1  1  0  0  0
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

Author: Claude, Claude Opus 5
-/

namespace Sz23_694_unofficial_658

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b+1, c+2, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e+1⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d, e⟩
  | _ => none

/-- Opening: `c₀` reaches the first canonical state `(2,0,0,1,0)` (size `D = 1`,
counter `A = 2`) via four opening steps. -/
theorem bootstrap : c₀ [fm]⊢* (⟨2, 0, 0, 1, 0⟩ : Q) := by
  execute fm 4

/-- Growth chain: with register `c = 1`, each unit of register `d` is moved into
registers `b` and `e` while `c` returns to `1`. -/
theorem chainB : ∀ N B D e, (⟨e, B, 1, N, D⟩ : Q) [fm]⊢* ⟨e, B+N, 1, 0, D+N⟩ := by
  intro N; induction N with
  | zero => intro B D e; rw [show B+0 = B from by ring, show D+0 = D from by ring]; finish
  | succ N ih =>
    intro B D e
    step fm; step fm
    apply stepStar_trans (ih (B+1) (D+1) e)
    rw [show B+1+N = B+(N+1) from by ring, show D+1+N = D+(N+1) from by ring]; finish

/-- Drain super-round: with register `c` empty, every three units of `b` are
consumed, adding `2` to `e`, while `c` returns to `1`. -/
theorem bdrain : ∀ q b D e, (⟨e, b+3*q, 1, 0, D⟩ : Q) [fm]⊢* ⟨e, b, 1, 0, D+2*q⟩ := by
  intro q; induction q with
  | zero => intro b D e; rw [show b+3*0 = b from by ring, show D+2*0 = D from by ring]; finish
  | succ q ih =>
    intro b D e
    rw [show b+3*(q+1) = (b+3*q)+3 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih b (D+2) e)
    rw [show (D+2)+2*q = D+2*(q+1) from by ring]; finish

/-- Register-transfer drain: move register `e` into register `d`. -/
theorem ddrain : ∀ D C e, (⟨e, 0, 0, C, D⟩ : Q) [fm]⊢* ⟨e, 0, 0, C+D, 0⟩ := by
  intro D; induction D with
  | zero => intro C e; rw [show C+0 = C from by ring]; finish
  | succ D ih =>
    intro C e
    step fm
    apply stepStar_trans (ih (C+1) e)
    rw [show (C+1)+D = C+(D+1) from by ring]; finish

/-- Macro-step for `D ≡ 0 (mod 3)`: `(e+1,0,0,3q,0) ⊢⁺ (e+2,0,0,5q+1,0)`. -/
theorem macro0 : ∀ q e, (⟨e+1, 0, 0, 3*q, 0⟩ : Q) [fm]⊢⁺ ⟨e+2, 0, 0, 5*q+1, 0⟩ := by
  intro q e
  step fm; step fm
  apply stepStar_trans (chainB (3*q) 0 1 e)
  apply stepStar_trans (bdrain q 0 (1+3*q) e)
  step fm
  apply stepStar_trans (ddrain ((1+3*q)+2*q) 0 (e+2))
  rw [show (0:ℕ)+((1+3*q)+2*q) = 5*q+1 from by ring]; finish

/-- Macro-step for `D ≡ 1 (mod 3)`: `(e+1,0,0,3q+1,0) ⊢⁺ (e+4,0,0,5q+3,0)`. -/
theorem macro1 : ∀ q e, (⟨e+1, 0, 0, 3*q+1, 0⟩ : Q) [fm]⊢⁺ ⟨e+4, 0, 0, 5*q+3, 0⟩ := by
  intro q e
  step fm; step fm
  apply stepStar_trans (chainB (3*q+1) 0 1 e)
  rw [show (0:ℕ)+(3*q+1) = 1+3*q from by ring]
  apply stepStar_trans (bdrain q 1 (1+(3*q+1)) e)
  step fm; step fm; step fm
  apply stepStar_trans (ddrain ((1+(3*q+1))+2*q+1) 0 (e+4))
  rw [show (0:ℕ)+((1+(3*q+1))+2*q+1) = 5*q+3 from by ring]; finish

/-- Macro-step for `D ≡ 2 (mod 3)`: `(e+1,0,0,3q+2,0) ⊢⁺ (e,0,0,5q+4,0)`. -/
theorem macro2 : ∀ q e, (⟨e+1, 0, 0, 3*q+2, 0⟩ : Q) [fm]⊢⁺ ⟨e, 0, 0, 5*q+4, 0⟩ := by
  intro q e
  step fm; step fm
  apply stepStar_trans (chainB (3*q+2) 0 1 e)
  rw [show (0:ℕ)+(3*q+2) = 2+3*q from by ring]
  apply stepStar_trans (bdrain q 2 (1+(3*q+2)) e)
  step fm; step fm
  apply stepStar_trans (ddrain ((1+(3*q+2))+2*q+1) 0 e)
  rw [show (0:ℕ)+((1+(3*q+2))+2*q+1) = 5*q+4 from by ring]; finish

/-!
## Equivalence with #47

#658 and #47 are not register relabelings, but their proven macro tables are the *same*
abstract map on `(size, counter)` and both bootstraps land on the same driver state
`(S, C) = (1, 2)`, so a shared driver compares them (see
`BBfLean/Size23/Conjugacy.lean`).  (Note the growth ratio here is `5/3`, matching the X7
family, not the `4/3` of the rest of X4.)  A canonical state with counter `0` is dead in
both machines.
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

/-- The driver state as a canonical state of #658. -/
def emb : ℕ × ℕ → Q := fun p ↦ ⟨p.2, 0, 0, p.1, 0⟩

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

/-- **#658 halts iff #47 halts.** -/
theorem halts_iff_47 : halts fm c₀ ↔ halts fm47 c47₀ :=
  (Conj.halts_iff_of_stepStar bootstrap).trans
    ((Conj.halts_iff_of_driver drive drive47 dead_halts dead_halts47 (1, 2)).trans
      (Conj.halts_iff_of_stepStar Sz23_694_unofficial_47.bootstrap).symm)

end Sz23_694_unofficial_658
