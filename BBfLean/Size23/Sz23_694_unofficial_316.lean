import BBfLean.FM
import Mathlib.Tactic.Ring
import BBfLean.Size23.Conjugacy
import BBfLean.Size23.Sz23_694_unofficial_48

/-!
# sz23_694_unofficial #316: [4/15, 1/18, 21/2, 121/3, 5/7, 3/11]

Vector representation:
```
 2 -1 -1  0  0
-1 -2  0  0  0
-1  1  0  1  0
 0 -1  0  0  2
 0  0  1 -1  0
 0  1  0  0 -1
```

This Fractran program may be a Cryptid.

It is proven equivalent to #48: `halts_iff_48 : halts fm c₀ ↔ halts fm48 c48₀`.  The two
machines have the same high-level macro table, so this one halts exactly when #48 does and
carries no independent open question.  The analysis of the family — canonical form, growth
engine, and the Collatz-like positivity invariant that is the reason it is a Cryptid —
belongs to #48.

The phase and macro lemmas below are retained only because the equivalence proof needs them
on this side; the `Equivalence with #48` section further down assembles them into a shared
driver.

Author: Claude, Claude Opus 5
-/

namespace Sz23_694_unofficial_316

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b+2, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d+1, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d, e+2⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b+1, c, d, e⟩
  | _ => none

/-- Opening: `c₀` reaches the first canonical state `(0,0,1,0,2)` via `R3, R4, R5`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 1, 0, 2⟩ : Q) := by
  execute fm 3

/-- Growth chain (`R3` then `R_bc` repeated): each unit of register `c` is moved into
`a` (net `+1`) and `d` (`+1`), draining `c` to zero. -/
theorem chainI : ∀ C a d e, (⟨a+1, 0, C, d, e⟩ : Q) [fm]⊢* ⟨a+1+C, 0, 0, d+C, e⟩ := by
  intro C; induction C with
  | zero => intro a d e; rw [show a+1+0 = a+1 from by ring, show d+0 = d from by ring]; finish
  | succ C ih =>
    intro a d e
    step fm; step fm
    apply stepStar_trans (ih (a+1) (d+1) e)
    rw [show a+1+1+C = a+1+(C+1) from by ring, show d+1+C = d+(C+1) from by ring]; finish

/-- Drain super-round (`R3`, `R3`, `R_ab`): with `b`, `c` empty, every three units of
`a` are consumed, adding `2` to `d`. -/
theorem adrain3 : ∀ q a D e, (⟨a+3*q, 0, 0, D, e⟩ : Q) [fm]⊢* ⟨a, 0, 0, D+2*q, e⟩ := by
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

/-- Macro-step for `c ≡ 0 (mod 3)`: `(0,0,3q+3,0,e+1) ⊢⁺ (0,0,5q+5,0,e+2)`. -/
theorem macro0 : ∀ q e, (⟨0, 0, 3*q+3, 0, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 5*q+5, 0, e+2⟩ := by
  intro q e
  step fm; step fm
  apply stepStar_trans (chainI (3*q+2) 1 0 e)
  rw [show 1+1+(3*q+2) = 1+3*(q+1) from by ring, show (0:ℕ)+(3*q+2) = 3*q+2 from by ring]
  apply stepStar_trans (adrain3 (q+1) 1 (3*q+2) e)
  rw [show (3*q+2)+2*(q+1) = 5*q+4 from by ring]
  step fm; step fm
  apply stepStar_trans (ddrain (5*q+4+1) 0 (e+2))
  rw [show (0:ℕ)+(5*q+4+1) = 5*q+5 from by ring]; finish

/-- Macro-step for `c ≡ 1 (mod 3)`: `(0,0,3q+1,0,e+1) ⊢⁺ (0,0,5q+2,0,e+4)`. -/
theorem macro1 : ∀ q e, (⟨0, 0, 3*q+1, 0, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 5*q+2, 0, e+4⟩ := by
  intro q e
  step fm; step fm
  apply stepStar_trans (chainI (3*q) 1 0 e)
  rw [show 1+1+3*q = 2+3*q from by ring, show (0:ℕ)+3*q = 3*q from by ring]
  apply stepStar_trans (adrain3 q 2 (3*q) e)
  rw [show 3*q+2*q = 5*q from by ring]
  step fm; step fm; step fm; step fm
  apply stepStar_trans (ddrain (5*q+1+1) 0 (e+2+2))
  rw [show (0:ℕ)+(5*q+1+1) = 5*q+2 from by ring, show e+2+2 = e+4 from by ring]; finish

/-- Macro-step for `c ≡ 2 (mod 3)`: `(0,0,3q+2,0,e+1) ⊢⁺ (0,0,5q+3,0,e)`. -/
theorem macro2 : ∀ q e, (⟨0, 0, 3*q+2, 0, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 5*q+3, 0, e⟩ := by
  intro q e
  step fm; step fm
  apply stepStar_trans (chainI (3*q+1) 1 0 e)
  rw [show 1+1+(3*q+1) = 0+3*(q+1) from by ring, show (0:ℕ)+(3*q+1) = 3*q+1 from by ring]
  apply stepStar_trans (adrain3 (q+1) 0 (3*q+1) e)
  apply stepStar_trans (ddrain ((3*q+1)+2*(q+1)) 0 e)
  rw [show (0:ℕ)+((3*q+1)+2*(q+1)) = 5*q+3 from by ring]; finish

/-!
## Equivalence with #48

#316 and #48 are not register relabelings, but their proven macro tables are the *same*
abstract map on `(size, counter)` and their bootstraps land on the same driver state, so a
shared driver compares them (see `BBfLean/Size23/Conjugacy.lean`).  The counter is the
register that can die, and a canonical state with counter `0` is immediately dead in both
machines.
-/

/-- Machine #48. -/
abbrev fm48 := Sz23_694_unofficial_48.fm

/-- The start configuration of #48. -/
abbrev c48₀ := Sz23_694_unofficial_48.c₀

/-- The shared abstract driver: `(V, C)` stands for the size `V + 1` together with the
counter `C`.  Writing the size this way is what keeps every macro-step applicable, and the
driver is closed because every macro output has the same shape. -/
def dstep : ℕ × ℕ → ℕ × ℕ := fun p ↦
  if p.1 % 3 = 0 then (5*(p.1/3)+1, p.2 + 3)
  else if p.1 % 3 = 1 then (5*(p.1/3)+2, p.2 - 1)
  else (5*(p.1/3)+4, p.2 + 1)

/-- The driver is dead exactly when the counter has hit `0`. -/
def Dead : ℕ × ℕ → Prop := fun p ↦ p.2 = 0

/-- The driver state as a canonical state of #316. -/
def emb : ℕ × ℕ → Q := fun p ↦ ⟨0, 0, p.1 + 1, 0, p.2⟩

/-- The driver state as a canonical state of #48. -/
def emb48 : ℕ × ℕ → Sz23_694_unofficial_48.Q := fun p ↦ ⟨0, 0, p.1 + 1, 0, p.2⟩

theorem dstep0 (q C : ℕ) : dstep (3*q, C+1) = (5*q+1, C+4) := by
  simp only [dstep]; rw [ite_eq_left (by omega)]
  congr 1
  omega

theorem dstep1 (q C : ℕ) : dstep (3*q+1, C+1) = (5*q+2, C) := by
  simp only [dstep]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  congr 1
  omega

theorem dstep2 (q C : ℕ) : dstep (3*q+2, C+1) = (5*q+4, C+2) := by
  simp only [dstep]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  congr 1
  omega

theorem drive : ∀ p, ¬ Dead p → (emb p) [fm]⊢⁺ (emb (dstep p)) := by
  rintro ⟨V, C⟩ hD
  obtain ⟨C, rfl⟩ : ∃ C', C = C'+1 := ⟨C-1, by simp only [Dead] at hD; omega⟩
  obtain ⟨q, h0 | h1 | h2 ⟩ : ∃ q, V = 3*q ∨ V = 3*q+1 ∨ V = 3*q+2 := ⟨V/3, by omega⟩
  · subst h0
    have h := macro1 q C
    rw [show 3*q+1 = 3*q+1 from by ring, show 5*q+2 = 5*q+1+1 from by ring] at h
    rw [dstep0]
    simpa only [emb] using h
  · subst h1
    have h := macro2 q C
    rw [show 3*q+2 = 3*q+1+1 from by ring, show 5*q+3 = 5*q+2+1 from by ring] at h
    rw [dstep1]
    simpa only [emb] using h
  · subst h2
    have h := macro0 q C
    rw [show 3*q+3 = 3*q+2+1 from by ring, show 5*q+5 = 5*q+4+1 from by ring] at h
    rw [dstep2]
    simpa only [emb] using h

theorem drive48 : ∀ p, ¬ Dead p → (emb48 p) [fm48]⊢⁺ (emb48 (dstep p)) := by
  rintro ⟨V, C⟩ hD
  obtain ⟨C, rfl⟩ : ∃ C', C = C'+1 := ⟨C-1, by simp only [Dead] at hD; omega⟩
  obtain ⟨q, h0 | h1 | h2 ⟩ : ∃ q, V = 3*q ∨ V = 3*q+1 ∨ V = 3*q+2 := ⟨V/3, by omega⟩
  · subst h0
    have h := Sz23_694_unofficial_48.macro1 q C
    rw [show 3*q+1 = 3*q+1 from by ring, show 5*q+2 = 5*q+1+1 from by ring] at h
    rw [dstep0]
    simpa only [emb48] using h
  · subst h1
    have h := Sz23_694_unofficial_48.macro2 q C
    rw [show 3*q+2 = 3*q+1+1 from by ring, show 5*q+3 = 5*q+2+1 from by ring] at h
    rw [dstep1]
    simpa only [emb48] using h
  · subst h2
    have h := Sz23_694_unofficial_48.macro0 q C
    rw [show 3*q+3 = 3*q+2+1 from by ring, show 5*q+5 = 5*q+4+1 from by ring] at h
    rw [dstep2]
    simpa only [emb48] using h

theorem dead_halts : ∀ p, Dead p → halts fm (emb p) := by
  rintro ⟨V, C⟩ hD
  simp only [Dead] at hD
  subst hD
  simp only [emb]
  exact halted_halts (by rcases V with _ | V <;> rfl)

theorem dead_halts48 : ∀ p, Dead p → halts fm48 (emb48 p) := by
  rintro ⟨V, C⟩ hD
  simp only [Dead] at hD
  subst hD
  simp only [emb48]
  exact halted_halts (by rcases V with _ | V <;> rfl)

/-- **#316 halts iff #48 halts.** -/
theorem halts_iff_48 : halts fm c₀ ↔ halts fm48 c48₀ :=
  (Conj.halts_iff_of_stepStar bootstrap).trans
    ((Conj.halts_iff_of_driver drive drive48 dead_halts dead_halts48 (0, 2)).trans
      (Conj.halts_iff_of_stepStar Sz23_694_unofficial_48.bootstrap).symm)

end Sz23_694_unofficial_316
