import BBfLean.FM
import Mathlib.Tactic.Ring
import BBfLean.Size23.Conjugacy
import BBfLean.Size23.Sz23_694_unofficial_11

/-!
# sz23_694_unofficial #321: [4/15, 1/54, 21/2, 11/3, 5/7, 2/11]

Vector representation:
```
 2 -1 -1  0  0
-1 -3  0  0  0
-1  1  0  1  0
 0 -1  0  0  1
 0  0  1 -1  0
 1  0  0  0 -1
```

This Fractran program may be a Cryptid.

It is proven equivalent to #11: `halts_iff_11 : halts fm c₀ ↔ halts fm11 c11₀`.  The two
machines have the same high-level macro table, so this one halts exactly when #11 does and
carries no independent open question.  The analysis of the family — canonical form, growth
engine, and the Collatz-like positivity invariant that is the reason it is a Cryptid —
belongs to #11.

The phase and macro lemmas below are retained only because the equivalence proof needs them
on this side; the `Equivalence with #11` section further down assembles them into a shared
driver.

Author: Claude Opus 4.8, Claude Opus 5
-/

namespace Sz23_694_unofficial_321

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b+3, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d+1, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a+1, b, c, d, e⟩
  | _ => none

/-- Register-transfer (`R5` repeated): with `a = b = 0`, move register `d` into
register `c`. -/
theorem dDrain : ∀ D C E, (⟨0, 0, C, D, E⟩ : Q) [fm]⊢* ⟨0, 0, C+D, 0, E⟩ := by
  intro D; induction D with
  | zero => intro C E; rw [show C+0 = C from by ring]; finish
  | succ D ih =>
    intro C E
    step fm
    apply stepStar_trans (ih (C+1) E)
    rw [show C+1+D = C+(D+1) from by ring]; finish

/-- Growth chain (`R3` then `R1` repeated): with `b = 0`, each unit of register
`c` is moved into `a` while raising `a` and `d` each by one. -/
theorem chainAC : ∀ C A D E, (⟨A+1, 0, C, D, E⟩ : Q) [fm]⊢* ⟨A+1+C, 0, 0, D+C, E⟩ := by
  intro C; induction C with
  | zero => intro A D E; rw [show A+1+0 = A+1 from by ring, show D+0 = D from by ring]; finish
  | succ C ih =>
    intro A D E
    step fm; step fm
    apply stepStar_trans (ih (A+1) (D+1) E)
    rw [show A+1+1+C = A+1+(C+1) from by ring, show D+1+C = D+(C+1) from by ring]; finish

/-- Drain super-round (`R3`, `R3`, `R3`, `R2`): with `b = c = 0`, every four
units of register `a` are consumed while `3` is added to `d`. -/
theorem drainA : ∀ q A D E, (⟨A+4*q, 0, 0, D, E⟩ : Q) [fm]⊢* ⟨A, 0, 0, D+3*q, E⟩ := by
  intro q; induction q with
  | zero => intro A D E; rw [show A+4*0 = A from by ring, show D+3*0 = D from by ring]; finish
  | succ q ih =>
    intro A D E
    rw [show A+4*(q+1) = A+4*q+3+1 from by ring]
    step fm; step fm; step fm; step fm
    apply stepStar_trans (ih A (D+3) E)
    rw [show D+3+3*q = D+3*(q+1) from by ring]; finish

/-- Macro-step for `d ≡ 0 (mod 4)`: `(0,0,0,4k,e+1) ⊢⁺ (0,0,0,7k+1,e+1)`. -/
theorem macro0 : ∀ e k, (⟨0, 0, 0, 4*k, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 7*k+1, e+1⟩ := by
  intro e k
  apply stepStar_stepPlus_stepPlus (dDrain (4*k) 0 (e+1))
  rw [show (0:ℕ)+4*k = 4*k from by ring]
  step fm
  apply stepStar_trans (chainAC (4*k) 0 0 e)
  rw [show (0:ℕ)+1+4*k = 1+4*k from by ring, show (0:ℕ)+4*k = 4*k from by ring]
  apply stepStar_trans (drainA k 1 (4*k) e)
  rw [show 4*k+3*k = 7*k from by ring]
  step fm; step fm; finish

/-- Macro-step for `d ≡ 1 (mod 4)`: `(0,0,0,4k+1,e+1) ⊢⁺ (0,0,0,7k+3,e+2)`. -/
theorem macro1 : ∀ e k, (⟨0, 0, 0, 4*k+1, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 7*k+3, e+2⟩ := by
  intro e k
  apply stepStar_stepPlus_stepPlus (dDrain (4*k+1) 0 (e+1))
  rw [show (0:ℕ)+(4*k+1) = 4*k+1 from by ring]
  step fm
  apply stepStar_trans (chainAC (4*k+1) 0 0 e)
  rw [show (0:ℕ)+1+(4*k+1) = 2+4*k from by ring, show (0:ℕ)+(4*k+1) = 4*k+1 from by ring]
  apply stepStar_trans (drainA k 2 (4*k+1) e)
  rw [show 4*k+1+3*k = 7*k+1 from by ring]
  step fm; step fm; step fm; step fm; finish

/-- Macro-step for `d ≡ 2 (mod 4)`: `(0,0,0,4k+2,e+1) ⊢⁺ (0,0,0,7k+5,e+3)`. -/
theorem macro2 : ∀ e k, (⟨0, 0, 0, 4*k+2, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 7*k+5, e+3⟩ := by
  intro e k
  apply stepStar_stepPlus_stepPlus (dDrain (4*k+2) 0 (e+1))
  rw [show (0:ℕ)+(4*k+2) = 4*k+2 from by ring]
  step fm
  apply stepStar_trans (chainAC (4*k+2) 0 0 e)
  rw [show (0:ℕ)+1+(4*k+2) = 3+4*k from by ring, show (0:ℕ)+(4*k+2) = 4*k+2 from by ring]
  apply stepStar_trans (drainA k 3 (4*k+2) e)
  rw [show 4*k+2+3*k = 7*k+2 from by ring]
  step fm; step fm; step fm; step fm; step fm; step fm; finish

/-- Macro-step for `d ≡ 3 (mod 4)`: `(0,0,0,4k+3,e+1) ⊢⁺ (0,0,0,7k+6,e)`. This is
the only rule that decreases `e`, and hence the only way the machine can halt. -/
theorem macro3 : ∀ e k, (⟨0, 0, 0, 4*k+3, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 7*k+6, e⟩ := by
  intro e k
  apply stepStar_stepPlus_stepPlus (dDrain (4*k+3) 0 (e+1))
  rw [show (0:ℕ)+(4*k+3) = 4*k+3 from by ring]
  step fm
  apply stepStar_trans (chainAC (4*k+3) 0 0 e)
  rw [show (0:ℕ)+1+(4*k+3) = 0+4*(k+1) from by ring, show (0:ℕ)+(4*k+3) = 4*k+3 from by ring]
  apply stepStar_trans (drainA (k+1) 0 (4*k+3) e)
  rw [show 4*k+3+3*(k+1) = 7*k+6 from by ring]; finish

/-- Opening: `c₀` reaches the first canonical state `(0,0,0,1,1)` via `R3`, `R4`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 0, 1, 1⟩ : Q) := by
  execute fm 2

/-!
## Equivalence with #11

#321 and #11 are not register relabelings, but their proven macro tables are the *same*
abstract map on `(size, counter)` — both are the `mod 4` table
`4k ↦ 7k+1 (+0)`, `4k+1 ↦ 7k+3 (+1)`, `4k+2 ↦ 7k+5 (+2)`, `4k+3 ↦ 7k+6 (−1)` — and both
bootstraps land on the same driver state `(S, C) = (1, 1)`, so a shared driver compares
them (see `BBfLean/Size23/Conjugacy.lean`).  Every macro needs the counter positive, and a
canonical state with counter `0` drains the size register and dies, on both sides.
-/

/-- Machine #11. -/
abbrev fm11 := Sz23_694_unofficial_11.fm

/-- The start configuration of #11. -/
abbrev c11₀ := Sz23_694_unofficial_11.c₀

/-- The shared abstract driver: `(S, C)` is the size `S` and the counter `C`. -/
def dstep : ℕ × ℕ → ℕ × ℕ := fun p ↦
  if p.1 % 4 = 0 then (7*(p.1/4)+1, p.2)
  else if p.1 % 4 = 1 then (7*(p.1/4)+3, p.2 + 1)
  else if p.1 % 4 = 2 then (7*(p.1/4)+5, p.2 + 2)
  else (7*(p.1/4)+6, p.2 - 1)

/-- The driver is dead exactly when the counter has hit `0`. -/
def Dead : ℕ × ℕ → Prop := fun p ↦ p.2 = 0

/-- The driver state as a canonical state of #321. -/
def emb : ℕ × ℕ → Q := fun p ↦ ⟨0, 0, 0, p.1, p.2⟩

/-- The driver state as a canonical state of #11. -/
def emb11 : ℕ × ℕ → Sz23_694_unofficial_11.Q := fun p ↦ ⟨p.2, 0, 0, 0, p.1⟩

theorem dstep0 (q C : ℕ) : dstep (4*q, C+1) = (7*q+1, C+1) := by
  simp only [dstep]; rw [ite_eq_left (by omega)]
  congr 1
  omega

theorem dstep1 (q C : ℕ) : dstep (4*q+1, C+1) = (7*q+3, C+2) := by
  simp only [dstep]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  congr 1
  omega

theorem dstep2 (q C : ℕ) : dstep (4*q+2, C+1) = (7*q+5, C+3) := by
  simp only [dstep]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  congr 1
  omega

theorem dstep3 (q C : ℕ) : dstep (4*q+3, C+1) = (7*q+6, C) := by
  simp only [dstep]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  congr 1
  omega

theorem drive : ∀ p, ¬ Dead p → (emb p) [fm]⊢⁺ (emb (dstep p)) := by
  rintro ⟨S, C⟩ hD
  obtain ⟨C, rfl⟩ : ∃ C', C = C'+1 := ⟨C-1, by simp only [Dead] at hD; omega⟩
  obtain ⟨q, h0 | h1 | h2 | h3⟩ :
      ∃ q, S = 4*q ∨ S = 4*q+1 ∨ S = 4*q+2 ∨ S = 4*q+3 := ⟨S/4, by omega⟩
  · subst h0; rw [dstep0]; simpa only [emb] using macro0 C q
  · subst h1; rw [dstep1]; simpa only [emb] using macro1 C q
  · subst h2; rw [dstep2]; simpa only [emb] using macro2 C q
  · subst h3; rw [dstep3]; simpa only [emb] using macro3 C q

theorem drive11 : ∀ p, ¬ Dead p → (emb11 p) [fm11]⊢⁺ (emb11 (dstep p)) := by
  rintro ⟨S, C⟩ hD
  obtain ⟨C, rfl⟩ : ∃ C', C = C'+1 := ⟨C-1, by simp only [Dead] at hD; omega⟩
  obtain ⟨q, h0 | h1 | h2 | h3⟩ :
      ∃ q, S = 4*q ∨ S = 4*q+1 ∨ S = 4*q+2 ∨ S = 4*q+3 := ⟨S/4, by omega⟩
  · subst h0; rw [dstep0]; simpa only [emb11] using Sz23_694_unofficial_11.macro0 C q
  · subst h1; rw [dstep1]; simpa only [emb11] using Sz23_694_unofficial_11.macro1 C q
  · subst h2; rw [dstep2]; simpa only [emb11] using Sz23_694_unofficial_11.macro2 C q
  · subst h3; rw [dstep3]; simpa only [emb11] using Sz23_694_unofficial_11.macro3 C q

theorem dead_halts : ∀ p, Dead p → halts fm (emb p) := by
  rintro ⟨S, C⟩ hD
  simp only [Dead] at hD
  subst hD
  simp only [emb]
  have h := dDrain S 0 0
  rw [show (0:ℕ)+S = S from by ring] at h
  exact stepStar_halts h (halted_halts (by rcases S with _ | S <;> rfl))

theorem dead_halts11 : ∀ p, Dead p → halts fm11 (emb11 p) := by
  rintro ⟨S, C⟩ hD
  simp only [Dead] at hD
  subst hD
  simp only [emb11]
  have h := Sz23_694_unofficial_11.eDrain S 0 0
  rw [show (0:ℕ)+S = S from by ring] at h
  exact stepStar_halts h (halted_halts (by rcases S with _ | S <;> rfl))

/-- **#321 halts iff #11 halts.** -/
theorem halts_iff_11 : halts fm c₀ ↔ halts fm11 c11₀ :=
  (Conj.halts_iff_of_stepStar bootstrap).trans
    ((Conj.halts_iff_of_driver drive drive11 dead_halts dead_halts11 (1, 1)).trans
      (Conj.halts_iff_of_stepStar Sz23_694_unofficial_11.bootstrap).symm)

end Sz23_694_unofficial_321
