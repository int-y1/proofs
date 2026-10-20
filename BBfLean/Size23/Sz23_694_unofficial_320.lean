import BBfLean.FM
import Mathlib.Tactic.Ring
import BBfLean.Size23.Conjugacy
import BBfLean.Size23.Sz23_694_unofficial_319

/-!
# sz23_694_unofficial #320: [4/15, 1/24, 7/3, 33/2, 5/11, 3/7]

Vector representation:
```
 2 -1 -1  0  0
-3 -1  0  0  0
 0 -1  0  1  0
-1  1  0  0  1
 0  0  1  0 -1
 0  1  0 -1  0
```

This Fractran program may be a Cryptid.

It is proven equivalent to #319: `halts_iff_319 : halts fm c₀ ↔ halts fm319 c319₀`.  The two
machines have the same high-level macro table, so this one halts exactly when #319 does and
carries no independent open question.  The analysis of the family — canonical form, growth
engine, and the Collatz-like positivity invariant that is the reason it is a Cryptid —
belongs to #319.

The phase and macro lemmas below are retained only because the equivalence proof needs them
on this side; the `Equivalence with #319` section further down assembles them into a shared
driver.

Author: Claude, Claude Opus 5
-/

namespace Sz23_694_unofficial_320

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+3, b+1, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+1, c, d, e⟩
  | _ => none

/-- Register-transfer drain (`R5` repeated): with `a = b = 0`, every unit of `e` is
moved into `c`. -/
theorem drain5 : ∀ e c d, (⟨0, 0, c, d, e⟩ : Q) [fm]⊢* ⟨0, 0, c+e, d, 0⟩ := by
  intro e; induction e with
  | zero => intro c d; rw [show c+0 = c from by ring]; finish
  | succ e ih =>
    intro c d
    step fm
    apply stepStar_trans (ih (c+1) d)
    rw [show (c+1)+e = c+(e+1) from by ring]; finish

/-- Build interleave (`R1,R4` repeated): with `b = 1`, every unit of `c` is turned
into one unit of the carry `a` and one unit of `e`. -/
theorem build : ∀ c a d e, (⟨a, 1, c, d, e⟩ : Q) [fm]⊢* ⟨a+c, 1, 0, d, e+c⟩ := by
  intro c; induction c with
  | zero => intro a d e; rw [show a+0 = a from by ring, show e+0 = e from by ring]; finish
  | succ c ih =>
    intro a d e
    step fm; step fm
    apply stepStar_trans (ih (a+1) d (e+1))
    rw [show (a+1)+c = a+(c+1) from by ring, show (e+1)+c = e+(c+1) from by ring]; finish

/-- Carry super-round (`R2,R4` repeated): with `b = 1` and `c = 0`, every four units
of the carry `a` add one to `e`. -/
theorem superRound : ∀ q A D E, (⟨A+4*q, 1, 0, D, E⟩ : Q) [fm]⊢* ⟨A, 1, 0, D, E+q⟩ := by
  intro q; induction q with
  | zero => intro A D E; rw [show A+4*0 = A from by ring, show E+0 = E from by ring]; finish
  | succ q ih =>
    intro A D E
    rw [show A+4*(q+1) = (A+4*q+1)+3 from by ring]
    step fm; step fm
    apply stepStar_trans (ih A D (E+1))
    rw [show (E+1)+q = E+(q+1) from by ring]; finish

/-- Macro-step for `c ≡ 0 (mod 4)` (`c = 4k`): `(0,0,4k,f+1,0) ⊢⁺ (0,0,5k,f+1,0)`. -/
theorem macro0 : ∀ k f, (⟨0, 0, 4*k, f+1, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 5*k, f+1, 0⟩ := by
  intro k f
  step fm
  apply stepStar_trans (build (4*k) 0 f 0)
  simp only [Nat.zero_add]
  rw [show 4*k = 0+4*k from by ring]
  apply stepStar_trans (superRound k 0 f (0+4*k))
  rw [show (0+4*k)+k = 5*k from by ring]
  step fm
  apply stepStar_trans (drain5 (5*k) 0 (f+1))
  rw [show 0+(5*k) = 5*k from by ring]; finish

/-- Macro-step for `c ≡ 1 (mod 4)` (`c = 4k+1`): `(0,0,4k+1,f+1,0) ⊢⁺ (0,0,5k+2,f+2,0)`. -/
theorem macro1 : ∀ k f, (⟨0, 0, 4*k+1, f+1, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 5*k+2, f+2, 0⟩ := by
  intro k f
  step fm
  apply stepStar_trans (build (4*k+1) 0 f 0)
  simp only [Nat.zero_add]
  rw [show 4*k+1 = 1+4*k from by ring]
  apply stepStar_trans (superRound k 1 f (1+4*k))
  rw [show (1+4*k)+k = 5*k+1 from by ring]
  step fm; step fm; step fm
  apply stepStar_trans (drain5 (5*k+2) 0 (f+2))
  rw [show 0+(5*k+2) = 5*k+2 from by ring]; finish

/-- Macro-step for `c ≡ 2 (mod 4)` (`c = 4k+2`): `(0,0,4k+2,f+1,0) ⊢⁺ (0,0,5k+4,f+3,0)`. -/
theorem macro2 : ∀ k f, (⟨0, 0, 4*k+2, f+1, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 5*k+4, f+3, 0⟩ := by
  intro k f
  step fm
  apply stepStar_trans (build (4*k+2) 0 f 0)
  simp only [Nat.zero_add]
  rw [show 4*k+2 = 2+4*k from by ring]
  apply stepStar_trans (superRound k 2 f (2+4*k))
  rw [show (2+4*k)+k = 5*k+2 from by ring]
  step fm; step fm; step fm; step fm; step fm
  apply stepStar_trans (drain5 (5*k+4) 0 (f+3))
  rw [show 0+(5*k+4) = 5*k+4 from by ring]; finish

/-- Macro-step for `c ≡ 3 (mod 4)` (`c = 4k+3`): `(0,0,4k+3,f+1,0) ⊢⁺ (0,0,5k+3,f,0)`. -/
theorem macro3 : ∀ k f, (⟨0, 0, 4*k+3, f+1, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 5*k+3, f, 0⟩ := by
  intro k f
  step fm
  apply stepStar_trans (build (4*k+3) 0 f 0)
  simp only [Nat.zero_add]
  rw [show 4*k+3 = 3+4*k from by ring]
  apply stepStar_trans (superRound k 3 f (3+4*k))
  rw [show (3+4*k)+k = 5*k+3 from by ring]
  step fm
  apply stepStar_trans (drain5 (5*k+3) 0 f)
  rw [show 0+(5*k+3) = 5*k+3 from by ring]; finish

/-- Opening: `c₀` reaches the first canonical state `(0,0,1,1,0)`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 1, 1, 0⟩ : Q) := by
  execute fm 3

/-!
## Equivalence with #319

#320 and #319 are the `d ↔ e` pair of X10, but no register permutation conjugates their
step functions.  Their proven macro tables are the *same* abstract map on
`(size, counter)` and their bootstraps land on the same driver state `(S, C) = (1, 1)`,
so a shared driver compares them (see `BBfLean/Size23/Conjugacy.lean`).
-/

/-- Machine #319. -/
abbrev fm319 := Sz23_694_unofficial_319.fm

/-- The start configuration of #319. -/
abbrev c319₀ := Sz23_694_unofficial_319.c₀

/-- The shared abstract driver: `(S, C)` is the size `S` and the counter `C`.  The macro
table is keyed by `S % 4`; the counter is the register that can die. -/
def dstep : ℕ × ℕ → ℕ × ℕ := fun p ↦
  if p.1 % 4 = 0 then (5*(p.1/4), p.2)
  else if p.1 % 4 = 1 then (5*(p.1/4)+2, p.2 + 1)
  else if p.1 % 4 = 2 then (5*(p.1/4)+4, p.2 + 2)
  else (5*(p.1/4)+3, p.2 - 1)

/-- The driver is dead exactly when the counter has hit `0`. -/
def Dead : ℕ × ℕ → Prop := fun p ↦ p.2 = 0

/-- The driver state as a canonical state of #320. -/
def emb : ℕ × ℕ → Q := fun p ↦ ⟨0, 0, p.1, p.2, 0⟩

/-- The driver state as a canonical state of #319. -/
def emb319 : ℕ × ℕ → Sz23_694_unofficial_319.Q := fun p ↦ ⟨0, 0, p.1, 0, p.2⟩

theorem dstep0 (q C : ℕ) : dstep (4*q, C+1) = (5*q, C+1) := by
  simp only [dstep]; rw [ite_eq_left (by omega)]; congr 1
  omega

theorem dstep1 (q C : ℕ) : dstep (4*q+1, C+1) = (5*q+2, C+2) := by
  simp only [dstep]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; congr 1
  omega

theorem dstep2 (q C : ℕ) : dstep (4*q+2, C+1) = (5*q+4, C+3) := by
  simp only [dstep]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; congr 1
  omega

theorem dstep3 (q C : ℕ) : dstep (4*q+3, C+1) = (5*q+3, C) := by
  simp only [dstep]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; congr 1
  omega

theorem drive : ∀ p, ¬ Dead p → (emb p) [fm]⊢⁺ (emb (dstep p)) := by
  rintro ⟨S, C⟩ hD
  obtain ⟨C, rfl⟩ : ∃ C', C = C'+1 := ⟨C-1, by simp only [Dead] at hD; omega⟩
  obtain ⟨q, h0 | h1 | h2 | h3 ⟩ : ∃ q, S = 4*q ∨ S = 4*q+1 ∨ S = 4*q+2 ∨ S = 4*q+3 := ⟨S/4, by omega⟩
  · subst h0; rw [dstep0]; simp only [emb]; exact macro0 q C
  · subst h1; rw [dstep1]; simp only [emb]; exact macro1 q C
  · subst h2; rw [dstep2]; simp only [emb]; exact macro2 q C
  · subst h3; rw [dstep3]; simp only [emb]; exact macro3 q C

theorem drive319 : ∀ p, ¬ Dead p → (emb319 p) [fm319]⊢⁺ (emb319 (dstep p)) := by
  rintro ⟨S, C⟩ hD
  obtain ⟨C, rfl⟩ : ∃ C', C = C'+1 := ⟨C-1, by simp only [Dead] at hD; omega⟩
  obtain ⟨q, h0 | h1 | h2 | h3 ⟩ : ∃ q, S = 4*q ∨ S = 4*q+1 ∨ S = 4*q+2 ∨ S = 4*q+3 := ⟨S/4, by omega⟩
  · subst h0; rw [dstep0]; simp only [emb319]; exact Sz23_694_unofficial_319.macro0 q C
  · subst h1; rw [dstep1]; simp only [emb319]; exact Sz23_694_unofficial_319.macro1 q C
  · subst h2; rw [dstep2]; simp only [emb319]; exact Sz23_694_unofficial_319.macro2 q C
  · subst h3; rw [dstep3]; simp only [emb319]; exact Sz23_694_unofficial_319.macro3 q C

theorem dead_halts : ∀ p, Dead p → halts fm (emb p) := by
  rintro ⟨S, C⟩ hD
  simp only [Dead] at hD
  subst hD
  simp only [emb]
  exact halted_halts (by rcases S with _ | S <;> rfl)

theorem dead_halts319 : ∀ p, Dead p → halts fm319 (emb319 p) := by
  rintro ⟨S, C⟩ hD
  simp only [Dead] at hD
  subst hD
  simp only [emb319]
  exact halted_halts (by rcases S with _ | S <;> rfl)

/-- **#320 halts iff #319 halts.** -/
theorem halts_iff_319 : halts fm c₀ ↔ halts fm319 c319₀ :=
  (Conj.halts_iff_of_stepStar bootstrap).trans
    ((Conj.halts_iff_of_driver drive drive319 dead_halts dead_halts319 (1, 1)).trans
      (Conj.halts_iff_of_stepStar Sz23_694_unofficial_319.bootstrap).symm)

end Sz23_694_unofficial_320
