import BBfLean.FM
import Mathlib.Tactic.Ring
import BBfLean.Size23.Conjugacy
import BBfLean.Size23.Sz23_694_unofficial_155

/-!
# sz23_694_unofficial #157: [14/15, 1/18, 63/2, 11/3, 5/7, 2/11]

Vector representation:
```
 1 -1 -1  1  0
-1 -2  0  0  0
-1  2  0  1  0
 0 -1  0  0  1
 0  0  1 -1  0
 1  0  0  0 -1
```

This Fractran program may be a Cryptid.

It is proven equivalent to #155: `halts_iff_155 : halts fm c₀ ↔ halts fm155 c155₀`.  The two
machines have the same high-level macro table, so this one halts exactly when #155 does and
carries no independent open question.  The analysis of the family — canonical form, growth
engine, and the Collatz-like positivity invariant that is the reason it is a Cryptid —
belongs to #155.

The phase and macro lemmas below are retained only because the equivalence proof needs them
on this side; the `Equivalence with #155` section further down assembles them into a shared
driver.

Author: Claude Opus 4.8, Claude Opus 5
-/

namespace Sz23_694_unofficial_157

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+1, b, c, d+1, e⟩
  | ⟨a+1, b+2, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+2, c, d+1, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a+1, b, c, d, e⟩
  | _ => none

/-- Opening: `c₀` reaches the first canonical state `(0,0,0,1,2)` via `R3,R4,R4`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 0, 1, 2⟩ : Q) := by
  execute fm 3

/-- Register-transfer (`R5` repeated): move register `d` into `c`. -/
theorem dtoc : ∀ D C e, (⟨0, 0, C, D, e⟩ : Q) [fm]⊢* ⟨0, 0, C+D, 0, e⟩ := by
  intro D
  induction D with
  | zero => intro C e; rw [show C+0 = C from by ring]; finish
  | succ D ih =>
    intro C e
    step fm
    apply stepStar_trans (ih (C+1) e)
    rw [show C+1+D = C+(D+1) from by ring]; finish

/-- Growth super-round (`R3,R1,R1`): with `a ≥ 1` and `b = 0`, every two units of
`c` are consumed, adding `1` to `a` and `3` to `d`; the residue `cc` is untouched. -/
theorem chainC : ∀ k A d f cc,
    (⟨A+1, 0, 2*k+cc, d, f⟩ : Q) [fm]⊢* ⟨A+1+k, 0, cc, d+3*k, f⟩ := by
  intro k
  induction k with
  | zero => intro A d f cc; rw [show 2*0+cc = cc from by ring]; finish
  | succ k ih =>
    intro A d f cc
    rw [show 2*(k+1)+cc = 2*k+cc+1+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (A+1) (d+3) f cc)
    rw [show A+1+1+k = A+1+(k+1) from by ring, show d+3+3*k = d+3*(k+1) from by ring]
    finish

/-- Tail drain, `a` even and `b = 0` (`R3,R2` pairs empty `a`). -/
theorem tailE0 : ∀ n d f, (⟨2*n, 0, 0, d, f⟩ : Q) [fm]⊢* ⟨0, 0, 0, d+n, f⟩ := by
  intro n
  induction n with
  | zero => intro d f; rw [show d+0 = d from by ring]; finish
  | succ n ih =>
    intro d f
    rw [show 2*(n+1) = 2*n+1+1 from by ring]
    step fm; step fm
    apply stepStar_trans (ih (d+1) f)
    rw [show d+1+n = d+(n+1) from by ring]; finish

/-- Tail drain, `a` odd and `b = 0` (`R3,R2` pairs then `R3,R4,R4`). -/
theorem tailE1 : ∀ n d f, (⟨2*n+1, 0, 0, d, f⟩ : Q) [fm]⊢* ⟨0, 0, 0, d+n+1, f+2⟩ := by
  intro n
  induction n with
  | zero =>
    intro d f
    step fm; step fm; step fm
    rw [show d+0+1 = d+1 from by ring]; finish
  | succ n ih =>
    intro d f
    rw [show 2*(n+1)+1 = 2*n+1+1+1 from by ring]
    step fm; step fm
    apply stepStar_trans (ih (d+1) f)
    rw [show d+1+n+1 = d+(n+1)+1 from by ring]; finish

/-- Tail drain, `a` even and `b = 1` (`R3,R2` pairs then `R4`). -/
theorem tailO0 : ∀ n d f, (⟨2*n, 1, 0, d, f⟩ : Q) [fm]⊢* ⟨0, 0, 0, d+n, f+1⟩ := by
  intro n
  induction n with
  | zero => intro d f; step fm; rw [show d+0 = d from by ring]; finish
  | succ n ih =>
    intro d f
    rw [show 2*(n+1) = 2*n+1+1 from by ring]
    step fm; step fm
    apply stepStar_trans (ih (d+1) f)
    rw [show d+1+n = d+(n+1) from by ring]; finish

/-- Tail drain, `a` odd and `b = 1` (`R3,R2` pairs then `R3,R4,R4,R4`). -/
theorem tailO1 : ∀ n d f, (⟨2*n+1, 1, 0, d, f⟩ : Q) [fm]⊢* ⟨0, 0, 0, d+n+1, f+3⟩ := by
  intro n
  induction n with
  | zero =>
    intro d f
    step fm; step fm; step fm; step fm
    rw [show d+0+1 = d+1 from by ring]; finish
  | succ n ih =>
    intro d f
    rw [show 2*(n+1)+1 = 2*n+1+1+1 from by ring]
    step fm; step fm
    apply stepStar_trans (ih (d+1) f)
    rw [show d+1+n+1 = d+(n+1)+1 from by ring]; finish

/-- Macro-step for `D ≡ 0 (mod 4)`: `(0,0,0,4k,e+1) ⊢⁺ (0,0,0,7k+1,e+2)`. -/
theorem macro0 : ∀ k e, (⟨0, 0, 0, 4*k, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 7*k+1, e+2⟩ := by
  intro k e
  apply stepStar_stepPlus_stepPlus (dtoc (4*k) 0 (e+1))
  rw [show (0:ℕ)+4*k = 2*(2*k) from by ring]
  step fm
  apply stepStar_trans (chainC (2*k) 0 0 e 0)
  rw [show (0:ℕ)+1+2*k = 2*k+1 from by ring, show (0:ℕ)+3*(2*k) = 6*k from by ring]
  apply stepStar_trans (tailE1 k (6*k) e)
  rw [show 6*k+k+1 = 7*k+1 from by ring]; finish

/-- Macro-step for `D ≡ 1 (mod 4)`: `(0,0,0,4k+1,e+1) ⊢⁺ (0,0,0,7k+3,e+3)`. -/
theorem macro1 : ∀ k e, (⟨0, 0, 0, 4*k+1, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 7*k+3, e+3⟩ := by
  intro k e
  apply stepStar_stepPlus_stepPlus (dtoc (4*k+1) 0 (e+1))
  rw [show (0:ℕ)+(4*k+1) = 2*(2*k)+1 from by ring]
  step fm
  apply stepStar_trans (chainC (2*k) 0 0 e 1)
  rw [show (0:ℕ)+1+2*k = 2*k+1 from by ring, show (0:ℕ)+3*(2*k) = 6*k from by ring]
  step fm; step fm
  apply stepStar_trans (tailO1 k (6*k+2) e)
  rw [show 6*k+2+k+1 = 7*k+3 from by ring]; finish

/-- Macro-step for `D ≡ 2 (mod 4)`: `(0,0,0,4k+2,e+1) ⊢⁺ (0,0,0,7k+4,e)`.
This is the halt-boundary rule: the counter drops from `e+1` to `e`. -/
theorem macro2 : ∀ k e, (⟨0, 0, 0, 4*k+2, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 7*k+4, e⟩ := by
  intro k e
  apply stepStar_stepPlus_stepPlus (dtoc (4*k+2) 0 (e+1))
  rw [show (0:ℕ)+(4*k+2) = 2*(2*k+1) from by ring]
  step fm
  apply stepStar_trans (chainC (2*k+1) 0 0 e 0)
  rw [show (0:ℕ)+1+(2*k+1) = 2*(k+1) from by ring, show (0:ℕ)+3*(2*k+1) = 6*k+3 from by ring]
  apply stepStar_trans (tailE0 (k+1) (6*k+3) e)
  rw [show 6*k+3+(k+1) = 7*k+4 from by ring]; finish

/-- Macro-step for `D ≡ 3 (mod 4)`: `(0,0,0,4k+3,e+1) ⊢⁺ (0,0,0,7k+6,e+1)`. -/
theorem macro3 : ∀ k e, (⟨0, 0, 0, 4*k+3, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 7*k+6, e+1⟩ := by
  intro k e
  apply stepStar_stepPlus_stepPlus (dtoc (4*k+3) 0 (e+1))
  rw [show (0:ℕ)+(4*k+3) = 2*(2*k+1)+1 from by ring]
  step fm
  apply stepStar_trans (chainC (2*k+1) 0 0 e 1)
  rw [show (0:ℕ)+1+(2*k+1) = 2*k+1+1 from by ring, show (0:ℕ)+3*(2*k+1) = 6*k+3 from by ring]
  step fm; step fm
  rw [show 2*k+1+1 = 2*(k+1) from by ring]
  apply stepStar_trans (tailO0 (k+1) (6*k+5) e)
  rw [show 6*k+5+(k+1) = 7*k+6 from by ring]; finish

/-!
## Equivalence with #155

#157 and #155 are not register relabelings, but their proven macro tables are the *same*
abstract map on `(size, counter)` and their bootstraps land on the same driver state, so a
shared driver compares them (see `BBfLean/Size23/Conjugacy.lean`).  A canonical state with
counter `0` simply drains the size register and dies, on both sides.
-/

/-- Machine #155. -/
abbrev fm155 := Sz23_694_unofficial_155.fm

/-- The start configuration of #155. -/
abbrev c155₀ := Sz23_694_unofficial_155.c₀

/-- The shared abstract driver: `(V, C)` stands for the size `V` together with the
counter `C`, which is the register that can die. -/
def dstep : ℕ × ℕ → ℕ × ℕ := fun p ↦
  if p.1 % 4 = 0 then (7*(p.1/4)+1, p.2 + 1)
  else if p.1 % 4 = 1 then (7*(p.1/4)+3, p.2 + 2)
  else if p.1 % 4 = 2 then (7*(p.1/4)+4, p.2 - 1)
  else (7*(p.1/4)+6, p.2)

/-- The driver is dead exactly when the counter has hit `0`. -/
def Dead : ℕ × ℕ → Prop := fun p ↦ p.2 = 0

/-- The driver state as a canonical state of #157. -/
def emb : ℕ × ℕ → Q := fun p ↦ ⟨0, 0, 0, p.1, p.2⟩

/-- The driver state as a canonical state of #155. -/
def emb155 : ℕ × ℕ → Sz23_694_unofficial_155.Q := fun p ↦ ⟨0, 0, p.1, 0, p.2⟩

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
  · subst h3
    have h := macro3 q C
    rw [dstep3]
    simpa only [emb] using h

theorem drive155 : ∀ p, ¬ Dead p → (emb155 p) [fm155]⊢⁺ (emb155 (dstep p)) := by
  rintro ⟨V, C⟩ hD
  obtain ⟨C, rfl⟩ : ∃ C', C = C'+1 := ⟨C-1, by simp only [Dead] at hD; omega⟩
  obtain ⟨q, h0 | h1 | h2 | h3 ⟩ : ∃ q, V = 4*q ∨ V = 4*q+1 ∨ V = 4*q+2 ∨ V = 4*q+3 := ⟨V/4, by omega⟩
  · subst h0
    have h := Sz23_694_unofficial_155.macro0 q C
    rw [dstep0]
    simpa only [emb155] using h
  · subst h1
    have h := Sz23_694_unofficial_155.macro1 q C
    rw [dstep1]
    simpa only [emb155] using h
  · subst h2
    have h := Sz23_694_unofficial_155.macro2 q C
    rw [dstep2]
    simpa only [emb155] using h
  · subst h3
    have h := Sz23_694_unofficial_155.macro3 q C
    rw [dstep3]
    simpa only [emb155] using h

theorem dead_halts : ∀ p, Dead p → halts fm (emb p) := by
  rintro ⟨V, C⟩ hD
  simp only [Dead] at hD
  subst hD
  simp only [emb]
  have h := dtoc (V) 0 0
  rw [show (0:ℕ)+(V) = (V) from by ring] at h
  exact stepStar_halts h (halted_halts (by rcases V with _ | V <;> rfl))

theorem dead_halts155 : ∀ p, Dead p → halts fm155 (emb155 p) := by
  rintro ⟨V, C⟩ hD
  simp only [Dead] at hD
  subst hD
  simp only [emb155]
  exact halted_halts (by rcases V with _ | V <;> rfl)

/-- **#157 halts iff #155 halts.** -/
theorem halts_iff_155 : halts fm c₀ ↔ halts fm155 c155₀ :=
  (Conj.halts_iff_of_stepStar bootstrap).trans
    ((Conj.halts_iff_of_driver drive drive155 dead_halts dead_halts155 (1, 2)).trans
      (Conj.halts_iff_of_stepStar Sz23_694_unofficial_155.bootstrap).symm)

end Sz23_694_unofficial_157
