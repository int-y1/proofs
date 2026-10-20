import BBfLean.FM
import Mathlib.Tactic.Ring
import BBfLean.Size23.Conjugacy
import BBfLean.Size23.Sz23_694_unofficial_208

/-!
# sz23_694_unofficial #210: [2/15, 1/12, 7/3, 99/2, 25/11, 2/7]

Vector representation:
```
 1 -1 -1  0  0
-2 -1  0  0  0
 0 -1  0  1  0
-1  2  0  0  1
 0  0  2  0 -1
 1  0  0 -1  0
```

This Fractran program may be a Cryptid.

It is proven equivalent to #208: `halts_iff_208 : halts fm c₀ ↔ halts fm208 c208₀`.  The two
machines have the same high-level macro table, so this one halts exactly when #208 does and
carries no independent open question.  The analysis of the family — canonical form, growth
engine, and the Collatz-like positivity invariant that is the reason it is a Cryptid —
belongs to #208.

The phase and macro lemmas below are retained only because the equivalence proof needs them
on this side; the `Equivalence with #208` section further down assembles them into a shared
driver.

Author: Claude Opus 4.8, Claude Opus 5
-/

namespace Sz23_694_unofficial_210

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+1, b, c, d, e⟩
  | ⟨a+2, b+1, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+2, c, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+2, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a+1, b, c, d, e⟩
  | _ => none

/-- Register-transfer (`R5` repeated): with `a = b = 0`, every unit of `e` is moved
into `c`, adding two units of `c` per unit of `e`. -/
theorem growc : ∀ e c d, (⟨0, 0, c, d, e⟩ : Q) [fm]⊢* ⟨0, 0, c+2*e, d, 0⟩ := by
  intro e; induction e with
  | zero => intro c d; rw [show c+2*0 = c from by ring]; finish
  | succ e ih =>
    intro c d
    step fm
    apply stepStar_trans (ih (c+2) d)
    rw [show (c+2)+2*e = c+2*(e+1) from by ring]; finish

/-- Size-build super-round (`R4,R1,R1` repeated): with `b = 0`, every round removes
two units of `c`, adds one to `a` and one to `e`. -/
theorem build : ∀ p a c d E, (⟨a+1, 0, c+2*p, d, E⟩ : Q) [fm]⊢* ⟨a+1+p, 0, c, d, E+p⟩ := by
  intro p; induction p with
  | zero =>
    intro a c d E
    rw [show c+2*0 = c from by ring, show a+1+0 = a+1 from by ring, show E+0 = E from by ring]
    finish
  | succ p ih =>
    intro a c d E
    rw [show c+2*(p+1) = (c+2*p)+1+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (a+1) c d (E+1))
    rw [show a+1+1+p = a+1+(p+1) from by ring, show (E+1)+p = E+(p+1) from by ring]
    finish

/-- Carry-drain super-round (`R4,R2,R2` repeated): with `b = c = 0`, every five
units of `a` add one to `e`. -/
theorem sdrain : ∀ k a d E, (⟨a+5*k, 0, 0, d, E⟩ : Q) [fm]⊢* ⟨a, 0, 0, d, E+k⟩ := by
  intro k; induction k with
  | zero => intro a d E; rw [show a+5*0 = a from by ring, show E+0 = E from by ring]; finish
  | succ k ih =>
    intro a d E
    rw [show a+5*(k+1) = (a+5*k)+4+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih a d (E+1))
    rw [show (E+1)+k = E+(k+1) from by ring]; finish

/-- Macro-step for `e ≡ 0 (mod 5)` (`e = 5m`): `d += 1`. -/
theorem macro_e0 : ∀ m f, (⟨0, 0, 0, f+1, 5*m⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, f+2, 6*m+1⟩ := by
  intro m f
  apply stepStar_stepPlus_stepPlus (growc (5*m) 0 (f+1))
  step fm
  apply stepStar_trans (build (5*m) 0 0 f 0)
  rw [show (0:ℕ)+1+5*m = 1+5*m from by ring, show (0:ℕ)+5*m = 5*m from by ring]
  apply stepStar_trans (sdrain m 1 f (5*m))
  rw [show 5*m+m = 6*m from by ring]
  step fm; step fm; step fm
  finish

/-- Macro-step for `e ≡ 1 (mod 5)` (`e = 5m+1`): `d += 3`. -/
theorem macro_e1 : ∀ m f, (⟨0, 0, 0, f+1, 5*m+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, f+4, 6*m+3⟩ := by
  intro m f
  apply stepStar_stepPlus_stepPlus (growc (5*m+1) 0 (f+1))
  step fm
  apply stepStar_trans (build (5*m+1) 0 0 f 0)
  rw [show (0:ℕ)+1+(5*m+1) = 2+5*m from by ring, show (0:ℕ)+(5*m+1) = 5*m+1 from by ring]
  apply stepStar_trans (sdrain m 2 f (5*m+1))
  rw [show (5*m+1)+m = 6*m+1 from by ring]
  step fm; step fm; step fm; step fm; step fm; step fm
  finish

/-- Macro-step for `e ≡ 2 (mod 5)` (`e = 5m+2`): `d += 0`. -/
theorem macro_e2 : ∀ m f, (⟨0, 0, 0, f+1, 5*m+2⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, f+1, 6*m+3⟩ := by
  intro m f
  apply stepStar_stepPlus_stepPlus (growc (5*m+2) 0 (f+1))
  step fm
  apply stepStar_trans (build (5*m+2) 0 0 f 0)
  rw [show (0:ℕ)+1+(5*m+2) = 3+5*m from by ring, show (0:ℕ)+(5*m+2) = 5*m+2 from by ring]
  apply stepStar_trans (sdrain m 3 f (5*m+2))
  rw [show (5*m+2)+m = 6*m+2 from by ring]
  step fm; step fm; step fm
  finish

/-- Macro-step for `e ≡ 3 (mod 5)` (`e = 5m+3`): `d += 2`. -/
theorem macro_e3 : ∀ m f, (⟨0, 0, 0, f+1, 5*m+3⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, f+3, 6*m+5⟩ := by
  intro m f
  apply stepStar_stepPlus_stepPlus (growc (5*m+3) 0 (f+1))
  step fm
  apply stepStar_trans (build (5*m+3) 0 0 f 0)
  rw [show (0:ℕ)+1+(5*m+3) = 4+5*m from by ring, show (0:ℕ)+(5*m+3) = 5*m+3 from by ring]
  apply stepStar_trans (sdrain m 4 f (5*m+3))
  rw [show (5*m+3)+m = 6*m+3 from by ring]
  step fm; step fm; step fm; step fm; step fm; step fm
  finish

/-- Macro-step for `e ≡ 4 (mod 5)` (`e = 5m+4`): `d -= 1`. -/
theorem macro_e4 : ∀ m f, (⟨0, 0, 0, f+1, 5*m+4⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, f, 6*m+5⟩ := by
  intro m f
  apply stepStar_stepPlus_stepPlus (growc (5*m+4) 0 (f+1))
  step fm
  apply stepStar_trans (build (5*m+4) 0 0 f 0)
  rw [show (0:ℕ)+1+(5*m+4) = 0+5*(m+1) from by ring, show (0:ℕ)+(5*m+4) = 5*m+4 from by ring]
  apply stepStar_trans (sdrain (m+1) 0 f (5*m+4))
  rw [show (5*m+4)+(m+1) = 6*m+5 from by ring]; finish

/-- Opening: `c₀` reaches the first canonical state `(0,0,0,2,1)`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 0, 2, 1⟩ : Q) := by
  execute fm 3

/-!
## Equivalence with #208

#210 and #208 are not register relabelings, but their proven macro tables are the *same*
abstract map on `(size, counter)` and their bootstraps land on the same driver state, so a
shared driver compares them (see `BBfLean/Size23/Conjugacy.lean`).  A canonical state with
counter `0` simply drains the size register and dies, on both sides.
-/

/-- Machine #208. -/
abbrev fm208 := Sz23_694_unofficial_208.fm

/-- The start configuration of #208. -/
abbrev c208₀ := Sz23_694_unofficial_208.c₀

/-- The shared abstract driver: `(V, C)` stands for the size `V` together with the
counter `C`, which is the register that can die. -/
def dstep : ℕ × ℕ → ℕ × ℕ := fun p ↦
  if p.1 % 5 = 0 then (6*(p.1/5)+1, p.2 + 1)
  else if p.1 % 5 = 1 then (6*(p.1/5)+3, p.2 + 3)
  else if p.1 % 5 = 2 then (6*(p.1/5)+3, p.2)
  else if p.1 % 5 = 3 then (6*(p.1/5)+5, p.2 + 2)
  else (6*(p.1/5)+5, p.2 - 1)

/-- The driver is dead exactly when the counter has hit `0`. -/
def Dead : ℕ × ℕ → Prop := fun p ↦ p.2 = 0

/-- The driver state as a canonical state of #210. -/
def emb : ℕ × ℕ → Q := fun p ↦ ⟨0, 0, 0, p.2, p.1⟩

/-- The driver state as a canonical state of #208. -/
def emb208 : ℕ × ℕ → Sz23_694_unofficial_208.Q := fun p ↦ ⟨0, 0, 0, p.1, p.2⟩

theorem dstep0 (q C : ℕ) : dstep (5*q, C+1) = (6*q+1, C+2) := by
  simp only [dstep]; rw [ite_eq_left (by omega)]
  congr 1
  omega

theorem dstep1 (q C : ℕ) : dstep (5*q+1, C+1) = (6*q+3, C+4) := by
  simp only [dstep]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  congr 1
  omega

theorem dstep2 (q C : ℕ) : dstep (5*q+2, C+1) = (6*q+3, C+1) := by
  simp only [dstep]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  congr 1
  omega

theorem dstep3 (q C : ℕ) : dstep (5*q+3, C+1) = (6*q+5, C+3) := by
  simp only [dstep]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  congr 1
  omega

theorem dstep4 (q C : ℕ) : dstep (5*q+4, C+1) = (6*q+5, C) := by
  simp only [dstep]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  congr 1
  omega

theorem drive : ∀ p, ¬ Dead p → (emb p) [fm]⊢⁺ (emb (dstep p)) := by
  rintro ⟨V, C⟩ hD
  obtain ⟨C, rfl⟩ : ∃ C', C = C'+1 := ⟨C-1, by simp only [Dead] at hD; omega⟩
  obtain ⟨q, h0 | h1 | h2 | h3 | h4 ⟩ : ∃ q, V = 5*q ∨ V = 5*q+1 ∨ V = 5*q+2 ∨ V = 5*q+3 ∨ V = 5*q+4 := ⟨V/5, by omega⟩
  · subst h0
    have h := macro_e0 q C
    rw [dstep0]
    simpa only [emb] using h
  · subst h1
    have h := macro_e1 q C
    rw [dstep1]
    simpa only [emb] using h
  · subst h2
    have h := macro_e2 q C
    rw [dstep2]
    simpa only [emb] using h
  · subst h3
    have h := macro_e3 q C
    rw [dstep3]
    simpa only [emb] using h
  · subst h4
    have h := macro_e4 q C
    rw [dstep4]
    simpa only [emb] using h

theorem drive208 : ∀ p, ¬ Dead p → (emb208 p) [fm208]⊢⁺ (emb208 (dstep p)) := by
  rintro ⟨V, C⟩ hD
  obtain ⟨C, rfl⟩ : ∃ C', C = C'+1 := ⟨C-1, by simp only [Dead] at hD; omega⟩
  obtain ⟨q, h0 | h1 | h2 | h3 | h4 ⟩ : ∃ q, V = 5*q ∨ V = 5*q+1 ∨ V = 5*q+2 ∨ V = 5*q+3 ∨ V = 5*q+4 := ⟨V/5, by omega⟩
  · subst h0
    have h := Sz23_694_unofficial_208.macro_d0 q C
    rw [dstep0]
    simpa only [emb208] using h
  · subst h1
    have h := Sz23_694_unofficial_208.macro_d1 q C
    rw [dstep1]
    simpa only [emb208] using h
  · subst h2
    have h := Sz23_694_unofficial_208.macro_d2 q C
    rw [dstep2]
    simpa only [emb208] using h
  · subst h3
    have h := Sz23_694_unofficial_208.macro_d3 q C
    rw [dstep3]
    simpa only [emb208] using h
  · subst h4
    have h := Sz23_694_unofficial_208.macro_d4 q C
    rw [dstep4]
    simpa only [emb208] using h

theorem dead_halts : ∀ p, Dead p → halts fm (emb p) := by
  rintro ⟨V, C⟩ hD
  simp only [Dead] at hD
  subst hD
  simp only [emb]
  have h := growc (V) 0 0
  rw [show (0:ℕ)+2*(V) = 2*(V) from by ring] at h
  exact stepStar_halts h (halted_halts (by rcases V with _ | V <;> rfl))

theorem dead_halts208 : ∀ p, Dead p → halts fm208 (emb208 p) := by
  rintro ⟨V, C⟩ hD
  simp only [Dead] at hD
  subst hD
  simp only [emb208]
  have h := Sz23_694_unofficial_208.growc (V) 0 0
  rw [show (0:ℕ)+2*(V) = 2*(V) from by ring] at h
  exact stepStar_halts h (halted_halts (by rcases V with _ | V <;> rfl))

/-- **#210 halts iff #208 halts.** -/
theorem halts_iff_208 : halts fm c₀ ↔ halts fm208 c208₀ :=
  (Conj.halts_iff_of_stepStar bootstrap).trans
    ((Conj.halts_iff_of_driver drive drive208 dead_halts dead_halts208 (1, 2)).trans
      (Conj.halts_iff_of_stepStar Sz23_694_unofficial_208.bootstrap).symm)

end Sz23_694_unofficial_210
