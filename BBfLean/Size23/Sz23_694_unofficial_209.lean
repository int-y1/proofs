import BBfLean.FM
import Mathlib.Tactic.Ring
import BBfLean.Size23.Conjugacy
import BBfLean.Size23.Sz23_694_unofficial_207

/-!
# sz23_694_unofficial #209: [2/15, 1/12, 7/3, 1089/2, 5/11, 2/7]

Vector representation:
```
 1 -1 -1  0  0
-2 -1  0  0  0
 0 -1  0  1  0
-1  2  0  0  2
 0  0  1  0 -1
 1  0  0 -1  0
```

This Fractran program may be a Cryptid.

It is proven equivalent to #207: `halts_iff_207 : halts fm c₀ ↔ halts fm207 c207₀`.  The two
machines have the same high-level macro table, so this one halts exactly when #207 does and
carries no independent open question.  The analysis of the family — canonical form, growth
engine, and the Collatz-like positivity invariant that is the reason it is a Cryptid —
belongs to #207.

The phase and macro lemmas below are retained only because the equivalence proof needs them
on this side; the `Equivalence with #207` section further down assembles them into a shared
driver.

Author: Claude Opus 4.8, Claude Opus 5
-/

namespace Sz23_694_unofficial_209

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+1, b, c, d, e⟩
  | ⟨a+2, b+1, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+2, c, d, e+2⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a+1, b, c, d, e⟩
  | _ => none

/-- Register-transfer drain (`R5` repeated): with `a = b = 0`, every unit of `e` is
moved into `c`. -/
theorem drain5 : ∀ e c D, (⟨0, 0, c, D, e⟩ : Q) [fm]⊢* ⟨0, 0, c+e, D, 0⟩ := by
  intro e; induction e with
  | zero => intro c D; rw [show c+0 = c from by ring]; finish
  | succ e ih =>
    intro c D
    step fm
    apply stepStar_trans (ih (c+1) D)
    rw [show (c+1)+e = c+(e+1) from by ring]; finish

/-- Size-grind super-round (`R4,R1,R1` repeated): with `b = 0`, every round removes
two units of `c`, adds one to `a` and two to `e`. -/
theorem grind : ∀ p a c D e, (⟨a+1, 0, c+2*p, D, e⟩ : Q) [fm]⊢* ⟨a+1+p, 0, c, D, e+2*p⟩ := by
  intro p; induction p with
  | zero =>
    intro a c D e
    rw [show c+2*0 = c from by ring, show a+1+0 = a+1 from by ring, show e+2*0 = e from by ring]
    finish
  | succ p ih =>
    intro a c D e
    rw [show c+2*(p+1) = (c+2*p)+1+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (a+1) c D (e+2))
    rw [show a+1+1+p = a+1+(p+1) from by ring, show (e+2)+2*p = e+2*(p+1) from by ring]
    finish

/-- Carry-drain super-round (`R4,R2,R2` repeated): with `b = c = 0`, every five
units of `a` add two to `e`. -/
theorem bdrain : ∀ k A D e, (⟨A+5*k, 0, 0, D, e⟩ : Q) [fm]⊢* ⟨A, 0, 0, D, e+2*k⟩ := by
  intro k; induction k with
  | zero => intro A D e; rw [show A+5*0 = A from by ring, show e+2*0 = e from by ring]; finish
  | succ k ih =>
    intro A D e
    rw [show A+5*(k+1) = (A+5*k)+2+2+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih A D (e+2))
    rw [show (e+2)+2*k = e+2*(k+1) from by ring]; finish

/-- Macro-step for `c ≡ 2 (mod 10)` (`c = 10j+2`): `D += 3`. -/
theorem macro_s2 : ∀ j f, (⟨0, 0, 10*j+2, f+1, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 12*j+6, f+4, 0⟩ := by
  intro j f
  step fm
  rw [show (10*j+2:ℕ) = 0+2*(5*j+1) from by ring]
  apply stepStar_trans (grind (5*j+1) 0 0 f 0)
  rw [show 0+1+(5*j+1) = 2+5*j from by ring, show 0+2*(5*j+1) = 10*j+2 from by ring]
  apply stepStar_trans (bdrain j 2 f (10*j+2))
  rw [show (10*j+2)+2*j = 12*j+2 from by ring]
  step fm; step fm; step fm; step fm; step fm; step fm
  apply stepStar_trans (drain5 (12*j+6) 0 (f+4))
  rw [show 0+(12*j+6) = 12*j+6 from by ring]; finish

/-- Macro-step for `c ≡ 4 (mod 10)` (`c = 10j+4`): `D += 0`. -/
theorem macro_s4 : ∀ j f, (⟨0, 0, 10*j+4, f+1, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 12*j+6, f+1, 0⟩ := by
  intro j f
  step fm
  rw [show (10*j+4:ℕ) = 0+2*(5*j+2) from by ring]
  apply stepStar_trans (grind (5*j+2) 0 0 f 0)
  rw [show 0+1+(5*j+2) = 3+5*j from by ring, show 0+2*(5*j+2) = 10*j+4 from by ring]
  apply stepStar_trans (bdrain j 3 f (10*j+4))
  rw [show (10*j+4)+2*j = 12*j+4 from by ring]
  step fm; step fm; step fm
  apply stepStar_trans (drain5 (12*j+6) 0 (f+1))
  rw [show 0+(12*j+6) = 12*j+6 from by ring]; finish

/-- Macro-step for `c ≡ 6 (mod 10)` (`c = 10j+6`): `D += 2`. -/
theorem macro_s6 : ∀ j f, (⟨0, 0, 10*j+6, f+1, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 12*j+10, f+3, 0⟩ := by
  intro j f
  step fm
  rw [show (10*j+6:ℕ) = 0+2*(5*j+3) from by ring]
  apply stepStar_trans (grind (5*j+3) 0 0 f 0)
  rw [show 0+1+(5*j+3) = 4+5*j from by ring, show 0+2*(5*j+3) = 10*j+6 from by ring]
  apply stepStar_trans (bdrain j 4 f (10*j+6))
  rw [show (10*j+6)+2*j = 12*j+6 from by ring]
  step fm; step fm; step fm; step fm; step fm; step fm
  apply stepStar_trans (drain5 (12*j+10) 0 (f+3))
  rw [show 0+(12*j+10) = 12*j+10 from by ring]; finish

/-- Macro-step for `c ≡ 8 (mod 10)` (`c = 10j+8`): `D -= 1` (the sole decreasing
branch — the only route to halting). -/
theorem macro_s8 : ∀ j f, (⟨0, 0, 10*j+8, f+1, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 12*j+10, f, 0⟩ := by
  intro j f
  step fm
  rw [show (10*j+8:ℕ) = 0+2*(5*j+4) from by ring]
  apply stepStar_trans (grind (5*j+4) 0 0 f 0)
  rw [show 0+1+(5*j+4) = 0+5*(j+1) from by ring, show 0+2*(5*j+4) = 10*j+8 from by ring]
  apply stepStar_trans (bdrain (j+1) 0 f (10*j+8))
  rw [show (10*j+8)+2*(j+1) = 12*j+10 from by ring]
  apply stepStar_trans (drain5 (12*j+10) 0 f)
  rw [show 0+(12*j+10) = 12*j+10 from by ring]; finish

/-- Macro-step for `c ≡ 0 (mod 10)` (`c = 10j+10`): `D += 1`. -/
theorem macro_s0 : ∀ j f, (⟨0, 0, 10*j+10, f+1, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 12*j+14, f+2, 0⟩ := by
  intro j f
  step fm
  rw [show (10*j+10:ℕ) = 0+2*(5*j+5) from by ring]
  apply stepStar_trans (grind (5*j+5) 0 0 f 0)
  rw [show 0+1+(5*j+5) = 1+5*(j+1) from by ring, show 0+2*(5*j+5) = 10*j+10 from by ring]
  apply stepStar_trans (bdrain (j+1) 1 f (10*j+10))
  rw [show (10*j+10)+2*(j+1) = 12*j+12 from by ring]
  step fm; step fm; step fm
  apply stepStar_trans (drain5 (12*j+14) 0 (f+2))
  rw [show 0+(12*j+14) = 12*j+14 from by ring]; finish

/-- Opening: `c₀` reaches the first canonical state `(0,0,2,2,0)`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 2, 2, 0⟩ : Q) := by
  execute fm 5

/-!
## Equivalence with #207

#209 and #207 are not register relabelings, but their proven macro tables are the *same*
abstract map on `(size, counter)` and their bootstraps land on the same driver state, so a
shared driver compares them (see `BBfLean/Size23/Conjugacy.lean`).  The counter is the
register that can die, and a canonical state with counter `0` is immediately dead in both
machines.  The size stays even, which is why the driver carries `V` with size `2V + 2`.
-/

/-- Machine #207. -/
abbrev fm207 := Sz23_694_unofficial_207.fm

/-- The start configuration of #207. -/
abbrev c207₀ := Sz23_694_unofficial_207.c₀

/-- The shared abstract driver: `(V, C)` stands for the size `2·V + 2` together with the
counter `C`.  Writing the size this way is what keeps every macro-step applicable, and the
driver is closed because every macro output has the same shape. -/
def dstep : ℕ × ℕ → ℕ × ℕ := fun p ↦
  if p.1 % 5 = 0 then (6*(p.1/5)+2, p.2 + 3)
  else if p.1 % 5 = 1 then (6*(p.1/5)+2, p.2)
  else if p.1 % 5 = 2 then (6*(p.1/5)+4, p.2 + 2)
  else if p.1 % 5 = 3 then (6*(p.1/5)+4, p.2 - 1)
  else (6*(p.1/5)+6, p.2 + 1)

/-- The driver is dead exactly when the counter has hit `0`. -/
def Dead : ℕ × ℕ → Prop := fun p ↦ p.2 = 0

/-- The driver state as a canonical state of #209. -/
def emb : ℕ × ℕ → Q := fun p ↦ ⟨0, 0, 2*p.1 + 2, p.2, 0⟩

/-- The driver state as a canonical state of #207. -/
def emb207 : ℕ × ℕ → Sz23_694_unofficial_207.Q := fun p ↦ ⟨0, 0, 2*p.1 + 2, 0, p.2⟩

theorem dstep0 (q C : ℕ) : dstep (5*q, C+1) = (6*q+2, C+4) := by
  simp only [dstep]; rw [ite_eq_left (by omega)]
  congr 1
  omega

theorem dstep1 (q C : ℕ) : dstep (5*q+1, C+1) = (6*q+2, C+1) := by
  simp only [dstep]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  congr 1
  omega

theorem dstep2 (q C : ℕ) : dstep (5*q+2, C+1) = (6*q+4, C+3) := by
  simp only [dstep]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  congr 1
  omega

theorem dstep3 (q C : ℕ) : dstep (5*q+3, C+1) = (6*q+4, C) := by
  simp only [dstep]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  congr 1
  omega

theorem dstep4 (q C : ℕ) : dstep (5*q+4, C+1) = (6*q+6, C+2) := by
  simp only [dstep]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  congr 1
  omega

theorem drive : ∀ p, ¬ Dead p → (emb p) [fm]⊢⁺ (emb (dstep p)) := by
  rintro ⟨V, C⟩ hD
  obtain ⟨C, rfl⟩ : ∃ C', C = C'+1 := ⟨C-1, by simp only [Dead] at hD; omega⟩
  obtain ⟨q, h0 | h1 | h2 | h3 | h4 ⟩ : ∃ q, V = 5*q ∨ V = 5*q+1 ∨ V = 5*q+2 ∨ V = 5*q+3 ∨ V = 5*q+4 := ⟨V/5, by omega⟩
  · subst h0
    have h := macro_s2 q C
    rw [show 10*q+2 = 2*(5*q)+2 from by ring, show 12*q+6 = 2*(6*q+2)+2 from by ring] at h
    rw [dstep0]
    simpa only [emb] using h
  · subst h1
    have h := macro_s4 q C
    rw [show 10*q+4 = 2*(5*q+1)+2 from by ring, show 12*q+6 = 2*(6*q+2)+2 from by ring] at h
    rw [dstep1]
    simpa only [emb] using h
  · subst h2
    have h := macro_s6 q C
    rw [show 10*q+6 = 2*(5*q+2)+2 from by ring, show 12*q+10 = 2*(6*q+4)+2 from by ring] at h
    rw [dstep2]
    simpa only [emb] using h
  · subst h3
    have h := macro_s8 q C
    rw [show 10*q+8 = 2*(5*q+3)+2 from by ring, show 12*q+10 = 2*(6*q+4)+2 from by ring] at h
    rw [dstep3]
    simpa only [emb] using h
  · subst h4
    have h := macro_s0 q C
    rw [show 10*q+10 = 2*(5*q+4)+2 from by ring, show 12*q+14 = 2*(6*q+6)+2 from by ring] at h
    rw [dstep4]
    simpa only [emb] using h

theorem drive207 : ∀ p, ¬ Dead p → (emb207 p) [fm207]⊢⁺ (emb207 (dstep p)) := by
  rintro ⟨V, C⟩ hD
  obtain ⟨C, rfl⟩ : ∃ C', C = C'+1 := ⟨C-1, by simp only [Dead] at hD; omega⟩
  obtain ⟨q, h0 | h1 | h2 | h3 | h4 ⟩ : ∃ q, V = 5*q ∨ V = 5*q+1 ∨ V = 5*q+2 ∨ V = 5*q+3 ∨ V = 5*q+4 := ⟨V/5, by omega⟩
  · subst h0
    have h := Sz23_694_unofficial_207.macro_s2 q C
    rw [show 10*q+2 = 2*(5*q)+2 from by ring, show 12*q+6 = 2*(6*q+2)+2 from by ring] at h
    rw [dstep0]
    simpa only [emb207] using h
  · subst h1
    have h := Sz23_694_unofficial_207.macro_s4 q C
    rw [show 10*q+4 = 2*(5*q+1)+2 from by ring, show 12*q+6 = 2*(6*q+2)+2 from by ring] at h
    rw [dstep1]
    simpa only [emb207] using h
  · subst h2
    have h := Sz23_694_unofficial_207.macro_s6 q C
    rw [show 10*q+6 = 2*(5*q+2)+2 from by ring, show 12*q+10 = 2*(6*q+4)+2 from by ring] at h
    rw [dstep2]
    simpa only [emb207] using h
  · subst h3
    have h := Sz23_694_unofficial_207.macro_s8 q C
    rw [show 10*q+8 = 2*(5*q+3)+2 from by ring, show 12*q+10 = 2*(6*q+4)+2 from by ring] at h
    rw [dstep3]
    simpa only [emb207] using h
  · subst h4
    have h := Sz23_694_unofficial_207.macro_s0 q C
    rw [show 10*q+10 = 2*(5*q+4)+2 from by ring, show 12*q+14 = 2*(6*q+6)+2 from by ring] at h
    rw [dstep4]
    simpa only [emb207] using h

theorem dead_halts : ∀ p, Dead p → halts fm (emb p) := by
  rintro ⟨V, C⟩ hD
  simp only [Dead] at hD
  subst hD
  simp only [emb]
  exact halted_halts (by rcases V with _ | V <;> rfl)

theorem dead_halts207 : ∀ p, Dead p → halts fm207 (emb207 p) := by
  rintro ⟨V, C⟩ hD
  simp only [Dead] at hD
  subst hD
  simp only [emb207]
  exact halted_halts (by rcases V with _ | V <;> rfl)

/-- **#209 halts iff #207 halts.** -/
theorem halts_iff_207 : halts fm c₀ ↔ halts fm207 c207₀ :=
  (Conj.halts_iff_of_stepStar bootstrap).trans
    ((Conj.halts_iff_of_driver drive drive207 dead_halts dead_halts207 (0, 2)).trans
      (Conj.halts_iff_of_stepStar Sz23_694_unofficial_207.bootstrap).symm)

end Sz23_694_unofficial_209
