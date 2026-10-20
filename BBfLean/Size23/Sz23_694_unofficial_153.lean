import BBfLean.FM
import Mathlib.Tactic.Ring
import BBfLean.Size23.Conjugacy
import BBfLean.Size23.Sz23_694_unofficial_151

/-!
# sz23_694_unofficial #153: [14/15, 1/12, 63/2, 11/3, 5/7, 2/11]

Vector representation:
```
 1 -1 -1  1  0
-2 -1  0  0  0
-1  2  0  1  0
 0 -1  0  0  1
 0  0  1 -1  0
 1  0  0  0 -1
```

This Fractran program may be a Cryptid.

It is proven equivalent to #151: `halts_iff_151 : halts fm c₀ ↔ halts fm151 c151₀`.  The two
machines have the same high-level macro table, so this one halts exactly when #151 does and
carries no independent open question.  The analysis of the family — canonical form, growth
engine, and the Collatz-like positivity invariant that is the reason it is a Cryptid —
belongs to #151.

The phase and macro lemmas below are retained only because the equivalence proof needs them
on this side; the `Equivalence with #151` section further down assembles them into a shared
driver.

Author: Claude Opus 4.8, Claude Opus 5
-/

namespace Sz23_694_unofficial_153

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+1, b, c, d+1, e⟩
  | ⟨a+2, b+1, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+2, c, d+1, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a+1, b, c, d, e⟩
  | _ => none

/-- Register-transfer drain (`R5` repeated): with `a = b = 0`, every unit of `d` is
moved into `c`. -/
theorem drain5 : ∀ D c e, (⟨0, 0, c, D, e⟩ : Q) [fm]⊢* ⟨0, 0, c+D, 0, e⟩ := by
  intro D; induction D with
  | zero => intro c e; rw [show c+0 = c from by ring]; finish
  | succ D ih =>
    intro c e
    step fm
    apply stepStar_trans (ih (c+1) e)
    rw [show (c+1)+D = c+(D+1) from by ring]; finish

/-- Super-round (`R3,R1,R1` repeated): with `b = 0`, every two units of `c` add one
to `a` and three to `d`; the leftover `r` of `c` is preserved. -/
theorem super : ∀ k a r d e, (⟨a+1, 0, 2*k+r, d, e⟩ : Q) [fm]⊢* ⟨a+1+k, 0, r, d+3*k, e⟩ := by
  intro k; induction k with
  | zero =>
    intro a r d e
    rw [show 2*0+r = r from by ring, show a+1+0 = a+1 from by ring, show d+3*0 = d from by ring]
    finish
  | succ k ih =>
    intro a r d e
    rw [show 2*(k+1)+r = (2*k+r)+1+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (a+1) r (d+3) e)
    rw [show a+1+1+k = a+1+(k+1) from by ring, show (d+3)+3*k = d+3*(k+1) from by ring]; finish

/-- Carry-drain super-round with `b = 0` (`R3,R2,R2` repeated): every five units of
`a` add one to `d`. -/
theorem blockB0 : ∀ g a d e, (⟨5*g+a, 0, 0, d, e⟩ : Q) [fm]⊢* ⟨a, 0, 0, d+g, e⟩ := by
  intro g; induction g with
  | zero => intro a d e; rw [show 5*0+a = a from by ring, show d+0 = d from by ring]; finish
  | succ g ih =>
    intro a d e
    rw [show 5*(g+1)+a = ((5*g+a)+2+2)+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih a (d+1) e)
    rw [show (d+1)+g = d+(g+1) from by ring]; finish

/-- Carry-drain super-round with `b = 1` (`R2,R3,R2` repeated): every five units of
`a` add one to `d`, preserving the single unit of `b`. -/
theorem blockB1 : ∀ g a d e, (⟨5*g+a, 1, 0, d, e⟩ : Q) [fm]⊢* ⟨a, 1, 0, d+g, e⟩ := by
  intro g; induction g with
  | zero => intro a d e; rw [show 5*0+a = a from by ring, show d+0 = d from by ring]; finish
  | succ g ih =>
    intro a d e
    rw [show 5*(g+1)+a = ((5*g+a)+2+1)+2 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih a (d+1) e)
    rw [show (d+1)+g = d+(g+1) from by ring]; finish

/-- Register-transfer drain (`R4` repeated): with `a = c = 0`, every unit of `b` is
moved into `e`. -/
theorem drain4 : ∀ b d e, (⟨0, b, 0, d, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, d, e+b⟩ := by
  intro b; induction b with
  | zero => intro d e; rw [show e+0 = e from by ring]; finish
  | succ b ih =>
    intro d e
    step fm
    apply stepStar_trans (ih d (e+1))
    rw [show (e+1)+b = e+(b+1) from by ring]; finish

/-- `D ≡ 0 (mod 10)`: `(0,0,0,10j,f+1) ⊢⁺ (0,0,0,16j+1,f+2)`. -/
theorem macro0 : ∀ j f, (⟨0, 0, 0, 10*j, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 16*j+1, f+2⟩ := by
  intro j f
  apply stepStar_stepPlus_stepPlus (drain5 (10*j) 0 (f+1))
  simp only [Nat.zero_add]
  step fm
  rw [show 10*j = 2*(5*j) from by ring]
  apply stepStar_trans (super (5*j) 0 0 0 f)
  simp only [Nat.zero_add]
  rw [show 1+5*j = 5*j+1 from by ring]
  apply stepStar_trans (blockB0 j 1 (3*(5*j)) f)
  step fm
  apply stepStar_trans (drain4 2 (3*(5*j)+j+1) f)
  rw [show 3*(5*j)+j+1 = 16*j+1 from by ring]; finish

/-- `D ≡ 1 (mod 10)`: `(0,0,0,10j+1,f+1) ⊢⁺ (0,0,0,16j+3,f+3)`. -/
theorem macro1 : ∀ j f, (⟨0, 0, 0, 10*j+1, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 16*j+3, f+3⟩ := by
  intro j f
  apply stepStar_stepPlus_stepPlus (drain5 (10*j+1) 0 (f+1))
  simp only [Nat.zero_add]
  step fm
  rw [show 10*j+1 = 2*(5*j)+1 from by ring]
  apply stepStar_trans (super (5*j) 0 1 0 f)
  simp only [Nat.zero_add]
  rw [show 1+5*j = 5*j+1 from by ring]
  step fm; step fm
  apply stepStar_trans (blockB1 j 1 (3*(5*j)+2) f)
  step fm
  apply stepStar_trans (drain4 3 (3*(5*j)+2+j+1) f)
  rw [show 3*(5*j)+2+j+1 = 16*j+3 from by ring]; finish

/-- `D ≡ 2 (mod 10)`: `(0,0,0,10j+2,f+1) ⊢⁺ (0,0,0,16j+5,f+4)`. -/
theorem macro2 : ∀ j f, (⟨0, 0, 0, 10*j+2, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 16*j+5, f+4⟩ := by
  intro j f
  apply stepStar_stepPlus_stepPlus (drain5 (10*j+2) 0 (f+1))
  simp only [Nat.zero_add]
  step fm
  rw [show 10*j+2 = 2*(5*j+1) from by ring]
  apply stepStar_trans (super (5*j+1) 0 0 0 f)
  simp only [Nat.zero_add]
  rw [show 1+(5*j+1) = 5*j+2 from by ring]
  apply stepStar_trans (blockB0 j 2 (3*(5*j+1)) f)
  step fm; step fm
  apply stepStar_trans (drain4 4 (3*(5*j+1)+j+2) f)
  rw [show 3*(5*j+1)+j+2 = 16*j+5 from by ring]; finish

/-- `D ≡ 3 (mod 10)`: `(0,0,0,10j+3,f+1) ⊢⁺ (0,0,0,16j+5,f)`. -/
theorem macro3 : ∀ j f, (⟨0, 0, 0, 10*j+3, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 16*j+5, f⟩ := by
  intro j f
  apply stepStar_stepPlus_stepPlus (drain5 (10*j+3) 0 (f+1))
  simp only [Nat.zero_add]
  step fm
  rw [show 10*j+3 = 2*(5*j+1)+1 from by ring]
  apply stepStar_trans (super (5*j+1) 0 1 0 f)
  simp only [Nat.zero_add]
  rw [show 1+(5*j+1) = 5*j+2 from by ring]
  step fm; step fm
  apply stepStar_trans (blockB1 j 2 (3*(5*j+1)+2) f)
  step fm
  rw [show 3*(5*j+1)+2+j = 16*j+5 from by ring]; finish

/-- `D ≡ 4 (mod 10)`: `(0,0,0,10j+4,f+1) ⊢⁺ (0,0,0,16j+7,f+1)`. -/
theorem macro4 : ∀ j f, (⟨0, 0, 0, 10*j+4, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 16*j+7, f+1⟩ := by
  intro j f
  apply stepStar_stepPlus_stepPlus (drain5 (10*j+4) 0 (f+1))
  simp only [Nat.zero_add]
  step fm
  rw [show 10*j+4 = 2*(5*j+2) from by ring]
  apply stepStar_trans (super (5*j+2) 0 0 0 f)
  simp only [Nat.zero_add]
  rw [show 1+(5*j+2) = 5*j+3 from by ring]
  apply stepStar_trans (blockB0 j 3 (3*(5*j+2)) f)
  step fm; step fm
  apply stepStar_trans (drain4 1 (3*(5*j+2)+j+1) f)
  rw [show 3*(5*j+2)+j+1 = 16*j+7 from by ring]; finish

/-- `D ≡ 5 (mod 10)`: `(0,0,0,10j+5,f+1) ⊢⁺ (0,0,0,16j+9,f+2)`. -/
theorem macro5 : ∀ j f, (⟨0, 0, 0, 10*j+5, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 16*j+9, f+2⟩ := by
  intro j f
  apply stepStar_stepPlus_stepPlus (drain5 (10*j+5) 0 (f+1))
  simp only [Nat.zero_add]
  step fm
  rw [show 10*j+5 = 2*(5*j+2)+1 from by ring]
  apply stepStar_trans (super (5*j+2) 0 1 0 f)
  simp only [Nat.zero_add]
  rw [show 1+(5*j+2) = 5*j+3 from by ring]
  step fm; step fm
  apply stepStar_trans (blockB1 j 3 (3*(5*j+2)+2) f)
  step fm; step fm
  apply stepStar_trans (drain4 2 (3*(5*j+2)+2+j+1) f)
  rw [show 3*(5*j+2)+2+j+1 = 16*j+9 from by ring]; finish

/-- `D ≡ 6 (mod 10)`: `(0,0,0,10j+6,f+1) ⊢⁺ (0,0,0,16j+11,f+3)`. -/
theorem macro6 : ∀ j f, (⟨0, 0, 0, 10*j+6, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 16*j+11, f+3⟩ := by
  intro j f
  apply stepStar_stepPlus_stepPlus (drain5 (10*j+6) 0 (f+1))
  simp only [Nat.zero_add]
  step fm
  rw [show 10*j+6 = 2*(5*j+3) from by ring]
  apply stepStar_trans (super (5*j+3) 0 0 0 f)
  simp only [Nat.zero_add]
  rw [show 1+(5*j+3) = 5*j+4 from by ring]
  apply stepStar_trans (blockB0 j 4 (3*(5*j+3)) f)
  step fm; step fm; step fm
  apply stepStar_trans (drain4 3 (3*(5*j+3)+j+2) f)
  rw [show 3*(5*j+3)+j+2 = 16*j+11 from by ring]; finish

/-- `D ≡ 7 (mod 10)`: `(0,0,0,10j+7,f+1) ⊢⁺ (0,0,0,16j+13,f+4)`. -/
theorem macro7 : ∀ j f, (⟨0, 0, 0, 10*j+7, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 16*j+13, f+4⟩ := by
  intro j f
  apply stepStar_stepPlus_stepPlus (drain5 (10*j+7) 0 (f+1))
  simp only [Nat.zero_add]
  step fm
  rw [show 10*j+7 = 2*(5*j+3)+1 from by ring]
  apply stepStar_trans (super (5*j+3) 0 1 0 f)
  simp only [Nat.zero_add]
  rw [show 1+(5*j+3) = 5*j+4 from by ring]
  step fm; step fm
  apply stepStar_trans (blockB1 j 4 (3*(5*j+3)+2) f)
  step fm; step fm; step fm
  apply stepStar_trans (drain4 4 (3*(5*j+3)+2+j+2) f)
  rw [show 3*(5*j+3)+2+j+2 = 16*j+13 from by ring]; finish

/-- `D ≡ 8 (mod 10)`: `(0,0,0,10j+8,f+1) ⊢⁺ (0,0,0,16j+13,f)`. -/
theorem macro8 : ∀ j f, (⟨0, 0, 0, 10*j+8, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 16*j+13, f⟩ := by
  intro j f
  apply stepStar_stepPlus_stepPlus (drain5 (10*j+8) 0 (f+1))
  simp only [Nat.zero_add]
  step fm
  rw [show 10*j+8 = 2*(5*j+4) from by ring]
  apply stepStar_trans (super (5*j+4) 0 0 0 f)
  simp only [Nat.zero_add]
  rw [show 1+(5*j+4) = 5*(j+1) from by ring]
  apply stepStar_trans (blockB0 (j+1) 0 (3*(5*j+4)) f)
  rw [show 3*(5*j+4)+(j+1) = 16*j+13 from by ring]; finish

/-- `D ≡ 9 (mod 10)`: `(0,0,0,10j+9,f+1) ⊢⁺ (0,0,0,16j+15,f+1)`. -/
theorem macro9 : ∀ j f, (⟨0, 0, 0, 10*j+9, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 16*j+15, f+1⟩ := by
  intro j f
  apply stepStar_stepPlus_stepPlus (drain5 (10*j+9) 0 (f+1))
  simp only [Nat.zero_add]
  step fm
  rw [show 10*j+9 = 2*(5*j+4)+1 from by ring]
  apply stepStar_trans (super (5*j+4) 0 1 0 f)
  simp only [Nat.zero_add]
  rw [show 1+(5*j+4) = 5*j+5 from by ring]
  step fm; step fm
  rw [show 5*j+5 = 5*(j+1) from by ring]
  apply stepStar_trans (blockB1 (j+1) 0 (3*(5*j+4)+2) f)
  apply stepStar_trans (drain4 1 (3*(5*j+4)+2+(j+1)) f)
  rw [show 3*(5*j+4)+2+(j+1) = 16*j+15 from by ring]; finish

/-- Opening: `c₀` reaches the first canonical state `(0,0,0,1,2)`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 0, 1, 2⟩ : Q) := by
  execute fm 3

/-!
## Equivalence with #151

#153 and #151 are not register relabelings, but their proven macro tables are the *same*
abstract map on `(size, counter)` and their bootstraps land on the same driver state, so a
shared driver compares them (see `BBfLean/Size23/Conjugacy.lean`).  A canonical state with
counter `0` simply drains the size register and dies, on both sides.  #151's macro table covers only the odd sizes, which is why the driver carries `V` with size `2V + 1`; the size stays odd.
-/

/-- Machine #151. -/
abbrev fm151 := Sz23_694_unofficial_151.fm

/-- The start configuration of #151. -/
abbrev c151₀ := Sz23_694_unofficial_151.c₀

/-- The shared abstract driver: `(V, C)` stands for the size `2·V + 1` together with the
counter `C`, which is the register that can die. -/
def dstep : ℕ × ℕ → ℕ × ℕ := fun p ↦
  if p.1 % 5 = 0 then (8*(p.1/5)+1, p.2 + 2)
  else if p.1 % 5 = 1 then (8*(p.1/5)+2, p.2 - 1)
  else if p.1 % 5 = 2 then (8*(p.1/5)+4, p.2 + 1)
  else if p.1 % 5 = 3 then (8*(p.1/5)+6, p.2 + 3)
  else (8*(p.1/5)+7, p.2)

/-- The driver is dead exactly when the counter has hit `0`. -/
def Dead : ℕ × ℕ → Prop := fun p ↦ p.2 = 0

/-- The driver state as a canonical state of #153. -/
def emb : ℕ × ℕ → Q := fun p ↦ ⟨0, 0, 0, 2*p.1 + 1, p.2⟩

/-- The driver state as a canonical state of #151. -/
def emb151 : ℕ × ℕ → Sz23_694_unofficial_151.Q := fun p ↦ ⟨0, 0, 0, 2*p.1 + 1, p.2⟩

theorem dstep0 (q C : ℕ) : dstep (5*q, C+1) = (8*q+1, C+3) := by
  simp only [dstep]; rw [ite_eq_left (by omega)]
  congr 1
  omega

theorem dstep1 (q C : ℕ) : dstep (5*q+1, C+1) = (8*q+2, C) := by
  simp only [dstep]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  congr 1
  omega

theorem dstep2 (q C : ℕ) : dstep (5*q+2, C+1) = (8*q+4, C+2) := by
  simp only [dstep]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  congr 1
  omega

theorem dstep3 (q C : ℕ) : dstep (5*q+3, C+1) = (8*q+6, C+4) := by
  simp only [dstep]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  congr 1
  omega

theorem dstep4 (q C : ℕ) : dstep (5*q+4, C+1) = (8*q+7, C+1) := by
  simp only [dstep]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  congr 1
  omega

theorem drive : ∀ p, ¬ Dead p → (emb p) [fm]⊢⁺ (emb (dstep p)) := by
  rintro ⟨V, C⟩ hD
  obtain ⟨C, rfl⟩ : ∃ C', C = C'+1 := ⟨C-1, by simp only [Dead] at hD; omega⟩
  obtain ⟨q, h0 | h1 | h2 | h3 | h4 ⟩ : ∃ q, V = 5*q ∨ V = 5*q+1 ∨ V = 5*q+2 ∨ V = 5*q+3 ∨ V = 5*q+4 := ⟨V/5, by omega⟩
  · subst h0
    have h := macro1 q C
    rw [show 10*q+1 = 2*(5*q)+1 from by ring, show 16*q+3 = 2*(8*q+1)+1 from by ring] at h
    rw [dstep0]
    simpa only [emb] using h
  · subst h1
    have h := macro3 q C
    rw [show 10*q+3 = 2*(5*q+1)+1 from by ring, show 16*q+5 = 2*(8*q+2)+1 from by ring] at h
    rw [dstep1]
    simpa only [emb] using h
  · subst h2
    have h := macro5 q C
    rw [show 10*q+5 = 2*(5*q+2)+1 from by ring, show 16*q+9 = 2*(8*q+4)+1 from by ring] at h
    rw [dstep2]
    simpa only [emb] using h
  · subst h3
    have h := macro7 q C
    rw [show 10*q+7 = 2*(5*q+3)+1 from by ring, show 16*q+13 = 2*(8*q+6)+1 from by ring] at h
    rw [dstep3]
    simpa only [emb] using h
  · subst h4
    have h := macro9 q C
    rw [show 10*q+9 = 2*(5*q+4)+1 from by ring, show 16*q+15 = 2*(8*q+7)+1 from by ring] at h
    rw [dstep4]
    simpa only [emb] using h

theorem drive151 : ∀ p, ¬ Dead p → (emb151 p) [fm151]⊢⁺ (emb151 (dstep p)) := by
  rintro ⟨V, C⟩ hD
  obtain ⟨C, rfl⟩ : ∃ C', C = C'+1 := ⟨C-1, by simp only [Dead] at hD; omega⟩
  obtain ⟨q, h0 | h1 | h2 | h3 | h4 ⟩ : ∃ q, V = 5*q ∨ V = 5*q+1 ∨ V = 5*q+2 ∨ V = 5*q+3 ∨ V = 5*q+4 := ⟨V/5, by omega⟩
  · subst h0
    have h := Sz23_694_unofficial_151.macro1 q C
    rw [show 10*q+1 = 2*(5*q)+1 from by ring, show 16*q+3 = 2*(8*q+1)+1 from by ring] at h
    rw [dstep0]
    simpa only [emb151] using h
  · subst h1
    have h := Sz23_694_unofficial_151.macro3 q C
    rw [show 10*q+3 = 2*(5*q+1)+1 from by ring, show 16*q+5 = 2*(8*q+2)+1 from by ring] at h
    rw [dstep1]
    simpa only [emb151] using h
  · subst h2
    have h := Sz23_694_unofficial_151.macro5 q C
    rw [show 10*q+5 = 2*(5*q+2)+1 from by ring, show 16*q+9 = 2*(8*q+4)+1 from by ring] at h
    rw [dstep2]
    simpa only [emb151] using h
  · subst h3
    have h := Sz23_694_unofficial_151.macro7 q C
    rw [show 10*q+7 = 2*(5*q+3)+1 from by ring, show 16*q+13 = 2*(8*q+6)+1 from by ring] at h
    rw [dstep3]
    simpa only [emb151] using h
  · subst h4
    have h := Sz23_694_unofficial_151.macro9 q C
    rw [show 10*q+9 = 2*(5*q+4)+1 from by ring, show 16*q+15 = 2*(8*q+7)+1 from by ring] at h
    rw [dstep4]
    simpa only [emb151] using h

theorem dead_halts : ∀ p, Dead p → halts fm (emb p) := by
  rintro ⟨V, C⟩ hD
  simp only [Dead] at hD
  subst hD
  simp only [emb]
  have h := drain5 (2*V + 1) 0 0
  rw [show (0:ℕ)+(2*V + 1) = (2*V + 1) from by ring] at h
  exact stepStar_halts h (halted_halts (by rcases V with _ | V <;> rfl))

theorem dead_halts151 : ∀ p, Dead p → halts fm151 (emb151 p) := by
  rintro ⟨V, C⟩ hD
  simp only [Dead] at hD
  subst hD
  simp only [emb151]
  have h := Sz23_694_unofficial_151.drain5 (2*V + 1) 0 0
  rw [show (0:ℕ)+(2*V + 1) = (2*V + 1) from by ring] at h
  exact stepStar_halts h (halted_halts (by rcases V with _ | V <;> rfl))

/-- **#153 halts iff #151 halts.** -/
theorem halts_iff_151 : halts fm c₀ ↔ halts fm151 c151₀ :=
  (Conj.halts_iff_of_stepStar bootstrap).trans
    ((Conj.halts_iff_of_driver drive drive151 dead_halts dead_halts151 (0, 2)).trans
      (Conj.halts_iff_of_stepStar Sz23_694_unofficial_151.bootstrap).symm)

end Sz23_694_unofficial_153
