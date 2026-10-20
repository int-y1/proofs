import BBfLean.FM
import Mathlib.Tactic.Ring
import BBfLean.Size23.Conjugacy
import BBfLean.Size23.Sz23_694_unofficial_152

/-!
# sz23_694_unofficial #154: [14/15, 1/12, 63/2, 11/3, 5/7, 3/11]

Vector representation:
```
 1 -1 -1  1  0
-2 -1  0  0  0
-1  2  0  1  0
 0 -1  0  0  1
 0  0  1 -1  0
 0  1  0  0 -1
```

This Fractran program may be a Cryptid.

It is proven equivalent to #152: `halts_iff_152 : halts fm c₀ ↔ halts fm152 c152₀`.  The two
machines have the same high-level macro table, so this one halts exactly when #152 does and
carries no independent open question.  The analysis of the family — canonical form, growth
engine, and the Collatz-like positivity invariant that is the reason it is a Cryptid —
belongs to #152.

The phase and macro lemmas below are retained only because the equivalence proof needs them
on this side; the `Equivalence with #152` section further down assembles them into a shared
driver.

Author: Claude Opus 4.8, Claude Opus 5
-/

namespace Sz23_694_unofficial_154

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+1, b, c, d+1, e⟩
  | ⟨a+2, b+1, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+2, c, d+1, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b+1, c, d, e⟩
  | _ => none

/-- Opening: `c₀` reaches the first canonical state `(0,0,1,0,2)` (`C = 1`, counter
`e = 2`) in four steps (`R3, R4, R4, R5`). -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 1, 0, 2⟩ : Q) := by
  execute fm 4

/-- Growth super-round (`R3, R1, R1`): with `b = 0` and `a ≥ 1`, two units of `C`
are consumed while `a` gains `1` and `d` gains `3`. Repeated `t` times. -/
theorem engineChain : ∀ t a d E X, (⟨a+1, 0, 2*t+X, d, E⟩ : Q) [fm]⊢* ⟨a+1+t, 0, X, d+3*t, E⟩ := by
  intro t
  induction t with
  | zero =>
    intro a d E X
    rw [show 2*0+X = X from by ring, show a+1+0 = a+1 from by ring, show d+3*0 = d from by ring]
    finish
  | succ t ih =>
    intro a d E X
    rw [show 2*(t+1)+X = (2*t+X+1)+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (a+1) (d+3) E X)
    rw [show a+1+(t+1) = (a+1)+1+t from by ring, show d+3*(t+1) = (d+3)+3*t from by ring]
    finish

/-- Parity fix-up A (`R3, R1`): consume the leftover single unit of `C`, moving `b`
back to `1` and adding `2` to `d`. -/
theorem evenTail : ∀ a d E, (⟨a+1, 0, 1, d, E⟩ : Q) [fm]⊢* ⟨a+1, 1, 0, d+2, E⟩ := by
  intro a d E; step fm; step fm; finish

/-- Parity fix-up B (`R2`): with `b = 1`, drop `a` by `2` and clear `b`. -/
theorem evenR2 : ∀ a D E, (⟨a+2, 1, 0, D, E⟩ : Q) [fm]⊢* ⟨a, 0, 0, D, E⟩ := by
  intro a D E; step fm; finish

/-- Drain super-round (`R3, R2, R2`): with `b = 0`, five units of `a` are consumed,
adding `1` to `d`. Repeated below. -/
theorem drainRound : ∀ a D E, (⟨a+5, 0, 0, D, E⟩ : Q) [fm]⊢* ⟨a, 0, 0, D+1, E⟩ := by
  intro a D E; step fm; step fm; step fm; finish

/-- Iterated drain: `p` drain super-rounds reduce `a` by `5p` and add `p` to `d`. -/
theorem bdrainJ : ∀ p a D E, (⟨5*p+a, 0, 0, D, E⟩ : Q) [fm]⊢* ⟨a, 0, 0, D+p, E⟩ := by
  intro p
  induction p with
  | zero =>
    intro a D E
    rw [show 5*0+a = a from by ring, show D+0 = D from by ring]; finish
  | succ p ih =>
    intro a D E
    rw [show 5*(p+1)+a = (5*p+a)+5 from by ring]
    apply stepStar_trans (drainRound (5*p+a) D E)
    apply stepStar_trans (ih a (D+1) E)
    rw [show (D+1)+p = D+(p+1) from by ring]; finish

/-- Residue tail `a ≡ 1`: `(1,0,0,D,E) ⊢* (0,0,0,D+1,E+2)`. -/
theorem tail1 : ∀ D E, (⟨1, 0, 0, D, E⟩ : Q) [fm]⊢* ⟨0, 0, 0, D+1, E+2⟩ := by
  intro D E; step fm; step fm; step fm; finish

/-- Residue tail `a ≡ 2`: `(2,0,0,D,E) ⊢* (0,0,0,D+2,E+4)`. -/
theorem tail2 : ∀ D E, (⟨2, 0, 0, D, E⟩ : Q) [fm]⊢* ⟨0, 0, 0, D+2, E+4⟩ := by
  intro D E; step fm; step fm; step fm; step fm; step fm; step fm; finish

/-- Residue tail `a ≡ 3`: `(3,0,0,D,E) ⊢* (0,0,0,D+1,E+1)`. -/
theorem tail3 : ∀ D E, (⟨3, 0, 0, D, E⟩ : Q) [fm]⊢* ⟨0, 0, 0, D+1, E+1⟩ := by
  intro D E; step fm; step fm; step fm; finish

/-- Residue tail `a ≡ 4`: `(4,0,0,D,E) ⊢* (0,0,0,D+2,E+3)`. -/
theorem tail4 : ∀ D E, (⟨4, 0, 0, D, E⟩ : Q) [fm]⊢* ⟨0, 0, 0, D+2, E+3⟩ := by
  intro D E; step fm; step fm; step fm; step fm; step fm; step fm; finish

/-- Special `b = 1` tail used only for `C = 2`: `(1,1,0,D,E) ⊢* (0,0,0,D+1,E+3)`. -/
theorem tail1b : ∀ D E, (⟨1, 1, 0, D, E⟩ : Q) [fm]⊢* ⟨0, 0, 0, D+1, E+3⟩ := by
  intro D E; step fm; step fm; step fm; step fm; finish

/-- Register-transfer (`R5` repeated): reload `C` from `d`. -/
theorem ddrain : ∀ D C e, (⟨0, 0, C, D, e⟩ : Q) [fm]⊢* ⟨0, 0, C+D, 0, e⟩ := by
  intro D
  induction D with
  | zero => intro C e; rw [show C+0 = C from by ring]; finish
  | succ D ih =>
    intro C e
    step fm
    apply stepStar_trans (ih (C+1) e)
    rw [show (C+1)+D = C+(D+1) from by ring]; finish

/-- Macro `C ≡ 0 (mod 10)` (`C = 10j+10 ≥ 10`): `e` unchanged. -/
theorem macro0 : ∀ j e, (⟨0, 0, 10*j+10, 0, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 16*j+16, 0, e+1⟩ := by
  intro j e
  step fm
  rw [show 10*j+10 = (10*j+9)+1 from by ring]
  step fm
  rw [show 10*j+9 = 2*(5*j+4)+1 from by ring]
  apply stepStar_trans (engineChain (5*j+4) 0 1 e 1)
  rw [show 0+1+(5*j+4) = (5*j+4)+1 from by ring]
  apply stepStar_trans (evenTail (5*j+4) (1+3*(5*j+4)) e)
  rw [show (5*j+4)+1 = (5*j+3)+2 from by ring]
  apply stepStar_trans (evenR2 (5*j+3) ((1+3*(5*j+4))+2) e)
  apply stepStar_trans (bdrainJ j 3 ((1+3*(5*j+4))+2) e)
  apply stepStar_trans (tail3 (((1+3*(5*j+4))+2)+j) e)
  apply stepStar_trans (ddrain ((((1+3*(5*j+4))+2)+j)+1) 0 (e+1))
  rw [show 0+((((1+3*(5*j+4))+2)+j)+1) = 16*j+16 from by ring]; finish

/-- Macro `C ≡ 1 (mod 10)` (`C = 10j+1`): `e += 1`. -/
theorem macro1 : ∀ j e, (⟨0, 0, 10*j+1, 0, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 16*j+2, 0, e+2⟩ := by
  intro j e
  step fm; step fm
  rw [show 10*j = 2*(5*j)+0 from by ring]
  apply stepStar_trans (engineChain (5*j) 0 1 e 0)
  rw [show 0+1+5*j = 5*j+1 from by ring]
  apply stepStar_trans (bdrainJ j 1 (1+3*(5*j)) e)
  apply stepStar_trans (tail1 ((1+3*(5*j))+j) e)
  apply stepStar_trans (ddrain (((1+3*(5*j))+j)+1) 0 (e+2))
  rw [show 0+(((1+3*(5*j))+j)+1) = 16*j+2 from by ring]; finish

/-- Macro `C ≡ 2 (mod 10)` (`C = 10j+12 ≥ 12`): `e += 2`. -/
theorem macro2 : ∀ j e, (⟨0, 0, 10*j+12, 0, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 16*j+20, 0, e+3⟩ := by
  intro j e
  step fm
  rw [show 10*j+12 = (10*j+11)+1 from by ring]
  step fm
  rw [show 10*j+11 = 2*(5*j+5)+1 from by ring]
  apply stepStar_trans (engineChain (5*j+5) 0 1 e 1)
  rw [show 0+1+(5*j+5) = (5*j+5)+1 from by ring]
  apply stepStar_trans (evenTail (5*j+5) (1+3*(5*j+5)) e)
  rw [show (5*j+5)+1 = (5*j+4)+2 from by ring]
  apply stepStar_trans (evenR2 (5*j+4) ((1+3*(5*j+5))+2) e)
  apply stepStar_trans (bdrainJ j 4 ((1+3*(5*j+5))+2) e)
  apply stepStar_trans (tail4 (((1+3*(5*j+5))+2)+j) e)
  apply stepStar_trans (ddrain ((((1+3*(5*j+5))+2)+j)+2) 0 (e+3))
  rw [show 0+((((1+3*(5*j+5))+2)+j)+2) = 16*j+20 from by ring]; finish

/-- Macro `C ≡ 3 (mod 10)` (`C = 10j+3`): `e += 3`. -/
theorem macro3 : ∀ j e, (⟨0, 0, 10*j+3, 0, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 16*j+6, 0, e+4⟩ := by
  intro j e
  step fm
  rw [show 10*j+3 = (10*j+2)+1 from by ring]
  step fm
  rw [show 10*j+2 = 2*(5*j+1)+0 from by ring]
  apply stepStar_trans (engineChain (5*j+1) 0 1 e 0)
  rw [show 0+1+(5*j+1) = 5*j+2 from by ring]
  apply stepStar_trans (bdrainJ j 2 (1+3*(5*j+1)) e)
  apply stepStar_trans (tail2 ((1+3*(5*j+1))+j) e)
  apply stepStar_trans (ddrain (((1+3*(5*j+1))+j)+2) 0 (e+4))
  rw [show 0+(((1+3*(5*j+1))+j)+2) = 16*j+6 from by ring]; finish

/-- Macro `C ≡ 4 (mod 10)` (`C = 10j+4`): `e -= 1` (a counter-decrement rule). -/
theorem macro4 : ∀ j e, (⟨0, 0, 10*j+4, 0, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 16*j+6, 0, e⟩ := by
  intro j e
  step fm
  rw [show 10*j+4 = (10*j+3)+1 from by ring]
  step fm
  rw [show 10*j+3 = 2*(5*j+1)+1 from by ring]
  apply stepStar_trans (engineChain (5*j+1) 0 1 e 1)
  rw [show 0+1+(5*j+1) = (5*j+1)+1 from by ring]
  apply stepStar_trans (evenTail (5*j+1) (1+3*(5*j+1)) e)
  rw [show (5*j+1)+1 = (5*j)+2 from by ring]
  apply stepStar_trans (evenR2 (5*j) ((1+3*(5*j+1))+2) e)
  apply stepStar_trans (bdrainJ j 0 ((1+3*(5*j+1))+2) e)
  apply stepStar_trans (ddrain (((1+3*(5*j+1))+2)+j) 0 e)
  rw [show 0+(((1+3*(5*j+1))+2)+j) = 16*j+6 from by ring]; finish

/-- Macro `C ≡ 5 (mod 10)` (`C = 10j+5`): `e` unchanged. -/
theorem macro5 : ∀ j e, (⟨0, 0, 10*j+5, 0, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 16*j+8, 0, e+1⟩ := by
  intro j e
  step fm
  rw [show 10*j+5 = (10*j+4)+1 from by ring]
  step fm
  rw [show 10*j+4 = 2*(5*j+2)+0 from by ring]
  apply stepStar_trans (engineChain (5*j+2) 0 1 e 0)
  rw [show 0+1+(5*j+2) = 5*j+3 from by ring]
  apply stepStar_trans (bdrainJ j 3 (1+3*(5*j+2)) e)
  apply stepStar_trans (tail3 ((1+3*(5*j+2))+j) e)
  apply stepStar_trans (ddrain (((1+3*(5*j+2))+j)+1) 0 (e+1))
  rw [show 0+(((1+3*(5*j+2))+j)+1) = 16*j+8 from by ring]; finish

/-- Macro `C ≡ 6 (mod 10)` (`C = 10j+6`): `e += 1`. -/
theorem macro6 : ∀ j e, (⟨0, 0, 10*j+6, 0, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 16*j+10, 0, e+2⟩ := by
  intro j e
  step fm
  rw [show 10*j+6 = (10*j+5)+1 from by ring]
  step fm
  rw [show 10*j+5 = 2*(5*j+2)+1 from by ring]
  apply stepStar_trans (engineChain (5*j+2) 0 1 e 1)
  rw [show 0+1+(5*j+2) = (5*j+2)+1 from by ring]
  apply stepStar_trans (evenTail (5*j+2) (1+3*(5*j+2)) e)
  rw [show (5*j+2)+1 = (5*j+1)+2 from by ring]
  apply stepStar_trans (evenR2 (5*j+1) ((1+3*(5*j+2))+2) e)
  apply stepStar_trans (bdrainJ j 1 ((1+3*(5*j+2))+2) e)
  apply stepStar_trans (tail1 (((1+3*(5*j+2))+2)+j) e)
  apply stepStar_trans (ddrain ((((1+3*(5*j+2))+2)+j)+1) 0 (e+2))
  rw [show 0+((((1+3*(5*j+2))+2)+j)+1) = 16*j+10 from by ring]; finish

/-- Macro `C ≡ 7 (mod 10)` (`C = 10j+7`): `e += 2`. -/
theorem macro7 : ∀ j e, (⟨0, 0, 10*j+7, 0, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 16*j+12, 0, e+3⟩ := by
  intro j e
  step fm
  rw [show 10*j+7 = (10*j+6)+1 from by ring]
  step fm
  rw [show 10*j+6 = 2*(5*j+3)+0 from by ring]
  apply stepStar_trans (engineChain (5*j+3) 0 1 e 0)
  rw [show 0+1+(5*j+3) = 5*j+4 from by ring]
  apply stepStar_trans (bdrainJ j 4 (1+3*(5*j+3)) e)
  apply stepStar_trans (tail4 ((1+3*(5*j+3))+j) e)
  apply stepStar_trans (ddrain (((1+3*(5*j+3))+j)+2) 0 (e+3))
  rw [show 0+(((1+3*(5*j+3))+j)+2) = 16*j+12 from by ring]; finish

/-- Macro `C ≡ 8 (mod 10)` (`C = 10j+8`): `e += 3`. -/
theorem macro8 : ∀ j e, (⟨0, 0, 10*j+8, 0, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 16*j+14, 0, e+4⟩ := by
  intro j e
  step fm
  rw [show 10*j+8 = (10*j+7)+1 from by ring]
  step fm
  rw [show 10*j+7 = 2*(5*j+3)+1 from by ring]
  apply stepStar_trans (engineChain (5*j+3) 0 1 e 1)
  rw [show 0+1+(5*j+3) = (5*j+3)+1 from by ring]
  apply stepStar_trans (evenTail (5*j+3) (1+3*(5*j+3)) e)
  rw [show (5*j+3)+1 = (5*j+2)+2 from by ring]
  apply stepStar_trans (evenR2 (5*j+2) ((1+3*(5*j+3))+2) e)
  apply stepStar_trans (bdrainJ j 2 ((1+3*(5*j+3))+2) e)
  apply stepStar_trans (tail2 (((1+3*(5*j+3))+2)+j) e)
  apply stepStar_trans (ddrain ((((1+3*(5*j+3))+2)+j)+2) 0 (e+4))
  rw [show 0+((((1+3*(5*j+3))+2)+j)+2) = 16*j+14 from by ring]; finish

/-- Macro `C ≡ 9 (mod 10)` (`C = 10j+9`): `e -= 1` (a counter-decrement rule). -/
theorem macro9 : ∀ j e, (⟨0, 0, 10*j+9, 0, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 16*j+14, 0, e⟩ := by
  intro j e
  step fm; step fm
  rw [show 10*j+8 = 2*(5*j+4)+0 from by ring]
  apply stepStar_trans (engineChain (5*j+4) 0 1 e 0)
  rw [show 0+1+(5*j+4) = 5*(j+1)+0 from by ring]
  apply stepStar_trans (bdrainJ (j+1) 0 (1+3*(5*j+4)) e)
  apply stepStar_trans (ddrain ((1+3*(5*j+4))+(j+1)) 0 e)
  rw [show 0+((1+3*(5*j+4))+(j+1)) = 16*j+14 from by ring]; finish

/-- Macro for the small canonical state `C = 2`: `(0,0,2,0,e+1) ⊢⁺ (0,0,4,0,e+3)`. -/
theorem macroC2 : ∀ e, (⟨0, 0, 2, 0, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 4, 0, e+3⟩ := by
  intro e
  step fm; step fm
  apply stepStar_trans (evenTail 0 1 e)
  apply stepStar_trans (tail1b (1+2) e)
  apply stepStar_trans (ddrain ((1+2)+1) 0 (e+3))
  rw [show 0+((1+2)+1) = 4 from by ring]; finish

/-!
## Equivalence with #152

#154 and #152 are not register relabelings, but their proven macro tables are the *same*
abstract map on `(size, counter)`: #152 covers only the even sizes, and on those #154's
table agrees with it entry for entry.  Their canonical orbits coincide from the third
state on, so a shared driver compares them (see `BBfLean/Size23/Conjugacy.lean`).

The size stays even and `≥ 4`, which is why the driver carries `V` with size `2V + 4`;
that is exactly the range #152's five macros cover.  A canonical state with counter `0`
is immediately dead in both machines.
-/

/-- Machine #152. -/
abbrev fm152 := Sz23_694_unofficial_152.fm

/-- The start configuration of #152. -/
abbrev c152₀ := Sz23_694_unofficial_152.c₀

/-- The shared abstract driver: `(V, C)` is the size `2V + 4` and the counter `C`. -/
def dstep : ℕ × ℕ → ℕ × ℕ := fun p ↦
  if p.1 % 5 = 0 then (8*(p.1/5)+1, p.2 - 1)
  else if p.1 % 5 = 1 then (8*(p.1/5)+3, p.2 + 1)
  else if p.1 % 5 = 2 then (8*(p.1/5)+5, p.2 + 3)
  else if p.1 % 5 = 3 then (8*(p.1/5)+6, p.2)
  else (8*(p.1/5)+8, p.2 + 2)

/-- The driver is dead exactly when the counter has hit `0`. -/
def Dead : ℕ × ℕ → Prop := fun p ↦ p.2 = 0

/-- The driver state as a canonical state of #154. -/
def emb : ℕ × ℕ → Q := fun p ↦ ⟨0, 0, 2*p.1 + 4, 0, p.2⟩

/-- The driver state as a canonical state of #152. -/
def emb152 : ℕ × ℕ → Sz23_694_unofficial_152.Q := fun p ↦ ⟨0, 0, 2*p.1 + 4, 0, p.2⟩

theorem dstep0 (q C : ℕ) : dstep (5*q, C+1) = (8*q+1, C) := by
  simp only [dstep]; rw [ite_eq_left (by omega)]
  congr 1
  omega

theorem dstep1 (q C : ℕ) : dstep (5*q+1, C+1) = (8*q+3, C+2) := by
  simp only [dstep]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  congr 1
  omega

theorem dstep2 (q C : ℕ) : dstep (5*q+2, C+1) = (8*q+5, C+4) := by
  simp only [dstep]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  congr 1
  omega

theorem dstep3 (q C : ℕ) : dstep (5*q+3, C+1) = (8*q+6, C+1) := by
  simp only [dstep]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  congr 1
  omega

theorem dstep4 (q C : ℕ) : dstep (5*q+4, C+1) = (8*q+8, C+3) := by
  simp only [dstep]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  congr 1
  omega

theorem drive : ∀ p, ¬ Dead p → (emb p) [fm]⊢⁺ (emb (dstep p)) := by
  rintro ⟨V, C⟩ hD
  obtain ⟨C, rfl⟩ : ∃ C', C = C'+1 := ⟨C-1, by simp only [Dead] at hD; omega⟩
  obtain ⟨q, h0 | h1 | h2 | h3 | h4⟩ :
      ∃ q, V = 5*q ∨ V = 5*q+1 ∨ V = 5*q+2 ∨ V = 5*q+3 ∨ V = 5*q+4 := ⟨V/5, by omega⟩
  · subst h0
    have h := macro4 q C
    rw [show 10*q+4 = 2*(5*q)+4 from by ring, show 16*q+6 = 2*(8*q+1)+4 from by ring] at h
    rw [dstep0]
    simpa only [emb] using h
  · subst h1
    have h := macro6 q C
    rw [show 10*q+6 = 2*(5*q+1)+4 from by ring, show 16*q+10 = 2*(8*q+3)+4 from by ring] at h
    rw [dstep1]
    simpa only [emb] using h
  · subst h2
    have h := macro8 q C
    rw [show 10*q+8 = 2*(5*q+2)+4 from by ring, show 16*q+14 = 2*(8*q+5)+4 from by ring] at h
    rw [dstep2]
    simpa only [emb] using h
  · subst h3
    have h := macro0 q C
    rw [show 10*q+10 = 2*(5*q+3)+4 from by ring, show 16*q+16 = 2*(8*q+6)+4 from by ring] at h
    rw [dstep3]
    simpa only [emb] using h
  · subst h4
    have h := macro2 q C
    rw [show 10*q+12 = 2*(5*q+4)+4 from by ring, show 16*q+20 = 2*(8*q+8)+4 from by ring] at h
    rw [dstep4]
    simpa only [emb] using h

theorem drive152 : ∀ p, ¬ Dead p → (emb152 p) [fm152]⊢⁺ (emb152 (dstep p)) := by
  rintro ⟨V, C⟩ hD
  obtain ⟨C, rfl⟩ : ∃ C', C = C'+1 := ⟨C-1, by simp only [Dead] at hD; omega⟩
  obtain ⟨q, h0 | h1 | h2 | h3 | h4⟩ :
      ∃ q, V = 5*q ∨ V = 5*q+1 ∨ V = 5*q+2 ∨ V = 5*q+3 ∨ V = 5*q+4 := ⟨V/5, by omega⟩
  · subst h0
    have h := Sz23_694_unofficial_152.macro4 q C
    rw [show 10*q+4 = 2*(5*q)+4 from by ring, show 16*q+6 = 2*(8*q+1)+4 from by ring] at h
    rw [dstep0]
    simpa only [emb152] using h
  · subst h1
    have h := Sz23_694_unofficial_152.macro6 q C
    rw [show 10*q+6 = 2*(5*q+1)+4 from by ring, show 16*q+10 = 2*(8*q+3)+4 from by ring] at h
    rw [dstep1]
    simpa only [emb152] using h
  · subst h2
    have h := Sz23_694_unofficial_152.macro8 q C
    rw [show 10*q+8 = 2*(5*q+2)+4 from by ring, show 16*q+14 = 2*(8*q+5)+4 from by ring] at h
    rw [dstep2]
    simpa only [emb152] using h
  · subst h3
    have h := Sz23_694_unofficial_152.macro0 q C
    rw [show 10*q+10 = 2*(5*q+3)+4 from by ring, show 16*q+16 = 2*(8*q+6)+4 from by ring] at h
    rw [dstep3]
    simpa only [emb152] using h
  · subst h4
    have h := Sz23_694_unofficial_152.macro2 q C
    rw [show 10*q+12 = 2*(5*q+4)+4 from by ring, show 16*q+20 = 2*(8*q+8)+4 from by ring] at h
    rw [dstep4]
    simpa only [emb152] using h

theorem dead_halts : ∀ p, Dead p → halts fm (emb p) := by
  rintro ⟨V, C⟩ hD
  simp only [Dead] at hD
  subst hD
  simp only [emb]
  exact halted_halts (by rfl)

theorem dead_halts152 : ∀ p, Dead p → halts fm152 (emb152 p) := by
  rintro ⟨V, C⟩ hD
  simp only [Dead] at hD
  subst hD
  simp only [emb152]
  exact halted_halts (by rfl)

/-- **#154 halts iff #152 halts.** -/
theorem halts_iff_152 : halts fm c₀ ↔ halts fm152 c152₀ := by
  have p154 : c₀ [fm]⊢* (emb (0, 5)) := by
    have h₁ := macro1 0 1
    rw [show 10*0+1 = 1 from by ring, show 16*0+2 = 2 from by ring] at h₁
    have h₂ := macroC2 2
    refine stepStar_trans bootstrap (stepPlus_stepStar (stepPlus_trans h₁ ?_))
    simpa only [emb] using h₂
  exact (Conj.halts_iff_of_stepStar p154).trans
    ((Conj.halts_iff_of_driver drive drive152 dead_halts dead_halts152 (0, 5)).trans
      (Conj.halts_iff_of_stepStar Sz23_694_unofficial_152.bootstrap).symm)

end Sz23_694_unofficial_154
