import BBfLean.FM
import Mathlib.Tactic.Ring
import BBfLean.Size23.Conjugacy
import BBfLean.Size23.Sz23_694_unofficial_317

/-!
# sz23_694_unofficial #318: [4/15, 1/18, 7/3, 99/2, 5/11, 2/7]

Vector representation:
```
 2 -1 -1  0  0
-1 -2  0  0  0
 0 -1  0  1  0
-1  2  0  0  1
 0  0  1  0 -1
 1  0  0 -1  0
```

This Fractran program may be a Cryptid.

It is proven equivalent to #317: `halts_iff_317 : halts fm c₀ ↔ halts fm317 c317₀`.  The two
machines have the same high-level macro table, so this one halts exactly when #317 does and
carries no independent open question.  The analysis of the family — canonical form, growth
engine, and the Collatz-like positivity invariant that is the reason it is a Cryptid —
belongs to #317.

The phase and macro lemmas below are retained only because the equivalence proof needs them
on this side; the `Equivalence with #317` section further down assembles them into a shared
driver.

Author: Claude, Claude Opus 5
-/

namespace Sz23_694_unofficial_318

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b+2, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+2, c, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a+1, b, c, d, e⟩
  | _ => none

/-- Opening: `c₀ = (1,0,0,0,0)` reaches the first canonical state `(0,0,0,2,1)`
(size `e = 1`, counter `d = 2`) via `R4,R3,R3`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 0, 2, 1⟩ : Q) := by
  execute fm 3

/-- Register-transfer drain (`R5` repeated): move register `e` into `c`. -/
theorem edrain : ∀ E C d, (⟨0, 0, C, d, E⟩ : Q) [fm]⊢* ⟨0, 0, C+E, d, 0⟩ := by
  intro E; induction E with
  | zero => intro C d; rw [show C+0 = C from by ring]; finish
  | succ E ih =>
    intro C d
    step fm
    apply stepStar_trans (ih (C+1) d)
    rw [show (C+1)+E = C+(E+1) from by ring]; finish

/-- Growth super-round (`R4,R1,R1`): with `b = 0` and `a ≥ 1`, each pair of units
of `c` is consumed, adding `3` to `a` and `1` to `e`. -/
theorem srchain : ∀ k a c d e, (⟨a+1, 0, c+2*k, d, e⟩ : Q) [fm]⊢* ⟨a+3*k+1, 0, c, d, e+k⟩ := by
  intro k; induction k with
  | zero =>
    intro a c d e
    rw [show c+2*0 = c from by ring, show a+3*0+1 = a+1 from by ring, show e+0 = e from by ring]
    finish
  | succ k ih =>
    intro a c d e
    rw [show c+2*(k+1) = (c+2*k)+2 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (a+3) c d (e+1))
    rw [show (a+3)+3*k+1 = a+3*(k+1)+1 from by ring, show (e+1)+k = e+(k+1) from by ring]
    finish

/-- Drain super-round (`R4,R2`) keeping `b = 0`: with `c = 0`, every two units of
`a` are consumed, adding `1` to `e`. -/
theorem drain0 : ∀ k a d e, (⟨a+2*k, 0, 0, d, e⟩ : Q) [fm]⊢* ⟨a, 0, 0, d, e+k⟩ := by
  intro k; induction k with
  | zero => intro a d e; rw [show a+2*0 = a from by ring, show e+0 = e from by ring]; finish
  | succ k ih =>
    intro a d e
    rw [show a+2*(k+1) = (a+2*k)+2 from by ring]
    step fm; step fm
    apply stepStar_trans (ih a d (e+1))
    rw [show (e+1)+k = e+(k+1) from by ring]; finish

/-- Odd-`c` finish (`R4,R1,R3`): the final single unit of `c` is consumed and
routed into `d`, growing `a` by one and `e` by one. -/
theorem leftover : ∀ a d e, (⟨a+1, 0, 1, d, e⟩ : Q) [fm]⊢* ⟨a+2, 0, 0, d+1, e+1⟩ := by
  intro a d e
  step fm; step fm; step fm
  finish

/-- Macro-step for `e ≡ 0 (mod 4)`: `(0,0,0,d+1,4m) ⊢⁺ (0,0,0,d+2,5m+1)`. -/
theorem macro0 : ∀ m d, (⟨0, 0, 0, d+1, 4*m⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, d+2, 5*m+1⟩ := by
  intro m d
  have hd := edrain (4*m) 0 (d+1)
  rw [show (0:ℕ)+4*m = 4*m from by ring] at hd
  apply stepStar_stepPlus_stepPlus hd
  step fm
  have hs := srchain (2*m) 0 0 d 0
  rw [show (0:ℕ)+1 = 1 from by ring, show (0:ℕ)+2*(2*m) = 4*m from by ring,
      show (0:ℕ)+3*(2*m)+1 = 6*m+1 from by ring, show (0:ℕ)+2*m = 2*m from by ring] at hs
  apply stepStar_trans hs
  have hb := drain0 (3*m) 1 d (2*m)
  rw [show (1:ℕ)+2*(3*m) = 6*m+1 from by ring, show (2*m)+3*m = 5*m from by ring] at hb
  apply stepStar_trans hb
  step fm; step fm; step fm
  finish

/-- Macro-step for `e ≡ 1 (mod 4)`: `(0,0,0,d+1,4m+1) ⊢⁺ (0,0,0,d+1,5m+2)`. -/
theorem macro1 : ∀ m d, (⟨0, 0, 0, d+1, 4*m+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, d+1, 5*m+2⟩ := by
  intro m d
  have hd := edrain (4*m+1) 0 (d+1)
  rw [show (0:ℕ)+(4*m+1) = 4*m+1 from by ring] at hd
  apply stepStar_stepPlus_stepPlus hd
  step fm
  have hs := srchain (2*m) 0 1 d 0
  rw [show (0:ℕ)+1 = 1 from by ring, show (1:ℕ)+2*(2*m) = 4*m+1 from by ring,
      show (0:ℕ)+3*(2*m)+1 = 6*m+1 from by ring, show (0:ℕ)+2*m = 2*m from by ring] at hs
  apply stepStar_trans hs
  have hl := leftover (6*m) d (2*m)
  rw [show (6*m)+1 = 6*m+1 from by ring, show (6*m)+2 = 6*m+2 from by ring,
      show (2*m)+1 = 2*m+1 from by ring] at hl
  apply stepStar_trans hl
  have hb := drain0 (3*m+1) 0 (d+1) (2*m+1)
  rw [show (0:ℕ)+2*(3*m+1) = 6*m+2 from by ring, show (2*m+1)+(3*m+1) = 5*m+2 from by ring] at hb
  apply stepStar_trans hb
  finish

/-- Macro-step for `e ≡ 2 (mod 4)`: `(0,0,0,d+1,4m+2) ⊢⁺ (0,0,0,d,5m+3)`. -/
theorem macro2 : ∀ m d, (⟨0, 0, 0, d+1, 4*m+2⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, d, 5*m+3⟩ := by
  intro m d
  have hd := edrain (4*m+2) 0 (d+1)
  rw [show (0:ℕ)+(4*m+2) = 4*m+2 from by ring] at hd
  apply stepStar_stepPlus_stepPlus hd
  step fm
  have hs := srchain (2*m+1) 0 0 d 0
  rw [show (0:ℕ)+1 = 1 from by ring, show (0:ℕ)+2*(2*m+1) = 4*m+2 from by ring,
      show (0:ℕ)+3*(2*m+1)+1 = 6*m+4 from by ring, show (0:ℕ)+(2*m+1) = 2*m+1 from by ring] at hs
  apply stepStar_trans hs
  have hb := drain0 (3*m+2) 0 d (2*m+1)
  rw [show (0:ℕ)+2*(3*m+2) = 6*m+4 from by ring, show (2*m+1)+(3*m+2) = 5*m+3 from by ring] at hb
  apply stepStar_trans hb
  finish

/-- Macro-step for `e ≡ 3 (mod 4)`: `(0,0,0,d+1,4m+3) ⊢⁺ (0,0,0,d+3,5m+5)`. -/
theorem macro3 : ∀ m d, (⟨0, 0, 0, d+1, 4*m+3⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, d+3, 5*m+5⟩ := by
  intro m d
  have hd := edrain (4*m+3) 0 (d+1)
  rw [show (0:ℕ)+(4*m+3) = 4*m+3 from by ring] at hd
  apply stepStar_stepPlus_stepPlus hd
  step fm
  have hs := srchain (2*m+1) 0 1 d 0
  rw [show (0:ℕ)+1 = 1 from by ring, show (1:ℕ)+2*(2*m+1) = 4*m+3 from by ring,
      show (0:ℕ)+3*(2*m+1)+1 = 6*m+4 from by ring, show (0:ℕ)+(2*m+1) = 2*m+1 from by ring] at hs
  apply stepStar_trans hs
  have hl := leftover (6*m+3) d (2*m+1)
  rw [show (6*m+3)+1 = 6*m+4 from by ring, show (6*m+3)+2 = 6*m+5 from by ring,
      show (2*m+1)+1 = 2*m+2 from by ring] at hl
  apply stepStar_trans hl
  have hb := drain0 (3*m+2) 1 (d+1) (2*m+2)
  rw [show (1:ℕ)+2*(3*m+2) = 6*m+5 from by ring, show (2*m+2)+(3*m+2) = 5*m+4 from by ring] at hb
  apply stepStar_trans hb
  step fm; step fm; step fm
  finish

/-!
## Equivalence with #317

#318 and #317 are not register relabelings, but their proven macro tables are the *same*
abstract map on `(size, counter)` and their bootstraps land on the same driver state, so a
shared driver compares them (see `BBfLean/Size23/Conjugacy.lean`).  A canonical state with
counter `0` simply drains the size register and dies, on both sides.
-/

/-- Machine #317. -/
abbrev fm317 := Sz23_694_unofficial_317.fm

/-- The start configuration of #317. -/
abbrev c317₀ := Sz23_694_unofficial_317.c₀

/-- The shared abstract driver: `(V, C)` stands for the size `V` together with the
counter `C`, which is the register that can die. -/
def dstep : ℕ × ℕ → ℕ × ℕ := fun p ↦
  if p.1 % 4 = 0 then (5*(p.1/4)+1, p.2 + 1)
  else if p.1 % 4 = 1 then (5*(p.1/4)+2, p.2)
  else if p.1 % 4 = 2 then (5*(p.1/4)+3, p.2 - 1)
  else (5*(p.1/4)+5, p.2 + 2)

/-- The driver is dead exactly when the counter has hit `0`. -/
def Dead : ℕ × ℕ → Prop := fun p ↦ p.2 = 0

/-- The driver state as a canonical state of #318. -/
def emb : ℕ × ℕ → Q := fun p ↦ ⟨0, 0, 0, p.2, p.1⟩

/-- The driver state as a canonical state of #317. -/
def emb317 : ℕ × ℕ → Sz23_694_unofficial_317.Q := fun p ↦ ⟨0, 0, 0, p.1, p.2⟩

theorem dstep0 (q C : ℕ) : dstep (4*q, C+1) = (5*q+1, C+2) := by
  simp only [dstep]; rw [ite_eq_left (by omega)]
  congr 1
  omega

theorem dstep1 (q C : ℕ) : dstep (4*q+1, C+1) = (5*q+2, C+1) := by
  simp only [dstep]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  congr 1
  omega

theorem dstep2 (q C : ℕ) : dstep (4*q+2, C+1) = (5*q+3, C) := by
  simp only [dstep]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  congr 1
  omega

theorem dstep3 (q C : ℕ) : dstep (4*q+3, C+1) = (5*q+5, C+3) := by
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

theorem drive317 : ∀ p, ¬ Dead p → (emb317 p) [fm317]⊢⁺ (emb317 (dstep p)) := by
  rintro ⟨V, C⟩ hD
  obtain ⟨C, rfl⟩ : ∃ C', C = C'+1 := ⟨C-1, by simp only [Dead] at hD; omega⟩
  obtain ⟨q, h0 | h1 | h2 | h3 ⟩ : ∃ q, V = 4*q ∨ V = 4*q+1 ∨ V = 4*q+2 ∨ V = 4*q+3 := ⟨V/4, by omega⟩
  · subst h0
    have h := Sz23_694_unofficial_317.macro0 q C
    rw [dstep0]
    simpa only [emb317] using h
  · subst h1
    have h := Sz23_694_unofficial_317.macro1 q C
    rw [dstep1]
    simpa only [emb317] using h
  · subst h2
    have h := Sz23_694_unofficial_317.macro2 q C
    rw [dstep2]
    simpa only [emb317] using h
  · subst h3
    have h := Sz23_694_unofficial_317.macro3 q C
    rw [dstep3]
    simpa only [emb317] using h

theorem dead_halts : ∀ p, Dead p → halts fm (emb p) := by
  rintro ⟨V, C⟩ hD
  simp only [Dead] at hD
  subst hD
  simp only [emb]
  have h := edrain (V) 0 0
  rw [show (0:ℕ)+(V) = (V) from by ring] at h
  exact stepStar_halts h (halted_halts (by rcases V with _ | V <;> rfl))

theorem dead_halts317 : ∀ p, Dead p → halts fm317 (emb317 p) := by
  rintro ⟨V, C⟩ hD
  simp only [Dead] at hD
  subst hD
  simp only [emb317]
  have h := Sz23_694_unofficial_317.ddrain (V) 0 0
  rw [show (0:ℕ)+(V) = (V) from by ring] at h
  exact stepStar_halts h (halted_halts (by rcases V with _ | V <;> rfl))

/-- **#318 halts iff #317 halts.** -/
theorem halts_iff_317 : halts fm c₀ ↔ halts fm317 c317₀ :=
  (Conj.halts_iff_of_stepStar bootstrap).trans
    ((Conj.halts_iff_of_driver drive drive317 dead_halts dead_halts317 (1, 2)).trans
      (Conj.halts_iff_of_stepStar Sz23_694_unofficial_317.bootstrap).symm)

end Sz23_694_unofficial_318
