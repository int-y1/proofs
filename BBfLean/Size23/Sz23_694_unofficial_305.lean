import BBfLean.FM
import Mathlib.Tactic.Ring
import BBfLean.Size23.Conjugacy
import BBfLean.Size23.Sz23_694_unofficial_304

/-!
# sz23_694_unofficial #305: [4/15, 1/12, 49/3, 33/2, 5/11, 2/7]

Vector representation:
```
 2 -1 -1  0  0
-2 -1  0  0  0
 0 -1  0  2  0
-1  1  0  0  1
 0  0  1  0 -1
 1  0  0 -1  0
```

This Fractran program may be a Cryptid.

It is proven equivalent to #304: `halts_iff_304 : halts fm c₀ ↔ halts fm304 c304₀`.  The two
machines have the same high-level macro table, so this one halts exactly when #304 does and
carries no independent open question.  The analysis of the family — canonical form, growth
engine, and the Collatz-like positivity invariant that is the reason it is a Cryptid —
belongs to #304.

The phase and macro lemmas below are retained only because the equivalence proof needs them
on this side; the `Equivalence with #304` section further down assembles them into a shared
driver.

Author: Claude, Claude Opus 5
-/

namespace Sz23_694_unofficial_305

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+2, b+1, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d+2, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a+1, b, c, d, e⟩
  | _ => none

/-- Opening: `c₀` reaches the first canonical state `(0,0,0,2,1)` (counter `d = 2`,
size `e = 1`, i.e. `e ≡ 1`, `m = 0`) via `R4` then `R3`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 0, 2, 1⟩ : Q) := by
  execute fm 2

/-- Register-transfer (`R5` repeated): move register `e` into `c`. -/
theorem transferR5 : ∀ E C D, (⟨0, 0, C, D, E⟩ : Q) [fm]⊢* ⟨0, 0, C+E, D, 0⟩ := by
  intro E; induction E with
  | zero => intro C D; rw [show C+0 = C from by ring]; finish
  | succ E ih =>
    intro C D
    step fm
    apply stepStar_trans (ih (C+1) D)
    rw [show (C+1)+E = C+(E+1) from by ring]; finish

/-- Growth chain (`R4` then `R1` repeated): with `b = c = 0` growing from `a`, each
unit of register `c` is moved into `a` (net `+1`) while the counter `e` gains one. -/
theorem growth : ∀ N a D e, (⟨a+1, 0, N, D, e⟩ : Q) [fm]⊢* ⟨a+N+1, 0, 0, D, e+N⟩ := by
  intro N; induction N with
  | zero => intro a D e; rw [show a+0+1 = a+1 from by ring, show e+0 = e from by ring]; finish
  | succ N ih =>
    intro a D e
    step fm; step fm
    apply stepStar_trans (ih (a+1) D (e+1))
    rw [show a+1+N+1 = a+(N+1)+1 from by ring, show e+1+N = e+(N+1) from by ring]; finish

/-- Drain super-round (`R4` then `R2`): with `b = c = 0`, every three units of `a`
are consumed while the counter `e` gains one, leaving the remainder `A` in `a`. -/
theorem drain : ∀ q A D e, (⟨A + 3*q, 0, 0, D, e⟩ : Q) [fm]⊢* ⟨A, 0, 0, D, e+q⟩ := by
  intro q; induction q with
  | zero => intro A D e; rw [show A+3*0 = A from by ring, show e+0 = e from by ring]; finish
  | succ q ih =>
    intro A D e
    rw [show A+3*(q+1) = (A+3*q+2)+1 from by ring]
    step fm; step fm
    apply stepStar_trans (ih A D (e+1))
    rw [show (e+1)+q = e+(q+1) from by ring]; finish

/-- Odometer tail for `a = 1` (`R4` then `R3`): `(1,0,0,D,e) ⊢* (0,0,0,D+2,e+1)`. -/
theorem tail1 : ∀ D e, (⟨1, 0, 0, D, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, D+2, e+1⟩ := by
  intro D e; step fm; step fm; finish

/-- Odometer tail for `a = 2` (two `R4,R3` rounds): `(2,0,0,D,e) ⊢* (0,0,0,D+4,e+2)`. -/
theorem tail2 : ∀ D e, (⟨2, 0, 0, D, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, D+4, e+2⟩ := by
  intro D e
  step fm; step fm
  apply stepStar_trans (tail1 (D+2) (e+1))
  rw [show (D+2)+2 = D+4 from by ring, show (e+1)+1 = e+2 from by ring]; finish

/-- Macro-step for `e ≡ 0 (mod 3)`: `(0,0,0,d+1,3m+3) ⊢⁺ (0,0,0,d+2,4m+5)`. -/
theorem macro0 : ∀ m d, (⟨0, 0, 0, d+1, 3*m+3⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, d+2, 4*m+5⟩ := by
  intro m d
  apply stepStar_stepPlus_stepPlus (transferR5 (3*m+3) 0 (d+1))
  rw [show (0:ℕ)+(3*m+3) = 3*m+3 from by ring]
  step fm
  apply stepStar_trans (growth (3*m+3) 0 d 0)
  rw [show (0:ℕ)+(3*m+3)+1 = 1+3*(m+1) from by ring, show (0:ℕ)+(3*m+3) = 3*m+3 from by ring]
  apply stepStar_trans (drain (m+1) 1 d (3*m+3))
  apply stepStar_trans (tail1 d ((3*m+3)+(m+1)))
  rw [show ((3*m+3)+(m+1))+1 = 4*m+5 from by ring]; finish

/-- Macro-step for `e ≡ 1 (mod 3)`: `(0,0,0,d+1,3m+1) ⊢⁺ (0,0,0,d+4,4m+3)`. -/
theorem macro1 : ∀ m d, (⟨0, 0, 0, d+1, 3*m+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, d+4, 4*m+3⟩ := by
  intro m d
  apply stepStar_stepPlus_stepPlus (transferR5 (3*m+1) 0 (d+1))
  rw [show (0:ℕ)+(3*m+1) = 3*m+1 from by ring]
  step fm
  apply stepStar_trans (growth (3*m+1) 0 d 0)
  rw [show (0:ℕ)+(3*m+1)+1 = 2+3*m from by ring, show (0:ℕ)+(3*m+1) = 3*m+1 from by ring]
  apply stepStar_trans (drain m 2 d (3*m+1))
  apply stepStar_trans (tail2 d ((3*m+1)+m))
  rw [show ((3*m+1)+m)+2 = 4*m+3 from by ring]; finish

/-- Macro-step for `e ≡ 2 (mod 3)`: `(0,0,0,d+1,3m+2) ⊢⁺ (0,0,0,d,4m+3)`. -/
theorem macro2 : ∀ m d, (⟨0, 0, 0, d+1, 3*m+2⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, d, 4*m+3⟩ := by
  intro m d
  apply stepStar_stepPlus_stepPlus (transferR5 (3*m+2) 0 (d+1))
  rw [show (0:ℕ)+(3*m+2) = 3*m+2 from by ring]
  step fm
  apply stepStar_trans (growth (3*m+2) 0 d 0)
  rw [show (0:ℕ)+(3*m+2)+1 = 0+3*(m+1) from by ring, show (0:ℕ)+(3*m+2) = 3*m+2 from by ring]
  apply stepStar_trans (drain (m+1) 0 d (3*m+2))
  rw [show (3*m+2)+(m+1) = 4*m+3 from by ring]; finish

/-!
## Equivalence with #304

#305 and #304 are not register relabelings, but their proven macro tables are the *same*
abstract map on `(size, counter)` and their bootstraps land on the same driver state, so a
shared driver compares them (see `BBfLean/Size23/Conjugacy.lean`).  A canonical state with
counter `0` simply drains the size register and dies, on both sides.
-/

/-- Machine #304. -/
abbrev fm304 := Sz23_694_unofficial_304.fm

/-- The start configuration of #304. -/
abbrev c304₀ := Sz23_694_unofficial_304.c₀

/-- The shared abstract driver: `(V, C)` stands for the size `V + 1` together with the
counter `C`, which is the register that can die. -/
def dstep : ℕ × ℕ → ℕ × ℕ := fun p ↦
  if p.1 % 3 = 0 then (4*(p.1/3)+2, p.2 + 3)
  else if p.1 % 3 = 1 then (4*(p.1/3)+2, p.2 - 1)
  else (4*(p.1/3)+4, p.2 + 1)

/-- The driver is dead exactly when the counter has hit `0`. -/
def Dead : ℕ × ℕ → Prop := fun p ↦ p.2 = 0

/-- The driver state as a canonical state of #305. -/
def emb : ℕ × ℕ → Q := fun p ↦ ⟨0, 0, 0, p.2, p.1 + 1⟩

/-- The driver state as a canonical state of #304. -/
def emb304 : ℕ × ℕ → Sz23_694_unofficial_304.Q := fun p ↦ ⟨0, 0, 0, p.1 + 1, p.2⟩

theorem dstep0 (q C : ℕ) : dstep (3*q, C+1) = (4*q+2, C+4) := by
  simp only [dstep]; rw [ite_eq_left (by omega)]
  congr 1
  omega

theorem dstep1 (q C : ℕ) : dstep (3*q+1, C+1) = (4*q+2, C) := by
  simp only [dstep]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  congr 1
  omega

theorem dstep2 (q C : ℕ) : dstep (3*q+2, C+1) = (4*q+4, C+2) := by
  simp only [dstep]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  congr 1
  omega

theorem drive : ∀ p, ¬ Dead p → (emb p) [fm]⊢⁺ (emb (dstep p)) := by
  rintro ⟨V, C⟩ hD
  obtain ⟨C, rfl⟩ : ∃ C', C = C'+1 := ⟨C-1, by simp only [Dead] at hD; omega⟩
  obtain ⟨q, h0 | h1 | h2 ⟩ : ∃ q, V = 3*q ∨ V = 3*q+1 ∨ V = 3*q+2 := ⟨V/3, by omega⟩
  · subst h0
    have h := macro1 q C
    rw [show 4*q+3 = 4*q+2+1 from by ring] at h
    rw [dstep0]
    simpa only [emb] using h
  · subst h1
    have h := macro2 q C
    rw [show 3*q+2 = 3*q+1+1 from by ring, show 4*q+3 = 4*q+2+1 from by ring] at h
    rw [dstep1]
    simpa only [emb] using h
  · subst h2
    have h := macro0 q C
    rw [show 3*q+3 = 3*q+2+1 from by ring, show 4*q+5 = 4*q+4+1 from by ring] at h
    rw [dstep2]
    simpa only [emb] using h

theorem drive304 : ∀ p, ¬ Dead p → (emb304 p) [fm304]⊢⁺ (emb304 (dstep p)) := by
  rintro ⟨V, C⟩ hD
  obtain ⟨C, rfl⟩ : ∃ C', C = C'+1 := ⟨C-1, by simp only [Dead] at hD; omega⟩
  obtain ⟨q, h0 | h1 | h2 ⟩ : ∃ q, V = 3*q ∨ V = 3*q+1 ∨ V = 3*q+2 := ⟨V/3, by omega⟩
  · subst h0
    have h := Sz23_694_unofficial_304.macro1 q C
    rw [show 4*q+3 = 4*q+2+1 from by ring] at h
    rw [dstep0]
    simpa only [emb304] using h
  · subst h1
    have h := Sz23_694_unofficial_304.macro2 q C
    rw [show 3*q+2 = 3*q+1+1 from by ring, show 4*q+3 = 4*q+2+1 from by ring] at h
    rw [dstep1]
    simpa only [emb304] using h
  · subst h2
    have h := Sz23_694_unofficial_304.macro0 q C
    rw [show 3*q+3 = 3*q+2+1 from by ring, show 4*q+5 = 4*q+4+1 from by ring] at h
    rw [dstep2]
    simpa only [emb304] using h

theorem dead_halts : ∀ p, Dead p → halts fm (emb p) := by
  rintro ⟨V, C⟩ hD
  simp only [Dead] at hD
  subst hD
  simp only [emb]
  have h := transferR5 (V + 1) 0 0
  rw [show (0:ℕ)+(V + 1) = (V + 1) from by ring] at h
  exact stepStar_halts h (halted_halts (by rcases V with _ | V <;> rfl))

theorem dead_halts304 : ∀ p, Dead p → halts fm304 (emb304 p) := by
  rintro ⟨V, C⟩ hD
  simp only [Dead] at hD
  subst hD
  simp only [emb304]
  have h := Sz23_694_unofficial_304.transferR5 (V + 1) 0 0
  rw [show (0:ℕ)+(V + 1) = (V + 1) from by ring] at h
  exact stepStar_halts h (halted_halts (by rcases V with _ | V <;> rfl))

/-- **#305 halts iff #304 halts.** -/
theorem halts_iff_304 : halts fm c₀ ↔ halts fm304 c304₀ :=
  (Conj.halts_iff_of_stepStar bootstrap).trans
    ((Conj.halts_iff_of_driver drive drive304 dead_halts dead_halts304 (0, 2)).trans
      (Conj.halts_iff_of_stepStar Sz23_694_unofficial_304.bootstrap).symm)

end Sz23_694_unofficial_305
