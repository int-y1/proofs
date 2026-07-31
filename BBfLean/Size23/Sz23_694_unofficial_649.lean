import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #649: [9/35, 1/429, 50/3, 11/25, 273/2]

Vector representation:
```
 0  2 -1 -1  0  0
 0 -1  0  0 -1 -1
 1 -1  2  0  0  0
 0  0 -2  0  1  0
-1  1  0  1  0  1
```

This Fractran program doesn't halt.

The reachable orbit funnels into the canonical family `⟨a, 0, a+3f-1, 0, 0, f⟩`
parameterized by a size register `a` and a small carry `f`.  One macro step first
drains register `c` into `e` (rule R4), then trades `a` against `e` while parking the
count in `d` (rules R5/R2), and finally grows a new `c` via an `R3,R1,R1` odometer
before an `R3` chain rebuilds the canonical form.  This multiplies `a` by roughly
`3/2` per macro step while the carry `f` does a bounded `±1` walk: on `c` even
`(a,f) ↦ ((3a+3f+3)/2, f+1)`, on `c` odd `(a,f) ↦ ((3a+3f-6)/2, f-1)` (with small
`f`-boundary variants).  The invariant `f ≥ 1 ∧ a ≥ 3f+3` is preserved by every
macro and keeps `a` positive forever, so the machine never halts.

Author: Claude
Tokens used: 270019
-/

namespace Sz23_694_unofficial_649

def Q := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b, c+1, d+1, e, f⟩ => some ⟨a, b+2, c, d, e, f⟩
  | ⟨a, b+1, c, d, e+1, f+1⟩ => some ⟨a, b, c, d, e, f⟩
  | ⟨a, b+1, c, d, e, f⟩ => some ⟨a+1, b, c+2, d, e, f⟩
  | ⟨a, b, c+2, d, e, f⟩ => some ⟨a, b, c, d, e+1, f⟩
  | ⟨a+1, b, c, d, e, f⟩ => some ⟨a, b+1, c, d+1, e, f+1⟩
  | _ => none

/-!
## Single-step lemmas
-/

/-- R4: drain `c` into `e` (b = d = 0). -/
theorem sR4 (a c e f : ℕ) : (⟨a, 0, c+2, 0, e, f⟩ : Q) [fm]⊢ ⟨a, 0, c, 0, e+1, f⟩ := by simp [fm]
/-- R5 with `c = 0`. -/
theorem sR5 (a d e f : ℕ) : (⟨a+1, 0, 0, d, e, f⟩ : Q) [fm]⊢ ⟨a, 1, 0, d+1, e, f+1⟩ := by simp [fm]
/-- R2 with `c = 0` (any `b`, `d`). -/
theorem sR2 (a b d e f : ℕ) : (⟨a, b+1, 0, d, e+1, f+1⟩ : Q) [fm]⊢ ⟨a, b, 0, d, e, f⟩ := by simp [fm]
/-- R5 in the c-odd opener (`c = 1`, `d = 0`). -/
theorem sR5b (a e f : ℕ) : (⟨a+1, 0, 1, 0, e, f⟩ : Q) [fm]⊢ ⟨a, 1, 1, 1, e, f+1⟩ := by simp [fm]
/-- R1 (top priority). -/
theorem sR1 (a b c d e f : ℕ) : (⟨a, b, c+1, d+1, e, f⟩ : Q) [fm]⊢ ⟨a, b+2, c, d, e, f⟩ := by simp [fm]
/-- R3 with `f = 0`, `c = d = 0`. -/
theorem sR3b (a b e : ℕ) : (⟨a, b+1, 0, 0, e, 0⟩ : Q) [fm]⊢ ⟨a+1, b, 2, 0, e, 0⟩ := by simp [fm]
/-- R3 in the growth super-round (`c = e = 0`). -/
theorem sR3g (X b d h : ℕ) : (⟨X, b+1, 0, d, 0, h⟩ : Q) [fm]⊢ ⟨X+1, b, 2, d, 0, h⟩ := by simp [fm]
/-- R3 in the final chain (`d = e = 0`). -/
theorem sR3c (X b c h : ℕ) : (⟨X, b+1, c, 0, 0, h⟩ : Q) [fm]⊢ ⟨X+1, b, c+2, 0, 0, h⟩ := by simp [fm]

/-!
## Phase primitives
-/

/-- Phase 1: repeated R4 drains `c` into `e`. -/
theorem drain4 : ∀ k a r e f, (⟨a, 0, r+2*k, 0, e, f⟩ : Q) [fm]⊢* ⟨a, 0, r, 0, e+k, f⟩ := by
  intro k; induction' k with k ih <;> intro a r e f
  · exists 0
  · rw [show r+2*(k+1) = (r+2*k)+2 from by ring, show e+(k+1) = (e+1)+k from by ring]
    exact stepStar_trans (step_stepStar (sR4 a (r+2*k) e f)) (ih a r (e+1) f)

/-- Phase 2: repeated (R5,R2) pairs move `e` into `d`. -/
theorem p2 : ∀ k a d e f, (⟨a+k, 0, 0, d, e+k, f⟩ : Q) [fm]⊢* ⟨a, 0, 0, d+k, e, f⟩ := by
  intro k; induction' k with k ih <;> intro a d e f
  · exists 0
  · rw [show a+(k+1) = (a+k)+1 from by ring, show e+(k+1) = (e+k)+1 from by ring,
        show d+(k+1) = (d+1)+k from by ring]
    refine stepStar_trans (step_stepStar (sR5 (a+k) d ((e+k)+1) f)) ?_
    exact stepStar_trans (step_stepStar (sR2 (a+k) 0 (d+1) (e+k) f)) (ih a (d+1) e f)

/-- Growth super-round chain: repeated (R3,R1,R1) drains `d` in steps of 2. -/
theorem drainD : ∀ k X B rem h,
    (⟨X, B+1, 0, rem+2*k, 0, h⟩ : Q) [fm]⊢* ⟨X+k, B+1+3*k, 0, rem, 0, h⟩ := by
  intro k; induction' k with k ih <;> intro X B rem h
  · exists 0
  · rw [show rem+2*(k+1) = (rem+2*k)+2 from by ring, show X+(k+1) = (X+1)+k from by ring,
        show B+1+3*(k+1) = (B+3)+1+3*k from by ring]
    refine stepStar_trans (step_stepStar (sR3g X B ((rem+2*k)+2) h)) ?_
    refine stepStar_trans (step_stepStar (sR1 (X+1) B 1 ((rem+2*k)+1) 0 h)) ?_
    refine stepStar_trans (step_stepStar (sR1 (X+1) (B+2) 0 (rem+2*k) 0 h)) ?_
    exact ih (X+1) (B+3) rem h

/-- Final R3 chain: drains `b` into `a` and `c`. -/
theorem rchain : ∀ B X c0 h, (⟨X, B, c0, 0, 0, h⟩ : Q) [fm]⊢* ⟨X+B, 0, c0+2*B, 0, 0, h⟩ := by
  intro B; induction' B with B ih <;> intro X c0 h
  · exists 0
  · rw [show X+(B+1) = (X+1)+B from by ring, show c0+2*(B+1) = (c0+2)+2*B from by ring]
    exact stepStar_trans (step_stepStar (sR3c X B c0 h)) (ih (X+1) (c0+2) h)

/-- Growth macro: `(A2+2, 0, 0, A2+3g+1, 0, g) ⊢⁺ (3A2+6g+6, 0, 3A2+9g+8, 0, 0, g+1)`. -/
theorem growth (A2 g : ℕ) :
    (⟨A2+2, 0, 0, A2+3*g+1, 0, g⟩ : Q) [fm]⊢⁺ ⟨3*A2+6*g+6, 0, 3*A2+9*g+8, 0, 0, g+1⟩ := by
  refine step_stepStar_stepPlus (sR5 (A2+1) (A2+3*g+1) 0 g) ?_
  rcases Nat.even_or_odd (A2+3*g+2) with ⟨p, hp⟩ | ⟨p, hp⟩
  · -- even: d after R5 is 0+2p
    rw [show (A2+3*g+1)+1 = 0+2*p from by omega]
    refine stepStar_trans (drainD p (A2+1) 0 0 (g+1)) ?_
    refine stepStar_trans (rchain (0+1+3*p) (A2+1+p) 0 (g+1)) ?_
    rw [show (A2+1+p)+(0+1+3*p) = 3*A2+6*g+6 from by omega,
        show (0:ℕ)+2*(0+1+3*p) = 3*A2+9*g+8 from by omega]
    exists 0
  · -- odd: d after R5 is 1+2p
    rw [show (A2+3*g+1)+1 = 1+2*p from by omega]
    refine stepStar_trans (drainD p (A2+1) 0 1 (g+1)) ?_
    rw [show (0:ℕ)+1+3*p = 3*p+1 from by ring]
    refine stepStar_trans (step_stepStar (sR3g (A2+1+p) (3*p) 1 (g+1))) ?_
    refine stepStar_trans (step_stepStar (sR1 (A2+1+p+1) (3*p) 1 0 0 (g+1))) ?_
    refine stepStar_trans (rchain (3*p+2) (A2+1+p+1) 1 (g+1)) ?_
    rw [show (A2+1+p+1)+(3*p+2) = 3*A2+6*g+6 from by omega,
        show (1:ℕ)+2*(3*p+2) = 3*A2+9*g+8 from by omega]
    exists 0

/-!
## Canonical-to-canonical macros

Canonical states are `⟨a, 0, a+3f-1, 0, 0, f⟩`.  The next canonical depends on the
parity of `c = a+3f-1` (equivalently of `a+f`) and, when `c` is odd, on whether
`f = 1`.
-/

/-- `c` even macro. -/
theorem M1_thm (A2 f : ℕ) :
    (⟨2*A2+3*f+3, 0, 2*A2+6*f+2, 0, 0, f⟩ : Q) [fm]⊢⁺
      ⟨3*A2+6*f+6, 0, 3*A2+9*f+8, 0, 0, f+1⟩ := by
  rw [show 2*A2+6*f+2 = 0+2*(A2+3*f+1) from by ring]
  refine stepStar_stepPlus_stepPlus (drain4 (A2+3*f+1) (2*A2+3*f+3) 0 0 f) ?_
  rw [show 2*A2+3*f+3 = (A2+2)+(A2+3*f+1) from by ring]
  refine stepStar_stepPlus_stepPlus (p2 (A2+3*f+1) (A2+2) 0 0 f) ?_
  simp only [Nat.zero_add]
  exact growth A2 f

/-- `c` odd, `f = 1` macro. -/
theorem M3_thm (A3 : ℕ) :
    (⟨2*A3+3, 0, 2*A3+5, 0, 0, 1⟩ : Q) [fm]⊢⁺ ⟨3*A3+6, 0, 3*A3+8, 0, 0, 1⟩ := by
  rw [show 2*A3+5 = 1+2*(A3+2) from by ring]
  refine stepStar_stepPlus_stepPlus (drain4 (A3+2) (2*A3+3) 1 0 1) ?_
  simp only [Nat.zero_add]
  rw [show 2*A3+3 = (2*A3+2)+1 from by ring]
  refine stepStar_stepPlus_stepPlus (step_stepStar (sR5b (2*A3+2) (A3+2) 1)) ?_
  refine stepStar_stepPlus_stepPlus (step_stepStar (sR1 (2*A3+2) 1 0 0 (A3+2) 2)) ?_
  refine stepStar_stepPlus_stepPlus (step_stepStar (sR2 (2*A3+2) 2 0 (A3+1) 1)) ?_
  refine stepStar_stepPlus_stepPlus (step_stepStar (sR2 (2*A3+2) 1 0 A3 0)) ?_
  refine stepStar_stepPlus_stepPlus (step_stepStar (sR3b (2*A3+2) 0 A3)) ?_
  refine stepStar_stepPlus_stepPlus (step_stepStar (sR4 (2*A3+3) 0 A3 0)) ?_
  rw [show A3+1 = 0+(A3+1) from by ring,
      show (2:ℕ)*A3+3 = (A3+2)+(A3+1) from by ring]
  refine stepStar_stepPlus_stepPlus (p2 (A3+1) (A3+2) 0 0 0) ?_
  simp only [Nat.zero_add]
  exact growth A3 0

/-- `c` odd, `f ≥ 2` macro. -/
theorem M2_thm (A2 F : ℕ) :
    (⟨2*A2+3*F+4, 0, 2*A2+6*F+9, 0, 0, F+2⟩ : Q) [fm]⊢⁺
      ⟨3*A2+6*F+6, 0, 3*A2+9*F+8, 0, 0, F+1⟩ := by
  rw [show 2*A2+6*F+9 = 1+2*(A2+3*F+4) from by ring]
  refine stepStar_stepPlus_stepPlus (drain4 (A2+3*F+4) (2*A2+3*F+4) 1 0 (F+2)) ?_
  simp only [Nat.zero_add]
  rw [show 2*A2+3*F+4 = (2*A2+3*F+3)+1 from by ring]
  refine stepStar_stepPlus_stepPlus (step_stepStar (sR5b (2*A2+3*F+3) (A2+3*F+4) (F+2))) ?_
  refine stepStar_stepPlus_stepPlus
    (step_stepStar (sR1 (2*A2+3*F+3) 1 0 0 (A2+3*F+4) (F+3))) ?_
  refine stepStar_stepPlus_stepPlus
    (step_stepStar (sR2 (2*A2+3*F+3) 2 0 (A2+3*F+3) (F+2))) ?_
  refine stepStar_stepPlus_stepPlus
    (step_stepStar (sR2 (2*A2+3*F+3) 1 0 (A2+3*F+2) (F+1))) ?_
  refine stepStar_stepPlus_stepPlus
    (step_stepStar (sR2 (2*A2+3*F+3) 0 0 (A2+3*F+1) F)) ?_
  rw [show A2+3*F+1 = 0+(A2+3*F+1) from by ring,
      show 2*A2+3*F+3 = (A2+2)+(A2+3*F+1) from by ring]
  refine stepStar_stepPlus_stepPlus (p2 (A2+3*F+1) (A2+2) 0 0 F) ?_
  simp only [Nat.zero_add]
  exact growth A2 F

/-!
## Non-halting
-/

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨6, 0, 8, 0, 0, 1⟩ : Q)) (by unfold c₀; execute fm 23)
  apply progress_nonhalt (fun q => ∃ a f, q = (⟨a, 0, a+3*f-1, 0, 0, f⟩ : Q) ∧ 1 ≤ f ∧ 3*f+3 ≤ a)
  · rintro q ⟨a, f, rfl, hf, ha⟩
    rcases Nat.even_or_odd (a+f) with ⟨m, hm⟩ | ⟨m, hm⟩
    · -- a+f even ⇒ c odd
      rcases f with _ | _ | F
      · omega
      · -- f = 1 (M3)
        obtain ⟨A3, rfl⟩ : ∃ A3, a = 2*A3+3 := ⟨(a-3)/2, by omega⟩
        refine ⟨_, ⟨3*A3+6, 1, rfl, by omega, by omega⟩, ?_⟩
        rw [show 2*A3+3+3*1-1 = 2*A3+5 from by omega,
            show 3*A3+6+3*1-1 = 3*A3+8 from by omega]
        exact M3_thm A3
      · -- f = F+2 (M2)
        obtain ⟨A2, rfl⟩ : ∃ A2, a = 2*A2+3*F+4 := ⟨(a-3*F-4)/2, by omega⟩
        refine ⟨_, ⟨3*A2+6*F+6, F+1, rfl, by omega, by omega⟩, ?_⟩
        rw [show 2*A2+3*F+4+3*(F+2)-1 = 2*A2+6*F+9 from by omega,
            show 3*A2+6*F+6+3*(F+1)-1 = 3*A2+9*F+8 from by omega]
        exact M2_thm A2 F
    · -- a+f odd ⇒ c even (M1)
      obtain ⟨A2, rfl⟩ : ∃ A2, a = 2*A2+3*f+3 := ⟨m-2*f-1, by omega⟩
      refine ⟨_, ⟨3*A2+6*f+6, f+1, rfl, by omega, by omega⟩, ?_⟩
      rw [show 2*A2+3*f+3+3*f-1 = 2*A2+6*f+2 from by omega,
          show 3*A2+6*f+6+3*(f+1)-1 = 3*A2+9*f+8 from by omega]
      exact M1_thm A2 f
  · exact ⟨6, 1, by norm_num, by norm_num⟩

end Sz23_694_unofficial_649
