import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #117: [1/6, 9/35, 25/3, 11/5, 28/11, 5/2]

Vector representation:
```
-1 -1  0  0  0
 0  2 -1 -1  0
 0 -1  2  0  0
 0  0 -1  0  1
 2  0  0  1 -1
-1  0  1  0  0
```

This Fractran program doesn't halt.

The canonical family is `(0,0,0,0,e)` (only the `e` register set). From such a state
the `R5` rule pumps `e` into `(2e,0,0,e,0)`; an `R6,R2,R1,R1` super-round then drains
`(a,d)` by `(3,1)` per round down to a small remainder selected by `e mod 3`; a short
tail feeds the leftover into a `b/c` drain governed by the conserved quantity
`2b+c+3d`, which is finally folded back into `e` by `R4`. The net effect on the size
register is `e ↦ e+1` when `e ≡ 1 (mod 3)` and `e ↦ e+2` when `e ≡ 2 (mod 3)`, so `e`
walks through exactly the integers not divisible by 3 (1,2,4,5,7,8,10,...), growing
without bound. The value of `e` is never `0 (mod 3)`, so the two macros form a complete
canonical→canonical transition table and the machine runs forever.

Author: Claude Opus 4.8
Tokens used: 132658
-/

namespace Sz23_694_unofficial_117

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c+2, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a+2, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | _ => none

/-- Phase A (`R5` repeated): with `b = c = 0`, pump `e` into `a` and `d`. -/
theorem phaseA : ∀ e a d, (⟨a, 0, 0, d, e⟩ : Q) [fm]⊢* ⟨a+2*e, 0, 0, d+e, 0⟩ := by
  intro e; induction e with
  | zero => intro a d; rw [show a+2*0 = a from by ring, show d+0 = d from by ring]; finish
  | succ e ih =>
    intro a d
    step fm
    apply stepStar_trans (ih (a+2) (d+1))
    rw [show (a+2)+2*e = a+2*(e+1) from by ring, show (d+1)+e = d+(e+1) from by ring]; finish

/-- Phase B (`R6,R2,R1,R1` super-round repeated): each round removes `3` from `a` and
`1` from `d`. -/
theorem phaseB : ∀ k A D, (⟨A+3*k, 0, 0, D+k, 0⟩ : Q) [fm]⊢* ⟨A, 0, 0, D, 0⟩ := by
  intro k; induction k with
  | zero => intro A D; rw [show A+3*0 = A from by ring, show D+0 = D from by ring]; finish
  | succ k ih =>
    intro A D
    rw [show A+3*(k+1) = (A+3*k)+3 from by ring, show D+(k+1) = (D+k)+1 from by ring]
    step fm
    step fm
    step fm
    step fm
    exact ih A D

/-- Phase C, branch `e ≡ 1`: the `R6,R2,R1,R1` tail from remainder `a = 2`. -/
theorem phaseC1 : ∀ D, (⟨2, 0, 0, D+1, 0⟩ : Q) [fm]⊢* ⟨0, 0, 2, D, 0⟩ := by
  intro D
  step fm
  step fm
  step fm
  step fm
  finish

/-- Phase C, branch `e ≡ 2`: the `R6,R2` tail from remainder `a = 1`. -/
theorem phaseC2 : ∀ D, (⟨1, 0, 0, D+1, 0⟩ : Q) [fm]⊢* ⟨0, 2, 0, D, 0⟩ := by
  intro D
  step fm
  step fm
  finish

/-- Middle drain (`R2`/`R3` only): with `a = e = 0`, the conserved quantity `2b+c+3d`
is folded entirely into `c`. The safety condition `b ≥ 1 ∨ c ≥ 1 ∨ d = 0` is preserved
and rules out the only stuck configuration `(0,0,0,d,0)` with `d ≥ 1`. -/
theorem drain : ∀ N, ∀ b c d, 3*d+b = N → (b ≥ 1 ∨ c ≥ 1 ∨ d = 0) →
    (⟨0, b, c, d, 0⟩ : Q) [fm]⊢* ⟨0, 0, 2*b+c+3*d, 0, 0⟩ := by
  intro N
  induction' N using Nat.strongRecOn with N ih
  intro b c d hN hsafe
  rcases c with _ | c'
  · rcases b with _ | b'
    · have hd0 : d = 0 := by omega
      subst hd0
      rw [show 2*0+0+3*0 = 0 from by ring]; finish
    · step fm
      rw [show 2*(b'+1)+0+3*d = 2*b'+2+3*d from by ring]
      exact ih (3*d+b') (by omega) b' 2 d (by omega) (Or.inr (Or.inl (by omega)))
  · rcases d with _ | d'
    · rcases b with _ | b'
      · rw [show 2*0+(c'+1)+3*0 = c'+1 from by ring]; finish
      · step fm
        rw [show 2*(b'+1)+(c'+1)+3*0 = 2*b'+(c'+3)+3*0 from by ring]
        exact ih (3*0+b') (by omega) b' (c'+3) 0 (by omega) (Or.inr (Or.inl (by omega)))
    · step fm
      rw [show 2*b+(c'+1)+3*(d'+1) = 2*(b+2)+c'+3*d' from by ring]
      exact ih (3*d'+(b+2)) (by omega) (b+2) c' d' (by omega) (Or.inl (by omega))

/-- Phase E (`R4` repeated): fold `c` back into `e`. -/
theorem phaseE : ∀ c e, (⟨0, 0, c, 0, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, 0, e+c⟩ := by
  intro c; induction c with
  | zero => intro e; rw [show e+0 = e from by ring]; finish
  | succ c ih =>
    intro e
    step fm
    apply stepStar_trans (ih (e+1))
    rw [show (e+1)+c = e+(c+1) from by ring]; finish

/-- Macro for `e = 3m+1`: `(0,0,0,0,3m+1) ⊢⁺ (0,0,0,0,3m+2)`. -/
theorem macro1 : ∀ m, (⟨0, 0, 0, 0, 3*m+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 0, 3*m+2⟩ := by
  intro m
  step fm
  apply stepStar_trans (phaseA (3*m) 2 1)
  rw [show 2+2*(3*m) = 2+3*(2*m) from by ring, show 1+3*m = (m+1)+2*m from by ring]
  apply stepStar_trans (phaseB (2*m) 2 (m+1))
  apply stepStar_trans (phaseC1 m)
  apply stepStar_trans (drain (3*m) 0 2 m (by omega) (by omega))
  rw [show 2*0+2+3*m = 3*m+2 from by ring]
  apply stepStar_trans (phaseE (3*m+2) 0)
  rw [show 0+(3*m+2) = 3*m+2 from by ring]; finish

/-- Macro for `e = 3m+2`: `(0,0,0,0,3m+2) ⊢⁺ (0,0,0,0,3m+4)`. -/
theorem macro2 : ∀ m, (⟨0, 0, 0, 0, 3*m+2⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 0, 3*m+4⟩ := by
  intro m
  step fm
  apply stepStar_trans (phaseA (3*m+1) 2 1)
  rw [show 2+2*(3*m+1) = 1+3*(2*m+1) from by ring,
      show 1+(3*m+1) = (m+1)+(2*m+1) from by ring]
  apply stepStar_trans (phaseB (2*m+1) 1 (m+1))
  apply stepStar_trans (phaseC2 m)
  apply stepStar_trans (drain (3*m+2) 2 0 m (by omega) (by omega))
  rw [show 2*2+0+3*m = 3*m+4 from by ring]
  apply stepStar_trans (phaseE (3*m+4) 0)
  rw [show 0+(3*m+4) = 3*m+4 from by ring]; finish

/-- Invariant: a canonical state `(0,0,0,0,e)` with `e ≢ 0 (mod 3)`. -/
def P : Q → Prop := fun q ↦ ∃ e, q = (⟨0, 0, 0, 0, e⟩ : Q) ∧ (e % 3 = 1 ∨ e % 3 = 2)

/-- The two macros form a complete canonical→canonical transition table. -/
theorem progress : ∀ q, P q → ∃ q', P q' ∧ q [fm]⊢⁺ q' := by
  intro q hq
  obtain ⟨e, rfl, hr⟩ := hq
  rcases hr with h | h
  · obtain ⟨m, rfl⟩ : ∃ m, e = 3*m+1 := ⟨e/3, by omega⟩
    exact ⟨⟨0, 0, 0, 0, 3*m+2⟩, ⟨3*m+2, rfl, Or.inr (by omega)⟩, macro1 m⟩
  · obtain ⟨m, rfl⟩ : ∃ m, e = 3*m+2 := ⟨e/3, by omega⟩
    exact ⟨⟨0, 0, 0, 0, 3*m+4⟩, ⟨3*m+4, rfl, Or.inl (by omega)⟩, macro2 m⟩

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨0, 0, 0, 0, 1⟩ : Q)) (by execute fm 2)
  exact progress_nonhalt P progress ⟨1, rfl, Or.inl (by omega)⟩
