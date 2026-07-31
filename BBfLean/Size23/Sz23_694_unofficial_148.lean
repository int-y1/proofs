import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #148: [112/15, 3/22, 35/2, 121/7, 3/11]

Vector representation:
```
 4 -1 -1  1  0
-1  1  0  0 -1
-1  0  1  1  0
 0  0  0 -1  2
 0  1  0  0 -1
```

This Fractran program doesn't halt.

## Orbit structure

From `c₀` the orbit reaches the canonical family `C(c,e) = (0,0,c,0,e)` (only
registers `3` and `5` nonzero). Each canonical macro cycle opens up register `1`
(via R5/R1), sweeps `c` into `a`/`d` while consuming `e` (R2/R1 loop), drains the
remaining `e` into `b` (R2 loop), drains `b` back into `a`/`d` (R3/R1 loop), drains
`a` into `c`/`d` (R3 loop), and finally drains `d` into `e` two-at-a-time (R4),
landing on `C(c+2e+1, 8e+2)`. This deterministic two-parameter recurrence keeps
`1 ≤ c ≤ e ≤ 4c` invariant (so every intermediate register stays positive) and
grows without bound, hence the program never halts.

Author: Claude Opus 4.8
Tokens used: 147739
-/

namespace Sz23_694_unofficial_148

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+4, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e+1⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+1, d+1, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c, d, e+2⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b+1, c, d, e⟩
  | _ => none

/-- Opening: R5 then R1 open up register `1`. -/
theorem phase0 : ∀ c e, (⟨0,0,c+1,0,e+1⟩ : Q) [fm]⊢⁺ ⟨4,0,c,1,e⟩ := by
  intro c e; step fm; step fm; finish

/-- Phase A: R2/R1 loop, sweeping `c` into `a`/`d` while consuming `e`. -/
theorem lA : ∀ k a d E, (⟨a+1,0,k,d,E+k⟩ : Q) [fm]⊢* ⟨a+1+3*k,0,0,d+k,E⟩ := by
  intro k; induction k with
  | zero => intro a d E; finish
  | succ k ih =>
    intro a d E
    rw [show E+(k+1) = (E+k)+1 from by ring]
    step fm; step fm
    apply stepStar_trans (ih (a+3) (d+1) E); ring_nf; finish

/-- Phase B: R2 loop draining the rest of `e` into `b`. -/
theorem lB : ∀ m a b d, (⟨a+m,b,0,d,m⟩ : Q) [fm]⊢* ⟨a,b+m,0,d,0⟩ := by
  intro m; induction m with
  | zero => intro a b d; finish
  | succ m ih =>
    intro a b d
    rw [show a+(m+1) = (a+m)+1 from by ring]
    step fm
    apply stepStar_trans (ih a (b+1) d); ring_nf; finish

/-- Phase C: R3/R1 loop draining `b` back into `a`/`d`. -/
theorem lC : ∀ k a d, (⟨a+1,k,0,d,0⟩ : Q) [fm]⊢* ⟨a+1+3*k,0,0,d+2*k,0⟩ := by
  intro k; induction k with
  | zero => intro a d; finish
  | succ k ih =>
    intro a d
    step fm; step fm
    apply stepStar_trans (ih (a+3) (d+2)); ring_nf; finish

/-- Phase D: R3 loop draining `a` into `c`/`d`. -/
theorem lD : ∀ a c d, (⟨a,0,c,d,0⟩ : Q) [fm]⊢* ⟨0,0,c+a,d+a,0⟩ := by
  intro a; induction a with
  | zero => intro c d; finish
  | succ a ih =>
    intro c d
    step fm
    apply stepStar_trans (ih (c+1) (d+1)); ring_nf; finish

/-- Phase E: R4 loop draining `d` into `e` two-at-a-time. -/
theorem lE : ∀ d c e, (⟨0,0,c,d,e⟩ : Q) [fm]⊢* ⟨0,0,c,0,e+2*d⟩ := by
  intro d; induction d with
  | zero => intro c e; finish
  | succ d ih =>
    intro c e
    step fm
    apply stepStar_trans (ih c (e+2)); ring_nf; finish

/-- The canonical macro step `C(c,e) ⊢⁺ C(c+2e+1, 8e+2)`, with the slack of the
`e ≤ 4c` invariant absorbed into `R` (`Q + R = 3C+3`). -/
theorem macroStep (C S R : ℕ) (hR : S + R = 3*C+3) :
    (⟨0,0,C+1,0,S+C+1⟩ : Q) [fm]⊢⁺ ⟨0,0,R+1+3*S,0,2*R+2*C+4+10*S⟩ := by
  have pA : (⟨4,0,C,1,S+C⟩ : Q) [fm]⊢* ⟨3*C+4,0,0,C+1,S⟩ := by
    have h1 := lA C 3 1 S
    rw [show (3:ℕ)+1+3*C = 3*C+4 from by ring, show (1:ℕ)+C = C+1 from by ring,
        show (3:ℕ)+1 = 4 from by ring] at h1
    exact h1
  have pB : (⟨3*C+4,0,0,C+1,S⟩ : Q) [fm]⊢* ⟨R+1,S,0,C+1,0⟩ := by
    have h1 := lB S (R+1) 0 (C+1)
    rw [show (R+1)+S = 3*C+4 from by omega, show (0:ℕ)+S = S from by ring] at h1
    exact h1
  have pC : (⟨R+1,S,0,C+1,0⟩ : Q) [fm]⊢* ⟨R+1+3*S,0,0,C+1+2*S,0⟩ :=
    lC S R (C+1)
  have pD : (⟨R+1+3*S,0,0,C+1+2*S,0⟩ : Q) [fm]⊢* ⟨0,0,R+1+3*S,C+R+2+5*S,0⟩ := by
    have h1 := lD (R+1+3*S) 0 (C+1+2*S)
    rw [show (0:ℕ)+(R+1+3*S) = R+1+3*S from by ring,
        show (C+1+2*S)+(R+1+3*S) = C+R+2+5*S from by ring] at h1
    exact h1
  have pE : (⟨0,0,R+1+3*S,C+R+2+5*S,0⟩ : Q) [fm]⊢* ⟨0,0,R+1+3*S,0,2*R+2*C+4+10*S⟩ := by
    have h1 := lE (C+R+2+5*S) (R+1+3*S) 0
    rw [show (0:ℕ)+2*(C+R+2+5*S) = 2*R+2*C+4+10*S from by ring] at h1
    exact h1
  exact stepPlus_stepStar_stepPlus (phase0 C (S+C))
    (stepStar_trans pA (stepStar_trans pB (stepStar_trans pC (stepStar_trans pD pE))))

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨0,0,1,0,2⟩ : Q)) (by execute fm 2)
  apply progress_nonhalt (fun q ↦ ∃ c e, q = (⟨0,0,c,0,e⟩ : Q) ∧ 1 ≤ c ∧ c ≤ e ∧ e ≤ 4*c)
  · rintro q ⟨c, e, rfl, hc, hce, he⟩
    obtain ⟨C, rfl⟩ : ∃ C, c = C+1 := ⟨c-1, by omega⟩
    obtain ⟨S, rfl⟩ : ∃ S, e = S+C+1 := ⟨e-C-1, by omega⟩
    obtain ⟨R, hR⟩ : ∃ R, S + R = 3*C+3 := ⟨3*C+3-S, by omega⟩
    exact ⟨⟨0,0,R+1+3*S,0,2*R+2*C+4+10*S⟩,
      ⟨R+1+3*S, 2*R+2*C+4+10*S, rfl, by omega, by omega, by omega⟩,
      macroStep C S R hR⟩
  · exact ⟨1, 2, rfl, by omega, by omega, by omega⟩
