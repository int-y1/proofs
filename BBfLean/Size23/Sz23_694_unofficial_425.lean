import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #425: [5/6, 8/105, 847/2, 3/11, 5/3]

Vector representation:
```
-1 -1  1  0  0
 3 -1 -1 -1  0
-1  0  0  1  2
 0  1  0  0 -1
 0 -1  1  0  0
```

This Fractran program doesn't halt. The register `e` is always exactly `2d`; the
reachable orbit passes through canonical states `(0,0,0,d,2d)` with `d ≥ 1`. Each such
state reaches the next canonical state via a clean piecewise-affine macro (an odometer of
ratio `5/2`): writing `d = 2m+1` (odd) the next value is `d' = 5m+3`, and writing
`d = 2m+2` (even) it is `d' = 5m+6`, i.e. `d' = ⌊5d/2⌋ + 1` in both cases, with
`e' = 2d'` maintained. The macro drains `e` into `b` (rule R4), sweeps `b` into `c` while
decrementing `d` via super-rounds `R2 R1 R1 R1`, and finally drains `c` back into `d,e`
via drain-rounds `R4 R2 R3 R3 R3` (each adds `+2` to `d` and `+5` to `e`, keeping
`e = 2d`). Both next values are again `≥ 1`, so the family is closed and `d` grows without
bound. The only halting states have `a = b = e = 0`, which the orbit never reaches because
every canonical state has `e = 2d ≥ 2 > 0`.

Author: Claude
Tokens used: 93688
-/

namespace Sz23_694_unofficial_425

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b+1, c+1, d+1, e⟩ => some ⟨a+3, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+1, e+2⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | _ => none

/-! ## Elementary step lemmas -/

/-- R4: `e → b`, valid while `a = c = 0` (any `b`). -/
theorem t_R4c0 (b d e : ℕ) : ((0,b,0,d,e+1) : Q) [fm]⊢ (0,b+1,0,d,e) := by
  rcases b with _|b <;> rcases d with _|d <;> rfl

/-- R5: `b → c`, valid while `a = c = e = 0`. -/
theorem t_R5 (b d : ℕ) : ((0,b+1,0,d,0) : Q) [fm]⊢ (0,b,1,d,0) := by
  rcases d with _|d <;> rfl

/-! ## Phase lemmas -/

/-- Phase A: drain `e` (= `E`) into `b`, keeping `a = c = 0`. -/
theorem PHA : ∀ E b d : ℕ, ((0,b,0,d,E) : Q) [fm]⊢* (0,b+E,0,d,0) := by
  intro E; induction' E with E ih <;> intro b d
  · finish
  · refine stepStar_trans (step_stepStar (t_R4c0 b d E)) ?_
    rw [show b+(E+1) = (b+1)+E from by ring]
    exact ih (b+1) d

/-- One super-round `R2 R1 R1 R1`: `b -= 4`, `c += 2`, `d -= 1`. -/
theorem t_SR (b cc D : ℕ) : ((0,b+4,cc+1,D+1,0) : Q) [fm]⊢* (0,b,cc+3,D,0) := by
  step fm; step fm; step fm; step fm; finish

/-- Phase SR: `k` super-rounds. -/
theorem PHSR : ∀ k b cc D : ℕ,
    ((0,b+4*k,cc+1,D+k,0) : Q) [fm]⊢* (0,b,cc+1+2*k,D,0) := by
  intro k; induction' k with k ih <;> intro b cc D
  · simp only [Nat.mul_zero, Nat.add_zero]; finish
  · rw [show b+4*(k+1) = (b+4*k)+4 from by ring, show D+(k+1) = (D+k)+1 from by ring]
    refine stepStar_trans (t_SR (b+4*k) cc (D+k)) ?_
    rw [show cc+1+2*(k+1) = (cc+2)+1+2*k from by ring]
    exact ih b (cc+2) D

/-- Odd tail `R2 R3 R3 R3`: from `b = 1`, drain `a` into `d,e`. -/
theorem t_tailOdd (cc D : ℕ) : ((0,1,cc+1,D+1,0) : Q) [fm]⊢* (0,0,cc,D+3,6) := by
  step fm; step fm; step fm; step fm; finish

/-- Even tail `R2 R1 R1 R3`: from `b = 3`, drain the residual `a = 1`. -/
theorem t_tailEven (cc D : ℕ) : ((0,3,cc+1,D+1,0) : Q) [fm]⊢* (0,0,cc+2,D+1,2) := by
  step fm; step fm; step fm; step fm; finish

/-- One drain-round `R4 R2 R3 R3 R3`: `c -= 1`, `d += 2`, `e += 5`. -/
theorem t_drainRound (cc D E : ℕ) :
    ((0,0,cc+1,D+1,E+1) : Q) [fm]⊢* (0,0,cc,D+3,E+6) := by
  step fm; step fm; step fm; step fm; step fm; finish

/-- Phase D: `n` drain-rounds. -/
theorem PHD : ∀ n cc D E : ℕ,
    ((0,0,cc+n,D+1,E+1) : Q) [fm]⊢* (0,0,cc,D+1+2*n,E+1+5*n) := by
  intro n; induction' n with n ih <;> intro cc D E
  · simp only [Nat.mul_zero, Nat.add_zero]; finish
  · rw [show cc+(n+1) = (cc+n)+1 from by ring]
    refine stepStar_trans (t_drainRound (cc+n) D E) ?_
    have h := ih cc (D+2) (E+5)
    rw [show (D+2)+1 = D+3 from by ring, show (E+5)+1 = E+6 from by ring,
        show (D+2)+1+2*n = D+1+2*(n+1) from by ring,
        show (E+5)+1+5*n = E+1+5*(n+1) from by ring] at h
    exact h

/-! ## Canonical → canonical macros, dispatched on the parity of `d` (`e = 2d`) -/

/-- Odd `d = 2m+1`  ⟶  `d' = 5m+3`. -/
theorem macroOdd (m : ℕ) : ((0,0,0,2*m+1,4*m+2) : Q) [fm]⊢⁺ (0,0,0,5*m+3,10*m+6) := by
  have s1 : ((0,0,0,2*m+1,4*m+2) : Q) [fm]⊢* (0,4*m+2,0,2*m+1,0) := by
    have h := PHA (4*m+2) 0 (2*m+1)
    rw [show 0+(4*m+2) = 4*m+2 from by ring] at h; exact h
  have s2 : ((0,4*m+2,0,2*m+1,0) : Q) [fm]⊢* (0,4*m+1,1,2*m+1,0) := by
    have h := t_R5 (4*m+1) (2*m+1)
    rw [show (4*m+1)+1 = 4*m+2 from by ring] at h; exact step_stepStar h
  have s3 : ((0,4*m+1,1,2*m+1,0) : Q) [fm]⊢* (0,1,2*m+1,m+1,0) := by
    have h := PHSR m 1 0 (m+1)
    rw [show 1+4*m = 4*m+1 from by ring, show (m+1)+m = 2*m+1 from by ring,
        show 0+1+2*m = 2*m+1 from by ring] at h
    exact h
  have s4 : ((0,1,2*m+1,m+1,0) : Q) [fm]⊢* (0,0,2*m,m+3,6) :=
    t_tailOdd (2*m) m
  have s5 : ((0,0,2*m,m+3,6) : Q) [fm]⊢* (0,0,0,5*m+3,10*m+6) := by
    have h := PHD (2*m) 0 (m+2) 5
    rw [show 0+2*m = 2*m from by ring, show (m+2)+1 = m+3 from by ring,
        show 5+1 = 6 from by ring, show (m+2)+1+2*(2*m) = 5*m+3 from by ring,
        show 5+1+5*(2*m) = 10*m+6 from by ring] at h
    exact h
  refine stepStar_stepPlus (stepStar_trans s1 (stepStar_trans s2 (stepStar_trans s3
    (stepStar_trans s4 s5)))) ?_
  intro h; simp only [Prod.mk.injEq] at h; omega

/-- Even `d = 2m+2`  ⟶  `d' = 5m+6`. -/
theorem macroEven (m : ℕ) : ((0,0,0,2*m+2,4*m+4) : Q) [fm]⊢⁺ (0,0,0,5*m+6,10*m+12) := by
  have s1 : ((0,0,0,2*m+2,4*m+4) : Q) [fm]⊢* (0,4*m+4,0,2*m+2,0) := by
    have h := PHA (4*m+4) 0 (2*m+2)
    rw [show 0+(4*m+4) = 4*m+4 from by ring] at h; exact h
  have s2 : ((0,4*m+4,0,2*m+2,0) : Q) [fm]⊢* (0,4*m+3,1,2*m+2,0) := by
    have h := t_R5 (4*m+3) (2*m+2)
    rw [show (4*m+3)+1 = 4*m+4 from by ring] at h; exact step_stepStar h
  have s3 : ((0,4*m+3,1,2*m+2,0) : Q) [fm]⊢* (0,3,2*m+1,m+2,0) := by
    have h := PHSR m 3 0 (m+2)
    rw [show 3+4*m = 4*m+3 from by ring, show (m+2)+m = 2*m+2 from by ring,
        show 0+1+2*m = 2*m+1 from by ring] at h
    exact h
  have s4 : ((0,3,2*m+1,m+2,0) : Q) [fm]⊢* (0,0,2*m+2,m+2,2) := by
    have h := t_tailEven (2*m) (m+1)
    rw [show (m+1)+1 = m+2 from by ring] at h
    exact h
  have s5 : ((0,0,2*m+2,m+2,2) : Q) [fm]⊢* (0,0,0,5*m+6,10*m+12) := by
    have h := PHD (2*m+2) 0 (m+1) 1
    rw [show 0+(2*m+2) = 2*m+2 from by ring, show (m+1)+1 = m+2 from by ring,
        show 1+1 = 2 from by ring, show (m+1)+1+2*(2*m+2) = 5*m+6 from by ring,
        show 1+1+5*(2*m+2) = 10*m+12 from by ring] at h
    exact h
  refine stepStar_stepPlus (stepStar_trans s1 (stepStar_trans s2 (stepStar_trans s3
    (stepStar_trans s4 s5)))) ?_
  intro h; simp only [Prod.mk.injEq] at h; omega

/-! ## Main theorem -/

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (0,0,0,1,2)) (by execute fm 1)
  apply progress_nonhalt (fm := fm) (P := fun q ↦ ∃ d, q = ((0,0,0,d,2*d) : Q) ∧ d ≥ 1)
  · intro q hq
    obtain ⟨d, hqd, hd⟩ := hq
    subst hqd
    rcases (by omega : d % 2 = 0 ∨ d % 2 = 1) with h | h
    · obtain ⟨m, rfl⟩ : ∃ m, d = 2*m+2 := ⟨(d-2)/2, by omega⟩
      refine ⟨(0,0,0,5*m+6,2*(5*m+6)), ⟨5*m+6, rfl, by omega⟩, ?_⟩
      have hmac := macroEven m
      rw [show (2:ℕ)*(2*m+2) = 4*m+4 from by ring, show (2:ℕ)*(5*m+6) = 10*m+12 from by ring]
      exact hmac
    · obtain ⟨m, rfl⟩ : ∃ m, d = 2*m+1 := ⟨d/2, by omega⟩
      refine ⟨(0,0,0,5*m+3,2*(5*m+3)), ⟨5*m+3, rfl, by omega⟩, ?_⟩
      have hmac := macroOdd m
      rw [show (2:ℕ)*(2*m+1) = 4*m+2 from by ring, show (2:ℕ)*(5*m+3) = 10*m+6 from by ring]
      exact hmac
  · exact ⟨1, rfl, by omega⟩

end Sz23_694_unofficial_425
