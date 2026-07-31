import BBfLean.FM
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# sz23_694_unofficial #388: [5/6, 392/55, 77/2, 39/7, 5/13]

Vector representation:
```
-1 -1  1  0  0  0
 3  0 -1  2 -1  0
-1  0  0  1  1  0
 0  1  0 -1  0  1
 0  0  1  0  0 -1
```

This Fractran program doesn't halt.

## Orbit structure

The registers correspond to primes `a=2, b=3, c=5, d=7, e=11, f=13`. From `c₀` the orbit
reaches the canonical family `(0,0,0,B,E,F)` (only the size register `d=B`, the reservoir
`e=E` and the counter `f=F` nonzero). One macro-step maps `(B,E,F) ↦ (4B+5, B+E+2, F+B-1)`:
the size register grows by roughly `×4` per round, so the orbit grows without bound and the
machine never halts. The invariant `1 ≤ B ∧ B+2 ≤ 3E ∧ E ≤ B` is preserved and holds at
the first canonical state `(0,0,0,1,1,0)`, so the family is closed.

Each macro round first loads `B` into `b` via rule `R4` (`d-1, b+1, f+1`), then a single
`R5` sparks `c` (`f-1, c+1`). The bulk is a drain in three interlocking phases captured by
separate lemmas. `rounds` fires the super-round `R2,R1,R1,R1` which removes `3` from `b` per
turn while transferring into `c`/`d` and consuming one unit of `e`; the `b mod 3` remainder
is flushed by `tail1`/`tail2`. Then the counter phase `cdrain` (built from `cdrain_e`, a run
of `R2`, and `cdrain_m`, alternating `R3,R2`) drains `c` fully, and finally `adrain` (rule
`R3` repeated) empties `a` back into `d` and `e`, reaching the next canonical state. All the
inequalities the phases need reduce to the invariant, which is discharged by `omega`.

Author: Claude
Tokens used: 162519
-/

namespace Sz23_694_unofficial_388

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e, f⟩ => some ⟨a, b, c+1, d, e, f⟩
  | ⟨a, b, c+1, d, e+1, f⟩ => some ⟨a+3, b, c, d+2, e, f⟩
  | ⟨a+1, b, c, d, e, f⟩ => some ⟨a, b, c, d+1, e+1, f⟩
  | ⟨a, b, c, d+1, e, f⟩ => some ⟨a, b+1, c, d, e, f+1⟩
  | ⟨a, b, c, d, e, f+1⟩ => some ⟨a, b, c+1, d, e, f⟩
  | _ => none

/-- Phase 1: drain the size register `d` into `b` (and counter `f`) via `R4`. -/
theorem p1 : ∀ D b e f, (⟨0,b,0,D,e,f⟩:Q) [fm]⊢* ⟨0,b+D,0,0,e,f+D⟩ := by
  intro D
  induction D with
  | zero => intro b e f; simp only [Nat.add_zero]; finish
  | succ D ih =>
    intro b e f
    step fm
    rw [show b+(D+1) = (b+1)+D from by ring, show f+(D+1) = (f+1)+D from by ring]
    exact ih (b+1) e (f+1)

/-- Super-round `R2,R1,R1,R1`, iterated `q` times: removes `3q` from `b`, consuming `q`
units of the reservoir `e` and transferring into `c` and `d`. -/
theorem rounds : ∀ q B0 c d e f,
    (⟨0, 3*q+B0, c+1, d, e+q, f⟩:Q) [fm]⊢* ⟨0, B0, c+1+2*q, d+2*q, e, f⟩ := by
  intro q
  induction q with
  | zero => intro B0 c d e f; simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero]; finish
  | succ q ih =>
    intro B0 c d e f
    rw [show 3*(q+1)+B0 = (3*q+B0)+3 from by ring, show e+(q+1) = (e+q)+1 from by ring]
    step fm
    step fm
    step fm
    step fm
    rw [show c+1+2*(q+1) = (c+2)+1+2*q from by ring, show d+2*(q+1) = (d+2)+2*q from by ring]
    exact ih B0 (c+2) (d+2) e f

/-- Flush of a `b ≡ 1 (mod 3)` remainder (`R2,R1`). -/
theorem tail1 : ∀ c d e f, (⟨0,1,c+1,d,e+1,f⟩:Q) [fm]⊢* ⟨2,0,c+1,d+2,e,f⟩ := by
  intro c d e f
  step fm
  step fm
  finish

/-- Flush of a `b ≡ 2 (mod 3)` remainder (`R2,R1,R1`). -/
theorem tail2 : ∀ c d e f, (⟨0,2,c+1,d,e+1,f⟩:Q) [fm]⊢* ⟨1,0,c+2,d+2,e,f⟩ := by
  intro c d e f
  step fm
  step fm
  step fm
  finish

/-- Counter phase, part 1: run `R2` while the reservoir `e` lasts. -/
theorem cdrain_e : ∀ e a m d f, (⟨a,0,e+m,d,e,f⟩:Q) [fm]⊢* ⟨a+3*e,0,m,d+2*e,0,f⟩ := by
  intro e
  induction e with
  | zero => intro a m d f; simp only [Nat.zero_add, Nat.mul_zero, Nat.add_zero]; finish
  | succ e ih =>
    intro a m d f
    rw [show (e+1)+m = (e+m)+1 from by ring]
    step fm
    rw [show a+3*(e+1) = (a+3)+3*e from by ring, show d+2*(e+1) = (d+2)+2*e from by ring]
    exact ih (a+3) m (d+2) f

/-- Counter phase, part 2: with `e = 0`, alternate `R3,R2` to drain `c`. -/
theorem cdrain_m : ∀ m a d f, (⟨a+1,0,m,d,0,f⟩:Q) [fm]⊢* ⟨a+1+2*m,0,0,d+3*m,0,f⟩ := by
  intro m
  induction m with
  | zero => intro a d f; simp only [Nat.mul_zero, Nat.add_zero]; finish
  | succ m ih =>
    intro a d f
    step fm
    step fm
    rw [show a+1+2*(m+1) = (a+2)+1+2*m from by ring, show d+3*(m+1) = (d+3)+3*m from by ring]
    exact ih (a+2) (d+3) f

/-- Full counter drain: from `(a,0,e+m,d,e,f)` (with `a` or `e` positive) drain `c` to `0`. -/
theorem cdrain : ∀ e m a d f, (a ≥ 1 ∨ e ≥ 1) →
    (⟨a,0,e+m,d,e,f⟩:Q) [fm]⊢* ⟨a+3*e+2*m,0,0,d+2*e+3*m,0,f⟩ := by
  intro e m a d f hh
  have h1 := cdrain_e e a m d f
  obtain ⟨a', ha'⟩ : ∃ a', a+3*e = a'+1 := ⟨a+3*e-1, by omega⟩
  have h2 := cdrain_m m a' (d+2*e) f
  rw [← ha'] at h2
  exact stepStar_trans h1 h2

/-- Final phase: empty `a` back into the size register `d` and the reservoir `e` (`R3`). -/
theorem adrain : ∀ A d e f, (⟨A,0,0,d,e,f⟩:Q) [fm]⊢* ⟨0,0,0,d+A,e+A,f⟩ := by
  intro A
  induction A with
  | zero => intro d e f; simp only [Nat.add_zero]; finish
  | succ A ih =>
    intro d e f
    step fm
    rw [show d+(A+1) = (d+1)+A from by ring, show e+(A+1) = (e+1)+A from by ring]
    exact ih (d+1) (e+1) f

/-- Canonical → canonical macro on the invariant region `1 ≤ B`, `B+2 ≤ 3E`, `E ≤ B`. -/
theorem macroStep : ∀ B E F, 1 ≤ B → B+2 ≤ 3*E → E ≤ B →
    (⟨0,0,0,B,E,F⟩:Q) [fm]⊢⁺ ⟨0,0,0,4*B+5, B+E+2, F+B-1⟩ := by
  intro B E F hB hBE hEB
  obtain ⟨B0, rfl⟩ : ∃ B0, B = B0+1 := ⟨B-1, by omega⟩
  have hpre : (⟨0,0,0,B0+1,E,F⟩:Q) [fm]⊢* ⟨0,B0+1,1,0,E,F+B0⟩ := by
    have hp1 := p1 (B0+1) 0 E F
    simp only [Nat.zero_add] at hp1
    rw [show F+(B0+1) = (F+B0)+1 from by ring] at hp1
    refine stepStar_trans hp1 ?_
    step fm; finish
  obtain ⟨q, r, hr3, hBqr⟩ : ∃ q r, r < 3 ∧ B0+1 = 3*q+r :=
    ⟨(B0+1)/3, (B0+1)%3, Nat.mod_lt _ (by omega), (Nat.div_add_mod (B0+1) 3).symm⟩
  obtain ⟨el, hel⟩ : ∃ el, E = q+el := ⟨E-q, by omega⟩
  interval_cases r
  · -- b ≡ 0 (mod 3)
    have hr := rounds q 0 0 0 el (F+B0)
    simp only [Nat.add_zero, Nat.zero_add] at hr
    rw [show (3*q:ℕ) = B0+1 from by omega, show el+q = E from by omega] at hr
    obtain ⟨m, hm⟩ : ∃ m, 1+2*q = el+m := ⟨1+2*q-el, by omega⟩
    have hc := cdrain el m 0 (2*q) (F+B0) (Or.inr (by omega))
    rw [← hm] at hc
    simp only [Nat.zero_add] at hc
    have ha := adrain (3*el+2*m) (2*q+2*el+3*m) 0 (F+B0)
    simp only [Nat.zero_add] at ha
    have hfull := stepStar_trans hpre (stepStar_trans hr (stepStar_trans hc ha))
    rw [show 4*(B0+1)+5 = (2*q+2*el+3*m)+(3*el+2*m) from by omega,
        show (B0+1)+E+2 = 3*el+2*m from by omega,
        show F+(B0+1)-1 = F+B0 from by omega]
    exact stepStar_stepPlus hfull (by intro h; simp only [Prod.mk.injEq] at h; omega)
  · -- b ≡ 1 (mod 3)
    obtain ⟨el', rfl⟩ : ∃ el', el = el'+1 := ⟨el-1, by omega⟩
    have hr := rounds q 1 0 0 (el'+1) (F+B0)
    simp only [Nat.zero_add] at hr
    rw [show 3*q+1 = B0+1 from by omega, show (el'+1)+q = E from by omega] at hr
    have ht := tail1 (2*q) (2*q) el' (F+B0)
    rw [show 2*q+1 = 1+2*q from by ring] at ht
    obtain ⟨m, hm⟩ : ∃ m, 1+2*q = el'+m := ⟨1+2*q-el', by omega⟩
    have hc := cdrain el' m 2 (2*q+2) (F+B0) (Or.inl (by omega))
    rw [← hm] at hc
    have ha := adrain (2+3*el'+2*m) ((2*q+2)+2*el'+3*m) 0 (F+B0)
    simp only [Nat.zero_add] at ha
    have hfull := stepStar_trans hpre (stepStar_trans hr (stepStar_trans ht (stepStar_trans hc ha)))
    rw [show 4*(B0+1)+5 = ((2*q+2)+2*el'+3*m)+(2+3*el'+2*m) from by omega,
        show (B0+1)+E+2 = 2+3*el'+2*m from by omega,
        show F+(B0+1)-1 = F+B0 from by omega]
    exact stepStar_stepPlus hfull (by intro h; simp only [Prod.mk.injEq] at h; omega)
  · -- b ≡ 2 (mod 3)
    obtain ⟨el', rfl⟩ : ∃ el', el = el'+1 := ⟨el-1, by omega⟩
    have hr := rounds q 2 0 0 (el'+1) (F+B0)
    simp only [Nat.zero_add] at hr
    rw [show 3*q+2 = B0+1 from by omega, show (el'+1)+q = E from by omega] at hr
    have ht := tail2 (2*q) (2*q) el' (F+B0)
    rw [show 2*q+1 = 1+2*q from by ring] at ht
    obtain ⟨m, hm⟩ : ∃ m, 2*q+2 = el'+m := ⟨2*q+2-el', by omega⟩
    have hc := cdrain el' m 1 (2*q+2) (F+B0) (Or.inl (by omega))
    rw [← hm] at hc
    have ha := adrain (1+3*el'+2*m) ((2*q+2)+2*el'+3*m) 0 (F+B0)
    simp only [Nat.zero_add] at ha
    have hfull := stepStar_trans hpre (stepStar_trans hr (stepStar_trans ht (stepStar_trans hc ha)))
    rw [show 4*(B0+1)+5 = ((2*q+2)+2*el'+3*m)+(1+3*el'+2*m) from by omega,
        show (B0+1)+E+2 = 1+3*el'+2*m from by omega,
        show F+(B0+1)-1 = F+B0 from by omega]
    exact stepStar_stepPlus hfull (by intro h; simp only [Prod.mk.injEq] at h; omega)

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨0,0,0,1,1,0⟩:Q)) (by execute fm 1)
  apply progress_nonhalt (fm := fm)
    (P := fun q ↦ ∃ B E F, q = (⟨0,0,0,B,E,F⟩:Q) ∧ 1 ≤ B ∧ B+2 ≤ 3*E ∧ E ≤ B)
  · intro q hq
    obtain ⟨B, E, F, rfl, hB, hBE, hEB⟩ := hq
    exact ⟨⟨0,0,0,4*B+5,B+E+2,F+B-1⟩,
      ⟨4*B+5, B+E+2, F+B-1, rfl, by omega, by omega, by omega⟩, macroStep B E F hB hBE hEB⟩
  · exact ⟨1, 1, 0, rfl, by omega, by omega, by omega⟩

end Sz23_694_unofficial_388
