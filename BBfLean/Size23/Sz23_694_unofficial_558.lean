import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #558: [77/15, 182/3, 189/143, 5/7, 3/2]

Vector representation:
```
 0 -1 -1  1  1  0
 1 -1  0  1  0  1
 0  3  0  1 -1 -1
 0  0  1 -1  0  0
-1  1  0  0  0  0
```

This Fractran program doesn't halt. The reachable orbit passes through canonical
states `(a,0,0,d,0,f)` with `a ≥ 1`, `d ≥ 1`, `f ≥ 1` and the invariant `d ≤ 3f`,
and each such state reaches the next one via the clean affine macro (ratio `4` in
`d`): `(a,0,0,d,0,f) ⊢⁺ (a+2d, 0,0, 4d+1, 0, d+f+1)`. The macro first transfers `d`
into `c` (`r4`), then drains `c` by an interleaved `r1`/`r3` super-round that consumes
`c` in blocks of three (a residue tail on `d mod 3` closes out the last block), and
finally drains the built-up `e` by an interleaved `r3`/`r2` super-round that rebuilds
`a`, `d` and `f`. The invariant `d ≤ 3f` is exactly the condition that `f` survives
the `c`-drain, and it is preserved (`4d+1 ≤ 3(d+f+1) ⟺ d ≤ 3f+2`), so the family is
closed and `a`, `d`, `f` grow without bound (`d_{n+1}=4d_n+1`). The orbit reaches the
first canonical state `(1,0,0,1,0,1)` after 2 steps and never halts.

Author: Claude
Tokens used: 137125
-/

namespace Sz23_694_unofficial_558

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e, f⟩ => some ⟨a, b, c, d+1, e+1, f⟩
  | ⟨a, b+1, c, d, e, f⟩ => some ⟨a+1, b, c, d+1, e, f+1⟩
  | ⟨a, b, c, d, e+1, f+1⟩ => some ⟨a, b+3, c, d+1, e, f⟩
  | ⟨a, b, c, d+1, e, f⟩ => some ⟨a, b, c+1, d, e, f⟩
  | ⟨a+1, b, c, d, e, f⟩ => some ⟨a, b+1, c, d, e, f⟩
  | _ => none

/-! ## Elementary single-step lemmas -/

/-- `r1`: consume `b`,`c`, produce `d`,`e`. -/
theorem sR1 (a b c d e f : ℕ) : ((a,b+1,c+1,d,e,f) : Q) [fm]⊢ (a,b,c,d+1,e+1,f) := by simp [fm]

/-- `r2` (with `c = 0`): consume `b`, produce `a`,`d`,`f`. -/
theorem sR2 (a b d e f : ℕ) : ((a,b+1,0,d,e,f) : Q) [fm]⊢ (a+1,b,0,d+1,e,f+1) := by simp [fm]

/-- `r3` (with `b = 0`): consume `e`,`f`, produce `b += 3`, `d`. -/
theorem sR3 (a c d e f : ℕ) : ((a,0,c,d,e+1,f+1) : Q) [fm]⊢ (a,3,c,d+1,e,f) := by simp [fm]

/-- `r4` (with `b = 0`, `e = 0`): transfer one unit of `d` into `c`. -/
theorem sr4 (a c d f : ℕ) : ((a,0,c,d+1,0,f) : Q) [fm]⊢ (a,0,c+1,d,0,f) := by simp [fm]

/-- `r5` (with `b = 0`, `d = 0`, `e = 0`): move one unit of `a` into `b`. -/
theorem sR5 (a c f : ℕ) : ((a+1,0,c,0,0,f) : Q) [fm]⊢ (a,1,c,0,0,f) := by simp [fm]

/-! ## Super-rounds -/

/-- Super-round in the `c`-drain: `r1,r3,r1,r1`. Consumes `3` of `c` and `1` of `f`,
grows `d += 4`, `e += 2`, keeps `b = 1`. -/
theorem sroundI (a c d e f : ℕ) : ((a,1,c+3,d,e,f+1) : Q) [fm]⊢* (a,1,c,d+4,e+2,f) := by
  refine stepStar_trans (step_stepStar (sR1 a 0 (c+2) d e (f+1))) ?_
  refine stepStar_trans (step_stepStar (sR3 a (c+2) (d+1) e f)) ?_
  refine stepStar_trans (step_stepStar (sR1 a 2 (c+1) (d+2) e f)) ?_
  exact step_stepStar (sR1 a 1 c (d+3) (e+1) f)

/-- Super-round in the `e`-drain: `r3,r2,r2,r2`. Consumes `1` of `e`, grows `a += 3`,
`d += 4`, `f += 3`, keeps `b = 0`. -/
theorem sroundII (a d e f : ℕ) : ((a,0,0,d,e+1,f+1) : Q) [fm]⊢* (a+3,0,0,d+4,e,f+3) := by
  refine stepStar_trans (step_stepStar (sR3 a 0 d e f)) ?_
  refine stepStar_trans (step_stepStar (sR2 a 2 (d+1) e f)) ?_
  refine stepStar_trans (step_stepStar (sR2 (a+1) 1 (d+2) e (f+1))) ?_
  exact step_stepStar (sR2 (a+2) 0 (d+3) e (f+2))

/-- Residue-`2` tail of the `c`-drain (`c = 2`): `r1,r3,r1`. -/
theorem tailI2 (a d e f : ℕ) : ((a,1,2,d,e,f+1) : Q) [fm]⊢* (a,2,0,d+3,e+1,f) := by
  refine stepStar_trans (step_stepStar (sR1 a 0 1 d e (f+1))) ?_
  refine stepStar_trans (step_stepStar (sR3 a 1 (d+1) e f)) ?_
  exact step_stepStar (sR1 a 2 0 (d+2) e f)

/-! ## Phase chains (by induction) -/

/-- Transfer all of `d` into `c` (`b = 0`, `e = 0`). -/
theorem drainD : ∀ D a c f, ((a,0,c,D,0,f) : Q) [fm]⊢* (a,0,c+D,0,0,f) := by
  intro D; induction' D with D ih <;> intro a c f
  · simp only [Nat.add_zero]; finish
  · have step1 := sr4 a c D f
    have step2 := ih a (c+1) f
    rw [show c+(D+1) = (c+1)+D from by ring]
    exact stepStar_trans (step_stepStar step1) step2

/-- `k` `c`-drain super-rounds. -/
theorem chainI : ∀ k a c d e f, ((a,1,c+3*k,d,e,f+k) : Q) [fm]⊢* (a,1,c,d+4*k,e+2*k,f) := by
  intro k; induction' k with k ih <;> intro a c d e f
  · simp only [Nat.mul_zero, Nat.add_zero]; finish
  · have step1 := sroundI a (c+3*k) d e (f+k)
    have step2 := ih a c (d+4) (e+2) f
    rw [show c+3*(k+1) = (c+3*k)+3 from by ring, show f+(k+1) = (f+k)+1 from by ring,
        show d+4*(k+1) = (d+4)+4*k from by ring, show e+2*(k+1) = (e+2)+2*k from by ring]
    exact stepStar_trans step1 step2

/-- `k` `e`-drain super-rounds. -/
theorem chainII : ∀ k a d e f, ((a,0,0,d,e+k,f+1) : Q) [fm]⊢* (a+3*k,0,0,d+4*k,e,f+1+2*k) := by
  intro k; induction' k with k ih <;> intro a d e f
  · simp only [Nat.mul_zero, Nat.add_zero]; finish
  · have step1 := sroundII a d (e+k) f
    have step2 := ih (a+3) (d+4) e (f+2)
    rw [show e+(k+1) = (e+k)+1 from by ring, show a+3*(k+1) = (a+3)+3*k from by ring,
        show d+4*(k+1) = (d+4)+4*k from by ring, show f+1+2*(k+1) = (f+2)+1+2*k from by ring]
    exact stepStar_trans step1 step2

/-- Drain the leftover `b` via `r2` (with `c = 0`). -/
theorem drainB : ∀ b a d e f, ((a,b,0,d,e,f) : Q) [fm]⊢* (a+b,0,0,d+b,e,f+b) := by
  intro b; induction' b with b ih <;> intro a d e f
  · simp only [Nat.add_zero]; finish
  · have step1 := sR2 a b d e f
    have step2 := ih (a+1) (d+1) e (f+1)
    rw [show a+(b+1) = (a+1)+b from by ring, show d+(b+1) = (d+1)+b from by ring,
        show f+(b+1) = (f+1)+b from by ring]
    exact stepStar_trans (step_stepStar step1) step2

/-! ## The canonical → canonical macros (dispatched on `d mod 3`) -/

/-- Macro for `d = 3k` (`f = k+m`, i.e. `d ≤ 3f`). -/
theorem macroR0 (a k m : ℕ) :
    ((a+1,0,0,3*k,0,k+m) : Q) [fm]⊢⁺ (a+6*k+1,0,0,12*k+1,0,4*k+m+1) := by
  have p1 : ((a+1,0,0,3*k,0,k+m) : Q) [fm]⊢* (a+1,0,3*k,0,0,k+m) := by
    have h := drainD (3*k) (a+1) 0 (k+m); rwa [Nat.zero_add] at h
  have p2 : ((a+1,0,3*k,0,0,k+m) : Q) [fm]⊢ (a,1,3*k,0,0,k+m) := sR5 a (3*k) (k+m)
  have p3 : ((a,1,3*k,0,0,k+m) : Q) [fm]⊢* (a,1,0,4*k,2*k,m) := by
    have h := chainI k a 0 0 0 m
    rw [show (0:ℕ)+3*k = 3*k from by ring, show m+k = k+m from by ring,
        show (0:ℕ)+4*k = 4*k from by ring, show (0:ℕ)+2*k = 2*k from by ring] at h
    exact h
  have p4 : ((a,1,0,4*k,2*k,m) : Q) [fm]⊢* (a+1,0,0,4*k+1,2*k,m+1) := by
    have h := drainB 1 a (4*k) (2*k) m
    rw [show (4*k)+1 = 4*k+1 from by ring] at h; exact h
  have p5 : ((a+1,0,0,4*k+1,2*k,m+1) : Q) [fm]⊢* (a+6*k+1,0,0,12*k+1,0,4*k+m+1) := by
    have h := chainII (2*k) (a+1) (4*k+1) 0 m
    rw [show (0:ℕ)+2*k = 2*k from by ring, show (a+1)+3*(2*k) = a+6*k+1 from by ring,
        show (4*k+1)+4*(2*k) = 12*k+1 from by ring, show m+1+2*(2*k) = 4*k+m+1 from by ring] at h
    exact h
  exact stepStar_stepPlus_stepPlus p1 (step_stepStar_stepPlus p2
    (stepStar_trans p3 (stepStar_trans p4 p5)))

/-- Macro for `d = 3k+1` (`f = k+1+m`, i.e. `d ≤ 3f`). -/
theorem macroR1 (a k m : ℕ) :
    ((a+1,0,0,3*k+1,0,k+1+m) : Q) [fm]⊢⁺ (a+6*k+3,0,0,12*k+5,0,4*k+m+3) := by
  have p1 : ((a+1,0,0,3*k+1,0,k+1+m) : Q) [fm]⊢* (a+1,0,3*k+1,0,0,k+1+m) := by
    have h := drainD (3*k+1) (a+1) 0 (k+1+m); rwa [Nat.zero_add] at h
  have p2 : ((a+1,0,3*k+1,0,0,k+1+m) : Q) [fm]⊢ (a,1,3*k+1,0,0,k+1+m) := sR5 a (3*k+1) (k+1+m)
  have p3 : ((a,1,3*k+1,0,0,k+1+m) : Q) [fm]⊢* (a,1,1,4*k,2*k,m+1) := by
    have h := chainI k a 1 0 0 (m+1)
    rw [show 1+3*k = 3*k+1 from by ring, show (m+1)+k = k+1+m from by ring,
        show (0:ℕ)+4*k = 4*k from by ring, show (0:ℕ)+2*k = 2*k from by ring] at h
    exact h
  have p4 : ((a,1,1,4*k,2*k,m+1) : Q) [fm]⊢ (a,0,0,4*k+1,2*k+1,m+1) := sR1 a 0 0 (4*k) (2*k) (m+1)
  have p5 : ((a,0,0,4*k+1,2*k+1,m+1) : Q) [fm]⊢* (a+6*k+3,0,0,12*k+5,0,4*k+m+3) := by
    have h := chainII (2*k+1) a (4*k+1) 0 m
    rw [show (0:ℕ)+(2*k+1) = 2*k+1 from by ring, show a+3*(2*k+1) = a+6*k+3 from by ring,
        show (4*k+1)+4*(2*k+1) = 12*k+5 from by ring,
        show m+1+2*(2*k+1) = 4*k+m+3 from by ring] at h
    exact h
  exact stepStar_stepPlus_stepPlus p1 (step_stepStar_stepPlus p2
    (stepStar_trans p3 (stepStar_trans (step_stepStar p4) p5)))

/-- Macro for `d = 3k+2` (`f = k+1+m`, i.e. `d ≤ 3f`). -/
theorem macroR2 (a k m : ℕ) :
    ((a+1,0,0,3*k+2,0,k+1+m) : Q) [fm]⊢⁺ (a+6*k+5,0,0,12*k+9,0,4*k+m+4) := by
  have p1 : ((a+1,0,0,3*k+2,0,k+1+m) : Q) [fm]⊢* (a+1,0,3*k+2,0,0,k+1+m) := by
    have h := drainD (3*k+2) (a+1) 0 (k+1+m); rwa [Nat.zero_add] at h
  have p2 : ((a+1,0,3*k+2,0,0,k+1+m) : Q) [fm]⊢ (a,1,3*k+2,0,0,k+1+m) := sR5 a (3*k+2) (k+1+m)
  have p3 : ((a,1,3*k+2,0,0,k+1+m) : Q) [fm]⊢* (a,1,2,4*k,2*k,m+1) := by
    have h := chainI k a 2 0 0 (m+1)
    rw [show 2+3*k = 3*k+2 from by ring, show (m+1)+k = k+1+m from by ring,
        show (0:ℕ)+4*k = 4*k from by ring, show (0:ℕ)+2*k = 2*k from by ring] at h
    exact h
  have p4 : ((a,1,2,4*k,2*k,m+1) : Q) [fm]⊢* (a,2,0,4*k+3,2*k+1,m) := tailI2 a (4*k) (2*k) m
  have p5 : ((a,2,0,4*k+3,2*k+1,m) : Q) [fm]⊢* (a+2,0,0,4*k+5,2*k+1,m+2) := by
    have h := drainB 2 a (4*k+3) (2*k+1) m
    rw [show (4*k+3)+2 = 4*k+5 from by ring, show m+2 = m+2 from by ring] at h; exact h
  have p6 : ((a+2,0,0,4*k+5,2*k+1,m+2) : Q) [fm]⊢* (a+6*k+5,0,0,12*k+9,0,4*k+m+4) := by
    have h := chainII (2*k+1) (a+2) (4*k+5) 0 (m+1)
    rw [show (0:ℕ)+(2*k+1) = 2*k+1 from by ring, show (m+1)+1 = m+2 from by ring,
        show (a+2)+3*(2*k+1) = a+6*k+5 from by ring,
        show (4*k+5)+4*(2*k+1) = 12*k+9 from by ring,
        show (m+1)+1+2*(2*k+1) = 4*k+m+4 from by ring] at h
    exact h
  exact stepStar_stepPlus_stepPlus p1 (step_stepStar_stepPlus p2
    (stepStar_trans p3 (stepStar_trans p4 (stepStar_trans p5 p6))))

/-! ## Main theorem -/

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (1,0,0,1,0,1)) (by execute fm 2)
  apply progress_nonhalt (fm := fm)
    (P := fun q ↦ ∃ A D F : ℕ, q = ((A,0,0,D,0,F) : Q) ∧
      1 ≤ A ∧ 1 ≤ D ∧ 1 ≤ F ∧ D ≤ 3*F)
  · intro q hq
    obtain ⟨A, D, F, rfl, hA, hD, hF, hDF⟩ := hq
    obtain ⟨a, rfl⟩ : ∃ a, A = a+1 := ⟨A-1, by omega⟩
    have h3 : D % 3 = 0 ∨ D % 3 = 1 ∨ D % 3 = 2 := by omega
    rcases h3 with h | h | h
    · obtain ⟨k, rfl⟩ : ∃ k, D = 3*k := ⟨D/3, by omega⟩
      obtain ⟨m, rfl⟩ : ∃ m, F = k+m := ⟨F-k, by omega⟩
      exact ⟨(a+6*k+1,0,0,12*k+1,0,4*k+m+1), ⟨a+6*k+1, 12*k+1, 4*k+m+1,
        rfl, by omega, by omega, by omega, by omega⟩, macroR0 a k m⟩
    · obtain ⟨k, rfl⟩ : ∃ k, D = 3*k+1 := ⟨D/3, by omega⟩
      obtain ⟨m, rfl⟩ : ∃ m, F = k+1+m := ⟨F-(k+1), by omega⟩
      exact ⟨(a+6*k+3,0,0,12*k+5,0,4*k+m+3), ⟨a+6*k+3, 12*k+5, 4*k+m+3,
        rfl, by omega, by omega, by omega, by omega⟩, macroR1 a k m⟩
    · obtain ⟨k, rfl⟩ : ∃ k, D = 3*k+2 := ⟨D/3, by omega⟩
      obtain ⟨m, rfl⟩ : ∃ m, F = k+1+m := ⟨F-(k+1), by omega⟩
      exact ⟨(a+6*k+5,0,0,12*k+9,0,4*k+m+4), ⟨a+6*k+5, 12*k+9, 4*k+m+4,
        rfl, by omega, by omega, by omega, by omega⟩, macroR2 a k m⟩
  · exact ⟨1, 1, 1, rfl, by omega, by omega, by omega, by omega⟩

end Sz23_694_unofficial_558
