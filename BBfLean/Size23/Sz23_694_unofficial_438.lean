import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #438: [56/15, 63/22, 65/2, 11/7, 3/13]

Vector representation:
```
 3 -1 -1  1  0  0
-1  2  0  1 -1  0
-1  0  1  0  0  1
 0  0  0 -1  1  0
 0  1  0  0  0 -1
```

This Fractran program doesn't halt. The reachable orbit passes through canonical
states `(a,0,0,d,0,f)` satisfying the band invariant `d+1 ≤ a ≤ 2d+1`, and each such
state reaches the next canonical state via a clean subtraction-free affine macro
`(a,0,0,d,0,f) ⊢⁺ (a+3d+2, 0,0, 3d+1, 0, f+2d)`. The macro drains `a` into `c`/`f`
(rule R3), moves `d` into `e` (R4), then runs an interleaved multiply phase: an
opening `R5,R1`, a block of `(R2,R1,R1)` super-rounds, an optional `R2,R1` bridge, a
run of consecutive `R2`'s and finally `(R3,R1)` pairs that drain the buffer. The band
`d+1 ≤ a ≤ 2d+1` is preserved (`d' = 3d+1`, `a' = a+3d+2` give `d'+1 ≤ a' ≤ 2d'+1`),
holds at `c₀ = (1,0,0,0,0,0)` (`a=1,d=0`), and forces `d` to grow like `3^n`, so the
orbit never halts.

Author: Claude
Tokens used: 156953
-/

namespace Sz23_694_unofficial_438

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e, f⟩ => some ⟨a+3, b, c, d+1, e, f⟩
  | ⟨a+1, b, c, d, e+1, f⟩ => some ⟨a, b+2, c, d+1, e, f⟩
  | ⟨a+1, b, c, d, e, f⟩ => some ⟨a, b, c+1, d, e, f+1⟩
  | ⟨a, b, c, d+1, e, f⟩ => some ⟨a, b, c, d, e+1, f⟩
  | ⟨a, b, c, d, e, f+1⟩ => some ⟨a, b+1, c, d, e, f⟩
  | _ => none

/-! ## Elementary step lemmas -/

/-- R3 single step: drain one from `a` into `c` and `f`. -/
theorem t_r3 (a c d f : ℕ) : ((a+1,0,c,d,0,f) : Q) [fm]⊢* (a,0,c+1,d,0,f+1) := by
  step fm; finish

/-- R4 single step: move one from `d` into `e`. -/
theorem t_r4 (c d e f : ℕ) : ((0,0,c,d+1,e,f) : Q) [fm]⊢* (0,0,c,d,e+1,f) := by
  step fm; finish

/-- Opening `R5,R1`: create a `b`, then fire `R1`. -/
theorem t_open (C E F : ℕ) : ((0,0,C+1,0,E,F+1) : Q) [fm]⊢* (3,0,C,1,E,F) := by
  step fm; step fm; finish

/-- Super-round `R2,R1,R1`: consume 2 from `c`, 1 from `e`, add 5 to `a`, 3 to `d`. -/
theorem t_round (a c d e f : ℕ) : ((a+1,0,c+2,d,e+1,f) : Q) [fm]⊢* (a+6,0,c,d+3,e,f) := by
  step fm; step fm; step fm; finish

/-- Consecutive `R2` (with `c=0`): consume one `e`, add 2 to `b`. -/
theorem t_r2 (A b d e f : ℕ) : ((A+1,b,0,d,e+1,f) : Q) [fm]⊢* (A,b+2,0,d+1,e,f) := by
  step fm; finish

/-- Buffer drain `R3,R1` (with `c=0`): consume one `b`, add 2 to `a`, 1 to `d`, 1 to `f`. -/
theorem t_r3r1 (a b d f : ℕ) : ((a+1,b+1,0,d,0,f) : Q) [fm]⊢* (a+3,b,0,d+1,0,f+1) := by
  step fm; step fm; finish

/-- Bridge `R2,R1` (with `c=1`): consume one `e`, clear the `c`, leave `b=1`. -/
theorem t_bridge (a d e f : ℕ) : ((a+1,0,1,d,e+1,f) : Q) [fm]⊢* (a+3,1,0,d+2,e,f) := by
  step fm; step fm; finish

/-! ## Phase lemmas -/

/-- Phase A: drain all of `a` into `c` (`+1` each) and `f` (`+1` each). -/
theorem phaseA : ∀ a c d f, ((a,0,c,d,0,f) : Q) [fm]⊢* (0,0,c+a,d,0,f+a) := by
  intro a; induction' a with a ih <;> intro c d f
  · simp only [Nat.add_zero]; finish
  · refine stepStar_trans (t_r3 a c d f) ?_
    rw [show c+(a+1) = (c+1)+a from by ring, show f+(a+1) = (f+1)+a from by ring]
    exact ih (c+1) d (f+1)

/-- Phase B: move all of `d` into `e`. -/
theorem phaseB : ∀ d c e f, ((0,0,c,d,e,f) : Q) [fm]⊢* (0,0,c,0,e+d,f) := by
  intro d; induction' d with d ih <;> intro c e f
  · simp only [Nat.add_zero]; finish
  · refine stepStar_trans (t_r4 c d e f) ?_
    rw [show e+(d+1) = (e+1)+d from by ring]
    exact ih c (e+1) f

/-- Super-rounds: `k` copies of `(R2,R1,R1)`. -/
theorem ROUNDS : ∀ k a c d e f,
    ((a+1,0,c+2*k,d,e+k,f) : Q) [fm]⊢* (a+1+5*k,0,c,d+3*k,e,f) := by
  intro k; induction' k with k ih <;> intro a c d e f
  · simp only [Nat.mul_zero, Nat.add_zero]; finish
  · rw [show c+2*(k+1) = (c+2*k)+2 from by ring, show e+(k+1) = (e+k)+1 from by ring]
    refine stepStar_trans (t_round a (c+2*k) d (e+k) f) ?_
    rw [show a+1+5*(k+1) = (a+5)+1+5*k from by ring, show d+3*(k+1) = (d+3)+3*k from by ring]
    exact ih (a+5) c (d+3) e f

/-- `R2` drain: `m` copies of consecutive `R2` (with `c=0`). -/
theorem R2DRAIN : ∀ m a b d e f,
    ((a+m,b,0,d,e+m,f) : Q) [fm]⊢* (a,b+2*m,0,d+m,e,f) := by
  intro m; induction' m with m ih <;> intro a b d e f
  · simp only [Nat.add_zero, Nat.mul_zero]; finish
  · rw [show a+(m+1) = (a+m)+1 from by ring, show e+(m+1) = (e+m)+1 from by ring]
    refine stepStar_trans (t_r2 (a+m) b d (e+m) f) ?_
    rw [show b+2*(m+1) = (b+2)+2*m from by ring, show d+(m+1) = (d+1)+m from by ring]
    exact ih a (b+2) (d+1) e f

/-- Buffer drain: `s` copies of `(R3,R1)` (with `c=0`). -/
theorem R3R1DRAIN : ∀ s a b d f,
    ((a+1,b+s,0,d,0,f) : Q) [fm]⊢* (a+1+2*s,b,0,d+s,0,f+s) := by
  intro s; induction' s with s ih <;> intro a b d f
  · simp only [Nat.add_zero, Nat.mul_zero]; finish
  · rw [show b+(s+1) = (b+s)+1 from by ring]
    refine stepStar_trans (t_r3r1 a (b+s) d f) ?_
    rw [show a+1+2*(s+1) = (a+2)+1+2*s from by ring, show d+(s+1) = (d+1)+s from by ring,
        show f+(s+1) = (f+1)+s from by ring]
    exact ih (a+2) b (d+1) (f+1)

/-! ## Canonical → canonical macro -/

/-- The affine macro on canonical states, valid on the band `d+1 ≤ a ≤ 2d+1`. -/
theorem macroStep (a d f : ℕ) (h1 : d+1 ≤ a) (h2 : a ≤ 2*d+1) :
    ((a,0,0,d,0,f) : Q) [fm]⊢⁺ (a+3*d+2, 0,0, 3*d+1, 0, f+2*d) := by
  -- phases A and B
  have hA : ((a,0,0,d,0,f) : Q) [fm]⊢* (0,0,a,d,0,f+a) := by
    have h := phaseA a 0 d f; rwa [show (0:ℕ)+a = a from by ring] at h
  have hB : ((0,0,a,d,0,f+a) : Q) [fm]⊢* (0,0,a,0,d,f+a) := by
    have h := phaseB d a 0 (f+a); rwa [show (0:ℕ)+d = d from by ring] at h
  have hAB := stepStar_trans hA hB
  by_cases hpar : a % 2 = 0
  · -- even: a = 2r+2, d = r+1+u, 0 ≤ u ≤ r
    obtain ⟨r, rfl⟩ : ∃ r, a = 2*r+2 := ⟨a/2 - 1, by omega⟩
    obtain ⟨u, rfl⟩ : ∃ u, d = r+1+u := ⟨d - (r+1), by omega⟩
    have hu : u ≤ r := by omega
    -- phase C chain
    have s0 : ((0,0,2*r+2,0,r+1+u,f+(2*r+2)) : Q) [fm]⊢* (3,0,2*r+1,1,r+1+u,f+(2*r+1)) := by
      have h := t_open (2*r+1) (r+1+u) (f+(2*r+1))
      rwa [show (2*r+1)+1 = 2*r+2 from by ring, show (f+(2*r+1))+1 = f+(2*r+2) from by ring] at h
    have s1 : ((3,0,2*r+1,1,r+1+u,f+(2*r+1)) : Q) [fm]⊢* (5*r+3,0,1,3*r+1,1+u,f+(2*r+1)) := by
      have h := ROUNDS r 2 1 1 (1+u) (f+(2*r+1))
      rw [show (1+u)+r = r+1+u from by ring, show 1+2*r = 2*r+1 from by ring,
          show 2+1+5*r = 5*r+3 from by ring, show 1+3*r = 3*r+1 from by ring] at h
      exact h
    have s2 : ((5*r+3,0,1,3*r+1,1+u,f+(2*r+1)) : Q) [fm]⊢* (5*r+5,1,0,3*r+3,u,f+(2*r+1)) := by
      have h := t_bridge (5*r+2) (3*r+1) u (f+(2*r+1))
      rw [show (5*r+2)+1 = 5*r+3 from by ring, show u+1 = 1+u from by ring,
          show (5*r+2)+3 = 5*r+5 from by ring, show (3*r+1)+2 = 3*r+3 from by ring] at h
      exact h
    have s3 : ((5*r+5,1,0,3*r+3,u,f+(2*r+1)) : Q) [fm]⊢* (5*r+5-u,1+2*u,0,3*r+3+u,0,f+(2*r+1)) := by
      have h := R2DRAIN u (5*r+5-u) 1 (3*r+3) 0 (f+(2*r+1))
      rw [show (5*r+5-u)+u = 5*r+5 from by omega, show (0:ℕ)+u = u from by ring,
          show (1:ℕ)+2*u = 1+2*u from by ring, show (3*r+3)+u = 3*r+3+u from by ring] at h
      exact h
    have s4 : ((5*r+5-u,1+2*u,0,3*r+3+u,0,f+(2*r+1)) : Q) [fm]⊢*
        (5*r+7+3*u,0,0,3*r+4+3*u,0,f+(2*r+2)+2*u) := by
      have h := R3R1DRAIN (1+2*u) (5*r+4-u) 0 (3*r+3+u) (f+(2*r+1))
      rw [show (5*r+4-u)+1 = 5*r+5-u from by omega, show (0:ℕ)+(1+2*u) = 1+2*u from by ring,
          show 5*r+5-u+2*(1+2*u) = 5*r+7+3*u from by omega,
          show (3*r+3+u)+(1+2*u) = 3*r+4+3*u from by ring,
          show (f+(2*r+1))+(1+2*u) = f+(2*r+2)+2*u from by ring] at h
      exact h
    have hC := stepStar_trans s0 (stepStar_trans s1 (stepStar_trans s2 (stepStar_trans s3 s4)))
    have hFull := stepStar_trans hAB hC
    rw [show 2*r+2+3*(r+1+u)+2 = 5*r+7+3*u from by ring,
        show 3*(r+1+u)+1 = 3*r+4+3*u from by ring,
        show f+2*(r+1+u) = f+(2*r+2)+2*u from by ring]
    exact stepStar_stepPlus hFull (by intro h; simp only [Prod.mk.injEq] at h; omega)
  · -- odd: a = 2r+1, d = r+t, 0 ≤ t ≤ r
    obtain ⟨r, rfl⟩ : ∃ r, a = 2*r+1 := ⟨a/2, by omega⟩
    obtain ⟨t, rfl⟩ : ∃ t, d = r+t := ⟨d - r, by omega⟩
    have ht : t ≤ r := by omega
    have s0 : ((0,0,2*r+1,0,r+t,f+(2*r+1)) : Q) [fm]⊢* (3,0,2*r,1,r+t,f+(2*r)) := by
      have h := t_open (2*r) (r+t) (f+(2*r))
      rwa [show (2*r)+1 = 2*r+1 from by ring, show (f+(2*r))+1 = f+(2*r+1) from by ring] at h
    have s1 : ((3,0,2*r,1,r+t,f+(2*r)) : Q) [fm]⊢* (5*r+3,0,0,3*r+1,t,f+(2*r)) := by
      have h := ROUNDS r 2 0 1 t (f+(2*r))
      rw [show t+r = r+t from by ring, show (0:ℕ)+2*r = 2*r from by ring,
          show 2+1+5*r = 5*r+3 from by ring, show 1+3*r = 3*r+1 from by ring] at h
      exact h
    have s2 : ((5*r+3,0,0,3*r+1,t,f+(2*r)) : Q) [fm]⊢* (5*r+3-t,2*t,0,3*r+1+t,0,f+(2*r)) := by
      have h := R2DRAIN t (5*r+3-t) 0 (3*r+1) 0 (f+(2*r))
      rw [show (5*r+3-t)+t = 5*r+3 from by omega, show (0:ℕ)+t = t from by ring,
          show (0:ℕ)+2*t = 2*t from by ring, show (3*r+1)+t = 3*r+1+t from by ring] at h
      exact h
    have s3 : ((5*r+3-t,2*t,0,3*r+1+t,0,f+(2*r)) : Q) [fm]⊢*
        (5*r+3+3*t,0,0,3*r+1+3*t,0,f+(2*r)+2*t) := by
      have h := R3R1DRAIN (2*t) (5*r+2-t) 0 (3*r+1+t) (f+(2*r))
      rw [show (5*r+2-t)+1 = 5*r+3-t from by omega, show (0:ℕ)+2*t = 2*t from by ring,
          show 5*r+3-t+2*(2*t) = 5*r+3+3*t from by omega,
          show (3*r+1+t)+2*t = 3*r+1+3*t from by ring,
          show (f+(2*r))+2*t = f+(2*r)+2*t from by ring] at h
      exact h
    have hC := stepStar_trans s0 (stepStar_trans s1 (stepStar_trans s2 s3))
    have hFull := stepStar_trans hAB hC
    rw [show 2*r+1+3*(r+t)+2 = 5*r+3+3*t from by ring,
        show 3*(r+t)+1 = 3*r+1+3*t from by ring,
        show f+2*(r+t) = f+(2*r)+2*t from by ring]
    exact stepStar_stepPlus hFull (by intro h; simp only [Prod.mk.injEq] at h; omega)

/-! ## Main theorem -/

theorem nonhalt : ¬halts fm c₀ := by
  apply progress_nonhalt (fm := fm)
    (P := fun q ↦ ∃ a d f, q = ((a,0,0,d,0,f) : Q) ∧ d+1 ≤ a ∧ a ≤ 2*d+1)
  · intro q hq
    obtain ⟨a, d, f, rfl, h1, h2⟩ := hq
    exact ⟨(a+3*d+2, 0,0, 3*d+1, 0, f+2*d), ⟨a+3*d+2, 3*d+1, f+2*d, rfl, by omega, by omega⟩,
      macroStep a d f h1 h2⟩
  · exact ⟨1, 0, 0, rfl, by omega, by omega⟩

end Sz23_694_unofficial_438
