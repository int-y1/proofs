import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #249: [27/35, 325/33, 182/3, 11/13, 3/2]

Vector representation:
```
 0  3 -1 -1  0  0
 0 -1  2  0 -1  1
 1 -1  0  1  0  1
 0  0  0  0  1 -1
-1  1  0  0  0  0
```

This Fractran program doesn't halt. The reachable orbit passes through canonical
states `(a,0,0,d,0,f)` with `a ≥ 1`, `d` and `f` odd, `d+1 ≤ 2f` and `f ≤ 3d`, and
each such state reaches the next one via a clean affine macro (ratio `6`):
`(a,0,0,d,0,f) ⊢⁺ (a+5f, 0,0, d+3f+1, 0, 6f+1)`. The macro drains `f` into `e`, then
an interleaved `r2`/`r1` round consumes `d` and rebuilds `f`, and a final `r3`/`r1`
tail refills the size registers. All three next values keep the invariants (`f` stays
odd since `6f+1` is odd, `d+3f+1` stays odd, and the two inequalities are preserved),
so the family is closed and `a`, `d`, `f` grow without bound (`f_{n+1}=6f_n+1`). The
orbit reaches the first canonical state `(6,0,0,5,0,7)` after 13 steps and never halts.

Author: Claude Code (Opus 4.8)
Tokens used: 145908
-/

namespace Sz23_694_unofficial_249

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b, c+1, d+1, e, f⟩ => some ⟨a, b+3, c, d, e, f⟩
  | ⟨a, b+1, c, d, e+1, f⟩ => some ⟨a, b, c+2, d, e, f+1⟩
  | ⟨a, b+1, c, d, e, f⟩ => some ⟨a+1, b, c, d+1, e, f+1⟩
  | ⟨a, b, c, d, e, f+1⟩ => some ⟨a, b, c, d, e+1, f⟩
  | ⟨a+1, b, c, d, e, f⟩ => some ⟨a, b+1, c, d, e, f⟩
  | _ => none

/-! ## Elementary single-step lemmas -/

/-- `r4`: transfer one unit of `f` into `e`. -/
theorem sF (a d e f : ℕ) : ((a,0,0,d,e,f+1) : Q) [fm]⊢ (a,0,0,d,e+1,f) := by simp [fm]

/-- `r5`: move one unit of `a` into `b`. -/
theorem sR5 (a d e : ℕ) : ((a+1,0,0,d,e,0) : Q) [fm]⊢ (a,1,0,d,e,0) := by simp [fm]

/-- `r2` (with `d = 0`): consume `b` and `e`, produce `c += 2` and `f += 1`. -/
theorem sR2 (a b c e f : ℕ) : ((a,b+1,c,0,e+1,f) : Q) [fm]⊢ (a,b,c+2,0,e,f+1) := by simp [fm]

/-- `r3` (with `c = 0`, `e = 0`): consume `b`, produce `a`, `d`, `f`. -/
theorem sR3 (a b d f : ℕ) : ((a,b+1,0,d,0,f) : Q) [fm]⊢ (a+1,b,0,d+1,0,f+1) := by simp [fm]

/-! ## Small multi-step rounds -/

/-- Interleaved round `r2,r1,r1` (needs `d ≥ 2`): `b += 5`, `d -= 2`, `e -= 1`, `f += 1`. -/
theorem roundA (a b d e f : ℕ) : ((a,b+1,0,d+2,e+1,f) : Q) [fm]⊢* (a,b+6,0,d,e,f+1) := by
  step fm; step fm; step fm; finish

/-- Finishing round `r2,r1` (with `d = 1`): `b += 2`, `d -= 1`, `e -= 1`, `f += 1`, `c := 1`. -/
theorem finA (a b e f : ℕ) : ((a,b+1,0,1,e+1,f) : Q) [fm]⊢* (a,b+3,1,0,e,f+1) := by
  step fm; step fm; finish

/-- Tail pair `r3,r1` (with `d = 0`): `a += 1`, `b += 2`, `c -= 1`, `f += 1`. -/
theorem pairCD (a b c f : ℕ) : ((a,b+1,c+1,0,0,f) : Q) [fm]⊢* (a+1,b+3,c,0,0,f+1) := by
  step fm; step fm; finish

/-! ## Phase chains (by induction) -/

/-- Phase 1: drain all of `f` into `e`. -/
theorem drainF : ∀ f a d e, ((a,0,0,d,e,f) : Q) [fm]⊢* (a,0,0,d,e+f,0) := by
  intro f; induction' f with f ih <;> intro a d e
  · rw [Nat.add_zero]; finish
  · refine stepStar_trans (step_stepStar (sF a d e f)) ?_
    rw [show e+(f+1) = (e+1)+f from by ring]; exact ih a d (e+1)

/-- Phase 3a: `k` rounds of `roundA`, reducing `d` by `2k`, `e` by `k`, growing `b`,`f`. -/
theorem chainA : ∀ k a b d e f, ((a,b+1,0,d+2*k,e+k,f) : Q) [fm]⊢* (a,b+1+5*k,0,d,e,f+k) := by
  intro k; induction' k with k ih <;> intro a b d e f
  · simp only [Nat.mul_zero, Nat.add_zero]; finish
  · have step1 := roundA a b (d+2*k) (e+k) f
    have step2 := ih a (b+5) d e (f+1)
    rw [show d+2*(k+1) = (d+2*k)+2 from by ring, show e+(k+1) = (e+k)+1 from by ring,
        show b+1+5*(k+1) = b+5+1+5*k from by ring, show f+(k+1) = f+1+k from by ring]
    exact stepStar_trans step1 step2

/-- Phase 3b: drain `e` via `r2` (with `d = 0`), moving into `c` and `f`. -/
theorem drainB : ∀ e a b c f, ((a,b+e,c,0,e,f) : Q) [fm]⊢* (a,b,c+2*e,0,0,f+e) := by
  intro e; induction' e with e ih <;> intro a b c f
  · simp only [Nat.mul_zero, Nat.add_zero]; finish
  · have step1 := sR2 a (b+e) c e f
    have step2 := ih a b (c+2) (f+1)
    rw [show b+(e+1) = (b+e)+1 from by ring, show c+2*(e+1) = (c+2)+2*e from by ring,
        show f+(e+1) = f+1+e from by ring]
    exact stepStar_trans (step_stepStar step1) step2

/-- Phase 4: drain `c` via `pairCD` pairs. -/
theorem drainC : ∀ c a b f, ((a,b+1,c,0,0,f) : Q) [fm]⊢* (a+c,b+1+2*c,0,0,0,f+c) := by
  intro c; induction' c with c ih <;> intro a b f
  · simp only [Nat.mul_zero, Nat.add_zero]; finish
  · have step1 := pairCD a b c f
    have step2 := ih (a+1) (b+2) (f+1)
    rw [show a+(c+1) = a+1+c from by ring, show b+1+2*(c+1) = b+2+1+2*c from by ring,
        show f+(c+1) = f+1+c from by ring]
    exact stepStar_trans step1 step2

/-- Phase 5: drain `b` via `r3` (with `c = 0`, `e = 0`), growing `a`, `d`, `f`. -/
theorem drainB2 : ∀ b a d f, ((a,b,0,d,0,f) : Q) [fm]⊢* (a+b,0,0,d+b,0,f+b) := by
  intro b; induction' b with b ih <;> intro a d f
  · simp only [Nat.add_zero]; finish
  · have step1 := sR3 a b d f
    have step2 := ih (a+1) (d+1) (f+1)
    rw [show a+(b+1) = a+1+b from by ring, show d+(b+1) = d+1+b from by ring,
        show f+(b+1) = f+1+b from by ring]
    exact stepStar_trans (step_stepStar step1) step2

/-! ## The canonical → canonical macro -/

/-- With `d = 2k+1` and `f = k+1+m` (`m ≤ 5k+2`), the canonical state
`(a+1,0,0,2k+1,0,k+1+m)` reaches the next canonical state. -/
theorem macroStep (a k m : ℕ) (hm : m ≤ 5*k+2) :
    ((a+1,0,0,2*k+1,0,k+1+m) : Q) [fm]⊢⁺
      (a+5*k+6+5*m,0,0,5*k+5+3*m,0,6*k+7+6*m) := by
  -- Phase 1: drain f into e
  have p1 : ((a+1,0,0,2*k+1,0,k+1+m):Q) [fm]⊢* (a+1,0,0,2*k+1,k+1+m,0) := by
    have h := drainF (k+1+m) (a+1) (2*k+1) 0
    rwa [Nat.zero_add] at h
  -- Phase 2: r5
  have p2 : ((a+1,0,0,2*k+1,k+1+m,0):Q) [fm]⊢ (a,1,0,2*k+1,k+1+m,0) :=
    sR5 a (2*k+1) (k+1+m)
  -- Phase 3a: k rounds
  have p3 : ((a,1,0,2*k+1,k+1+m,0):Q) [fm]⊢* (a,5*k+1,0,1,m+1,k) := by
    have h := chainA k a 0 1 (m+1) 0
    rw [show (0:ℕ)+1 = 1 from by ring, show 1+2*k = 2*k+1 from by ring,
        show (m+1)+k = k+1+m from by ring, show (1:ℕ)+5*k = 5*k+1 from by ring,
        show (0:ℕ)+k = k from by ring] at h
    exact h
  -- Phase 3a finishing round (d = 1)
  have p4 : ((a,5*k+1,0,1,m+1,k):Q) [fm]⊢* (a,5*k+3,1,0,m,k+1) := finA a (5*k) m k
  -- Phase 3b: drain e
  have p5 : ((a,5*k+3,1,0,m,k+1):Q) [fm]⊢* (a,5*k+3-m,1+2*m,0,0,k+1+m) := by
    have h := drainB m a (5*k+3-m) 1 (k+1)
    rw [show (5*k+3-m)+m = 5*k+3 from by omega] at h
    exact h
  -- Phase 4: drain c
  have p6 : ((a,5*k+3-m,1+2*m,0,0,k+1+m):Q) [fm]⊢*
      (a+1+2*m,5*k+5+3*m,0,0,0,k+2+3*m) := by
    have h := drainC (1+2*m) a (5*k+2-m) (k+1+m)
    rw [show (5*k+2-m)+1 = 5*k+3-m from by omega,
        show a+(1+2*m) = a+1+2*m from by ring,
        show 5*k+3-m+2*(1+2*m) = 5*k+5+3*m from by omega,
        show (k+1+m)+(1+2*m) = k+2+3*m from by ring] at h
    exact h
  -- Phase 5: drain b
  have p7 : ((a+1+2*m,5*k+5+3*m,0,0,0,k+2+3*m):Q) [fm]⊢*
      (a+5*k+6+5*m,0,0,5*k+5+3*m,0,6*k+7+6*m) := by
    have h := drainB2 (5*k+5+3*m) (a+1+2*m) 0 (k+2+3*m)
    rw [show (a+1+2*m)+(5*k+5+3*m) = a+5*k+6+5*m from by ring,
        show (0:ℕ)+(5*k+5+3*m) = 5*k+5+3*m from by ring,
        show (k+2+3*m)+(5*k+5+3*m) = 6*k+7+6*m from by ring] at h
    exact h
  -- Compose
  have rest : ((a,1,0,2*k+1,k+1+m,0):Q) [fm]⊢*
      (a+5*k+6+5*m,0,0,5*k+5+3*m,0,6*k+7+6*m) :=
    stepStar_trans p3 (stepStar_trans p4 (stepStar_trans p5 (stepStar_trans p6 p7)))
  exact stepStar_stepPlus_stepPlus p1 (step_stepStar_stepPlus p2 rest)

/-! ## Main theorem -/

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (6,0,0,5,0,7)) (by execute fm 13)
  apply progress_nonhalt (fm := fm)
    (P := fun q ↦ ∃ A D F : ℕ, q = ((A,0,0,D,0,F) : Q) ∧
      1 ≤ A ∧ D % 2 = 1 ∧ F % 2 = 1 ∧ D+1 ≤ 2*F ∧ F ≤ 3*D)
  · intro q hq
    obtain ⟨A, D, F, rfl, hA, hDodd, hFodd, h1, h2⟩ := hq
    obtain ⟨a, rfl⟩ : ∃ a, A = a+1 := ⟨A-1, by omega⟩
    obtain ⟨k, rfl⟩ : ∃ k, D = 2*k+1 := ⟨(D-1)/2, by omega⟩
    obtain ⟨m, rfl⟩ : ∃ m, F = k+1+m := ⟨F-(k+1), by omega⟩
    refine ⟨(a+5*k+6+5*m,0,0,5*k+5+3*m,0,6*k+7+6*m), ⟨a+5*k+6+5*m, 5*k+5+3*m, 6*k+7+6*m,
      rfl, by omega, by omega, by omega, by omega, by omega⟩, macroStep a k m (by omega)⟩
  · exact ⟨6, 5, 7, rfl, by omega, by omega, by omega, by omega, by omega⟩

end Sz23_694_unofficial_249
