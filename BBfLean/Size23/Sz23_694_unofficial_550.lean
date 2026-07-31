import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #550: [72/35, 5/22, 147/2, 11/3, 5/7]

Vector representation:
```
 3  2 -1 -1  0
-1  0  1  0 -1
-1  1  0  2  0
 0 -1  0  0  1
 0  0  1 -1  0
```

This Fractran program doesn't halt.

The orbit is recurrent on the canonical family `C(D,E) = (0,D,0,E,0)`. From `c₀` the
machine reaches `(0,9,0,9,0)`, and every canonical state satisfies the preserved
invariant `3E ≥ D+6 ∧ E ≤ D+1`. One macro `C(D,E) ⊢⁺ C(4D+5, E+3D+4)` carries the
orbit forward. It runs in phases: an `R4` sweep draining `b` into `e`, a single `R5`,
then an `R1/R2` pair loop that grows `a,b` while draining `d`, an `R2` drain that
clears `e` into `c`, and finally an `R3/R1` tail that clears `c` (in `(R3,R1,R1)`
rounds) followed by an `R3` sweep draining `a`. Throughout the tail the quantities
`J1 = a+b+5c+4e` and `J2 = d-2b-5c-5e` are invariant, so the machine lands exactly on
`(0, 4D+5, 0, E+3D+4, 0)`; the preserved invariant `a+3d ≥ e+1` guarantees the drains
never stall. Since `D` grows like `4D+5` without bound, the program never halts.

Author: Claude
Tokens used: 135348
-/

namespace Sz23_694_unofficial_550

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a+3, b+2, c, d, e⟩
  | ⟨a+1, b, c, d, e+1⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d+2, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+1, d, e⟩
  | _ => none

/-- Phase A: the `R4` sweep drains `D` off `b` into `e` (when `a = c = 0`). -/
theorem phaseA : ∀ D E e, ((0, D, 0, E, e) : Q) [fm]⊢* (0, 0, 0, E, e + D) := by
  intro D; induction' D with D ih <;> intro E e
  · rw [show e + 0 = e from by ring]; exists 0
  · step fm
    apply stepStar_trans (ih E (e + 1))
    ring_nf; finish

/-- Phase B: one `R5` step opens a `c` from `d`. -/
theorem phaseB_step : ∀ d e, ((0, 0, 0, d + 1, e) : Q) [fm]⊢ (0, 0, 1, d, e) := by
  intro d e; simp only [fm]

/-- Phase C: the `R1/R2` pair loop; each pair moves `1` off `d,e` and adds `2` to `a,b`. -/
theorem pairLoop : ∀ d a b e, ((a, b, 1, d, e + d) : Q) [fm]⊢* (a + 2*d, b + 2*d, 1, 0, e) := by
  intro d; induction' d with d ih <;> intro a b e
  · rw [show e + 0 = e from by ring, show a + 2*0 = a from by ring,
        show b + 2*0 = b from by ring]; exists 0
  · rw [show e + (d + 1) = (e + d) + 1 from by ring]
    step fm
    step fm
    apply stepStar_trans (ih (a + 2) (b + 2) e)
    ring_nf; finish

/-- Phase D: the `R2` drain clears `e` (with `d = 0`), moving it into `c`. -/
theorem eDrain : ∀ f a b c, ((a + f, b, c, 0, f) : Q) [fm]⊢* (a, b, c + f, 0, 0) := by
  intro f; induction' f with f ih <;> intro a b c
  · rw [show a + 0 = a from by ring, show c + 0 = c from by ring]; exists 0
  · rw [show a + (f + 1) = (a + f) + 1 from by ring]
    step fm
    apply stepStar_trans (ih a b (c + 1))
    ring_nf; finish

/-- The `R3` sweep drains `A` off `a` into `b` (adding `2` to `d` each step), when `c = e = 0`. -/
theorem esweep : ∀ A B d, ((A, B, 0, d, 0) : Q) [fm]⊢* (0, A + B, 0, d + 2*A, 0) := by
  intro A; induction' A with A ih <;> intro B d
  · rw [show 0 + B = B from by ring, show d + 2*0 = d from by ring]; exists 0
  · step fm
    apply stepStar_trans (ih (B + 1) (d + 2))
    ring_nf; finish

/-- Phase E: the `R3/R1` tail clears `c` in `(R3,R1,R1)` rounds, then an `R3` sweep.
Strong induction on `c`. Requires the leading register `≥ 1` (written `A + 1`). -/
theorem phaseE : ∀ c A B,
    ((A + 1, B, c, 0, 0) : Q) [fm]⊢* (0, A + 1 + B + 5*c, 0, 2*(A + 1) + 5*c, 0) := by
  intro c
  induction' c using Nat.strongRecOn with c ih
  intro A B
  rcases c with _ | _ | k
  · apply stepStar_trans (esweep (A + 1) B 0)
    ring_nf; finish
  · step fm
    step fm
    step fm
    apply stepStar_trans (esweep (A + 2) (B + 4) 3)
    ring_nf; finish
  · step fm
    step fm
    step fm
    apply stepStar_trans (ih k (by omega) (A + 5) (B + 5))
    ring_nf; finish

/-- The canonical→canonical macro (as `⊢*`). -/
theorem macroStar : ∀ D E, 3*E ≥ D + 6 → E ≤ D + 1 →
    ((0, D, 0, E, 0) : Q) [fm]⊢* (0, 4*D + 5, 0, E + 3*D + 4, 0) := by
  intro D E hinv _
  obtain ⟨F, rfl⟩ : ∃ F, E = F + 1 := ⟨E - 1, by omega⟩
  obtain ⟨g, rfl⟩ : ∃ g, D = F + g := ⟨D - F, by omega⟩
  obtain ⟨k, hk⟩ : ∃ k, 2*F = g + k + 3 := ⟨2*F - g - 3, by omega⟩
  rw [show 4*(F + g) + 5 = 2*k + 6*g + 11 from by omega,
      show (F + 1) + 3*(F + g) + 4 = 2*k + 5*g + 11 from by omega]
  apply stepStar_trans (phaseA (F + g) (F + 1) 0)
  rw [show (0:ℕ) + (F + g) = F + g from by ring]
  apply stepStar_trans (step_stepStar (phaseB_step F (F + g)))
  rw [show F + g = g + F from by ring]
  apply stepStar_trans (pairLoop F 0 0 g)
  rw [show (0:ℕ) + 2*F = 2*F from by ring]
  rw [hk]
  rw [show g + k + 3 = (k + 3) + g from by ring]
  apply stepStar_trans (eDrain g (k + 3) ((k + 3) + g) 1)
  rw [show k + 3 = (k + 2) + 1 from by ring]
  apply stepStar_trans (phaseE (1 + g) (k + 2) (((k + 2) + 1) + g))
  ring_nf; finish

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ((0, 9, 0, 9, 0) : Q))
  · execute fm 11
  · apply progress_nonhalt (P := fun q ↦ ∃ D E, q = ((0, D, 0, E, 0) : Q) ∧ 3*E ≥ D + 6 ∧ E ≤ D + 1)
    · intro q hq
      obtain ⟨D, E, rfl, hinv, hle⟩ := hq
      refine ⟨(0, 4*D + 5, 0, E + 3*D + 4, 0), ⟨4*D + 5, E + 3*D + 4, rfl, by omega, by omega⟩, ?_⟩
      exact stepStar_stepPlus (macroStar D E hinv hle)
        (by intro h; simp only [Prod.mk.injEq] at h; omega)
    · exact ⟨9, 9, rfl, by omega, by omega⟩

end Sz23_694_unofficial_550
