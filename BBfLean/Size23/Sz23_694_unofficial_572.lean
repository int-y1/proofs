import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #572: [77/30, 91/2, 8/143, 15/7, 11/3]

Vector representation:
```
-1 -1 -1  1  1  0
-1  0  0  1  0  1
 3  0  0  0 -1 -1
 0  1  1 -1  0  0
 0 -1  0  0  1  0
```

This Fractran program doesn't halt.

Starting from `(1,0,0,0,0,0)` the orbit settles into the canonical family
`C(c) = (0,0,c,3^c,0,f_c)` (states with `a=b=e=0`), obeying the conserved quantity
`a+b-2c-d+e+2f = 1`. Each macro cycle proceeds in three phases: R4 drains `d` into
`(b,c)`; an interleaved `R1,R1,R1,R3` grind (seeded by `R5,R3`) moves that mass back
while building `e`; and an `R3,R2,R2,R2` odometer drains `e`, tripling `d`. Concretely
`(0,0,c,3n+3,0,n+1+g) ⊢⁺ (0,0,c+1,9n+9,0,4n+g+5)`, so `c` increments and `d` triples
forever. The register `d` grows without bound (`d = 3^c`), so the machine never halts.

Author: Claude
Tokens used: 102635
-/

namespace Sz23_694_unofficial_572

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c+1, d, e, f⟩ => some ⟨a, b, c, d+1, e+1, f⟩
  | ⟨a+1, b, c, d, e, f⟩ => some ⟨a, b, c, d+1, e, f+1⟩
  | ⟨a, b, c, d, e+1, f+1⟩ => some ⟨a+3, b, c, d, e, f⟩
  | ⟨a, b, c, d+1, e, f⟩ => some ⟨a, b+1, c+1, d, e, f⟩
  | ⟨a, b+1, c, d, e, f⟩ => some ⟨a, b, c, d, e+1, f⟩
  | _ => none

/-- Phase 1: `R4` drains `d` into `b` and `c` (while `a = e = 0`). -/
theorem phase1 : ∀ d b c f, (⟨0, b, c, d, 0, f⟩ : Q) [fm]⊢* ⟨0, b+d, c+d, 0, 0, f⟩ := by
  intro d; induction' d with d ih <;> intro b c f
  · finish
  · step fm
    apply stepStar_trans (ih (b+1) (c+1) f); ring_nf; finish

/-- Phase 2 grind: `k` super-rounds of `R1,R1,R1,R3`, each removing `(3,3)` from `(b,c)`
and adding `(3,2)` to `(d,e)` at the cost of one `f`. -/
theorem unit : ∀ k b c d e f,
    (⟨3, b+3*k, c+3*k, d, e, f+k⟩ : Q) [fm]⊢* ⟨3, b, c, d+3*k, e+2*k, f⟩ := by
  intro k; induction' k with k ih <;> intro b c d e f
  · simp only [Nat.mul_zero, Nat.add_zero]; finish
  · rw [show b+3*(k+1) = (b+3*k)+3 from by ring,
        show c+3*(k+1) = (c+3*k)+3 from by ring,
        show f+(k+1) = (f+k)+1 from by ring]
    step fm; step fm; step fm; step fm
    apply stepStar_trans (ih b c (d+3) (e+2) f); ring_nf; finish

/-- Phase 3: `R3,R2,R2,R2` odometer drains `e`, adding `3e` to `d` and `2e` to `f`. -/
theorem phase3 : ∀ e c d f,
    (⟨0, 0, c, d, e, f+1⟩ : Q) [fm]⊢* ⟨0, 0, c, d+3*e, 0, f+1+2*e⟩ := by
  intro e; induction' e with e ih <;> intro c d f
  · simp only [Nat.mul_zero, Nat.add_zero]; finish
  · step fm; step fm; step fm; step fm
    apply stepStar_trans (ih c (d+3) (f+2)); ring_nf; finish

/-- Canonical→canonical macro: `c` increments and `d` triples. -/
theorem macroStep : ∀ c n g,
    (⟨0, 0, c, 3*n+3, 0, n+1+g⟩ : Q) [fm]⊢⁺ ⟨0, 0, c+1, 9*n+9, 0, 4*n+g+5⟩ := by
  intro c n g
  apply stepStar_stepPlus_stepPlus (phase1 (3*n+3) 0 c (n+1+g))
  rw [Nat.zero_add, show n+1+g = (n+g)+1 from by ring]
  -- seed: R5 then R3
  step fm; step fm
  -- phase 2 units
  rw [show 3*n+2 = 2+3*n from by ring,
      show c+(3*n+3) = (c+3)+3*n from by ring,
      show n+g = g+n from by ring]
  apply stepStar_trans (unit n 2 (c+3) 0 0 g)
  simp only [Nat.zero_add]
  -- finish: R1, R1, R2
  step fm; step fm; step fm
  -- phase 3 odometer
  apply stepStar_trans (phase3 (2*n+2) (c+1) (3*n+3) g); ring_nf; finish

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨0, 0, 1, 3, 0, 3⟩) (by unfold c₀; execute fm 7)
  apply progress_nonhalt_simple (fm := fm) (A := ℕ × ℕ × ℕ)
    (fun i => (⟨0, 0, i.1, 3*i.2.1+3, 0, i.2.1+1+i.2.2⟩ : Q)) (1, 0, 2)
  intro i; obtain ⟨c, n, g⟩ := i
  refine ⟨(c+1, 3*n+2, n+g+2), ?_⟩
  show (⟨0, 0, c, 3*n+3, 0, n+1+g⟩ : Q) [fm]⊢⁺ ⟨0, 0, c+1, 3*(3*n+2)+3, 0, (3*n+2)+1+(n+g+2)⟩
  rw [show 3*(3*n+2)+3 = 9*n+9 from by ring,
      show (3*n+2)+1+(n+g+2) = 4*n+g+5 from by ring]
  exact macroStep c n g

end Sz23_694_unofficial_572
