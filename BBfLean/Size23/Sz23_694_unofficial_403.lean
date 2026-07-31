import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #403: [5/6, 49/2, 4/35, 99/7, 35/33]

Vector representation:
```
-1 -1  1  0  0
-1  0  0  2  0
 2  0 -1 -1  0
 0  2  0 -1  1
 0 -1  1  1 -1
```

This Fractran program doesn't halt.

The reachable orbit funnels into canonical states of the form `(0,0,0,D,E)`, and the
induced map on `(D,E)` is a clean base-3 odometer.  Writing `D = 3t+2` or `D = 3t+4`
(the residue `D mod 3` alternates forever between `2` and `1`, never hitting `0`), one
full sub-cycle multiplies `D` by roughly `4` and adds `t` to `E`.  Concretely
`(0,0,0,3t+2,E) ⊢⁺ (0,0,0,12t+10,E+t)` and `(0,0,0,3t+4,E) ⊢⁺ (0,0,0,12t+17,E+t+1)`,
and `12t+10 ≡ 1`, `12t+17 ≡ 2 (mod 3)`, so the two forms alternate.  Both `D` and `E`
grow without bound, so the machine never halts.  Each sub-cycle decomposes into: an R4
chain draining `d` into `b` (×2) and `e`; an R5,R3,R1,R1 super-round draining `b` while
growing `c`; a residue-specific tail; and an R3,R2,R2 chain converting `c` back into `d`
(×3) to refill the size register for the next canonical state.  This machine has the
same five rules as #391 but rules R2/R3 are swapped in priority, so the internal phases
differ while the induced canonical map is identical.

Author: Claude
Tokens used: 76500
-/

namespace Sz23_694_unofficial_403

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+2, e⟩
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+2, c, d, e+1⟩
  | ⟨a, b+1, c, d, e+1⟩ => some ⟨a, b, c+1, d+1, e⟩
  | _ => none

/-- Phase A: R4 drains `d` into `b` (×2) and `e`. -/
theorem phaseA : ∀ d b e, ((0, b, 0, d, e) : Q) [fm]⊢* (0, b + 2 * d, 0, 0, e + d) := by
  intro d
  induction d with
  | zero => intro b e; finish
  | succ d ih =>
    intro b e
    step fm
    rw [show b + 2 * (d + 1) = (b + 2) + 2 * d from by ring,
        show e + (d + 1) = (e + 1) + d from by ring]
    exact ih (b + 2) (e + 1)

/-- Super-round R5,R3,R1,R1: each round removes 3 from `b`, adds 2 to `c`, removes 1 from `e`. -/
theorem bchain : ∀ k B C e, ((0, 3 * k + B, C, 0, k + e) : Q) [fm]⊢* (0, B, C + 2 * k, 0, e) := by
  intro k
  induction k with
  | zero => intro B C e; simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero]; finish
  | succ k ih =>
    intro B C e
    rw [show 3 * (k + 1) + B = (3 * k + B + 2) + 1 from by ring,
        show (k + 1) + e = (k + e) + 1 from by ring]
    step fm
    step fm
    step fm
    step fm
    rw [show C + 2 * (k + 1) = (C + 2) + 2 * k from by ring]
    exact ih B (C + 2) e

/-- Phase C: R3,R2,R2 chain converts `c` into `d` (×3), leaving `d ≥ 1` throughout. -/
theorem phaseC : ∀ C d e, ((0, 0, C, d + 1, e) : Q) [fm]⊢* (0, 0, 0, d + 1 + 3 * C, e) := by
  intro C
  induction C with
  | zero => intro d e; simp only [Nat.mul_zero, Nat.add_zero]; finish
  | succ C ih =>
    intro d e
    step fm
    step fm
    step fm
    rw [show d + 1 + 3 * (C + 1) = (d + 3) + 1 + 3 * C from by ring]
    exact ih (d + 3) e

/-- Sub-cycle macro for canonical states with `D ≡ 2 (mod 3)`. -/
theorem macro2 (t E : ℕ) :
    ((0, 0, 0, 3 * t + 2, E) : Q) [fm]⊢⁺ (0, 0, 0, 12 * t + 10, E + t) := by
  have h : ((0, 0, 0, 3 * t + 2, E) : Q) [fm]⊢* (0, 0, 0, 12 * t + 10, E + t) := by
    apply stepStar_trans (phaseA (3 * t + 2) 0 E)
    rw [show 0 + 2 * (3 * t + 2) = 3 * (2 * t + 1) + 1 from by ring,
        show E + (3 * t + 2) = (2 * t + 1) + (E + t + 1) from by ring]
    apply stepStar_trans (bchain (2 * t + 1) 1 0 (E + t + 1))
    rw [show (0 : ℕ) + 2 * (2 * t + 1) = 4 * t + 2 from by ring]
    step fm
    step fm
    step fm
    step fm
    apply stepStar_trans (phaseC (4 * t + 2) 3 (E + t))
    rw [show 3 + 1 + 3 * (4 * t + 2) = 12 * t + 10 from by ring]
    finish
  exact stepStar_stepPlus h (by intro he; simp only [Prod.mk.injEq] at he; omega)

/-- Sub-cycle macro for canonical states with `D ≡ 1 (mod 3)` (written `D = 3t+4`). -/
theorem macro1 (t E : ℕ) :
    ((0, 0, 0, 3 * t + 4, E) : Q) [fm]⊢⁺ (0, 0, 0, 12 * t + 17, E + t + 1) := by
  have h : ((0, 0, 0, 3 * t + 4, E) : Q) [fm]⊢* (0, 0, 0, 12 * t + 17, E + t + 1) := by
    apply stepStar_trans (phaseA (3 * t + 4) 0 E)
    rw [show 0 + 2 * (3 * t + 4) = 3 * (2 * t + 2) + 2 from by ring,
        show E + (3 * t + 4) = (2 * t + 2) + (E + t + 2) from by ring]
    apply stepStar_trans (bchain (2 * t + 2) 2 0 (E + t + 2))
    rw [show (0 : ℕ) + 2 * (2 * t + 2) = 4 * t + 4 from by ring]
    step fm
    step fm
    step fm
    step fm
    apply stepStar_trans (phaseC (4 * t + 5) 1 (E + t + 1))
    rw [show 1 + 1 + 3 * (4 * t + 5) = 12 * t + 17 from by ring]
    finish
  exact stepStar_stepPlus h (by intro he; simp only [Prod.mk.injEq] at he; omega)

/-- The reachable canonical family: `(0,0,0,D,E)` with `D ≡ 2` or `D ≡ 1 (mod 3)`. -/
def P (q : Q) : Prop :=
  ∃ t E, q = (0, 0, 0, 3 * t + 2, E) ∨ q = (0, 0, 0, 3 * t + 4, E)

theorem progress : ∀ q, P q → ∃ q', P q' ∧ q [fm]⊢⁺ q' := by
  intro q ⟨t, E, hq⟩
  rcases hq with h | h
  · subst h
    refine ⟨(0, 0, 0, 12 * t + 10, E + t), ⟨4 * t + 2, E + t, Or.inr ?_⟩, macro2 t E⟩
    simp [Prod.mk.injEq]; ring
  · subst h
    refine ⟨(0, 0, 0, 12 * t + 17, E + t + 1), ⟨4 * t + 5, E + t + 1, Or.inl ?_⟩, macro1 t E⟩
    simp [Prod.mk.injEq]; ring

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (0, 0, 0, 2, 0)) (by execute fm 1)
  exact progress_nonhalt (fm := fm) P progress ⟨0, 0, Or.inl rfl⟩

end Sz23_694_unofficial_403
