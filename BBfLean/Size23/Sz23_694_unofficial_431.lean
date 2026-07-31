import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #431: [5/6, 9/35, 49/33, 22/7, 231/2]

Vector representation:
```
-1 -1  1  0  0
 0  2 -1 -1  0
 0 -1  0  2 -1
 1  0  0 -1  1
-1  1  0  1  1
```

This Fractran program doesn't halt.

The orbit conserves the invariant `3a + 4b + 7c + d - 2e = 3` and visits a canonical
family `(0,0,0, 2e+3, e)` indexed by the growing register `e`. From such a state the
orbit first empties `d` into `a` (giving `(2e+3, 0,0,0, 3e+3)`), then runs a mod-4
"carry" phase (rounds of `R5,R1,R2,R1,R1`) that converts `a` into `c ≈ a/2` while
nudging `e`, and finally drains `c` back through `b` into `d` and `e` (rounds of
`R2,R2,R3` followed by an `R3` chain). The net effect is a parity-dispatched affine map
on `e`: if `e` is even then `e ↦ 3e/2 + 1`, and if `e` is odd then `e ↦ (3e+3)/2`. Both
branches strictly increase `e` and always land back on a canonical state (`d` stays
positive so a step is always enabled), so the machine runs forever. This machine shares
its canonical family and `e`-map with #406; only the rule priority between the two
mixed-register rules is swapped, which reshapes the internal phases (`b` now
accumulates during the drain).

Author: Claude
Tokens used: 109552
-/

namespace Sz23_694_unofficial_431

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b+1, c, d, e+1⟩ => some ⟨a, b, c, d+2, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a+1, b, c, d, e+1⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d+1, e+1⟩
  | _ => none

/-! ## Robust single-step lemmas (registers `c`,`d` may be symbolic). -/

theorem r4step (a d e : ℕ) : ((a, 0, 0, d+1, e) : Q) [fm]⊢ (a+1, 0, 0, d, e+1) := by
  simp [fm]

theorem r5step (a c e : ℕ) : ((a+1, 0, c, 0, e) : Q) [fm]⊢ (a, 1, c, 1, e+1) := by
  simp [fm]

/-- `R2` with `b = 0` fixed (so `R1` cannot fire); `a`,`c`,`d` may be symbolic. -/
theorem r2b0 (a c d e : ℕ) : ((a, 0, c+1, d+1, e) : Q) [fm]⊢ (a, 2, c, d, e) := by
  simp [fm]

/-- `R2` with `a = 0` fixed (so `R1` cannot fire); `b`,`c`,`d` may be symbolic. -/
theorem r2a0 (b c d e : ℕ) : ((0, b, c+1, d+1, e) : Q) [fm]⊢ (0, b+2, c, d, e) := by
  simp [fm]

/-- `R3` with `d = 0` fixed (so `R2` cannot fire); `c` may be symbolic. -/
theorem r3d0 (b c e : ℕ) : ((0, b+1, c, 0, e+1) : Q) [fm]⊢ (0, b, c, 2, e) := by
  simp [fm]

/-- `R3` with `c = 0` fixed (so `R2` cannot fire); `d` may be symbolic. -/
theorem r3c0 (b d e : ℕ) : ((0, b+1, 0, d, e+1) : Q) [fm]⊢ (0, b, 0, d+2, e) := by
  simp [fm]

/-! ## Phase lemmas. -/

/-- Empty `d` into `a` via repeated `R4`. -/
theorem phaseA : ∀ j a e, ((a, 0, 0, j, e) : Q) [fm]⊢* (a+j, 0, 0, 0, e+j) := by
  intro j; induction' j with j ih <;> intro a e
  · finish
  · apply stepStar_trans (step_stepStar (r4step a j e))
    rw [show a+(j+1) = (a+1)+j from by ring, show e+(j+1) = (e+1)+j from by ring]
    exact ih (a+1) (e+1)

/-- One mod-4 carry round: consume 4 from `a`, add 2 to `c`, add 1 to `e`. -/
theorem b1round (a c e : ℕ) : ((a+4, 0, c, 0, e) : Q) [fm]⊢* (a, 0, c+2, 0, e+1) := by
  apply stepStar_trans (step_stepStar (r5step (a+3) c e))
  step fm
  apply stepStar_trans (step_stepStar (r2b0 (a+2) c 0 (e+1)))
  step fm
  step fm
  finish

/-- Iterated carry rounds. -/
theorem manyB1 : ∀ j a c e, ((a + 4*j, 0, c, 0, e) : Q) [fm]⊢* (a, 0, c + 2*j, 0, e + j) := by
  intro j; induction' j with j ih <;> intro a c e
  · simp only [Nat.mul_zero, Nat.add_zero]; finish
  · rw [show a + 4*(j+1) = (a+4*j)+4 from by ring,
        show c + 2*(j+1) = (c+2)+2*j from by ring,
        show e + (j+1) = (e+1)+j from by ring]
    exact stepStar_trans (b1round (a+4*j) c e) (ih a (c+2) (e+1))

/-- Carry-phase finish when the leftover is `a = 3` (`e` even). -/
theorem finish3 (c e : ℕ) : ((3, 0, c, 0, e) : Q) [fm]⊢* (0, 0, c+1, 2, e) := by
  apply stepStar_trans (step_stepStar (r5step 2 c e))
  step fm
  apply stepStar_trans (step_stepStar (r2b0 1 c 0 (e+1)))
  step fm
  exact step_stepStar (r3d0 0 (c+1) e)

/-- Carry-phase finish when the leftover is `a = 1` (`e` odd). -/
theorem finish1 (c e : ℕ) : ((1, 0, c+1, 0, e) : Q) [fm]⊢* (0, 2, c, 2, e) := by
  apply stepStar_trans (step_stepStar (r5step 0 (c+1) e))
  apply stepStar_trans (step_stepStar (r2a0 1 c 0 (e+1)))
  exact step_stepStar (r3d0 2 c e)

/-- One drain round while `c ≥ 2`: `R2,R2,R3`, moving `2` from `c` into `b` (net `+3`). -/
theorem drainBlock (b c e : ℕ) : ((0, b, c+2, 2, e+1) : Q) [fm]⊢* (0, b+3, c, 2, e) := by
  apply stepStar_trans (step_stepStar (r2a0 b (c+1) 1 (e+1)))
  apply stepStar_trans (step_stepStar (r2a0 (b+2) c 0 (e+1)))
  exact step_stepStar (r3d0 (b+3) c e)

/-- Iterated drain rounds down to `c = 1`. -/
theorem phaseC1 : ∀ k b e, ((0, b, 2*k+1, 2, e+k) : Q) [fm]⊢* (0, b+3*k, 1, 2, e) := by
  intro k; induction' k with k ih <;> intro b e
  · simp only [Nat.mul_zero, Nat.add_zero]; finish
  · rw [show 2*(k+1)+1 = (2*k+1)+2 from by ring,
        show e+(k+1) = (e+k)+1 from by ring,
        show b+3*(k+1) = (b+3)+3*k from by ring]
    exact stepStar_trans (drainBlock b (2*k+1) (e+k)) (ih (b+3) e)

/-- Odd tail: from `c = 1`, `R2,R3` empties `c` and refills `d` to `3`. -/
theorem oddTail (b e : ℕ) : ((0, b, 1, 2, e+1) : Q) [fm]⊢* (0, b+1, 0, 3, e) := by
  apply stepStar_trans (step_stepStar (r2a0 b 0 1 (e+1)))
  exact step_stepStar (r3c0 (b+1) 1 e)

/-- Drain `b` into `d` (and `e`) via an `R3` chain. -/
theorem phaseC2 : ∀ B d e, ((0, B, 0, d, e+B) : Q) [fm]⊢* (0, 0, 0, d+2*B, e) := by
  intro B; induction' B with B ih <;> intro d e
  · simp only [Nat.mul_zero, Nat.add_zero]; finish
  · rw [show e+(B+1) = (e+B)+1 from by ring, show d+2*(B+1) = (d+2)+2*B from by ring]
    exact stepStar_trans (step_stepStar (r3c0 B d (e+B))) (ih (d+2) e)

/-! ## Canonical → canonical macros. -/

/-- `e = 2m` (even): `e ↦ 3m+1`. -/
theorem macroEven : ∀ m,
    ((0, 0, 0, 2*(2*m)+3, 2*m) : Q) [fm]⊢⁺ (0, 0, 0, 2*(3*m+1)+3, 3*m+1) := by
  intro m
  rw [show 2*(2*m)+3 = 4*m+3 from by ring, show 2*(3*m+1)+3 = 6*m+5 from by ring]
  apply stepStar_stepPlus_stepPlus (phaseA (4*m+3) 0 (2*m))
  simp only [Nat.zero_add]
  rw [show 2*m + (4*m+3) = 6*m+3 from by ring, show (4:ℕ)*m+3 = 3+4*m from by ring]
  apply stepStar_stepPlus_stepPlus (manyB1 m 3 0 (6*m+3))
  simp only [Nat.zero_add]
  rw [show (6*m+3) + m = 7*m+3 from by ring]
  apply stepStar_stepPlus_stepPlus (finish3 (2*m) (7*m+3))
  rw [show (7:ℕ)*m+3 = (6*m+3)+m from by ring]
  apply stepStar_stepPlus_stepPlus (phaseC1 m 0 (6*m+3))
  simp only [Nat.zero_add]
  rw [show (6:ℕ)*m+3 = (6*m+2)+1 from by ring]
  apply stepStar_stepPlus_stepPlus (oddTail (3*m) (6*m+2))
  rw [show (6:ℕ)*m+2 = (3*m+1)+(3*m+1) from by ring,
      show (6:ℕ)*m+5 = 3+2*(3*m+1) from by ring]
  exact stepStar_stepPlus (phaseC2 (3*m+1) 3 (3*m+1))
    (by simp only [ne_eq, Prod.mk.injEq]; omega)

/-- `e = 2m+1` (odd): `e ↦ 3m+3`. -/
theorem macroOdd : ∀ m,
    ((0, 0, 0, 2*(2*m+1)+3, 2*m+1) : Q) [fm]⊢⁺ (0, 0, 0, 2*(3*m+3)+3, 3*m+3) := by
  intro m
  rw [show 2*(2*m+1)+3 = 4*m+5 from by ring, show 2*(3*m+3)+3 = 6*m+9 from by ring]
  apply stepStar_stepPlus_stepPlus (phaseA (4*m+5) 0 (2*m+1))
  simp only [Nat.zero_add]
  rw [show (2*m+1) + (4*m+5) = 6*m+6 from by ring, show (4:ℕ)*m+5 = 1+4*(m+1) from by ring]
  apply stepStar_stepPlus_stepPlus (manyB1 (m+1) 1 0 (6*m+6))
  simp only [Nat.zero_add]
  rw [show (6*m+6) + (m+1) = 7*m+7 from by ring, show 2*(m+1) = (2*m+1)+1 from by ring]
  apply stepStar_stepPlus_stepPlus (finish1 (2*m+1) (7*m+7))
  rw [show (7:ℕ)*m+7 = (6*m+7)+m from by ring]
  apply stepStar_stepPlus_stepPlus (phaseC1 m 2 (6*m+7))
  rw [show (6:ℕ)*m+7 = (6*m+6)+1 from by ring, show 2+3*m = 3*m+2 from by ring]
  apply stepStar_stepPlus_stepPlus (oddTail (3*m+2) (6*m+6))
  rw [show (6:ℕ)*m+6 = (3*m+3)+(3*m+3) from by ring,
      show (6:ℕ)*m+9 = 3+2*(3*m+3) from by ring, show 3*m+2+1 = 3*m+3 from by ring]
  exact stepStar_stepPlus (phaseC2 (3*m+3) 3 (3*m+3))
    (by simp only [ne_eq, Prod.mk.injEq]; omega)

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ((0, 0, 0, 3, 0) : Q)) (by execute fm 2)
  apply progress_nonhalt (P := fun q ↦ ∃ e, q = ((0, 0, 0, 2*e+3, e) : Q))
  · rintro q ⟨e, rfl⟩
    obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' e
    · exact ⟨(0, 0, 0, 2*(3*m+1)+3, 3*m+1), ⟨3*m+1, rfl⟩, macroEven m⟩
    · exact ⟨(0, 0, 0, 2*(3*m+3)+3, 3*m+3), ⟨3*m+3, rfl⟩, macroOdd m⟩
  · exact ⟨0, rfl⟩

end Sz23_694_unofficial_431
