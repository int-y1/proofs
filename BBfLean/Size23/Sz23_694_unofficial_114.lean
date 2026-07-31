import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #114: [1/6, 5/2, 16/385, 21/5, 44/3]

Vector representation:
```
-1 -1  0  0  0
-1  0  1  0  0
 4  0 -1 -1 -1
 0  1 -1  1  0
 2 -1  0  0  1
```

This Fractran program doesn't halt.

The reachable orbit visits canonical states `(0,0,c,d,0)` with `c ≡ 1` or `5 (mod 6)`.
From such a state the machine first transfers `c` into `b` while raising `d` by `c`
(`R4` build phase, giving `(0,c,0,d+c,0)`), then drains `b` into `e` via `R5,R1,R1`
rounds (`-3` to `b`, `+1` to `e` per round, leaving a small `c ∈ {1,2}` residue), then
drains `e` back into `c` and `d` via `R3,R2,R2,R2,R2` rounds (`+3` to `c`, `-1` to `d`,
`-1` to `e` per round). The two canonical-to-canonical macros are

* `(0,0,6k+5,d,0) ⊢⁺ (0,0,6k+7,d+4k+3,0)`
* `(0,0,6k+7,d,0) ⊢⁺ (0,0,6(k+1)+5,d+4k+4,0)`

so `c` grows by `2,4,2,4,…` and `d` grows quadratically forever; the machine never halts.

Author: Claude Opus 4.8
Tokens used: 123197
-/

namespace Sz23_694_unofficial_114

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c+1, d+1, e+1⟩ => some ⟨a+4, b, c, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b+1, c, d+1, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+2, b, c, d, e+1⟩
  | _ => none

/-- Single `R4` step, generic over the symbolic `d` register. -/
theorem r4 : ∀ B c dd, (⟨0, B, c+1, dd, 0⟩ : Q) [fm]⊢ ⟨0, B+1, c, dd+1, 0⟩ := by
  intro B c dd; rcases dd with _ | dd <;> rfl

/-- Build phase: `R4` transfers `c` into `b`, raising `d` by the same amount. -/
theorem buildA : ∀ n B dd, (⟨0, B, n, dd, 0⟩ : Q) [fm]⊢* ⟨0, B+n, 0, dd+n, 0⟩ := by
  intro n; induction n with
  | zero => intro B dd; rw [Nat.add_zero, Nat.add_zero]; finish
  | succ n ih =>
    intro B dd
    apply stepStar_trans (step_stepStar (r4 B n dd))
    apply stepStar_trans (ih (B+1) (dd+1))
    rw [show (B+1)+n = B+(n+1) from by ring, show (dd+1)+n = dd+(n+1) from by ring]; finish

/-- `b`-drain rounds: each `R5,R1,R1` round moves `3` off `b` and `1` onto `e`. -/
theorem bdrainJ : ∀ j r D e, (⟨0, 3*j+r, 0, D, e⟩ : Q) [fm]⊢* ⟨0, r, 0, D, e+j⟩ := by
  intro j; induction j with
  | zero => intro r D e; rw [show 3*0+r = r from by ring, Nat.add_zero]; finish
  | succ j ih =>
    intro r D e
    rw [show 3*(j+1)+r = ((3*j+r)+2)+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih r D (e+1))
    rw [show (e+1)+j = e+(j+1) from by ring]; finish

/-- `b`-drain finish when the residue is `2`: leaves `c = 1`. -/
theorem base2 : ∀ D e, (⟨0, 2, 0, D, e⟩ : Q) [fm]⊢⁺ ⟨0, 0, 1, D, e+1⟩ := by
  intro D e; step fm; step fm; step fm; finish

/-- `b`-drain finish when the residue is `1`: leaves `c = 2`. -/
theorem base1 : ∀ D e, (⟨0, 1, 0, D, e⟩ : Q) [fm]⊢⁺ ⟨0, 0, 2, D, e+1⟩ := by
  intro D e; step fm; step fm; step fm; finish

/-- `e`-drain: each `R3,R2,R2,R2,R2` round moves `1` off `e` and `d`, adding `3` to `c`. -/
theorem b2 : ∀ e c d, (⟨0, 0, c+1, d+e, e⟩ : Q) [fm]⊢* ⟨0, 0, c+1+3*e, d, 0⟩ := by
  intro e; induction e with
  | zero => intro c d; rw [Nat.add_zero, show c+1+3*0 = c+1 from by ring]; finish
  | succ e ih =>
    intro c d
    rw [show d+(e+1) = (d+e)+1 from by ring]
    step fm; step fm; step fm; step fm; step fm
    apply stepStar_trans (ih (c+3) d)
    rw [show (c+3)+1+3*e = c+1+3*(e+1) from by ring]; finish

/-- Macro from a `c ≡ 5 (mod 6)` canonical state to the next (`c ≡ 1`) one. -/
theorem macro1 : ∀ k d, (⟨0, 0, 6*k+5, d, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 6*k+7, d+4*k+3, 0⟩ := by
  intro k d
  apply stepStar_stepPlus_stepPlus (buildA (6*k+5) 0 d)
  rw [show (0:ℕ)+(6*k+5) = 3*(2*k+1)+2 from by ring]
  apply stepStar_stepPlus_stepPlus (bdrainJ (2*k+1) 2 (d+(6*k+5)) 0)
  rw [Nat.zero_add]
  apply stepPlus_stepStar_stepPlus (base2 (d+(6*k+5)) (2*k+1))
  rw [show (2*k+1)+1 = 2*k+2 from by ring, show d+(6*k+5) = (d+4*k+3)+(2*k+2) from by ring]
  have h := b2 (2*k+2) 0 (d+4*k+3)
  rw [show (0:ℕ)+1+3*(2*k+2) = 6*k+7 from by ring, Nat.zero_add] at h
  exact h

/-- Macro from a `c ≡ 1 (mod 6)` canonical state to the next (`c ≡ 5`) one. -/
theorem macro2 : ∀ k d, (⟨0, 0, 6*k+7, d, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 6*(k+1)+5, d+4*k+4, 0⟩ := by
  intro k d
  apply stepStar_stepPlus_stepPlus (buildA (6*k+7) 0 d)
  rw [show (0:ℕ)+(6*k+7) = 3*(2*k+2)+1 from by ring]
  apply stepStar_stepPlus_stepPlus (bdrainJ (2*k+2) 1 (d+(6*k+7)) 0)
  rw [Nat.zero_add]
  apply stepPlus_stepStar_stepPlus (base1 (d+(6*k+7)) (2*k+2))
  rw [show (2*k+2)+1 = 2*k+3 from by ring, show d+(6*k+7) = (d+4*k+4)+(2*k+3) from by ring]
  have h := b2 (2*k+3) 1 (d+4*k+4)
  rw [show (1:ℕ)+1+3*(2*k+3) = 6*(k+1)+5 from by ring, show (1:ℕ)+1 = 2 from by ring] at h
  exact h

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨0, 0, 5, 0, 0⟩ : Q)) (by execute fm 10)
  apply progress_nonhalt (P := fun q ↦
    (∃ k d, q = (⟨0, 0, 6*k+5, d, 0⟩ : Q)) ∨ (∃ k d, q = (⟨0, 0, 6*k+7, d, 0⟩ : Q)))
  · rintro q (⟨k, d, rfl⟩ | ⟨k, d, rfl⟩)
    · exact ⟨⟨0, 0, 6*k+7, d+4*k+3, 0⟩, Or.inr ⟨k, d+4*k+3, rfl⟩, macro1 k d⟩
    · exact ⟨⟨0, 0, 6*(k+1)+5, d+4*k+4, 0⟩, Or.inl ⟨k+1, d+4*k+4, rfl⟩, macro2 k d⟩
  · exact Or.inl ⟨0, 0, rfl⟩

end Sz23_694_unofficial_114
