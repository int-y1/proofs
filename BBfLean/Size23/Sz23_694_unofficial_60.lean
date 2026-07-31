import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #60: [1/30, 35/3, 81/77, 2/7, 99/2]

Vector representation:
```
-1 -1 -1  0  0
 0 -1  1  1  0
 0  4  0 -1 -1
 1  0  0 -1  0
-1  2  0  0  1
```

This Fractran program doesn't halt.

The reachable orbit visits canonical states of the form `(0,0,c,d,e)` with `d ∈ {1,2}`
and `e ≥ 1`. From such a state the machine first drains `e` into `(c,d)` via a `R3,R2,R2,R2,R2`
descent (`c += 4`, `d += 3`, `e -= 1` per unit), then drains `d` into `a` via `R4`, then drains
`a` back via `R5,R1,R1` rounds (each round `a -= 3`, `c -= 2`, `e += 1`). Because `d = d₀ + 3e`
with `d₀ ∈ {1,2}`, register `a` always ends a round with remainder `1` or `2` (never `0`), so the
machine never gets stuck. The two canonical-to-canonical macros are:

* `(0,0,c,2,n+1) ⊢⁺ (0,0,c+2(n+1),1,n+2)`
* `(0,0,c,1,n+1) ⊢⁺ (0,0,c+2(n+1)+2,2,n+2)`

with `d` alternating `2 → 1 → 2 → …` forever, so the machine steps forever.

Author: Claude Opus 4.8
Tokens used: 100045
-/

namespace Sz23_694_unofficial_60

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c+1, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c+1, d+1, e⟩
  | ⟨a, b, c, d+1, e+1⟩ => some ⟨a, b+4, c, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a+1, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+2, c, d, e+1⟩
  | _ => none

/-- Descent: `R3,R2,R2,R2,R2` moves one unit of `e` into `c` (`+4`) and `d` (`+3`). -/
theorem descent : ∀ e c d, (⟨0, 0, c, d+1, e⟩ : Q) [fm]⊢* ⟨0, 0, c+4*e, d+1+3*e, 0⟩ := by
  intro e; induction e with
  | zero => intro c d; rw [show c+4*0 = c from by ring, show d+1+3*0 = d+1 from by ring]; finish
  | succ e ih =>
    intro c d
    step fm; step fm; step fm; step fm; step fm
    apply stepStar_trans (ih (c+4) (d+3))
    rw [show (c+4)+4*e = c+4*(e+1) from by ring,
        show (d+3)+1+3*e = d+1+3*(e+1) from by ring]; finish

/-- `R4` drain: `d` is moved into `a`. -/
theorem drain4 : ∀ n a c, (⟨a, 0, c, n, 0⟩ : Q) [fm]⊢* ⟨a+n, 0, c, 0, 0⟩ := by
  intro n; induction n with
  | zero => intro a c; rw [Nat.add_zero]; finish
  | succ n ih =>
    intro a c
    step fm
    apply stepStar_trans (ih (a+1) c)
    rw [show (a+1)+n = a+(n+1) from by ring]; finish

/-- Rounds: each `R5,R1,R1` round subtracts `3` from `a`, `2` from `c`, adds `1` to `e`. -/
theorem rounds : ∀ r a c E, (⟨3*r+a, 0, 2*r+c, 0, E⟩ : Q) [fm]⊢* ⟨a, 0, c, 0, E+r⟩ := by
  intro r; induction r with
  | zero =>
    intro a c E
    rw [show 3*0+a = a from by ring, show 2*0+c = c from by ring, Nat.add_zero]; finish
  | succ r ih =>
    intro a c E
    rw [show 3*(r+1)+a = ((3*r+a)+2)+1 from by ring,
        show 2*(r+1)+c = ((2*r+c)+1)+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih a c (E+1))
    rw [show (E+1)+r = E+(r+1) from by ring]; finish

/-- Macro from a `d = 2` canonical state to the next (`d = 1`) canonical state. -/
theorem macroA : ∀ n c, (⟨0, 0, c, 2, n+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, c+2*(n+1), 1, n+2⟩ := by
  intro n c
  apply stepStar_stepPlus_stepPlus (descent (n+1) c 1)
  apply stepStar_stepPlus_stepPlus (drain4 (1+1+3*(n+1)) 0 (c+4*(n+1)))
  rw [show (0:ℕ)+(1+1+3*(n+1)) = 3*(n+1)+2 from by ring,
      show c+4*(n+1) = 2*(n+1)+(c+2*n+2) from by ring]
  apply stepStar_stepPlus_stepPlus (rounds (n+1) 2 (c+2*n+2) 0)
  rw [Nat.zero_add]
  step fm; step fm; step fm; finish

/-- Macro from a `d = 1` canonical state to the next (`d = 2`) canonical state. -/
theorem macroB : ∀ n c, (⟨0, 0, c, 1, n+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, c+2*(n+1)+2, 2, n+2⟩ := by
  intro n c
  apply stepStar_stepPlus_stepPlus (descent (n+1) c 0)
  apply stepStar_stepPlus_stepPlus (drain4 (0+1+3*(n+1)) 0 (c+4*(n+1)))
  rw [show (0:ℕ)+(0+1+3*(n+1)) = 3*(n+1)+1 from by ring,
      show c+4*(n+1) = 2*(n+1)+(c+2*n+2) from by ring]
  apply stepStar_stepPlus_stepPlus (rounds (n+1) 1 (c+2*n+2) 0)
  rw [Nat.zero_add]
  step fm; step fm; step fm; finish

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨0, 0, 2, 2, 1⟩ : Q)) (by execute fm 3)
  apply progress_nonhalt (P := fun q ↦
    (∃ c n, q = (⟨0, 0, c, 2, n+1⟩ : Q)) ∨ (∃ c n, q = (⟨0, 0, c, 1, n+1⟩ : Q)))
  · rintro q (⟨c, n, rfl⟩ | ⟨c, n, rfl⟩)
    · exact ⟨⟨0, 0, c+2*(n+1), 1, n+2⟩, Or.inr ⟨c+2*(n+1), n+1, rfl⟩, macroA n c⟩
    · exact ⟨⟨0, 0, c+2*(n+1)+2, 2, n+2⟩, Or.inl ⟨c+2*(n+1)+2, n+1, rfl⟩, macroB n c⟩
  · exact Or.inl ⟨2, 0, rfl⟩

end Sz23_694_unofficial_60
