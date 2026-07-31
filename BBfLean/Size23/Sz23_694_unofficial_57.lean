import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #57: [1/30, 14/3, 3/77, 6655/2, 343/5]

Vector representation:
```
-1 -1 -1  0  0
 1 -1  0  1  0
 0  1  0 -1 -1
-1  0  1  0  3
 0  0 -1  3  0
```

This Fractran program doesn't halt.

The reachable orbit visits canonical states of two shapes: reset states
`(0,0,1,0,6j+5)` and `e=5` states `(2m,0,1,0,5)` (register `a` always even). The
canonical-to-canonical transitions are:

* reset  : `(0,0,1,0,E+3) ⊢⁺ (E,0,1,0,5)`
* stay   : `(4k+2,0,1,0,5) ⊢⁺ (6k+4,0,1,0,5)`   (`a ≡ 2 mod 4`)
* exit   : `(4k+4,0,1,0,5) ⊢⁺ (0,0,1,0,6k+11)`   (`a ≡ 0 mod 4`)

These cover every reachable canonical state, so the machine steps forever.

Author: Claude Opus 4.8
Tokens used: 135193
-/

namespace Sz23_694_unofficial_57

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c+1, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+1, b, c, d+1, e⟩
  | ⟨a, b, c, d+1, e+1⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+1, d, e+3⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b, c, d+3, e⟩
  | _ => none

/-- `R4` chain: register `a` is drained into `c` (and `e += 3` per unit). -/
theorem chain4 : ∀ n c e, (⟨n, 0, c, 0, e⟩ : Q) [fm]⊢* ⟨0, 0, c+n, 0, e+3*n⟩ := by
  intro n; induction n with
  | zero => intro c e; rw [show c+0=c from by ring, show e+3*0=e from by ring]; finish
  | succ n ih =>
    intro c e
    step fm
    apply stepStar_trans (ih (c+1) (e+3))
    rw [show (c+1)+n = c+(n+1) from by ring, show (e+3)+3*n = e+3*(n+1) from by ring]; finish

/-- Pump with `c = 0`: each `R3,R2` pair moves one unit of `e` into `a`. -/
theorem pump : ∀ E A D, (⟨A, 0, 0, D+1, E⟩ : Q) [fm]⊢* ⟨A+E, 0, 0, D+1, 0⟩ := by
  intro E; induction E with
  | zero => intro A D; rw [Nat.add_zero]; finish
  | succ E ih =>
    intro A D
    step fm; step fm
    apply stepStar_trans (ih (A+1) D)
    rw [show (A+1)+E = A+(E+1) from by ring]; finish

/-- Super-round (`R3,R2,R3,R1`) with `c > 0`: consumes one unit of `c` and `d`
and two units of `e`. -/
theorem round : ∀ C D E, (⟨0, 0, C+1, D+1, E+2⟩ : Q) [fm]⊢* ⟨0, 0, C, D, E⟩ := by
  intro C D E
  step fm; step fm; step fm; step fm; finish

/-- Block: `R5` refills `d` to `3`, then three super-rounds drain it. -/
theorem block : ∀ C E, (⟨0, 0, C+4, 0, E+6⟩ : Q) [fm]⊢* ⟨0, 0, C, 0, E⟩ := by
  intro C E
  step fm
  apply stepStar_trans (round (C+2) 2 (E+4))
  apply stepStar_trans (round (C+1) 1 (E+2))
  exact round C 0 E

/-- Repeated blocks: `c -= 4k`, `e -= 6k`. -/
theorem blocks : ∀ k C E, (⟨0, 0, C+4*k, 0, E+6*k⟩ : Q) [fm]⊢* ⟨0, 0, C, 0, E⟩ := by
  intro k; induction k with
  | zero => intro C E; rw [show C+4*0=C from by ring, show E+6*0=E from by ring]; finish
  | succ k ih =>
    intro C E
    rw [show C+4*(k+1) = (C+4*k)+4 from by ring, show E+6*(k+1) = (E+6*k)+6 from by ring]
    apply stepStar_trans (block (C+4*k) (E+6*k))
    exact ih C E

/-- Reset macro: `(0,0,1,0,E+3) ⊢⁺ (E,0,1,0,5)`. -/
theorem reset : ∀ E, (⟨0, 0, 1, 0, E+3⟩ : Q) [fm]⊢⁺ ⟨E, 0, 1, 0, 5⟩ := by
  intro E
  step fm
  apply stepStar_trans (pump (E+3) 0 2)
  rw [Nat.zero_add]
  step fm; step fm; step fm
  apply stepStar_trans (pump 2 (E+1) 1)
  step fm; step fm; step fm
  apply stepStar_trans (pump 2 (E+1) 0)
  step fm; step fm; step fm; step fm; finish

/-- Stay macro (`a ≡ 2 mod 4`): `(4k+2,0,1,0,5) ⊢⁺ (6k+4,0,1,0,5)`. -/
theorem stay : ∀ k, (⟨4*k+2, 0, 1, 0, 5⟩ : Q) [fm]⊢⁺ ⟨6*k+4, 0, 1, 0, 5⟩ := by
  intro k
  step fm
  apply stepStar_trans (chain4 (4*k+1) 2 8)
  rw [show 2+(4*k+1) = 3+4*k from by ring, show 8+3*(4*k+1) = (6*k+11)+6*k from by ring]
  apply stepStar_trans (blocks k 3 (6*k+11))
  step fm
  apply stepStar_trans (round 1 2 (6*k+9))
  apply stepStar_trans (round 0 1 (6*k+7))
  apply stepStar_trans (pump (6*k+7) 0 0)
  rw [Nat.zero_add]
  step fm; step fm; step fm; step fm; finish

/-- Exit macro (`a ≡ 0 mod 4`): `(4k+4,0,1,0,5) ⊢⁺ (0,0,1,0,6k+11)`. -/
theorem exit : ∀ k, (⟨4*k+4, 0, 1, 0, 5⟩ : Q) [fm]⊢⁺ ⟨0, 0, 1, 0, 6*k+11⟩ := by
  intro k
  step fm
  apply stepStar_trans (chain4 (4*k+3) 2 8)
  rw [show 2+(4*k+3) = 1+4*(k+1) from by ring, show 8+3*(4*k+3) = (6*k+11)+6*(k+1) from by ring]
  exact blocks (k+1) 1 (6*k+11)

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨0, 0, 1, 0, 5⟩ : Q)) (by execute fm 26)
  apply progress_nonhalt (P := fun q ↦
    (∃ j, q = (⟨0, 0, 1, 0, 6*j+5⟩ : Q)) ∨ (∃ m, q = (⟨2*m, 0, 1, 0, 5⟩ : Q)))
  · rintro q (⟨j, rfl⟩ | ⟨m, rfl⟩)
    · exact ⟨⟨6*j+2, 0, 1, 0, 5⟩,
        Or.inr ⟨3*j+1, by rw [show 2*(3*j+1) = 6*j+2 from by ring]⟩,
        reset (6*j+2)⟩
    · obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' m
      · rcases k with _ | k
        · exact ⟨⟨2, 0, 1, 0, 5⟩,
            Or.inr ⟨1, by rw [show 2*1 = 2 from by ring]⟩,
            by rw [show 2*(2*0) = 0 from by ring]; exact reset 2⟩
        · exact ⟨⟨0, 0, 1, 0, 6*k+11⟩,
            Or.inl ⟨k+1, by rw [show 6*(k+1)+5 = 6*k+11 from by ring]⟩,
            by rw [show 2*(2*(k+1)) = 4*k+4 from by ring]; exact exit k⟩
      · exact ⟨⟨6*k+4, 0, 1, 0, 5⟩,
          Or.inr ⟨3*k+2, by rw [show 2*(3*k+2) = 6*k+4 from by ring]⟩,
          by rw [show 2*(2*k+1) = 4*k+2 from by ring]; exact stay k⟩
  · exact Or.inl ⟨0, rfl⟩

end Sz23_694_unofficial_57
