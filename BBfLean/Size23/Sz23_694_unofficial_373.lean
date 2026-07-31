import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #373: [5/6, 2/35, 539/2, 3/7, 350/33]

Vector representation:
```
-1 -1  1  0  0
 1  0 -1 -1  0
-1  0  0  2  1
 0  1  0 -1  0
 1 -1  2  1 -1
```

This Fractran program does NOT halt.

## Orbit structure

The reachable orbit runs through the canonical family `(0, 0, 0, D, E)` (registers
`a`, `b`, `c` empty). A previous, narrower view of the induced `(D, E)`-map looks
Collatz-like (the `E`-increment jumps around), but on the full orbit the round
index carries a hidden parity: `D` always satisfies `D mod 6 ∈ {2, 4}` and the two
classes alternate. Each canonical macro-step decomposes into four clean phases:
a `d→b` transfer (`R4` repeated), an interleaved `R5,R1,R2,R1` chain that grinds
`b` down while feeding `c` (spending one unit of `e` per triple), an `R3,R2,R2`
drain that pours `c` into `a`, and finally an `R3` descent that empties `a` into
`d` and `e`. Writing `D = 6j+2` (resp. `6j+4`) and `E = 2j+1+g` (resp. `2j+2+g`),
the macro sends `(0,0,0,6j+2,2j+1+g) ⊢⁺ (0,0,0,6j+4,6j+3+g)` and
`(0,0,0,6j+4,2j+2+g) ⊢⁺ (0,0,0,6j+8,6j+6+g)`. Both land back in the family with a
strictly larger `D` (and non-negative leftover `g`), so `E` grows quadratically and
the machine runs forever.

Author: Claude
Tokens used: 150090
-/

namespace Sz23_694_unofficial_373

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a+1, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+2, e+1⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a, b+1, c, d, e+1⟩ => some ⟨a+1, b, c+2, d+1, e⟩
  | _ => none

/-- Phase 1: `d → b` transfer (`R4` repeated) with `a = c = 0`. -/
theorem transDB : ∀ D b e, (⟨0, b, 0, D, e⟩ : Q) [fm]⊢* ⟨0, b + D, 0, 0, e⟩ := by
  intro D; induction D with
  | zero => intro b e; rw [show b + 0 = b from by ring]; finish
  | succ D ih =>
    intro b e
    step fm
    apply stepStar_trans (ih (b + 1) e)
    rw [show b + 1 + D = b + (D + 1) from by ring]; finish

/-- Phase 2a for `b ≡ 2 (mod 3)`: the `R5,R1,R2,R1` chain grinds `b` down to `0`,
feeding `c`, spending one `e` per triple and ending with `a = 1`. -/
theorem phase2a_e2 : ∀ m c e, (⟨0, 3 * m + 2, c, 0, e + m + 1⟩ : Q) [fm]⊢* ⟨1, 0, c + 3 * m + 2, 0, e⟩ := by
  intro m; induction m with
  | zero =>
    intro c e
    rw [show 3 * 0 + 2 = 2 from by ring, show e + 0 + 1 = e + 1 from by ring,
      show c + 3 * 0 + 2 = c + 2 from by ring]
    step fm; step fm; step fm; finish
  | succ m ih =>
    intro c e
    rw [show 3 * (m + 1) + 2 = 3 * m + 5 from by ring, show e + (m + 1) + 1 = e + m + 2 from by ring]
    step fm; step fm; step fm; step fm
    apply stepStar_trans (ih (c + 3) e)
    rw [show c + 3 * (m + 1) + 2 = (c + 3) + 3 * m + 2 from by ring]; finish

/-- Phase 2a for `b ≡ 1 (mod 3)`: same chain, but the final unit is `R5,R2`,
ending with `a = 2`. -/
theorem phase2a_e4 : ∀ m c e, (⟨0, 3 * m + 1, c, 0, e + m + 1⟩ : Q) [fm]⊢* ⟨2, 0, c + 3 * m + 1, 0, e⟩ := by
  intro m; induction m with
  | zero =>
    intro c e
    rw [show 3 * 0 + 1 = 1 from by ring, show e + 0 + 1 = e + 1 from by ring,
      show c + 3 * 0 + 1 = c + 1 from by ring]
    step fm; step fm; finish
  | succ m ih =>
    intro c e
    rw [show 3 * (m + 1) + 1 = 3 * m + 4 from by ring, show e + (m + 1) + 1 = e + m + 2 from by ring]
    step fm; step fm; step fm; step fm
    apply stepStar_trans (ih (c + 3) e)
    rw [show c + 3 * (m + 1) + 1 = (c + 3) + 3 * m + 1 from by ring]; finish

/-- Phase 2b: the `R3,R2,R2` drain pours `c` (in pairs) into `a`, raising `e`. -/
theorem phase2b : ∀ k a e, (⟨a + 1, 0, 2 * k, 0, e⟩ : Q) [fm]⊢* ⟨a + 1 + k, 0, 0, 0, e + k⟩ := by
  intro k; induction k with
  | zero =>
    intro a e
    rw [show 2 * 0 = 0 from by ring, show a + 1 + 0 = a + 1 from by ring, show e + 0 = e from by ring]
    finish
  | succ k ih =>
    intro a e
    rw [show 2 * (k + 1) = 2 * k + 2 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (a + 1) (e + 1))
    rw [show a + 1 + 1 + k = a + 1 + (k + 1) from by ring, show e + 1 + k = e + (k + 1) from by ring]
    finish

/-- Descent: `R3` repeated empties `a` into `d` (by 2) and `e` (by 1). -/
theorem descent : ∀ A d e, (⟨A, 0, 0, d, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, d + 2 * A, e + A⟩ := by
  intro A; induction A with
  | zero => intro d e; rw [show d + 2 * 0 = d from by ring, show e + 0 = e from by ring]; finish
  | succ A ih =>
    intro d e
    step fm
    apply stepStar_trans (ih (d + 2) (e + 1))
    rw [show (d + 2) + 2 * A = d + 2 * (A + 1) from by ring,
      show (e + 1) + A = e + (A + 1) from by ring]; finish

/-- Canonical macro-step for `D ≡ 2 (mod 6)`. -/
theorem macro2_star (j g : ℕ) :
    (⟨0, 0, 0, 6 * j + 2, 2 * j + 1 + g⟩ : Q) [fm]⊢* ⟨0, 0, 0, 6 * j + 4, 6 * j + 3 + g⟩ := by
  apply stepStar_trans (transDB (6 * j + 2) 0 (2 * j + 1 + g))
  rw [show (0 + (6 * j + 2) : ℕ) = 3 * (2 * j) + 2 from by ring,
    show (2 * j + 1 + g : ℕ) = g + 2 * j + 1 from by ring]
  apply stepStar_trans (phase2a_e2 (2 * j) 0 g)
  rw [show (0 + 3 * (2 * j) + 2 : ℕ) = 2 * (3 * j + 1) from by ring]
  apply stepStar_trans (phase2b (3 * j + 1) 0 g)
  rw [show (0 + 1 + (3 * j + 1) : ℕ) = 3 * j + 2 from by ring]
  apply stepStar_trans (descent (3 * j + 2) 0 (g + (3 * j + 1)))
  rw [show (0 + 2 * (3 * j + 2) : ℕ) = 6 * j + 4 from by ring,
    show ((g + (3 * j + 1)) + (3 * j + 2) : ℕ) = 6 * j + 3 + g from by ring]; finish

/-- Canonical macro-step for `D ≡ 4 (mod 6)`. -/
theorem macro4_star (j g : ℕ) :
    (⟨0, 0, 0, 6 * j + 4, 2 * j + 2 + g⟩ : Q) [fm]⊢* ⟨0, 0, 0, 6 * j + 8, 6 * j + 6 + g⟩ := by
  apply stepStar_trans (transDB (6 * j + 4) 0 (2 * j + 2 + g))
  rw [show (0 + (6 * j + 4) : ℕ) = 3 * (2 * j + 1) + 1 from by ring,
    show (2 * j + 2 + g : ℕ) = g + (2 * j + 1) + 1 from by ring]
  apply stepStar_trans (phase2a_e4 (2 * j + 1) 0 g)
  rw [show (0 + 3 * (2 * j + 1) + 1 : ℕ) = 2 * (3 * j + 2) from by ring]
  apply stepStar_trans (phase2b (3 * j + 2) 1 g)
  rw [show (1 + 1 + (3 * j + 2) : ℕ) = 3 * j + 4 from by ring]
  apply stepStar_trans (descent (3 * j + 4) 0 (g + (3 * j + 2)))
  rw [show (0 + 2 * (3 * j + 4) : ℕ) = 6 * j + 8 from by ring,
    show ((g + (3 * j + 2)) + (3 * j + 4) : ℕ) = 6 * j + 6 + g from by ring]; finish

/-- Macro-step for `D ≡ 2 (mod 6)` as a non-trivial (`⊢⁺`) transition. -/
theorem step2 (j g : ℕ) :
    (⟨0, 0, 0, 6 * j + 2, 2 * j + 1 + g⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 6 * j + 4, 6 * j + 3 + g⟩ :=
  stepStar_stepPlus (macro2_star j g) (by intro h; simp only [Prod.mk.injEq] at h; omega)

/-- Macro-step for `D ≡ 4 (mod 6)` as a non-trivial (`⊢⁺`) transition. -/
theorem step4 (j g : ℕ) :
    (⟨0, 0, 0, 6 * j + 4, 2 * j + 2 + g⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 6 * j + 8, 6 * j + 6 + g⟩ :=
  stepStar_stepPlus (macro4_star j g) (by intro h; simp only [Prod.mk.injEq] at h; omega)

/-- Opening: `c₀` reaches the first canonical state `(0,0,0,2,1)` via a single `R3`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 0, 2, 1⟩ : Q) := by execute fm 1

/-- The machine does not halt. -/
theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts bootstrap
  apply progress_nonhalt
    (fun q => ∃ j g, q = (⟨0, 0, 0, 6 * j + 2, 2 * j + 1 + g⟩ : Q) ∨
      q = (⟨0, 0, 0, 6 * j + 4, 2 * j + 2 + g⟩ : Q))
  · rintro q ⟨j, g, rfl | rfl⟩
    · refine ⟨⟨0, 0, 0, 6 * j + 4, 2 * j + 2 + (4 * j + 1 + g)⟩, ⟨j, 4 * j + 1 + g, Or.inr rfl⟩, ?_⟩
      rw [show (2 * j + 2 + (4 * j + 1 + g) : ℕ) = 6 * j + 3 + g from by ring]
      exact step2 j g
    · refine ⟨⟨0, 0, 0, 6 * (j + 1) + 2, 2 * (j + 1) + 1 + (4 * j + 3 + g)⟩,
        ⟨j + 1, 4 * j + 3 + g, Or.inl rfl⟩, ?_⟩
      rw [show (6 * (j + 1) + 2 : ℕ) = 6 * j + 8 from by ring,
        show (2 * (j + 1) + 1 + (4 * j + 3 + g) : ℕ) = 6 * j + 6 + g from by ring]
      exact step4 j g
  · exact ⟨0, 0, Or.inl rfl⟩

end Sz23_694_unofficial_373
