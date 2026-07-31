import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #120: [1/6, 9/385, 25/3, 28/5, 99/2]

Vector representation:
```
-1 -1  0  0  0
 0  2 -1 -1 -1
 0 -1  2  0  0
 2  0 -1  1  0
-1  2  0  0  1
```

This Fractran program doesn't halt.

The canonical states have the form `(a,0,0,d,0)` and split into two families by
`a mod 3`. From `c₀` the machine reaches `(4,0,0,2,0)`. The macro decomposes into an
`R5,R1,R1` drain of the first register (growing `e`), a short connector, an `R2,R2,R3`
interleave that trades `(d,e)` for `b` while keeping the size register `c = 2`, an `R3`
drain of `b` into `c`, and finally an `R4` sweep of `c` into the first register and `d`.
The net effect is the clean period-2 odometer `(3k+1,·,·,d,·) → (6k+14,·,·,d+2k+6,·)`
and `(3k+2,·,·,d,·) → (6k+10,·,·,d+2k+4,·)`, with the two residue classes alternating.
Both the first register and `d` grow without bound, so the program never halts.

Author: Claude (Opus 4.8)
Tokens used: 150852
-/

namespace Sz23_694_unofficial_120

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b, c+1, d+1, e+1⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c+2, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+2, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+2, c, d, e+1⟩
  | _ => none

/-- First-register drain via `R5,R1,R1`: three from `a` become one added to `e`. -/
theorem chain1 : ∀ m a d e, (a + 3 * m, 0, 0, d, e) [fm]⊢* (a, 0, 0, d, e + m) := by
  intro m; induction' m with m ih <;> intro a d e
  · exists 0
  · rw [show a + 3 * (m + 1) = (a + 3 * m + 2) + 1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih a d (e + 1))
    ring_nf; finish

/-- `R2,R2,R3` interleave: one round trades `(2,2)` off `(d,e)` for `3` added to `b`,
keeping the size register `c = 2`. -/
theorem interleave : ∀ n b d e,
    (0, b, 2, d + 2 * n, e + 2 * n) [fm]⊢* (0, b + 3 * n, 2, d, e) := by
  intro n; induction' n with n ih <;> intro b d e
  · exists 0
  · rw [show d + 2 * (n + 1) = (d + 2 * n + 1) + 1 from by ring,
        show e + 2 * (n + 1) = (e + 2 * n + 1) + 1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (b + 3) d e)
    ring_nf; finish

/-- `R3` drain of `b` into `c` (when `a = e = 0`). -/
theorem bdrain : ∀ b c d, (0, b, c, d, 0) [fm]⊢* (0, 0, c + 2 * b, d, 0) := by
  intro b; induction' b with b ih <;> intro c d
  · rw [show c + 2 * 0 = c from by ring]; finish
  · step fm
    apply stepStar_trans (ih (c + 2) d)
    ring_nf; finish

/-- `R4` sweep of `c` into the first register and `d` (when `b = e = 0`). -/
theorem sweep : ∀ c a d, (a, 0, c, d, 0) [fm]⊢* (a + 2 * c, 0, 0, d + c, 0) := by
  intro c; induction' c with c ih <;> intro a d
  · rw [show a + 2 * 0 = a from by ring, show d + 0 = d from by ring]; finish
  · step fm
    apply stepStar_trans (ih (a + 2) (d + 1))
    ring_nf; finish

/-- Macro for the `a ≡ 1 (mod 3)` family. -/
theorem macro_false : ∀ j g,
    ((6 * j + 4, 0, 0, 2 * j + 2 + g, 0) : Q) [fm]⊢⁺ (12 * j + 20, 0, 0, 6 * j + 10 + g, 0) := by
  intro j g
  rw [show (6 * j + 4 : ℕ) = 1 + 3 * (2 * j + 1) from by ring]
  apply stepStar_stepPlus_stepPlus (chain1 (2 * j + 1) 1 (2 * j + 2 + g) 0)
  step fm; step fm
  rw [show (2 * j + 2 + g : ℕ) = g + 2 * (j + 1) from by ring,
      show (0 + (2 * j + 1) + 1 : ℕ) = 0 + 2 * (j + 1) from by ring]
  apply stepStar_trans (interleave (j + 1) 1 g 0)
  apply stepStar_trans (bdrain (1 + 3 * (j + 1)) 2 g)
  apply stepStar_trans (sweep (2 + 2 * (1 + 3 * (j + 1))) 0 g)
  ring_nf; finish

/-- Macro for the `a ≡ 2 (mod 3)` family. -/
theorem macro_true : ∀ j g,
    ((6 * j + 2, 0, 0, 2 * j + 1 + g, 0) : Q) [fm]⊢⁺ (12 * j + 10, 0, 0, 6 * j + 5 + g, 0) := by
  intro j g
  rw [show (6 * j + 2 : ℕ) = 2 + 3 * (2 * j) from by ring]
  apply stepStar_stepPlus_stepPlus (chain1 (2 * j) 2 (2 * j + 1 + g) 0)
  step fm; step fm; step fm
  rw [show (2 * j + 1 + g : ℕ) = (g + 1) + 2 * j from by ring,
      show (0 + 2 * j + 1 : ℕ) = 1 + 2 * j from by ring]
  apply stepStar_trans (interleave j 0 (g + 1) 1)
  step fm
  apply stepStar_trans (bdrain (0 + 3 * j + 2) 1 g)
  apply stepStar_trans (sweep (1 + 2 * (0 + 3 * j + 2)) 0 g)
  ring_nf; finish

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ((4 : ℕ), (0 : ℕ), (0 : ℕ), (2 : ℕ), (0 : ℕ)))
  · execute fm 9
  · apply progress_nonhalt (P := fun q ↦
      (∃ j g, q = ((6 * j + 4, 0, 0, 2 * j + 2 + g, 0) : Q)) ∨
      (∃ j g, q = ((6 * j + 2, 0, 0, 2 * j + 1 + g, 0) : Q)))
    · intro q hq
      rcases hq with ⟨j, g, rfl⟩ | ⟨j, g, rfl⟩
      · exact ⟨(12 * j + 20, 0, 0, 6 * j + 10 + g, 0),
          Or.inr ⟨2 * j + 3, 2 * j + 3 + g,
            Prod.ext (by ring) (Prod.ext rfl (Prod.ext rfl (Prod.ext (by ring) rfl)))⟩,
          macro_false j g⟩
      · exact ⟨(12 * j + 10, 0, 0, 6 * j + 5 + g, 0),
          Or.inl ⟨2 * j + 1, 2 * j + 1 + g,
            Prod.ext (by ring) (Prod.ext rfl (Prod.ext rfl (Prod.ext (by ring) rfl)))⟩,
          macro_true j g⟩
    · exact Or.inl ⟨0, 0, rfl⟩

end Sz23_694_unofficial_120
