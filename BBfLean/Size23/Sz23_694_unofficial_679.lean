import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #679: [9/70, 25/2, 44/15, 7/55, 3/5]

Vector representation:
```
-1  2 -1 -1  0
-1  0  2  0  0
 2 -1 -1  0  1
 0  0 -1  1 -1
 0  1 -1  0  0
```

This Fractran program doesn't halt.

The canonical states have the form `(0,0,D+2,D,0)` and the machine implements the
doubling map `D ↦ 2*D+1` on the register `D` (while keeping the size register at
`D+2`). From `c₀` the machine reaches `(0,0,3,1,0)` (so `D = 1`). Each macro decomposes
into an opening `R5`, an `R3,R1,R1` drain that trades `(3,2)` off `(c,d)` for `3` added
to `b` (raising `e`), a residue-specific tail that drains the remaining `d` at `c ∈ {1,2}`,
an `R3,R2,R2` growth chain that drains `b` back into the size register, and finally an
`R4` sweep of the accumulated `e` into `d`. The doubling halts only on the residue
`D ≡ 2 (mod 3)`, but the reachable orbit stays in `{D ≢ 2 (mod 3)}` (which is closed
under `D ↦ 2*D+1`, alternating between `D ≡ 0` and `D ≡ 1`), so it never halts. Since
`D` doubles each macro, both `c` and `d` grow without bound.

Author: Claude (Opus 4.8)
Tokens used: 143092
-/

namespace Sz23_694_unofficial_679

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b, c+1, d+1, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+2, d, e⟩
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+2, b, c, d, e+1⟩
  | ⟨a, b, c+1, d, e+1⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b+1, c, d, e⟩
  | _ => none

/-- `R3,R1,R1` drain: one round trades `(3,2)` off `(c,d)` for `3` added to `b`, `1` to `e`. -/
theorem subA : ∀ k b c d e,
    ((0, b+1, c + 3*k, d + 2*k, e) : Q) [fm]⊢* (0, b+1 + 3*k, c, d, e+k) := by
  intro k; induction' k with k ih <;> intro b c d e
  · exists 0
  · rw [show c + 3*(k+1) = (c + 3*k) + 3 from by ring,
        show d + 2*(k+1) = (d + 2*k) + 2 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (b+3) c d (e+1))
    ring_nf; finish

/-- Tail drain at `c = 1` (via `R3,R2,R1`): each round drains one `d`, adds one to `b,e`. -/
theorem tailC1 : ∀ k b d e,
    ((0, b+1, 1, d + k, e) : Q) [fm]⊢* (0, b+1 + k, 1, d, e+k) := by
  intro k; induction' k with k ih <;> intro b d e
  · exists 0
  · rw [show d + (k+1) = (d + k) + 1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (b+1) d (e+1))
    ring_nf; finish

/-- Tail drain at `c = 2` (via `R3,R1,R2`): each round drains one `d`, adds one to `b,e`. -/
theorem tailC2 : ∀ k b d e,
    ((0, b+1, 2, d + k, e) : Q) [fm]⊢* (0, b+1 + k, 2, d, e+k) := by
  intro k; induction' k with k ih <;> intro b d e
  · exists 0
  · rw [show d + (k+1) = (d + k) + 1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (b+1) d (e+1))
    ring_nf; finish

/-- `R3,R2,R2` growth chain draining `b` into the size register `c` (when `d = 0`). -/
theorem grow : ∀ b c e,
    ((0, b, c+1, 0, e) : Q) [fm]⊢* (0, 0, c+1 + 3*b, 0, e+b) := by
  intro b; induction' b with b ih <;> intro c e
  · exists 0
  · step fm; step fm; step fm
    apply stepStar_trans (ih (c+3) (e+1))
    ring_nf; finish

/-- `R4` sweep of `e` into `d` (when `a = b = 0`). -/
theorem sweep : ∀ k c d,
    ((0, 0, c + k, d, k) : Q) [fm]⊢* (0, 0, c, d + k, 0) := by
  intro k; induction' k with k ih <;> intro c d
  · exists 0
  · rw [show c + (k+1) = (c + k) + 1 from by ring]
    step fm
    apply stepStar_trans (ih c (d+1))
    ring_nf; finish

/-- Macro for the `D ≡ 0 (mod 3)` family: `(0,0,3m+2,3m,0) ⊢⁺ (0,0,6m+3,6m+1,0)`. -/
theorem macro0 : ∀ m,
    ((0, 0, 3*m+2, 3*m, 0) : Q) [fm]⊢⁺ (0, 0, 6*m+3, 6*m+1, 0) := by
  intro m
  step fm
  rw [show ((0, 1, 3*m+1, 3*m, 0) : Q) = (0, 0+1, 1 + 3*m, m + 2*m, 0) from
    Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring))))]
  apply stepStar_trans (subA m 0 1 m 0)
  rw [show ((0, 0+1 + 3*m, 1, m, 0+m) : Q) = (0, 3*m+1, 1, 0 + m, m) from
    Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring))))]
  apply stepStar_trans (tailC1 m (3*m) 0 m)
  rw [show ((0, 3*m+1 + m, 1, 0, m+m) : Q) = (0, 4*m+1, 0+1, 0, 2*m) from
    Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring))))]
  apply stepStar_trans (grow (4*m+1) 0 (2*m))
  rw [show ((0, 0, 0+1 + 3*(4*m+1), 0, 2*m + (4*m+1)) : Q)
      = (0, 0, (6*m+3) + (6*m+1), 0, 6*m+1) from
    Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring))))]
  apply stepStar_trans (sweep (6*m+1) (6*m+3) 0)
  rw [show ((0, 0, 6*m+3, 0 + (6*m+1), 0) : Q) = (0, 0, 6*m+3, 6*m+1, 0) from
    Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring))))]
  finish

/-- Macro for the `D ≡ 1 (mod 3)` family: `(0,0,3m+3,3m+1,0) ⊢⁺ (0,0,6m+5,6m+3,0)`. -/
theorem macro1 : ∀ m,
    ((0, 0, 3*m+3, 3*m+1, 0) : Q) [fm]⊢⁺ (0, 0, 6*m+5, 6*m+3, 0) := by
  intro m
  step fm
  rw [show ((0, 1, 3*m+2, 3*m+1, 0) : Q) = (0, 0+1, 2 + 3*m, (m+1) + 2*m, 0) from
    Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring))))]
  apply stepStar_trans (subA m 0 2 (m+1) 0)
  rw [show ((0, 0+1 + 3*m, 2, m+1, 0+m) : Q) = (0, 3*m+1, 2, 0 + (m+1), m) from
    Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring))))]
  apply stepStar_trans (tailC2 (m+1) (3*m) 0 m)
  rw [show ((0, 3*m+1 + (m+1), 2, 0, m + (m+1)) : Q) = (0, 4*m+2, 1+1, 0, 2*m+1) from
    Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring))))]
  apply stepStar_trans (grow (4*m+2) 1 (2*m+1))
  rw [show ((0, 0, 1+1 + 3*(4*m+2), 0, (2*m+1) + (4*m+2)) : Q)
      = (0, 0, (6*m+5) + (6*m+3), 0, 6*m+3) from
    Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring))))]
  apply stepStar_trans (sweep (6*m+3) (6*m+5) 0)
  rw [show ((0, 0, 6*m+5, 0 + (6*m+3), 0) : Q) = (0, 0, 6*m+5, 6*m+3, 0) from
    Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring))))]
  finish

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ((0, 0, 3, 1, 0) : Q))
  · execute fm 6
  · apply progress_nonhalt (P := fun q ↦
      (∃ m, q = ((0, 0, 3*m+2, 3*m, 0) : Q)) ∨
      (∃ m, q = ((0, 0, 3*m+3, 3*m+1, 0) : Q)))
    · intro q hq
      rcases hq with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact ⟨(0, 0, 6*m+3, 6*m+1, 0), Or.inr ⟨2*m,
          Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring)
            (Prod.ext (by ring) (by ring))))⟩, macro0 m⟩
      · exact ⟨(0, 0, 6*m+5, 6*m+3, 0), Or.inl ⟨2*m+1,
          Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring)
            (Prod.ext (by ring) (by ring))))⟩, macro1 m⟩
    · exact Or.inr ⟨0, rfl⟩

end Sz23_694_unofficial_679
