import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #681: [9/70, 44/15, 25/2, 7/55, 3/5]

Vector representation:
```
-1  2 -1 -1  0
 2 -1 -1  0  1
-1  0  2  0  0
 0  0 -1  1 -1
 0  1 -1  0  0
```

This Fractran program doesn't halt.

This machine is the priority-flip sibling of #679: the two fractions `44/15` and
`25/2` are swapped in order, so where both apply the machine now fires the
`b`-consuming rule (`44/15`) before the `c`-doubling rule (`25/2`). The canonical
states are the same, `(0,0,D+2,D,0)`, and the machine implements the same doubling
map `D ↦ 2*D+1` on `D` (keeping the size register at `D+2`); from `c₀` it reaches
`(0,0,2,0,0)` (`D = 0`). The priority flip reshapes the internal path: each macro
opens with `R5`, then an interleaved `R2,R1,R1` super-round trades `(3,2)` off
`(c,d)` for `3` added to `b` and `1` to `e`, a residue tail (`c ∈ {1,2}`) drains the
remaining `d`, an interleaved super-round then drains `b` back into `a` while pumping
`e`, an `R3` sweep pours `a` into the size register `c`, and finally an `R4` sweep
pours `e` into `d`. The doubling would get stuck only on `D ≡ 2 (mod 3)`, but the
reachable orbit stays in `{D ≢ 2 (mod 3)}` (closed under `D ↦ 2*D+1`, alternating
`D ≡ 0` and `D ≡ 1`), so it never halts. Since `D` doubles each macro, both `c` and
`d` grow without bound.

Author: Claude (Opus 4.8)
Tokens used: 121009
-/

namespace Sz23_694_unofficial_681

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b, c+1, d+1, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+2, b, c, d, e+1⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+2, d, e⟩
  | ⟨a, b, c+1, d, e+1⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b+1, c, d, e⟩
  | _ => none

/-- `R2,R1,R1` super-round: one round trades `(3,2)` off `(c,d)` for `3` added to `b`,
`1` to `e`. -/
theorem subA : ∀ k b c d e,
    ((0, b+1, c + 3*k, d + 2*k, e) : Q) [fm]⊢* (0, b+1 + 3*k, c, d, e+k) := by
  intro k; induction' k with k ih <;> intro b c d e
  · exists 0
  · rw [show c + 3*(k+1) = (c + 3*k) + 3 from by ring,
        show d + 2*(k+1) = (d + 2*k) + 2 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (b+3) c d (e+1))
    ring_nf; finish

/-- Tail drain at `c = 1`: each round drains one `d`, adds one to `b,e`. -/
theorem tailC1 : ∀ k b d e,
    ((0, b+1, 1, d + k, e) : Q) [fm]⊢* (0, b+1 + k, 1, d, e+k) := by
  intro k; induction' k with k ih <;> intro b d e
  · exists 0
  · rw [show d + (k+1) = (d + k) + 1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (b+1) d (e+1))
    ring_nf; finish

/-- Tail drain at `c = 2`: each round drains one `d`, adds one to `b,e`. -/
theorem tailC2 : ∀ k b d e,
    ((0, b+1, 2, d + k, e) : Q) [fm]⊢* (0, b+1 + k, 2, d, e+k) := by
  intro k; induction' k with k ih <;> intro b d e
  · exists 0
  · rw [show d + (k+1) = (d + k) + 1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (b+1) d (e+1))
    ring_nf; finish

/-- `b`-drain at `c = 1` (odd `b`): `R2,R3,R2` super-rounds pour `b` into `a` while
raising `e`; the final `R2` finishes an odd `b`, landing `b = c = d = 0`. -/
theorem drainC1 : ∀ n a e,
    ((a, 2*n+1, 1, 0, e) : Q) [fm]⊢* (a+3*n+2, 0, 0, 0, e+2*n+1) := by
  intro n; induction' n with n ih <;> intro a e
  · step fm; ring_nf; finish
  · rw [show 2*(n+1)+1 = (2*n+1)+2 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (a+3) (e+2))
    ring_nf; finish

/-- `b`-drain at `c = 2` (even `b`): `R2,R2,R3` super-rounds pour `b` into `a` while
raising `e`, landing `b = d = 0` with `c = 2`. -/
theorem drainC2 : ∀ n a e,
    ((a, 2*n, 2, 0, e) : Q) [fm]⊢* (a+3*n, 0, 2, 0, e+2*n) := by
  intro n; induction' n with n ih <;> intro a e
  · simp only [Nat.mul_zero, Nat.add_zero]; exists 0
  · rw [show 2*(n+1) = (2*n)+2 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (a+3) (e+2))
    ring_nf; finish

/-- `R3` sweep of `a` into the size register `c` (when `b = d = 0`). -/
theorem growA : ∀ a c e,
    ((a, 0, c, 0, e) : Q) [fm]⊢* (0, 0, c+2*a, 0, e) := by
  intro a; induction' a with a ih <;> intro c e
  · rw [show c+2*0 = c from by ring]; exists 0
  · step fm
    apply stepStar_trans (ih (c+2) e)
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
  rw [show ((0, 3*m+1 + m, 1, 0, m+m) : Q) = (0, 2*(2*m)+1, 1, 0, 2*m) from
    Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring))))]
  apply stepStar_trans (drainC1 (2*m) 0 (2*m))
  rw [show ((0 + 3*(2*m) + 2, 0, 0, 0, 2*m + 2*(2*m) + 1) : Q) = (6*m+2, 0, 0, 0, 6*m+1) from
    Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring))))]
  apply stepStar_trans (growA (6*m+2) 0 (6*m+1))
  rw [show ((0, 0, 0 + 2*(6*m+2), 0, 6*m+1) : Q) = (0, 0, (6*m+3) + (6*m+1), 0, 6*m+1) from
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
  rw [show ((0, 3*m+1 + (m+1), 2, 0, m + (m+1)) : Q) = (0, 2*(2*m+1), 2, 0, 2*m+1) from
    Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring))))]
  apply stepStar_trans (drainC2 (2*m+1) 0 (2*m+1))
  rw [show ((0 + 3*(2*m+1), 0, 2, 0, (2*m+1) + 2*(2*m+1)) : Q) = (6*m+3, 0, 2, 0, 6*m+3) from
    Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring))))]
  apply stepStar_trans (growA (6*m+3) 2 (6*m+3))
  rw [show ((0, 0, 2 + 2*(6*m+3), 0, 6*m+3) : Q) = (0, 0, (6*m+5) + (6*m+3), 0, 6*m+3) from
    Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring))))]
  apply stepStar_trans (sweep (6*m+3) (6*m+5) 0)
  rw [show ((0, 0, 6*m+5, 0 + (6*m+3), 0) : Q) = (0, 0, 6*m+5, 6*m+3, 0) from
    Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring))))]
  finish

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ((0, 0, 2, 0, 0) : Q))
  · execute fm 1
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
    · exact Or.inl ⟨0, rfl⟩

end Sz23_694_unofficial_681
