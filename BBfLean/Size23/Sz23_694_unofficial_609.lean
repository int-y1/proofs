import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #609: [9/10, 22/21, 4459/2, 5/11, 3/91]

Vector representation:
```
-1  2 -1  0  0  0
 1 -1  0 -1  1  0
-1  0  0  3  0  1
 0  0  1  0 -1  0
 0  1  0 -1  0 -1
```

This Fractran program doesn't halt.

## Orbit structure

From `c₀` the orbit settles into the canonical family `(0, 0, 0, e+3, e, f)` (only the
`d`, `e`, `f` registers nonzero, with `d = e + 3`), which is closed under a single
macro-step mapping `(e, f) ↦ (2*e + 1, f + e)`: `e` doubles (`+1`) while the carry `f`
accumulates the old `e`. Parameterising `e = p+1` and `f = g+1` gives the clean odometer
`(p, g) ↦ (2*p + 2, g + p + 1)`, closed for all `p, g : ℕ` with no side conditions.

Each macro decomposes into four phases: an `R4` chain draining `e` into `c`; a single
`R5` step priming the block loop; an `[R2, R1]` block loop that consumes `c` down to `0`
while injecting the freed units back into `d`/`e`; and a final interleaved `R2`/`R3`
drain (`R2` has priority over `R3`) that empties `a` and `b`, rebuilding `d` and `e` for
the next canonical state. The drain terminates without halting because the invariant
`a ≥ 1 ∨ b = 0 ∨ d ≥ 1` is preserved along it, and the composite measure `4*a + 4*b + d`
strictly decreases. Since `f = g+1 ≥ 1` always holds (the sole halting risk is `R5` on an
empty `f`), the orbit grows without bound and never halts. This machine is in the
`#178/#180/#569` cluster but is not a register-relabelling of them (its `R5` rule has the
opposite sign pattern), so the macro is derived directly on its own canonical family.

Author: Claude
Tokens used: 100113
-/

namespace Sz23_694_unofficial_609

def Q := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b, c+1, d, e, f⟩ => some ⟨a, b+2, c, d, e, f⟩
  | ⟨a, b+1, c, d+1, e, f⟩ => some ⟨a+1, b, c, d, e+1, f⟩
  | ⟨a+1, b, c, d, e, f⟩ => some ⟨a, b, c, d+3, e, f+1⟩
  | ⟨a, b, c, d, e+1, f⟩ => some ⟨a, b, c+1, d, e, f⟩
  | ⟨a, b, c, d+1, e, f+1⟩ => some ⟨a, b+1, c, d, e, f⟩
  | _ => none

/-- Phase A — `R4` chain: with `a = b = 0`, move all of `e` into `c`. -/
theorem r4chain : ∀ n c d f, ((0, 0, c, d, n, f) : Q) [fm]⊢* (0, 0, c+n, d, 0, f) := by
  intro n
  induction n with
  | zero => intro c d f; simp only [Nat.add_zero]; finish
  | succ k ih =>
    intro c d f
    step fm
    apply stepStar_trans (ih (c+1) d f)
    rw [show c+(k+1) = (c+1)+k from by ring]
    finish

/-- Phase C — the `[R2, R1]` block loop: `n` rounds each remove `1` from `c` and `1`
from `d`, adding `1` to `b` and `1` to `e`. -/
theorem blockLoop : ∀ n b r e f,
    ((0, b+1, n, r+n, e, f) : Q) [fm]⊢* (0, b+1+n, 0, r, e+n, f) := by
  intro n
  induction n with
  | zero => intro b r e f; simp only [Nat.add_zero]; finish
  | succ k ih =>
    intro b r e f
    step fm
    step fm
    apply stepStar_trans (ih (b+1) r (e+1) f)
    rw [show b+1+(k+1) = (b+1)+1+k from by ring, show e+(k+1) = (e+1)+k from by ring]
    finish

/-- Phase D+E — interleaved `R2`/`R3` drain: `R2` (priority) empties `b` while `R3`
empties `a`; ends at `(0, 0, 0, d+3*a+2*b, E+b, f+a+b)`. Proven by bound induction on the
strictly decreasing measure `4*a + 4*b + d`; the invariant `a ≥ 1 ∨ b = 0 ∨ d ≥ 1`
(preserved along the drain) rules out the only halting state `(0, ≥1, 0, 0, ·, ·)`. -/
theorem drain : ∀ N a b d E f, 4*a+4*b+d ≤ N → (1 ≤ a ∨ b = 0 ∨ 1 ≤ d) →
    ((a, b, 0, d, E, f) : Q) [fm]⊢* (0, 0, 0, d+3*a+2*b, E+b, f+a+b) := by
  intro N
  induction N with
  | zero =>
    intro a b d E f hN _
    have h : a = 0 ∧ b = 0 ∧ d = 0 := by omega
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp only [Nat.mul_zero, Nat.add_zero]
    finish
  | succ N ih =>
    intro a b d E f hN hH
    rcases b with _ | b'
    · rcases a with _ | a'
      · simp only [Nat.mul_zero, Nat.add_zero]
        finish
      · step fm
        apply stepStar_trans (ih a' 0 (d+3) E (f+1) (by omega) (by omega))
        rw [show d+3*(a'+1)+2*0 = (d+3)+3*a'+2*0 from by ring,
            show f+(a'+1)+0 = (f+1)+a'+0 from by ring]
        finish
    · rcases d with _ | d'
      · have ha : 1 ≤ a := by rcases hH with h | h | h <;> omega
        obtain ⟨a'', rfl⟩ : ∃ a'', a = a''+1 := ⟨a-1, by omega⟩
        step fm
        apply stepStar_trans (ih a'' (b'+1) 3 E (f+1) (by omega) (by omega))
        rw [show 0+3*(a''+1)+2*(b'+1) = 3+3*a''+2*(b'+1) from by ring,
            show f+(a''+1)+(b'+1) = (f+1)+a''+(b'+1) from by ring]
        finish
      · step fm
        apply stepStar_trans (ih (a+1) b' d' (E+1) f (by omega) (by omega))
        rw [show (d'+1)+3*a+2*(b'+1) = d'+3*(a+1)+2*b' from by ring,
            show E+(b'+1) = (E+1)+b' from by ring,
            show f+a+(b'+1) = f+(a+1)+b' from by ring]
        finish

/-- Canonical→canonical macro: `(p, g) ↦ (2*p+2, g+p+1)`. -/
theorem macroStep : ∀ p g,
    ((0, 0, 0, p+4, p+1, g+1) : Q) [fm]⊢⁺ (0, 0, 0, 2*p+6, 2*p+3, g+p+2) := by
  intro p g
  apply stepStar_stepPlus_stepPlus (r4chain (p+1) 0 (p+4) (g+1))
  rw [Nat.zero_add]
  apply stepPlus_stepStar_stepPlus
    (show ((0, 0, p+1, p+4, 0, g+1) : Q) [fm]⊢⁺ (0, 1, p+1, p+3, 0, g) from by
      step fm; finish)
  rw [show (p+3 : ℕ) = 2+(p+1) from by ring]
  apply stepStar_trans (blockLoop (p+1) 0 2 0 g)
  simp only [Nat.zero_add]
  rw [show 1+(p+1) = p+2 from by ring]
  apply stepStar_trans (drain (4*(p+2)+2) 0 (p+2) 2 (p+1) g (by omega) (by omega))
  rw [show 2*p+6 = 2+3*0+2*(p+2) from by ring,
      show 2*p+3 = (p+1)+(p+2) from by ring,
      show g+p+2 = g+0+(p+2) from by ring]
  finish

/-- Canonical family `(0, 0, 0, p+4, p+1, g+1)`, closed under `macroStep`. -/
def C : ℕ × ℕ → Q := fun ⟨p, g⟩ ↦ ((0, 0, 0, p+4, p+1, g+1) : Q)

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := C (2, 1)) (by execute fm 12)
  apply progress_nonhalt_simple C (2, 1)
  intro ⟨p, g⟩
  exact ⟨(2*p+2, g+p+1), macroStep p g⟩

end Sz23_694_unofficial_609
