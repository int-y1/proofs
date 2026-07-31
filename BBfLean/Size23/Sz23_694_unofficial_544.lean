import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #544: [7/60, 4/77, 363/2, 5/11, 14/5]

Vector representation:
```
-2 -1 -1  1  0
 2  0  0 -1 -1
-1  1  0  0  2
 0  0  1  0 -1
 1  0 -1  1  0
```

This Fractran program doesn't halt. The orbit passes through canonical states of the
form `(0, C, 0, 0, A)`, where the size register `e = A` is always even and `A/2` runs
through the integers `≡ 1, 2 (mod 3)` (so `A ≡ 2, 4 (mod 6)`), while `C` grows
quadratically. This machine has the same five rules as #543 but with two of the
fractions swapped, which flips the priority of `4/77` above `363/2`; no register
permutation conjugates it to #543, so the internal phase lemmas are re-derived. Each
canonical state deterministically reaches the next: rule 4 transfers `e` into `c`, a
six-step descent unit drains `c` in blocks of three while incrementing a counter `d`, a
short residue-dependent tail (for `c ≡ 1` vs `c ≡ 2`) plus a three-step drain unit
empty `c` and `d` into `a`, and finally rule 3 pumps `a` back into `e` (doubling it) and
`b`. Writing `A = 6j+2` (type X) and `A = 6j+4` (type Y) with the residual `b = C - k`
absorbed into a free parameter `f`, this gives the clean recurrences
`(0, 2j+f, 0, 0, 6j+2) ⊢⁺ (0, (2j+1)+(f+2j+1), 0, 0, 6j+4)` and
`(0, (2j+1)+f, 0, 0, 6j+4) ⊢⁺ (0, 2(j+1)+(f+2j+3), 0, 0, 6(j+1)+2)`, so the two types
alternate forever and the machine never halts.

Author: Claude
Tokens used: 72640
-/

namespace Sz23_694_unofficial_544

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+2, b+1, c+1, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b, c, d+1, e+1⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d, e+2⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+1, b, c, d+1, e⟩
  | _ => none

/-- Transfer phase: rule 4 repeatedly moves the size register `e` into `c`. -/
theorem transferN : ∀ n c d, ((0, c, d, 0, n) : Q) [fm]⊢* (0, c, d + n, 0, 0) := by
  intro n
  induction' n with n ih
  · intro c d; rw [Nat.add_zero]; finish
  · intro c d
    step fm
    apply stepStar_trans (ih c (d + 1))
    rw [show d + 1 + n = d + (n + 1) from by ring]; finish

/-- One descent unit: removes 3 from `c`, 1 from `b`, and adds 1 to `d`. -/
theorem descUnit : ∀ b c d, ((0, b + 1, c + 3, d, 0) : Q) [fm]⊢* (0, b, c, d + 1, 0) := by
  intro b c d
  step fm; step fm; step fm; step fm; step fm; step fm; finish

/-- Descent phase: `m` descent units drain `3*m` from `c` and add `m` to `d`. -/
theorem descentN : ∀ m c rem d, ((0, m + c, 3 * m + rem, d, 0) : Q) [fm]⊢*
    (0, c, rem, d + m, 0) := by
  intro m
  induction' m with m ih
  · intro c rem d; simp only [Nat.zero_add, Nat.mul_zero, Nat.add_zero]; finish
  · intro c rem d
    rw [show (m + 1) + c = (m + c) + 1 from by ring,
        show 3 * (m + 1) + rem = (3 * m + rem) + 3 from by ring]
    apply stepStar_trans (descUnit (m + c) (3 * m + rem) d)
    apply stepStar_trans (ih c rem (d + 1))
    rw [show (d + 1) + m = d + (m + 1) from by ring]; finish

/-- Tail for the residue-2 branch (`c = 2`): converts to a pure `d`-drain. -/
theorem tail2c : ∀ b k, ((0, b, 2, k, 0) : Q) [fm]⊢* (2, b, 0, k, 0) := by
  intro b k; step fm; step fm; step fm; step fm; step fm; finish

/-- Tail for the residue-1 branch (`c = 1`): converts to a pure `d`-drain. -/
theorem tail1c : ∀ b k, ((0, b, 1, k + 1, 0) : Q) [fm]⊢* (4, b + 1, 0, k, 0) := by
  intro b k; step fm; step fm; step fm; step fm; finish

/-- One drain unit: removes 2 from `d`, adds 3 to `a` and 1 to `b`. -/
theorem drainUnit : ∀ a b d, ((a + 1, b, 0, d + 2, 0) : Q) [fm]⊢* (a + 4, b + 1, 0, d, 0) := by
  intro a b d
  step fm; step fm; step fm; finish

/-- Drain phase: `n` drain units empty `2*n` from `d` into `a` and `b`. -/
theorem drainN : ∀ n a b, ((a + 1, b, 0, 2 * n, 0) : Q) [fm]⊢* (a + 1 + 3 * n, b + n, 0, 0, 0) := by
  intro n
  induction' n with n ih
  · intro a b; simp only [Nat.mul_zero, Nat.add_zero]; finish
  · intro a b
    rw [show 2 * (n + 1) = (2 * n) + 2 from by ring]
    apply stepStar_trans (drainUnit a b (2 * n))
    rw [show a + 4 = (a + 3) + 1 from by ring]
    apply stepStar_trans (ih (a + 3) (b + 1))
    rw [show (a + 3) + 1 + 3 * n = a + 1 + 3 * (n + 1) from by ring,
        show (b + 1) + n = b + (n + 1) from by ring]; finish

/-- Build phase: rule 3 pumps `a` back into `e` (doubling) and `b`. -/
theorem buildN : ∀ a b e, ((a, b, 0, 0, e) : Q) [fm]⊢* (0, b + a, 0, 0, e + 2 * a) := by
  intro a
  induction' a with a ih
  · intro b e; simp only [Nat.add_zero, Nat.mul_zero]; finish
  · intro b e
    step fm
    apply stepStar_trans (ih (b + 1) (e + 2))
    rw [show (b + 1) + a = b + (a + 1) from by ring,
        show (e + 2) + 2 * a = e + 2 * (a + 1) from by ring]; finish

/-- Canonical macro for type X (`e = 6j+2`, even descent count `2j`). -/
theorem macroX : ∀ j f, ((0, 2 * j + f, 0, 0, 6 * j + 2) : Q) [fm]⊢⁺
    (0, (2 * j + 1) + (f + 2 * j + 1), 0, 0, 6 * j + 4) := by
  intro j f
  refine stepStar_stepPlus ?_ (by intro h; simp only [Prod.mk.injEq] at h; omega)
  apply stepStar_trans (transferN (6 * j + 2) (2 * j + f) 0)
  rw [show (0 : ℕ) + (6 * j + 2) = 3 * (2 * j) + 2 from by ring]
  apply stepStar_trans (descentN (2 * j) f 2 0)
  rw [show (0 : ℕ) + 2 * j = 2 * j from by ring]
  apply stepStar_trans (tail2c f (2 * j))
  apply stepStar_trans (drainN j 1 f)
  apply stepStar_trans (buildN (1 + 1 + 3 * j) (f + j) 0)
  rw [show (f + j) + (1 + 1 + 3 * j) = (2 * j + 1) + (f + 2 * j + 1) from by ring,
      show (0 : ℕ) + 2 * (1 + 1 + 3 * j) = 6 * j + 4 from by ring]; finish

/-- Canonical macro for type Y (`e = 6j+4`, odd descent count `2j+1`). -/
theorem macroY : ∀ j f, ((0, (2 * j + 1) + f, 0, 0, 6 * j + 4) : Q) [fm]⊢⁺
    (0, 2 * (j + 1) + (f + 2 * j + 3), 0, 0, 6 * (j + 1) + 2) := by
  intro j f
  refine stepStar_stepPlus ?_ (by intro h; simp only [Prod.mk.injEq] at h; omega)
  apply stepStar_trans (transferN (6 * j + 4) ((2 * j + 1) + f) 0)
  rw [show (0 : ℕ) + (6 * j + 4) = 3 * (2 * j + 1) + 1 from by ring]
  apply stepStar_trans (descentN (2 * j + 1) f 1 0)
  rw [show (0 : ℕ) + (2 * j + 1) = 2 * j + 1 from by ring]
  apply stepStar_trans (tail1c f (2 * j))
  apply stepStar_trans (drainN j 3 (f + 1))
  apply stepStar_trans (buildN (3 + 1 + 3 * j) (f + 1 + j) 0)
  rw [show (f + 1 + j) + (3 + 1 + 3 * j) = 2 * (j + 1) + (f + 2 * j + 3) from by ring,
      show (0 : ℕ) + 2 * (3 + 1 + 3 * j) = 6 * (j + 1) + 2 from by ring]; finish

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (0, 1, 0, 0, 2)) (by execute fm 1)
  apply progress_nonhalt (P := fun q ↦ ∃ j f,
    q = ((0, 2 * j + f, 0, 0, 6 * j + 2) : Q) ∨
    q = ((0, (2 * j + 1) + f, 0, 0, 6 * j + 4) : Q))
  · intro q ⟨j, f, hq⟩
    rcases hq with h | h
    · subst h
      exact ⟨_, ⟨j, f + 2 * j + 1, Or.inr rfl⟩, macroX j f⟩
    · subst h
      exact ⟨_, ⟨j + 1, f + 2 * j + 3, Or.inl rfl⟩, macroY j f⟩
  · exact ⟨0, 1, Or.inl rfl⟩
