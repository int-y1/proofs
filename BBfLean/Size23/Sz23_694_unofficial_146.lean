import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #146: [11/315, 20/3, 9/22, 7/2, 33/7]

Vector representation:
```
 0 -2 -1 -1  1
 2 -1  1  0  0
-1  2  0  0 -1
-1  0  0  1  0
 0  1  0 -1  1
```

This Fractran program doesn't halt. The orbit passes through canonical states of the
form `(a, 0, c, 0, 0)`, where `a` runs through the integers `≡ 1, 2 (mod 3)` (starting
`5, 7, 11, 13, 17, …`) and `c` grows quadratically. Writing `a = 3m+r` with `r ∈ {1, 2}`
and `c = m + f`, each canonical state deterministically reaches the next one: the `a`
register is transferred to `d`, a descent macro drains `d` in blocks of three (each
lowering `c` by one and raising a counter `e`), a short residue-dependent tail resets `d`
to zero, and a build macro pumps the counter back into `a` and `c`. This gives the clean
recurrences `(3m+1,0,m+f,0,0) ⊢⁺ (3(m+1)+2,0,(m+1)+(m+f+2),0,0)` and
`(3m+2,0,m+f,0,0) ⊢⁺ (3(m+1)+1,0,(m+1)+(m+f+1),0,0)`, so the machine loops forever.

Author: Claude Opus 4.8
Tokens used: 133553
-/

namespace Sz23_694_unofficial_146

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+2, c+1, d+1, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+2, b, c+1, d, e⟩
  | ⟨a+1, b, c, d, e+1⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+1, c, d, e+1⟩
  | _ => none

/-- Transfer phase: rule 4 repeatedly moves `a` into `d`. -/
theorem transferN : ∀ n c d, ((n, 0, c, d, 0) : Q) [fm]⊢* (0, 0, c, d + n, 0) := by
  intro n
  induction' n with n ih
  · intro c d; rw [Nat.add_zero]; finish
  · intro c d
    step fm
    apply stepStar_trans (ih c (d + 1))
    rw [show d + 1 + n = d + (n + 1) from by ring]; finish

/-- One descent unit: rules 5,2,3,1,3,1 remove 3 from `d`, 1 from `c`, add 1 to `e`. -/
theorem descUnit : ∀ c d e, ((0, 0, c + 1, d + 4, e) : Q) [fm]⊢* (0, 0, c, d + 1, e + 1) := by
  intro c d e
  step fm; step fm; step fm; step fm; step fm; step fm; finish

/-- Descent phase: `m` descent units. -/
theorem descentN : ∀ m c d e, ((0, 0, m + c, (d + 1) + 3 * m, e) : Q) [fm]⊢*
    (0, 0, c, d + 1, e + m) := by
  intro m
  induction' m with m ih
  · intro c d e; simp only [Nat.zero_add, Nat.mul_zero, Nat.add_zero]; finish
  · intro c d e
    rw [show (m + 1) + c = (m + c) + 1 from by ring,
        show (d + 1) + 3 * (m + 1) = (d + 3 * m) + 4 from by ring]
    apply stepStar_trans (descUnit (m + c) (d + 3 * m) e)
    rw [show (d + 3 * m) + 1 = (d + 1) + 3 * m from by ring]
    apply stepStar_trans (ih c d (e + 1))
    rw [show (e + 1) + m = e + (m + 1) from by ring]; finish

/-- Tail for the `a ≡ 1 (mod 3)` residue (final `d = 1`): rules 5,2. -/
theorem tailA : ∀ c e, ((0, 0, c, 1, e) : Q) [fm]⊢* (2, 0, c + 1, 0, e + 1) := by
  intro c e; step fm; step fm; finish

/-- Tail for the `a ≡ 2 (mod 3)` residue (final `d = 2`): rules 5,2,3,1. -/
theorem tailB : ∀ c e, ((0, 0, c, 2, e) : Q) [fm]⊢* (1, 0, c, 0, e + 1) := by
  intro c e; step fm; step fm; step fm; step fm; finish

/-- One build unit: rules 3,2,2 pump one unit of `e` into `a` (+3) and `c` (+2). -/
theorem buildUnit : ∀ a c k, ((a + 1, 0, c, 0, k + 1) : Q) [fm]⊢* (a + 4, 0, c + 2, 0, k) := by
  intro a c k
  refine stepStar_trans (step_stepStar (show fm (a + 1, 0, c, 0, k + 1) = some (a, 2, c, 0, k)
    from ?_)) ?_
  · rcases c with _ | c <;> rfl
  refine stepStar_trans (step_stepStar (show fm (a, 2, c, 0, k) = some (a + 2, 1, c + 1, 0, k)
    from ?_)) ?_
  · rcases c with _ | c <;> rfl
  exact step_stepStar (show fm (a + 2, 1, c + 1, 0, k) = some (a + 4, 0, c + 2, 0, k) from rfl)

/-- Build phase: `k` build units drain the counter `e` back into `a` and `c`. -/
theorem buildN : ∀ k a c, ((a + 1, 0, c, 0, k) : Q) [fm]⊢* (a + 1 + 3 * k, 0, c + 2 * k, 0, 0) := by
  intro k
  induction' k with k ih
  · intro a c; simp only [Nat.mul_zero, Nat.add_zero]; finish
  · intro a c
    apply stepStar_trans (buildUnit a c k)
    rw [show a + 4 = (a + 3) + 1 from by ring]
    apply stepStar_trans (ih (a + 3) (c + 2))
    rw [show (a + 3) + 1 + 3 * k = a + 1 + 3 * (k + 1) from by ring,
        show (c + 2) + 2 * k = c + 2 * (k + 1) from by ring]; finish

/-- Canonical macro for the `a ≡ 1 (mod 3)` residue. -/
theorem macroA : ∀ m f, ((3 * m + 1, 0, m + f, 0, 0) : Q) [fm]⊢⁺
    (3 * (m + 1) + 2, 0, (m + 1) + (m + f + 2), 0, 0) := by
  intro m f
  refine stepStar_stepPlus ?_ (by intro h; simp only [Prod.mk.injEq] at h; omega)
  apply stepStar_trans (transferN (3 * m + 1) (m + f) 0)
  rw [show (0 : ℕ) + (3 * m + 1) = (0 + 1) + 3 * m from by ring]
  apply stepStar_trans (descentN m f 0 0)
  rw [show (0 : ℕ) + 1 = 1 from by ring, show (0 : ℕ) + m = m from by ring]
  apply stepStar_trans (tailA f m)
  apply stepStar_trans (buildN (m + 1) 1 (f + 1))
  rw [show 1 + 1 + 3 * (m + 1) = 3 * (m + 1) + 2 from by ring,
      show (f + 1) + 2 * (m + 1) = (m + 1) + (m + f + 2) from by ring]; finish

/-- Canonical macro for the `a ≡ 2 (mod 3)` residue. -/
theorem macroB : ∀ m f, ((3 * m + 2, 0, m + f, 0, 0) : Q) [fm]⊢⁺
    (3 * (m + 1) + 1, 0, (m + 1) + (m + f + 1), 0, 0) := by
  intro m f
  refine stepStar_stepPlus ?_ (by intro h; simp only [Prod.mk.injEq] at h; omega)
  apply stepStar_trans (transferN (3 * m + 2) (m + f) 0)
  rw [show (0 : ℕ) + (3 * m + 2) = (1 + 1) + 3 * m from by ring]
  apply stepStar_trans (descentN m f 1 0)
  rw [show (1 : ℕ) + 1 = 2 from by ring, show (0 : ℕ) + m = m from by ring]
  apply stepStar_trans (tailB f m)
  apply stepStar_trans (buildN (m + 1) 0 f)
  rw [show 0 + 1 + 3 * (m + 1) = 3 * (m + 1) + 1 from by ring,
      show f + 2 * (m + 1) = (m + 1) + (m + f + 1) from by ring]; finish

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (5, 0, 3, 0, 0)) (by execute fm 6)
  apply progress_nonhalt (P := fun q ↦ ∃ m f,
    q = ((3 * m + 1, 0, m + f, 0, 0) : Q) ∨ q = ((3 * m + 2, 0, m + f, 0, 0) : Q))
  · intro q ⟨m, f, hq⟩
    rcases hq with h | h
    · subst h
      exact ⟨_, ⟨m + 1, m + f + 2, Or.inr rfl⟩, macroA m f⟩
    · subst h
      exact ⟨_, ⟨m + 1, m + f + 1, Or.inl rfl⟩, macroB m f⟩
  · exact ⟨1, 2, Or.inr rfl⟩
