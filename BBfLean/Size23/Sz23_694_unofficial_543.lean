import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #543: [7/60, 363/2, 4/77, 5/11, 14/5]

Vector representation:
```
-2 -1 -1  1  0
-1  1  0  0  2
 2  0  0 -1 -1
 0  0  1  0 -1
 1  0 -1  1  0
```

This Fractran program doesn't halt. The orbit passes through canonical states of the
form `(0, C, 0, 0, A)`, where `A` (the size register `e`) runs through the integers
`≡ 1, 2 (mod 3)` and `C` grows quadratically. This is exactly machine #146's canonical
family `(A, 0, C, 0, 0)` under the left-cyclic register relabeling
`σ(a,b,c,d,e) = (b,c,d,e,a)`, and one checks numerically that `fm₅₄₃ ∘ σ = σ ∘ fm₁₄₆`
step for step, so #146's non-halting proof ports verbatim by applying `σ` positionally
to every state. Writing `A = 3m+r` with `r ∈ {1, 2}` and `C = m + f`, each canonical
state deterministically reaches the next: the size register is transferred, a descent
macro drains it in blocks of three (each lowering `C` by one and raising a counter), a
short residue-dependent tail resets, and a build macro pumps the counter back. This gives
the clean recurrences `(0,m+f,0,0,3m+1) ⊢⁺ (0,(m+1)+(m+f+2),0,0,3(m+1)+2)` and
`(0,m+f,0,0,3m+2) ⊢⁺ (0,(m+1)+(m+f+1),0,0,3(m+1)+1)`, so the machine loops forever.

Author: Claude
Tokens used: 62898
-/

namespace Sz23_694_unofficial_543

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+2, b+1, c+1, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d, e+2⟩
  | ⟨a, b, c, d+1, e+1⟩ => some ⟨a+2, b, c, d, e⟩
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
theorem descUnit : ∀ c d e, ((0, c + 1, d + 4, e, 0) : Q) [fm]⊢* (0, c, d + 1, e + 1, 0) := by
  intro c d e
  step fm; step fm; step fm; step fm; step fm; step fm; finish

/-- Descent phase: `m` descent units. -/
theorem descentN : ∀ m c d e, ((0, m + c, (d + 1) + 3 * m, e, 0) : Q) [fm]⊢*
    (0, c, d + 1, e + m, 0) := by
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

/-- Tail for the residue-1 branch (final `d = 1`). -/
theorem tailA : ∀ c e, ((0, c, 1, e, 0) : Q) [fm]⊢* (0, c + 1, 0, e + 1, 2) := by
  intro c e; step fm; step fm; finish

/-- Tail for the residue-2 branch (final `d = 2`). -/
theorem tailB : ∀ c e, ((0, c, 2, e, 0) : Q) [fm]⊢* (0, c, 0, e + 1, 1) := by
  intro c e; step fm; step fm; step fm; step fm; finish

/-- One build unit: pumps one counter unit back into the size register `e` (+3) and `b` (+2). -/
theorem buildUnit : ∀ a c k, ((0, c, 0, k + 1, a + 1) : Q) [fm]⊢* (0, c + 2, 0, k, a + 4) := by
  intro a c k
  refine stepStar_trans (step_stepStar (show fm (0, c, 0, k + 1, a + 1) = some (2, c, 0, k, a)
    from ?_)) ?_
  · rcases c with _ | c <;> rfl
  refine stepStar_trans (step_stepStar (show fm (2, c, 0, k, a) = some (1, c + 1, 0, k, a + 2)
    from ?_)) ?_
  · rcases c with _ | c <;> rfl
  exact step_stepStar (show fm (1, c + 1, 0, k, a + 2) = some (0, c + 2, 0, k, a + 4) from rfl)

/-- Build phase: `k` build units refill the size register from the counter. -/
theorem buildN : ∀ k a c, ((0, c, 0, k, a + 1) : Q) [fm]⊢* (0, c + 2 * k, 0, 0, a + 1 + 3 * k) := by
  intro k
  induction' k with k ih
  · intro a c; simp only [Nat.mul_zero, Nat.add_zero]; finish
  · intro a c
    apply stepStar_trans (buildUnit a c k)
    rw [show a + 4 = (a + 3) + 1 from by ring]
    apply stepStar_trans (ih (a + 3) (c + 2))
    rw [show (a + 3) + 1 + 3 * k = a + 1 + 3 * (k + 1) from by ring,
        show (c + 2) + 2 * k = c + 2 * (k + 1) from by ring]; finish

/-- Canonical macro for the residue-1 class (`e ≡ 1 mod 3`). -/
theorem macroA : ∀ m f, ((0, m + f, 0, 0, 3 * m + 1) : Q) [fm]⊢⁺
    (0, (m + 1) + (m + f + 2), 0, 0, 3 * (m + 1) + 2) := by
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

/-- Canonical macro for the residue-2 class (`e ≡ 2 mod 3`). -/
theorem macroB : ∀ m f, ((0, m + f, 0, 0, 3 * m + 2) : Q) [fm]⊢⁺
    (0, (m + 1) + (m + f + 1), 0, 0, 3 * (m + 1) + 1) := by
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
  apply stepStar_not_halts_not_halts (c₂ := (0, 3, 0, 0, 4)) (by execute fm 10)
  apply progress_nonhalt (P := fun q ↦ ∃ m f,
    q = ((0, m + f, 0, 0, 3 * m + 1) : Q) ∨ q = ((0, m + f, 0, 0, 3 * m + 2) : Q))
  · intro q ⟨m, f, hq⟩
    rcases hq with h | h
    · subst h
      exact ⟨_, ⟨m + 1, m + f + 2, Or.inr rfl⟩, macroA m f⟩
    · subst h
      exact ⟨_, ⟨m + 1, m + f + 1, Or.inl rfl⟩, macroB m f⟩
  · exact ⟨1, 2, Or.inl rfl⟩
