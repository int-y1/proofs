import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #548: [7/90, 9/77, 605/3, 2/11, 21/2]

Vector representation:
```
-1 -2 -1  1  0
 0  2  0 -1 -1
 0 -1  1  0  2
 1  0  0  0 -1
-1  1  0  1  0
```

This Fractran program doesn't halt. The orbit passes through canonical states of the
form `(0, 0, C, 0, E)`, where the size register `e = E` runs through the integers coprime
to `6` (`E ≡ 5, 1 (mod 6)`) while the accumulator `c = C` grows quadratically. This
machine has exactly the same five rules as the proven cluster member #547; the two only
differ by the priority order of the two fractions `9/77` and `605/3` (rules `R2` and `R3`).
That swap leaves the canonical family, the 5-step bootstrap and the transfer/descent/tail
phases unchanged (verified numerically against `#eval`), but it reshapes the final drain:
here rule 2 (higher priority) fires whenever `d, e ≥ 1`, growing `b`, and rule 3 only drains
`b` back into `c`/`e` once `e` runs out, so the drain is an interleaved competition rather
than #547's clean three-step unit. This drain is re-derived by strong induction on the
measure `3*d + b`, which strictly decreases on every step, giving the same net effect
`(0,0,c,d,e) ⊢* (0,0,c+2d,0,e+3d)`. Each canonical state deterministically reaches the next:
rule 4 transfers `e` into `a`, a six-step descent unit drains `a` in blocks of three while
filling a counter `d`, a short residue-dependent tail (for `a ≡ 2` vs `a ≡ 1 (mod 3)`)
leaves a pure `(0,0,·,d,·)` state, and the interleaved drain empties `d` into `c` and `e`.
Writing `E = 6j+5` (type X) and `E = 6j+7` (type Y) with
the residual accumulator absorbed into a free parameter `f`, this gives the clean recurrences
`(0, 0, (2j+1)+f, 0, 6j+5) ⊢⁺ (0, 0, (2j+2)+(2j+2+f), 0, 6j+7)` and
`(0, 0, (2j+2)+f, 0, 6j+7) ⊢⁺ (0, 0, (2(j+1)+1)+(2j+4+f), 0, 6(j+1)+5)`, so the two types
alternate forever and the machine never halts.

Author: Claude
Tokens used: 76881
-/

namespace Sz23_694_unofficial_548

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+2, c+1, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b, c, d+1, e+1⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e+2⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a+1, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d+1, e⟩
  | _ => none

/-- Atomic rule-4 step, generic over the (possibly zero) leading register `a`. -/
theorem stepR4 : ∀ a c e, ((a, 0, c, 0, e + 1) : Q) [fm]⊢ (a + 1, 0, c, 0, e) := by
  intro a c e; cases a <;> rfl

/-- Transfer phase: rule 4 repeatedly moves the size register `e` into `a`. -/
theorem transferN : ∀ n a c, ((a, 0, c, 0, n) : Q) [fm]⊢* (a + n, 0, c, 0, 0) := by
  intro n
  induction' n with n ih
  · intro a c; rw [Nat.add_zero]; finish
  · intro a c
    apply stepStar_trans (step_stepStar (stepR4 a c n))
    apply stepStar_trans (ih (a + 1) c)
    rw [show a + 1 + n = a + (n + 1) from by ring]; finish

/-- One descent unit: removes 3 from `a`, 1 from `c`, and adds 1 to `d`. -/
theorem descentUnit : ∀ a c d, ((a + 3, 0, c + 1, d, 0) : Q) [fm]⊢* (a, 0, c, d + 1, 0) := by
  intro a c d
  step fm; step fm; step fm; step fm; step fm; step fm; finish

/-- Descent phase: `k` descent units drain `3*k` from `a` and `k` from `c`, adding `k` to `d`. -/
theorem descentN : ∀ k a c d, ((3 * k + a, 0, k + c, d, 0) : Q) [fm]⊢*
    (a, 0, c, d + k, 0) := by
  intro k
  induction' k with k ih
  · intro a c d; simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero]; finish
  · intro a c d
    rw [show 3 * (k + 1) + a = (3 * k + a) + 3 from by ring,
        show (k + 1) + c = (k + c) + 1 from by ring]
    apply stepStar_trans (descentUnit (3 * k + a) (k + c) d)
    apply stepStar_trans (ih a c (d + 1))
    rw [show (d + 1) + k = d + (k + 1) from by ring]; finish

/-- Tail for `a = 2` (`a ≡ 2 (mod 3)`, type X): drops into a pure `(0,0,·,·,·)` state. -/
theorem tailX : ∀ c d, ((2, 0, c, d, 0) : Q) [fm]⊢* (0, 0, c, d + 1, 1) := by
  intro c d; step fm; step fm; step fm; step fm; finish

/-- Tail for `a = 1` (`a ≡ 1 (mod 3)`, type Y): drops into a pure `(0,0,·,·,·)` state. -/
theorem tailY : ∀ c d, ((1, 0, c, d, 0) : Q) [fm]⊢* (0, 0, c + 1, d + 1, 2) := by
  intro c d; step fm; step fm; finish

/-- Pure `b`-drain via rule 3 (fires when `d = 0`): each unit moves 1 from `b` to `c`
and adds 2 to `e`. -/
theorem drainB : ∀ b c e, ((0, b, c, 0, e) : Q) [fm]⊢* (0, 0, c + b, 0, e + 2 * b) := by
  intro b
  induction' b with b ih <;> intro c e
  · simp only [Nat.add_zero, Nat.mul_zero]; finish
  · step fm
    apply stepStar_trans (ih (c + 1) (e + 2))
    rw [show c + (b + 1) = (c + 1) + b from by ring,
        show e + 2 * (b + 1) = (e + 2) + 2 * b from by ring]; finish

/-- Interleaved drain: from `(0, b, c, d, e)` with `e ≥ 1 ∨ b ≥ 1`, the machine drains
both `d` (via rule 2, which requires `d, e ≥ 1` and grows `b`) and `b` (via rule 3, when
`e = 0`), reaching the pure state `(0, 0, c+b+2d, 0, e+2b+3d)`. Proved by strong induction
on the measure `3*d + b`, which strictly decreases on every step. -/
theorem drainAll : ∀ m b c d e, 3 * d + b = m → (1 ≤ e ∨ 1 ≤ b) →
    ((0, b, c, d, e) : Q) [fm]⊢* (0, 0, c + b + 2 * d, 0, e + 2 * b + 3 * d) := by
  intro m
  induction' m using Nat.strongRecOn with m ih
  intro b c d e hm hpre
  rcases d with _ | d'
  · simp only [Nat.mul_zero, Nat.add_zero]
    exact drainB b c e
  · rcases e with _ | e'
    · rcases b with _ | b'
      · exact absurd hpre (by omega)
      · step fm
        apply stepStar_trans
          (ih (3 * (d' + 1) + b') (by omega) b' (c + 1) (d' + 1) 2 (by ring) (Or.inl (by omega)))
        rw [show c + (b' + 1) + 2 * (d' + 1) = (c + 1) + b' + 2 * (d' + 1) from by ring,
            show (0 : ℕ) + 2 * (b' + 1) + 3 * (d' + 1) = 2 + 2 * b' + 3 * (d' + 1) from by ring]
        finish
    · step fm
      apply stepStar_trans
        (ih (3 * d' + (b + 2)) (by omega) (b + 2) c d' e' (by ring) (Or.inr (by omega)))
      rw [show c + b + 2 * (d' + 1) = c + (b + 2) + 2 * d' from by ring,
          show (e' + 1) + 2 * b + 3 * (d' + 1) = e' + 2 * (b + 2) + 3 * d' from by ring]
      finish

/-- Canonical macro for type X (`e = 6j+5`, descent count `2j+1`, tail `a = 2`). -/
theorem macroX : ∀ j f, ((0, 0, (2 * j + 1) + f, 0, 6 * j + 5) : Q) [fm]⊢⁺
    (0, 0, (2 * j + 2) + (2 * j + 2 + f), 0, 6 * j + 7) := by
  intro j f
  refine stepStar_stepPlus ?_ (by intro h; simp only [Prod.mk.injEq] at h; omega)
  apply stepStar_trans (transferN (6 * j + 5) 0 ((2 * j + 1) + f))
  rw [show (0 : ℕ) + (6 * j + 5) = 3 * (2 * j + 1) + 2 from by ring]
  apply stepStar_trans (descentN (2 * j + 1) 2 f 0)
  rw [show (0 : ℕ) + (2 * j + 1) = 2 * j + 1 from by ring]
  apply stepStar_trans (tailX f (2 * j + 1))
  rw [show (2 * j + 1) + 1 = 2 * j + 2 from by ring]
  apply stepStar_trans (drainAll (3 * (2 * j + 2)) 0 f (2 * j + 2) 1 (by ring) (Or.inl (by omega)))
  rw [show f + 0 + 2 * (2 * j + 2) = (2 * j + 2) + (2 * j + 2 + f) from by ring,
      show (1 : ℕ) + 2 * 0 + 3 * (2 * j + 2) = 6 * j + 7 from by ring]; finish

/-- Canonical macro for type Y (`e = 6j+7`, descent count `2j+2`, tail `a = 1`). -/
theorem macroY : ∀ j f, ((0, 0, (2 * j + 2) + f, 0, 6 * j + 7) : Q) [fm]⊢⁺
    (0, 0, (2 * (j + 1) + 1) + (2 * j + 4 + f), 0, 6 * (j + 1) + 5) := by
  intro j f
  refine stepStar_stepPlus ?_ (by intro h; simp only [Prod.mk.injEq] at h; omega)
  apply stepStar_trans (transferN (6 * j + 7) 0 ((2 * j + 2) + f))
  rw [show (0 : ℕ) + (6 * j + 7) = 3 * (2 * j + 2) + 1 from by ring]
  apply stepStar_trans (descentN (2 * j + 2) 1 f 0)
  rw [show (0 : ℕ) + (2 * j + 2) = 2 * j + 2 from by ring]
  apply stepStar_trans (tailY f (2 * j + 2))
  rw [show (2 * j + 2) + 1 = 2 * j + 3 from by ring]
  apply stepStar_trans
    (drainAll (3 * (2 * j + 3)) 0 (f + 1) (2 * j + 3) 2 (by ring) (Or.inl (by omega)))
  rw [show (f + 1) + 0 + 2 * (2 * j + 3) = (2 * (j + 1) + 1) + (2 * j + 4 + f) from by ring,
      show (2 : ℕ) + 2 * 0 + 3 * (2 * j + 3) = 6 * (j + 1) + 5 from by ring]; finish

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (0, 0, 3, 0, 5)) (by execute fm 5)
  apply progress_nonhalt (P := fun q ↦ ∃ j f,
    q = ((0, 0, (2 * j + 1) + f, 0, 6 * j + 5) : Q) ∨
    q = ((0, 0, (2 * j + 2) + f, 0, 6 * j + 7) : Q))
  · intro q ⟨j, f, hq⟩
    rcases hq with h | h
    · subst h
      exact ⟨_, ⟨j, 2 * j + 2 + f, Or.inr rfl⟩, macroX j f⟩
    · subst h
      exact ⟨_, ⟨j + 1, 2 * j + 4 + f, Or.inl rfl⟩, macroY j f⟩
  · exact ⟨0, 2, Or.inl rfl⟩

end Sz23_694_unofficial_548
