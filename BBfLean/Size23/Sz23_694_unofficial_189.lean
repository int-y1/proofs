import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #189: [14/15, 9/77, 125/7, 11/2, 63/11]

Vector representation:
```
 1 -1 -1  1  0
 0  2  0 -1 -1
 0  0  3 -1  0
-1  0  0  0  1
 0  2  0  1 -1
```

This Fractran program doesn't halt.

The canonical family is `(a, 0, c, 0, 0)` (the `a` and `c` registers set, the rest zero).
From such a state with `a ≥ 1`, rule `R4` drains all of `a` into `e` giving `(0,0,c,0,a)`,
then `R5` fires once to seed `(0,2,c,1,a-1)`. A drain phase using only `R1`/`R2`/`R3` then
runs to completion: `R2` decreases `e` (and only `R2` does), so `e` is monotone and `R3`
(which refills `c`) fires only once `e = 0`; the two conserved quantities `a+b+2e` and
`c+2b+3d+e` pin the exit state, and the measure `5e+3b+2d` strictly decreases on every
rule, so the phase terminates at the next canonical state `(2a, 0, c+a+6, 0, 0)`. The
domain condition needed for the drain never to get stuck is `a ≤ c+1`, which is preserved
by the macro `(a,c) ↦ (2a, c+a+6)`, so starting from `(1,0,0,0,0)` the machine visits
`(2^n, 0, 2^n+6n-1, 0, 0)` forever and never halts.

Author: Claude Opus 4.8
Tokens used: 198800
-/

namespace Sz23_694_unofficial_189

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+1, b, c, d+1, e⟩
  | ⟨a, b, c, d+1, e+1⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+3, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b+2, c, d+1, e⟩
  | _ => none

/-- The middle drain phase (rules `R1`/`R2`/`R3` only). With `f0 = a+b+2e` and
`f2 = c+2b+3d+e` (both conserved), and the domain condition `c+d ≥ e+1` together with a
progress guard, the phase reaches the canonical state `(f0, 0, f2, 0, 0)`. Proved by
strong induction on the measure `5e+3b+2d`. -/
theorem drain : ∀ M a b c d e f0 f2, 5 * e + 3 * b + 2 * d = M → c + d ≥ e + 1 →
    (1 ≤ d ∨ e = 0 ∨ 1 ≤ b) → f0 = a + b + 2 * e → f2 = c + 2 * b + 3 * d + e →
    (⟨a, b, c, d, e⟩ : Q) [fm]⊢* ⟨f0, 0, f2, 0, 0⟩ := by
  intro M
  induction' M using Nat.strongRecOn with M ih
  intro a b c d e f0 f2 hM hcd hex hf0 hf2
  rcases e with _ | e
  · rcases b with _ | b
    · rcases d with _ | d
      · -- terminal state
        rw [hf0, hf2, show a + 0 + 2 * 0 = a from by ring,
          show c + 2 * 0 + 3 * 0 + 0 = c from by ring]
        exact ⟨0, rfl⟩
      · -- R3 fires
        step fm
        exact ih (5 * 0 + 3 * 0 + 2 * d) (by omega) a 0 (c + 3) d 0 f0 f2 rfl
          (by omega) (by omega) (by omega) (by omega)
    · rcases c with _ | c
      · rcases d with _ | d
        · exact absurd hcd (by omega)
        · -- R3 fires
          step fm
          exact ih (5 * 0 + 3 * (b + 1) + 2 * d) (by omega) a (b + 1) 3 d 0 f0 f2 rfl
            (by omega) (by omega) (by omega) (by omega)
      · -- R1 fires
        step fm
        exact ih (5 * 0 + 3 * b + 2 * (d + 1)) (by omega) (a + 1) b c (d + 1) 0 f0 f2 rfl
          (by omega) (by omega) (by omega) (by omega)
  · rcases b with _ | b
    · rcases d with _ | d
      · exact absurd hex (by omega)
      · -- R2 fires
        step fm
        exact ih (5 * e + 3 * 2 + 2 * d) (by omega) a 2 c d e f0 f2 rfl
          (by omega) (by omega) (by omega) (by omega)
    · rcases c with _ | c
      · rcases d with _ | d
        · exact absurd hcd (by omega)
        · -- R2 fires
          step fm
          exact ih (5 * e + 3 * (b + 3) + 2 * d) (by omega) a (b + 3) 0 d e f0 f2 rfl
            (by omega) (by omega) (by omega) (by omega)
      · -- R1 fires
        step fm
        exact ih (5 * (e + 1) + 3 * b + 2 * (d + 1)) (by omega) (a + 1) b c (d + 1) (e + 1) f0 f2
          rfl (by omega) (by omega) (by omega) (by omega)

/-- Phase `R4`: drain all of the `a` register into `e`. -/
theorem r4phase : ∀ k c e, (⟨k, 0, c, 0, e⟩ : Q) [fm]⊢* ⟨0, 0, c, 0, e + k⟩ := by
  intro k
  induction k with
  | zero => intro c e; rw [show e + 0 = e from rfl]; exact ⟨0, rfl⟩
  | succ k ih =>
    intro c e
    step fm
    apply stepStar_trans (ih c (e + 1))
    rw [show e + (k + 1) = (e + 1) + k from by omega]
    exact ⟨0, rfl⟩

/-- The canonical → canonical macro: `(a+1, 0, c, 0, 0) ⊢⁺ (2a+2, 0, c+a+7, 0, 0)`,
valid whenever `a ≤ c` (i.e. the source satisfies `a+1 ≤ c+1`). -/
theorem macroStep : ∀ A c, A ≤ c →
    (⟨A + 1, 0, c, 0, 0⟩ : Q) [fm]⊢⁺ ⟨2 * A + 2, 0, c + A + 7, 0, 0⟩ := by
  intro A c hAc
  have h4 : (⟨A + 1, 0, c, 0, 0⟩ : Q) [fm]⊢* ⟨0, 0, c, 0, A + 1⟩ := by
    have h := r4phase (A + 1) c 0
    rw [Nat.zero_add] at h
    exact h
  have hd : (⟨0, 2, c, 1, A⟩ : Q) [fm]⊢* ⟨2 * A + 2, 0, c + A + 7, 0, 0⟩ :=
    drain (5 * A + 3 * 2 + 2 * 1) 0 2 c 1 A (2 * A + 2) (c + A + 7) rfl
      (by omega) (by omega) (by omega) (by omega)
  apply stepStar_stepPlus_stepPlus h4
  exact step_stepStar_stepPlus (by rfl) hd

theorem nonhalt : ¬halts fm c₀ := by
  apply progress_nonhalt (fm := fm)
    (P := fun q ↦ ∃ A c, q = (⟨A + 1, 0, c, 0, 0⟩ : Q) ∧ A ≤ c)
  · rintro q ⟨A, c, rfl, hAc⟩
    exact ⟨⟨2 * A + 2, 0, c + A + 7, 0, 0⟩,
      ⟨2 * A + 1, c + A + 7, rfl, by omega⟩,
      macroStep A c hAc⟩
  · exact ⟨0, 0, rfl, le_refl 0⟩

end Sz23_694_unofficial_189
