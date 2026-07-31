import BBfLean.FM
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# sz23_694_unofficial #206: [2/105, 81/2, 55/3, 7/605, 3/5]

Vector representation:
```
 1 -1 -1 -1  0
-1  4  0  0  0
 0 -1  1  0  1
 0  0 -1  1 -2
 0  1 -1  0  0
```

This Fractran program doesn't halt.

This machine is the fraction-order swap of #205 (`81/2` and `55/3` exchanged), which only
changes the priority of rules `R2` (`81/2`, `a→b`) and `R3` (`55/3`, `b→c,e`). The orbit is
recurrent on the very same canonical family `(0,0,c,0,e)`, register `c` (prime 5) being the
"size" and `e` (prime 11) a coupled counter. Each canonical state runs the identical clean
odometer macro `(0,0,c,0,e) ⊢⁺ (0,0, c + e/2, 0, e + e/2 + 1)`: an `R4` chain moves `e/2`
units into `d`, an `R5/R1` opening starts the drain, and a `d`-drain governed only by rules
`R1,R2,R3` finishes it. The two quantities `4a+b+c+2d` and `4a+b+3d+e` are conserved by the
drain, and `5a+b+5d` strictly decreases each step, so the drain always lands on the next
canonical state (the priority swap only reshuffles the drain's internal path, not its
endpoint). The invariant `e/2 + 2 ≤ c` (which holds at the start `(0,0,4,0,4)` and is
preserved) keeps the macro firing forever, so the machine never halts.

Author: Claude Code (Opus 4.8)
Tokens used: 66422
-/

namespace Sz23_694_unofficial_206

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d+1, e⟩ => some ⟨a+1, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+4, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e+1⟩
  | ⟨a, b, c+1, d, e+2⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b+1, c, d, e⟩
  | _ => none

/-- Phase A (`R4` chain): move `f` units `(e -= 2, d += 1)` per step. -/
theorem chainA : ∀ f C D g, ((0, 0, C + f, D, g + 2 * f) : Q) [fm]⊢* (0, 0, C, D + f, g) := by
  intro f
  induction f with
  | zero => intro C D g; simp only [Nat.mul_zero, Nat.add_zero]; finish
  | succ f ih =>
    intro C D g
    rw [show C + (f + 1) = (C + f) + 1 from by ring,
        show g + 2 * (f + 1) = (g + 2 * f) + 2 from by ring]
    step fm
    rw [show D + (f + 1) = (D + 1) + f from by ring]
    exact ih C (D + 1) g

/-- Invariant delimiting the `R1/R2/R3` drain region. -/
def INV (a b c d : ℕ) : Prop := 1 ≤ a ∨ 2 ≤ b ∨ (1 ≤ b ∧ 1 ≤ c) ∨ d = 0

/-- The drain phase: from any `INV` state, only rules `R1,R2,R3` fire, both `4a+b+c+2d`
and `4a+b+3d+e` are conserved, and the process lands on `(0,0,·,0,·)`. Because rule `R2`
here has priority over `R3` (the #205→#206 swap), the case analysis dispatches on `a` first. -/
theorem drain : ∀ M, ∀ a b c d e, 5 * a + b + 5 * d ≤ M → INV a b c d →
    ((a, b, c, d, e) : Q) [fm]⊢* (0, 0, 4 * a + b + c + 2 * d, 0, 4 * a + b + 3 * d + e) := by
  intro M
  induction' M using Nat.strongRecOn with M ih
  intro a b c d e hM hinv
  rcases a with _ | a
  · -- a = 0
    rcases b with _ | b
    · -- a = 0, b = 0 : INV forces d = 0
      rcases d with _ | d
      · rw [show 4 * 0 + 0 + c + 2 * 0 = c from by ring,
            show 4 * 0 + 0 + 3 * 0 + e = e from by ring]
        finish
      · exfalso; unfold INV at hinv; omega
    · -- a = 0, b = b+1
      rcases c with _ | c
      · -- c = 0 : R3
        step fm
        have h := ih (5 * 0 + b + 5 * d) (by omega) 0 b 1 d (e + 1) (le_refl _)
          (by unfold INV at hinv ⊢; omega)
        rw [show 4 * 0 + (b + 1) + 0 + 2 * d = 4 * 0 + b + 1 + 2 * d from by ring,
            show 4 * 0 + (b + 1) + 3 * d + e = 4 * 0 + b + 3 * d + (e + 1) from by ring]
        exact h
      · rcases d with _ | d
        · -- d = 0 : R3
          step fm
          have h := ih (5 * 0 + b + 5 * 0) (by omega) 0 b (c + 2) 0 (e + 1) (le_refl _)
            (by unfold INV; omega)
          rw [show 4 * 0 + (b + 1) + (c + 1) + 2 * 0 = 4 * 0 + b + (c + 2) + 2 * 0 from by ring,
              show 4 * 0 + (b + 1) + 3 * 0 + e = 4 * 0 + b + 3 * 0 + (e + 1) from by ring]
          exact h
        · -- c = c+1, d = d+1 : R1
          step fm
          have h := ih (5 * 1 + b + 5 * d) (by omega) 1 b c d e (le_refl _)
            (by unfold INV; omega)
          rw [show 4 * 0 + (b + 1) + (c + 1) + 2 * (d + 1) = 4 * 1 + b + c + 2 * d from by ring,
              show 4 * 0 + (b + 1) + 3 * (d + 1) + e = 4 * 1 + b + 3 * d + e from by ring]
          exact h
  · -- a = a+1
    rcases b with _ | b
    · -- b = 0 : R2
      step fm
      have h := ih (5 * a + 4 + 5 * d) (by omega) a 4 c d e (le_refl _)
        (by unfold INV; omega)
      rw [show 4 * (a + 1) + 0 + c + 2 * d = 4 * a + 4 + c + 2 * d from by ring,
          show 4 * (a + 1) + 0 + 3 * d + e = 4 * a + 4 + 3 * d + e from by ring]
      exact h
    · rcases c with _ | c
      · -- c = 0 : R2
        step fm
        have h := ih (5 * a + (b + 5) + 5 * d) (by omega) a (b + 5) 0 d e (le_refl _)
          (by unfold INV; omega)
        rw [show 4 * (a + 1) + (b + 1) + 0 + 2 * d = 4 * a + (b + 5) + 0 + 2 * d from by ring,
            show 4 * (a + 1) + (b + 1) + 3 * d + e = 4 * a + (b + 5) + 3 * d + e from by ring]
        exact h
      · rcases d with _ | d
        · -- d = 0 : R2
          step fm
          have h := ih (5 * a + (b + 5) + 5 * 0) (by omega) a (b + 5) (c + 1) 0 e (le_refl _)
            (by unfold INV; omega)
          rw [show 4 * (a + 1) + (b + 1) + (c + 1) + 2 * 0 = 4 * a + (b + 5) + (c + 1) + 2 * 0 from by ring,
              show 4 * (a + 1) + (b + 1) + 3 * 0 + e = 4 * a + (b + 5) + 3 * 0 + e from by ring]
          exact h
        · -- c = c+1, d = d+1 : R1
          step fm
          have h := ih (5 * (a + 2) + b + 5 * d) (by omega) (a + 2) b c d e (le_refl _)
            (by unfold INV; omega)
          rw [show 4 * (a + 1) + (b + 1) + (c + 1) + 2 * (d + 1) = 4 * (a + 2) + b + c + 2 * d from by ring,
              show 4 * (a + 1) + (b + 1) + 3 * (d + 1) + e = 4 * (a + 2) + b + 3 * d + e from by ring]
          exact h

/-- The canonical→canonical macro `(0,0,c,0,2f+r) ⊢⁺ (0,0,c+f,0,3f+r+1)`. -/
theorem mainMacro : ∀ f c r, r ≤ 1 → 1 ≤ f → f + 2 ≤ c →
    ((0, 0, c, 0, 2 * f + r) : Q) [fm]⊢⁺ (0, 0, c + f, 0, 3 * f + r + 1) := by
  intro f c r hr hf hc
  obtain ⟨X, rfl⟩ : ∃ X, c = X + f + 2 := ⟨c - f - 2, by omega⟩
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  have hA : ((0, 0, X + (g + 1) + 2, 0, 2 * (g + 1) + r) : Q) [fm]⊢* (0, 0, X + 2, g + 1, r) := by
    have h := chainA (g + 1) (X + 2) 0 r
    rwa [show (X + 2) + (g + 1) = X + (g + 1) + 2 from by ring,
         show r + 2 * (g + 1) = 2 * (g + 1) + r from by ring,
         show 0 + (g + 1) = g + 1 from by ring] at h
  have hRR : ((0, 0, X + 2, g + 1, r) : Q) [fm]⊢⁺ (1, 0, X, g, r) := by
    interval_cases r <;> (step fm; step fm; finish)
  have hD : ((1, 0, X, g, r) : Q) [fm]⊢* (0, 0, 4 * 1 + 0 + X + 2 * g, 0, 4 * 1 + 0 + 3 * g + r) :=
    drain (5 * 1 + 0 + 5 * g) 1 0 X g r (le_refl _) (by unfold INV; omega)
  have hChain := stepStar_stepPlus_stepPlus hA (stepPlus_stepStar_stepPlus hRR hD)
  rw [show X + (g + 1) + 2 + (g + 1) = 4 * 1 + 0 + X + 2 * g from by ring,
      show 3 * (g + 1) + r + 1 = 4 * 1 + 0 + 3 * g + r from by ring]
  exact hChain

/-- The reachable canonical family. -/
def P (q : Q) : Prop := ∃ c e, q = (0, 0, c, 0, e) ∧ 2 ≤ e ∧ e / 2 + 2 ≤ c

theorem progress : ∀ q, P q → ∃ q', P q' ∧ q [fm]⊢⁺ q' := by
  intro q ⟨c, e, hq, he2, hce⟩
  subst hq
  refine ⟨(0, 0, c + e / 2, 0, e + e / 2 + 1),
    ⟨c + e / 2, e + e / 2 + 1, rfl, by omega, by omega⟩, ?_⟩
  have hmm := mainMacro (e / 2) c (e % 2) (by omega) (by omega) (by omega)
  rw [show 2 * (e / 2) + e % 2 = e from by omega] at hmm
  rw [show 3 * (e / 2) + e % 2 + 1 = e + e / 2 + 1 from by omega] at hmm
  exact hmm

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (0, 0, 4, 0, 4)) (by execute fm 5)
  exact progress_nonhalt (fm := fm) P progress ⟨4, 4, rfl, by omega, by omega⟩

end Sz23_694_unofficial_206
