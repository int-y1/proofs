import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #228: [2/15, 99/14, 1375/2, 91/11, 3/13]

Vector representation:
```
 1 -1 -1  0  0  0
-1  2  0 -1  1  0
-1  0  3  0  1  0
 0  0  0  1 -1  1
 0  1  0  0  0 -1
```

This Fractran program doesn't halt.

The orbit is recurrent on the canonical family `Cf (E,g,f) = (0,0,E+g+2,0,E+1,f)`.
Each canonical step runs three phases: an `R4` drain moving the whole `e`-register into
`d` (and `f`), a single `R5`, and a two-dimensional grinding drain (`R1/R2/R3`) that
returns to canonical form. The grinding drain conserves the two linear quantities
`a+b+2d+e` and `a+c-3d-2e`, and its progress measure `4a+4b+c+5d` strictly decreases by
`1` every step, so it terminates at the unique `(0,0,·,0,·)` state fixed by those
invariants. The induced map on `(E,g,f)` is the clean affine recurrence
`(E,g,f) ↦ (2E+2, g+1, f+E)`, which grows without bound, so the machine never halts.

Author: Claude Code (Opus 4.8)
Tokens used: 169067
-/

namespace Sz23_694_unofficial_228

def Q := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e, f⟩ => some ⟨a+1, b, c, d, e, f⟩
  | ⟨a+1, b, c, d+1, e, f⟩ => some ⟨a, b+2, c, d, e+1, f⟩
  | ⟨a+1, b, c, d, e, f⟩ => some ⟨a, b, c+3, d, e+1, f⟩
  | ⟨a, b, c, d, e+1, f⟩ => some ⟨a, b, c, d+1, e, f+1⟩
  | ⟨a, b, c, d, e, f+1⟩ => some ⟨a, b+1, c, d, e, f⟩
  | _ => none

/-- Phase A (`R4` repeated): move the whole `e`-register into `d`, adding to `f`. -/
theorem phaseA : ∀ n c d f, (⟨0, 0, c, d, n, f⟩ : Q) [fm]⊢* ⟨0, 0, c, d + n, 0, f + n⟩ := by
  intro n; induction n with
  | zero => intro c d f; rw [show d + 0 = d from by ring, show f + 0 = f from by ring]; exists 0
  | succ n ih =>
    intro c d f
    step fm
    have key := ih c (d + 1) (f + 1)
    rw [show d + (n + 1) = (d + 1) + n from by ring,
        show f + (n + 1) = (f + 1) + n from by ring]
    exact key

/-- The grinding drain. The measure `4a+4b+c+5d` decreases by `1` each `R1/R2/R3` step, and
the two conserved quantities force termination at `(0,0,3a+2b+c+d,0,a+b+2d+e,w)`. -/
theorem drain : ∀ N a b c d e w, 4 * a + 4 * b + c + 5 * d ≤ N → 1 ≤ a + b → d + 1 ≤ a + c →
    (⟨a, b, c, d, e, w⟩ : Q) [fm]⊢* ⟨0, 0, 3 * a + 2 * b + c + d, 0, a + b + 2 * d + e, w⟩ := by
  intro N
  induction N with
  | zero => intro a b c d e w hN hab hac; exfalso; omega
  | succ N ih =>
    intro a b c d e w hN hab hac
    by_cases hb : 1 ≤ b
    · by_cases hc : 1 ≤ c
      · -- R1
        obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
        obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
        step fm
        have key := ih (a + 1) b' c' d e w (by omega) (by omega) (by omega)
        rw [show 3 * a + 2 * (b' + 1) + (c' + 1) + d = 3 * (a + 1) + 2 * b' + c' + d from by ring,
            show a + (b' + 1) + 2 * d + e = (a + 1) + b' + 2 * d + e from by ring]
        exact key
      · have hc0 : c = 0 := by omega
        subst hc0
        by_cases hd : 1 ≤ d
        · by_cases ha : 1 ≤ a
          · -- R2 (c = 0)
            obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
            obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
            step fm
            have key := ih a' (b + 2) 0 d' (e + 1) w (by omega) (by omega) (by omega)
            rw [show 3 * (a' + 1) + 2 * b + 0 + (d' + 1) = 3 * a' + 2 * (b + 2) + 0 + d' from by ring,
                show (a' + 1) + b + 2 * (d' + 1) + e = a' + (b + 2) + 2 * d' + (e + 1) from by ring]
            exact key
          · exfalso; omega
        · have hd0 : d = 0 := by omega
          subst hd0
          by_cases ha : 1 ≤ a
          · -- R3 (c = 0, d = 0, b ≥ 1)
            obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
            step fm
            have key := ih a' b 3 0 (e + 1) w (by omega) (by omega) (by omega)
            rw [show 3 * (a' + 1) + 2 * b + 0 + 0 = 3 * a' + 2 * b + 3 + 0 from by ring,
                show (a' + 1) + b + 2 * 0 + e = a' + b + 2 * 0 + (e + 1) from by ring]
            exact key
          · exfalso; omega
    · have hb0 : b = 0 := by omega
      subst hb0
      have ha : 1 ≤ a := by omega
      by_cases hd : 1 ≤ d
      · -- R2 (b = 0)
        obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
        obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
        step fm
        have key := ih a' 2 c d' (e + 1) w (by omega) (by omega) (by omega)
        rw [show 3 * (a' + 1) + 2 * 0 + c + (d' + 1) = 3 * a' + 2 * 2 + c + d' from by ring,
            show (a' + 1) + 0 + 2 * (d' + 1) + e = a' + 2 + 2 * d' + (e + 1) from by ring]
        exact key
      · have hd0 : d = 0 := by omega
        subst hd0
        -- R3 (b = 0, d = 0), possibly terminal
        obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
        step fm
        rcases a' with _ | a''
        · rw [show 3 * (0 + 1) + 2 * 0 + c + 0 = c + 3 from by ring,
              show (0 + 1) + 0 + 2 * 0 + e = e + 1 from by ring]
          exists 0
        · have key := ih (a'' + 1) 0 (c + 3) 0 (e + 1) w (by omega) (by omega) (by omega)
          rw [show 3 * ((a'' + 1) + 1) + 2 * 0 + c + 0 = 3 * (a'' + 1) + 2 * 0 + (c + 3) + 0 from by ring,
              show ((a'' + 1) + 1) + 0 + 2 * 0 + e = (a'' + 1) + 0 + 2 * 0 + (e + 1) from by ring]
          exact key

/-- Canonical family indexed by `(E, g, f)`. -/
def Cf : ℕ × ℕ × ℕ → Q := fun ⟨E, g, f⟩ => ⟨0, 0, E + g + 2, 0, E + 1, f⟩

/-- The canonical-to-canonical macro: `(E,g,f) ↦ (2E+2, g+1, f+E)`. -/
theorem macroStep (E g f : ℕ) :
    (⟨0, 0, E + g + 2, 0, E + 1, f⟩ : Q) [fm]⊢⁺ ⟨0, 0, 2 * E + g + 5, 0, 2 * E + 3, f + E⟩ := by
  have hA := phaseA (E + 1) (E + g + 2) 0 f
  rw [show (0 : ℕ) + (E + 1) = E + 1 from by ring, show f + (E + 1) = (f + E) + 1 from by ring] at hA
  have hD := drain (4 * 0 + 4 * 1 + (E + g + 2) + 5 * (E + 1)) 0 1 (E + g + 2) (E + 1) 0 (f + E)
      (le_refl _) (by omega) (by omega)
  rw [show 3 * 0 + 2 * 1 + (E + g + 2) + (E + 1) = 2 * E + g + 5 from by ring,
      show 0 + 1 + 2 * (E + 1) + 0 = 2 * E + 3 from by ring] at hD
  refine stepStar_stepPlus_stepPlus hA ?_
  refine step_stepStar_stepPlus ?_ hD
  rfl

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨0, 0, 3, 0, 1, 0⟩ : Q)) (by execute fm 1)
  apply progress_nonhalt_simple (fm := fm) Cf (0, 1, 0)
  intro i
  obtain ⟨E, g, f⟩ := i
  refine ⟨(2 * E + 2, g + 1, f + E), ?_⟩
  simp only [Cf]
  rw [show (2 * E + 2) + (g + 1) + 2 = 2 * E + g + 5 from by ring,
      show (2 * E + 2) + 1 = 2 * E + 3 from by ring]
  exact macroStep E g f

end Sz23_694_unofficial_228
