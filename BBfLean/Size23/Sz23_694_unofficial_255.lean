import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #255: [28/15, 63/22, 25/2, 11/7, 14/5]

Vector representation:
```
 2 -1 -1  1  0
-1  2  0  1 -1
-1  0  2  0  0
 0  0  0 -1  1
 1  0 -1  1  0
```

This Fractran program doesn't halt.

The orbit is recurrent on the canonical family `Cf (E, g) = (0, 0, E+g+1, 0, E)`, a
widening of the raw canonical family `(0, 0, C, 0, E)` by the gap coordinate `g = C-E-1`
(the raw family alone has the Collatz-looking map `C ↦ C+4E+1`, `E ↦ 3E+1`; carrying `g`
makes it a clean affine odometer). Each canonical state runs an `R5` open, a coupled
`R1/R2/R3` drain (`R2` peels one `e` into two `b`, which `R1` pumps back into `a` while
consuming `c`, and `R3` refills `c` from `a` once `e` is gone), and an `R4` transfer of
`d` back into `e`. The drain terminates cleanly whenever `a + 2c ≥ e + 1`, an invariant
maintained along the whole orbit. The induced map is `(E, g) ↦ (3E+1, 2E+g)`, so `E`
grows like `(3^n-1)/2` and the machine never halts.

Author: Claude Code (Opus 4.8)
Tokens used: 156616
-/

namespace Sz23_694_unofficial_255

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+2, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e+1⟩ => some ⟨a, b+2, c, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+2, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+1, b, c, d+1, e⟩
  | _ => none

/-- The coupled `R1/R2/R3` drain. From any state with `a + 2c ≥ e + 1` (and the two
structural invariants preventing a stall), the machine drains `a`, `b`, `e` to zero,
landing at `(0, 0, c+2a+3b+4e, d+b+3e, 0)`. Proved by strong induction on the measure
`2a + 5b + 9e`, which strictly decreases on each of `R1`, `R2`, `R3`. The output
components `C`, `D` are threaded as parameters so the recursive call keeps the same
target, reducing every arithmetic obligation to `omega`. -/
theorem drain : ∀ (M a b c d e : ℕ), 2 * a + 5 * b + 9 * e = M →
    a + 2 * c ≥ e + 1 → (a ≥ 1 ∨ b ≥ 1 ∨ e = 0) → (a ≥ 1 ∨ b = 0 ∨ c ≥ 1) →
    ∀ (C D : ℕ), C = c + 2 * a + 3 * b + 4 * e → D = d + b + 3 * e →
    (⟨a, b, c, d, e⟩ : Q) [fm]⊢* ⟨0, 0, C, D, 0⟩ := by
  intro M
  induction' M using Nat.strongRecOn with M ih
  intro a b c d e hM h1 h2 h3 C D hC hD
  rcases b with _ | b'
  · rcases a with _ | a'
    · rcases e with _ | e'
      · rw [show C = c from by omega, show D = d from by omega]; finish
      · exfalso; omega
    · rcases e with _ | e'
      · step fm
        exact ih (2 * a' + 5 * 0 + 9 * 0) (by omega) a' 0 (c + 2) d 0
          (by omega) (by omega) (by omega) (by omega) C D (by omega) (by omega)
      · step fm
        exact ih (2 * a' + 5 * 2 + 9 * e') (by omega) a' 2 c (d + 1) e'
          (by omega) (by omega) (by omega) (by omega) C D (by omega) (by omega)
  · rcases c with _ | c'
    · rcases a with _ | a'
      · exfalso; omega
      · rcases e with _ | e'
        · step fm
          exact ih (2 * a' + 5 * (b' + 1) + 9 * 0) (by omega) a' (b' + 1) 2 d 0
            (by omega) (by omega) (by omega) (by omega) C D (by omega) (by omega)
        · step fm
          exact ih (2 * a' + 5 * (b' + 3) + 9 * e') (by omega) a' (b' + 3) 0 (d + 1) e'
            (by omega) (by omega) (by omega) (by omega) C D (by omega) (by omega)
    · step fm
      exact ih (2 * (a + 2) + 5 * b' + 9 * e) (by omega) (a + 2) b' c' (d + 1) e
        (by omega) (by omega) (by omega) (by omega) C D (by omega) (by omega)

/-- `R4` transfer: drain `d` back into `e`. -/
theorem r4chain : ∀ (D C e : ℕ), (⟨0, 0, C, D, e⟩ : Q) [fm]⊢* ⟨0, 0, C, 0, e + D⟩ := by
  intro D; induction D with
  | zero => intro C e; finish
  | succ D ih =>
    intro C e
    step fm
    rw [show e + (D + 1) = e + 1 + D from by omega]
    exact ih C (e + 1)

/-- Canonical family, widened by the gap coordinate `g`. -/
def Cf : ℕ × ℕ → Q := fun p ↦ ⟨0, 0, p.1 + p.2 + 1, 0, p.1⟩

/-- The canonical macro-step: `(E, g) ↦ (3E+1, 2E+g)`. -/
theorem macroStep (E g : ℕ) :
    (⟨0, 0, E + g + 1, 0, E⟩ : Q) [fm]⊢⁺ ⟨0, 0, (3 * E + 1) + (2 * E + g) + 1, 0, 3 * E + 1⟩ := by
  step fm
  apply stepStar_trans
    (drain (2 * 1 + 5 * 0 + 9 * E) 1 0 (E + g) 1 E (by omega) (by omega) (by omega) (by omega)
      ((3 * E + 1) + (2 * E + g) + 1) (3 * E + 1) (by omega) (by omega))
  have h := r4chain (3 * E + 1) ((3 * E + 1) + (2 * E + g) + 1) 0
  rw [show (0 : ℕ) + (3 * E + 1) = 3 * E + 1 from by omega] at h
  exact h

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨0, 0, 2, 0, 0⟩ : Q)) (by execute fm 1)
  apply progress_nonhalt_simple (fm := fm) Cf (0, 1)
  intro i
  obtain ⟨E, g⟩ := i
  exact ⟨(3 * E + 1, 2 * E + g), macroStep E g⟩

end Sz23_694_unofficial_255
