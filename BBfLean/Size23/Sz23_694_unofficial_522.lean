import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #522: [7/30, 16/77, 33/2, 5/11, 77/3]

Vector representation:
```
-1 -1 -1  1  0
 4  0  0 -1 -1
-1  1  0  0  1
 0  0  1  0 -1
 0 -1  0  1  1
```

This Fractran program doesn't halt.

After a 151-step bootstrap the orbit enters the canonical family
`C(n,g) = (4n+8, n+g+3, 0, 0, 0)`, a state with only `a` and `b` nonzero where the
`a` register is always a multiple of `4` (write `a = 4N` with `N = n+2`, and the
`b` register as `N+1+g`). Each macro runs four phases — an `R3` up-diagonal that
moves all of `a` into `b` and `e` (giving `(0, a+b, 0, 0, a)`), an `R4` drain of `e`
into `c`, an `R5/R2/R1×4` odometer that drains `c` four at a time into `d` (each
super-round also spends `5` of the `b` register, leaving the residual `g+1`), and a
final `R3/R2` growth chain that empties `d` back into `a` (adding `3` to `a` and `1`
to `b` per unit). The net effect is the clean affine map
`C(n,g) ⊢⁺ C(3n+5, n+g)`, i.e. `a` triples (`a' = 3a+4`) while `b` accumulates
(`b' = b + 3N - 1`). The residual `g ≥ 0` is preserved, so every super-round always
has enough of `b` to fire; the family is closed under the macro and the machine never
halts.

Author: Claude
Tokens used: 130897
-/

namespace Sz23_694_unofficial_522

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c+1, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b, c, d+1, e+1⟩ => some ⟨a+4, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d+1, e+1⟩
  | _ => none

/-- Phase A (`R3` chain): moves all of `a` into `b` and `e`. -/
theorem phaseA : ∀ a b e, (⟨a, b, 0, 0, e⟩ : Q) [fm]⊢* ⟨0, a + b, 0, 0, e + a⟩ := by
  intro a; induction a with
  | zero =>
    intro b e
    rw [show 0 + b = b from by ring, show e + 0 = e from by ring]; exists 0
  | succ a ih =>
    intro b e
    step fm
    apply stepStar_trans (ih (b + 1) (e + 1))
    rw [show a + (b + 1) = (a + 1) + b from by ring,
        show (e + 1) + a = e + (a + 1) from by ring]; finish

/-- Phase B (`R4` chain): drains `e` into `c`. -/
theorem phaseB : ∀ e b c, (⟨0, b, c, 0, e⟩ : Q) [fm]⊢* ⟨0, b, c + e, 0, 0⟩ := by
  intro e; induction e with
  | zero =>
    intro b c
    rw [show c + 0 = c from by ring]; exists 0
  | succ e ih =>
    intro b c
    step fm
    apply stepStar_trans (ih b (c + 1))
    rw [show (c + 1) + e = c + (e + 1) from by ring]; finish

/-- Phase E (odometer descent): each super-round (`R5,R2,R1,R1,R1,R1`) drains `4` from
`c` and `5` from `b`, moving `4` into `d`. -/
theorem phaseE : ∀ m B D,
    (⟨0, B + 5 * m, 4 * m, D, 0⟩ : Q) [fm]⊢* ⟨0, B, 0, D + 4 * m, 0⟩ := by
  intro m; induction m with
  | zero =>
    intro B D
    rw [show B + 5 * 0 = B from by ring, show D + 4 * 0 = D from by ring,
        show 4 * 0 = 0 from by ring]; exists 0
  | succ m ih =>
    intro B D
    rw [show B + 5 * (m + 1) = (B + 5 * m) + 5 from by ring,
        show 4 * (m + 1) = 4 * m + 4 from by ring]
    step fm; step fm; step fm; step fm; step fm; step fm
    apply stepStar_trans (ih B (D + 4))
    rw [show (D + 4) + 4 * m = D + (4 * m + 4) from by ring]; finish

/-- Phase F (`R3/R2` growth chain): drains `d` into `a` (and grows `b`). -/
theorem phaseF : ∀ D a b,
    (⟨a + 1, b, 0, D, 0⟩ : Q) [fm]⊢* ⟨a + 1 + 3 * D, b + D, 0, 0, 0⟩ := by
  intro D; induction D with
  | zero =>
    intro a b
    rw [show a + 1 + 3 * 0 = a + 1 from by ring, show b + 0 = b from by ring]; exists 0
  | succ D ih =>
    intro a b
    step fm; step fm
    apply stepStar_trans (ih (a + 3) (b + 1))
    rw [show (a + 3) + 1 + 3 * D = a + 1 + 3 * (D + 1) from by ring,
        show (b + 1) + D = b + (D + 1) from by ring]; finish

/-- Canonical macro: `C(n,g) ⊢⁺ C(3n+5, n+g)`. -/
theorem macroStep (n g : ℕ) :
    (⟨4 * n + 8, n + g + 3, 0, 0, 0⟩ : Q) [fm]⊢⁺
      ⟨4 * (3 * n + 5) + 8, (3 * n + 5) + (n + g) + 3, 0, 0, 0⟩ := by
  have h0 : (⟨4 * n + 8, n + g + 3, 0, 0, 0⟩ : Q) [fm]⊢*
      ⟨0, 5 * n + g + 11, 0, 0, 4 * n + 8⟩ := by
    have h := phaseA (4 * n + 8) (n + g + 3) 0
    rwa [show (4 * n + 8) + (n + g + 3) = 5 * n + g + 11 from by ring,
         show 0 + (4 * n + 8) = 4 * n + 8 from by ring] at h
  have h1 : (⟨0, 5 * n + g + 11, 0, 0, 4 * n + 8⟩ : Q) [fm]⊢*
      ⟨0, 5 * n + g + 11, 4 * n + 8, 0, 0⟩ := by
    have h := phaseB (4 * n + 8) (5 * n + g + 11) 0
    rwa [show 0 + (4 * n + 8) = 4 * n + 8 from by ring] at h
  have h2 : (⟨0, 5 * n + g + 11, 4 * n + 8, 0, 0⟩ : Q) [fm]⊢*
      ⟨0, g + 1, 0, 4 * n + 8, 0⟩ := by
    have h := phaseE (n + 2) (g + 1) 0
    rwa [show (g + 1) + 5 * (n + 2) = 5 * n + g + 11 from by ring,
         show 0 + 4 * (n + 2) = 4 * n + 8 from by ring,
         show 4 * (n + 2) = 4 * n + 8 from by ring] at h
  have h3 : (⟨0, g + 1, 0, 4 * n + 8, 0⟩ : Q) [fm]⊢⁺ ⟨4, g, 0, 4 * n + 8, 0⟩ := by
    step fm; step fm; finish
  have h4 : (⟨4, g, 0, 4 * n + 8, 0⟩ : Q) [fm]⊢* ⟨12 * n + 28, 4 * n + g + 8, 0, 0, 0⟩ := by
    have h := phaseF (4 * n + 8) 3 g
    rwa [show 3 + 1 + 3 * (4 * n + 8) = 12 * n + 28 from by ring,
         show g + (4 * n + 8) = 4 * n + g + 8 from by ring] at h
  have hall := stepStar_stepPlus_stepPlus h0
    (stepStar_stepPlus_stepPlus h1
      (stepStar_stepPlus_stepPlus h2
        (stepPlus_stepStar_stepPlus h3 h4)))
  rwa [show 12 * n + 28 = 4 * (3 * n + 5) + 8 from by ring,
       show 4 * n + g + 8 = (3 * n + 5) + (n + g) + 3 from by ring] at hall

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨60, 19, 0, 0, 0⟩) (by execute fm 151)
  apply progress_nonhalt_simple (fm := fm) (A := ℕ × ℕ)
    (fun p ↦ (⟨4 * p.1 + 8, p.1 + p.2 + 3, 0, 0, 0⟩ : Q)) (13, 3)
  intro p
  exact ⟨(3 * p.1 + 5, p.1 + p.2), macroStep p.1 p.2⟩

end Sz23_694_unofficial_522
