import BBfLean.FM
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# sz23_694_unofficial #675: [9/35, 5/66, 77/3, 8/7, 21/2]

Vector representation:
```
 0  2 -1 -1  0
-1 -1  1  0 -1
 0 -1  0  1  1
 3  0  0 -1  0
-1  1  0  1  0
```

This Fractran program doesn't halt.

This machine is a pure register relabelling of the proven #630: the map
`σ : (a,b,c,d,e) ↦ (e,b,c,a,d)` satisfies `fm₆₇₅ ∘ σ = σ ∘ fm₆₃₀` as total
functions with identical rule priority, so the whole non-halting argument ports
verbatim (only the bootstrap from `c₀` is re-derived).  Writing states as
`(a,b,c,d,e)`, the orbit settles into the canonical family `(0, 0, 0, D, E)`
carrying the invariant `2D - E ∈ {1,2,3}`.  Each macro first dumps `D` into `a`
(tripled) via `R4`, then runs a base-3 descent whose blocks (`R5,R1,R2,R2,R2`)
each move three units out of `E` and grow `c` by two, using `a` as fuel.  A
residue-specific tail (dispatched on `E mod 3`) finishes the descent, and a clean
`c`-regime (`edrain`, `cdrain`, `bdrain`) rebuilds the next canonical
`(0,0,0,D',E')`.  The induced map is the base-3 odometer `E' = E + ⌊E/3⌋ + 1`,
`D' = 2⌊E/3⌋ + 2`, so the size register grows by a factor `≈ 4/3` forever.
`advance` covers all three residue classes and `progress_nonhalt` turns the
covered transition table into `¬halts`.

Author: Claude
Tokens used: 50878
-/

namespace Sz23_694_unofficial_675

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a+1, b+1, c, d, e+1⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d+1, e+1⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a+3, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c, d+1, e⟩
  | _ => none


/-- Dump phase (`R4` repeated): all of `a` moves into `e` (tripled). -/
theorem dump : ∀ A d e, (⟨ e, 0, 0,A, d⟩ : Q) [fm]⊢* ⟨ e + 3 * A, 0, 0,0, d⟩ := by
  intro A; induction A with
  | zero => intro d e; rw [show e + 3 * 0 = e from by ring]; finish
  | succ A ih =>
    intro d e
    step fm
    apply stepStar_trans (ih d (e + 3))
    rw [show e + 3 + 3 * A = e + 3 * (A + 1) from by ring]; finish

/-- Dump as a non-empty step (used to launch the macro). -/
theorem dumpP : ∀ A d, (⟨ 0, 0, 0,A + 1, d⟩ : Q) [fm]⊢⁺ ⟨ 3 * (A + 1), 0, 0,0, d⟩ := by
  intro A d
  step fm
  apply stepStar_trans (dump A d 3)
  rw [show 3 + 3 * A = 3 * (A + 1) from by ring]; finish

/-- General descent block (`R5,R1,R2,R2,R2`): moves `3` out of `d`, grows `c` by
`2`, burns `4` of `e`. -/
theorem block : ∀ c d e, (⟨ e + 4, 0, c + 1,0, d + 3⟩ : Q) [fm]⊢* ⟨ e, 0, c + 3,0, d⟩ := by
  intro c d e; step fm; step fm; step fm; step fm; step fm; finish

/-- First descent block (`R5,R2,R1,R2,R2`), starting from `c = 0`. -/
theorem firstblock : ∀ d e, (⟨ e + 4, 0, 0,0, d + 3⟩ : Q) [fm]⊢* ⟨ e, 0, 2,0, d⟩ := by
  intro d e; step fm; step fm; step fm; step fm; step fm; finish

/-- Iterated descent block. -/
theorem descentChain : ∀ n c d e,
    (⟨ e + 4 * n, 0, c + 1,0, d + 3 * n⟩ : Q) [fm]⊢* ⟨ e, 0, c + 1 + 2 * n,0, d⟩ := by
  intro n; induction n with
  | zero =>
    intro c d e
    rw [show d + 3 * 0 = d from by ring, show e + 4 * 0 = e from by ring,
        show c + 1 + 2 * 0 = c + 1 from by ring]; finish
  | succ n ih =>
    intro c d e
    rw [show d + 3 * (n + 1) = (d + 3 * n) + 3 from by ring,
        show e + 4 * (n + 1) = (e + 4 * n) + 4 from by ring]
    apply stepStar_trans (block c (d + 3 * n) (e + 4 * n))
    rw [show c + 3 = (c + 2) + 1 from by ring]
    apply stepStar_trans (ih (c + 2) d e)
    rw [show (c + 2) + 1 + 2 * n = c + 1 + 2 * (n + 1) from by ring]; finish

/-- Combined descent: from the dumped state to the residue-tail entry. -/
theorem descend : ∀ w r f,
    (⟨ (4 * w + r + 1 + f) + 4, 0, 0,0, (3 * w + r) + 3⟩ : Q) [fm]⊢* ⟨ r + 1 + f, 0, 2 * w + 2,0, r⟩ := by
  intro w r f
  apply stepStar_trans (firstblock (3 * w + r) (4 * w + r + 1 + f))
  rw [show (3 * w + r : ℕ) = r + 3 * w from by ring,
      show (4 * w + r + 1 + f : ℕ) = (r + 1 + f) + 4 * w from by ring]
  apply stepStar_trans (descentChain w 1 r (r + 1 + f))
  rw [show (1 + 1 + 2 * w : ℕ) = 2 * w + 2 from by ring]; finish

/-- Tail for `d ≡ 0 (mod 3)` (`R5,R1`). -/
theorem tailR0 : ∀ c e, (⟨ e + 1, 0, c + 1,0, 0⟩ : Q) [fm]⊢* ⟨ e, 3, c,0, 0⟩ := by
  intro c e; step fm; step fm; finish

/-- Tail for `d ≡ 1 (mod 3)` (`R5,R1,R2`). -/
theorem tailR1 : ∀ c e, (⟨ e + 2, 0, c + 1,0, 1⟩ : Q) [fm]⊢* ⟨ e, 2, c + 1,0, 0⟩ := by
  intro c e; step fm; step fm; step fm; finish

/-- Tail for `d ≡ 2 (mod 3)` (`R5,R1,R2,R2`). -/
theorem tailR2 : ∀ c e, (⟨ e + 3, 0, c + 1,0, 2⟩ : Q) [fm]⊢* ⟨ e, 1, c + 2,0, 0⟩ := by
  intro c e; step fm; step fm; step fm; step fm; finish

/-- `e`-drain (`R3,R1,R2` per unit): burns all of `e`, keeping `b` and `c` fixed. -/
theorem edrain : ∀ e B C, (⟨ e, B + 1, C + 1,0, 0⟩ : Q) [fm]⊢* ⟨ 0, B + 1, C + 1,0, 0⟩ := by
  intro e; induction e with
  | zero => intro B C; finish
  | succ e ih => intro B C; step fm; step fm; step fm; exact ih B C

/-- `c`-drain (`R3,R1` pairs): moves `c` into `b` and `d`. -/
theorem cdrain : ∀ C B d, (⟨ 0, B + 1, C,0, d⟩ : Q) [fm]⊢* ⟨ 0, B + 1 + C, 0,0, d + C⟩ := by
  intro C; induction C with
  | zero => intro B d; rw [show B + 1 + 0 = B + 1 from by ring, show d + 0 = d from by ring]; finish
  | succ C ih =>
    intro B d; step fm; step fm
    apply stepStar_trans (ih (B + 1) (d + 1))
    rw [show (B + 1) + 1 + C = B + 1 + (C + 1) from by ring,
        show (d + 1) + C = d + (C + 1) from by ring]; finish

/-- `b`-drain (`R3` repeated): moves all of `b` into `a` and `d`. -/
theorem bdrain : ∀ B a d, (⟨ 0, B, 0,a, d⟩ : Q) [fm]⊢* ⟨ 0, 0, 0,a + B, d + B⟩ := by
  intro B; induction B with
  | zero => intro a d; rw [show a + 0 = a from by ring, show d + 0 = d from by ring]; finish
  | succ B ih =>
    intro a d; step fm
    apply stepStar_trans (ih (a + 1) (d + 1))
    rw [show (a + 1) + B = a + (B + 1) from by ring,
        show (d + 1) + B = d + (B + 1) from by ring]; finish

/-- `c`-regime finisher for residue `0`. -/
theorem finishR0 : ∀ w f, (⟨ 1 + f, 0, 2 * w + 2,0, 0⟩ : Q) [fm]⊢* ⟨ 0, 0, 0,2 * w + 4, 4 * w + 5⟩ := by
  intro w f
  rw [show (2 * w + 2 : ℕ) = (2 * w + 1) + 1 from by ring, show (1 + f : ℕ) = f + 1 from by ring]
  apply stepStar_trans (tailR0 (2 * w + 1) f)
  apply stepStar_trans (edrain f 2 (2 * w))
  apply stepStar_trans (cdrain (2 * w + 1) 2 0)
  apply stepStar_trans (bdrain (2 + 1 + (2 * w + 1)) 0 (0 + (2 * w + 1)))
  rw [show (0 + (2 + 1 + (2 * w + 1)) : ℕ) = 2 * w + 4 from by ring,
      show ((0 + (2 * w + 1)) + (2 + 1 + (2 * w + 1)) : ℕ) = 4 * w + 5 from by ring]; finish

/-- `c`-regime finisher for residue `1`. -/
theorem finishR1 : ∀ w f, (⟨ 2 + f, 0, 2 * w + 2,0, 1⟩ : Q) [fm]⊢* ⟨ 0, 0, 0,2 * w + 4, 4 * w + 6⟩ := by
  intro w f
  rw [show (2 * w + 2 : ℕ) = (2 * w + 1) + 1 from by ring, show (2 + f : ℕ) = f + 2 from by ring]
  apply stepStar_trans (tailR1 (2 * w + 1) f)
  apply stepStar_trans (edrain f 1 (2 * w + 1))
  apply stepStar_trans (cdrain ((2 * w + 1) + 1) 1 0)
  apply stepStar_trans (bdrain (1 + 1 + ((2 * w + 1) + 1)) 0 (0 + ((2 * w + 1) + 1)))
  rw [show (0 + (1 + 1 + ((2 * w + 1) + 1)) : ℕ) = 2 * w + 4 from by ring,
      show ((0 + ((2 * w + 1) + 1)) + (1 + 1 + ((2 * w + 1) + 1)) : ℕ) = 4 * w + 6 from by ring]; finish

/-- `c`-regime finisher for residue `2`. -/
theorem finishR2 : ∀ w f, (⟨ 3 + f, 0, 2 * w + 2,0, 2⟩ : Q) [fm]⊢* ⟨ 0, 0, 0,2 * w + 4, 4 * w + 7⟩ := by
  intro w f
  rw [show (2 * w + 2 : ℕ) = (2 * w + 1) + 1 from by ring, show (3 + f : ℕ) = f + 3 from by ring]
  apply stepStar_trans (tailR2 (2 * w + 1) f)
  apply stepStar_trans (edrain f 0 ((2 * w + 1) + 1))
  apply stepStar_trans (cdrain (((2 * w + 1) + 1) + 1) 0 0)
  apply stepStar_trans (bdrain (0 + 1 + (((2 * w + 1) + 1) + 1)) 0 (0 + (((2 * w + 1) + 1) + 1)))
  rw [show (0 + (0 + 1 + (((2 * w + 1) + 1) + 1)) : ℕ) = 2 * w + 4 from by ring,
      show ((0 + (((2 * w + 1) + 1) + 1)) + (0 + 1 + (((2 * w + 1) + 1) + 1)) : ℕ) = 4 * w + 7 from by ring]; finish

/-- Every canonical state `(a,0,0,d,0)` with `d ≥ 3` and `d+1 ≤ 2a ≤ d+3`
advances to another such canonical state. -/
theorem advance : ∀ a d, 3 ≤ d → d + 1 ≤ 2 * a → 2 * a ≤ d + 3 →
    ∃ a' d', 3 ≤ d' ∧ d' + 1 ≤ 2 * a' ∧ 2 * a' ≤ d' + 3 ∧
      (⟨ 0, 0, 0,a, d⟩ : Q) [fm]⊢⁺ ⟨ 0, 0, 0,a', d'⟩ := by
  intro a d h3 h1 h2
  obtain ⟨w, r, hr, rfl⟩ : ∃ w r, r < 3 ∧ d = 3 * w + r + 3 :=
    ⟨(d - 3) / 3, (d - 3) % 3, Nat.mod_lt _ (by norm_num), by omega⟩
  obtain ⟨A, rfl⟩ : ∃ A, a = A + 1 := ⟨a - 1, by omega⟩
  obtain ⟨f, hf⟩ : ∃ f, 3 * A = 4 * w + r + 2 + f := ⟨3 * A - (4 * w + r + 2), by omega⟩
  refine ⟨2 * w + 4, 4 * w + 5 + r, by omega, by omega, by omega, ?_⟩
  apply stepPlus_stepStar_stepPlus (dumpP A (3 * w + r + 3))
  rw [show 3 * (A + 1) = (4 * w + r + 1 + f) + 4 from by omega]
  apply stepStar_trans (descend w r f)
  interval_cases r
  · rw [show (0 + 1 + f : ℕ) = 1 + f from by ring, show (4 * w + 5 + 0 : ℕ) = 4 * w + 5 from by ring]
    exact finishR0 w f
  · rw [show (1 + 1 + f : ℕ) = 2 + f from by ring, show (4 * w + 5 + 1 : ℕ) = 4 * w + 6 from by ring]
    exact finishR1 w f
  · rw [show (2 + 1 + f : ℕ) = 3 + f from by ring, show (4 * w + 5 + 2 : ℕ) = 4 * w + 7 from by ring]
    exact finishR2 w f

/-- The machine does not halt. -/
theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨0, 0, 0, 2, 3⟩) (by execute fm 40)
  apply progress_nonhalt (fun q => ∃ a d, 3 ≤ d ∧ d + 1 ≤ 2 * a ∧ 2 * a ≤ d + 3 ∧
    q = (⟨0, 0, 0, a, d⟩ : Q))
  · rintro q ⟨a, d, h3, h1, h2, rfl⟩
    obtain ⟨a', d', h3', h1', h2', htr⟩ := advance a d h3 h1 h2
    exact ⟨⟨0, 0, 0, a', d'⟩, ⟨a', d', h3', h1', h2', rfl⟩, htr⟩
  · exact ⟨2, 3, by norm_num, by norm_num, by norm_num, rfl⟩

end Sz23_694_unofficial_675
