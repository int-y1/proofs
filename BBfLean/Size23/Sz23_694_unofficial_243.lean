import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #243: [27/10, 539/2, 2/21, 5/7, 4/55]

Vector representation:
```
-1  3 -1  0  0
-1  0  0  2  1
 1 -1  0 -1  0
 0  0  1 -1  0
 2  0 -1  0 -1
```

This Fractran program does NOT halt.

## Orbit structure

The reachable orbit runs through the canonical family `(0, 0, 0, D, E)`. Sampling
only `(D, E)` gives a Collatz-like map, but widening with a carry exposes a clean
odometer: writing `D = 3·k + 2` and `E = g + k + 1`, every canonical state advances
by one macro-step to `(0, 0, 0, 3·k'+2, g'+k'+1)` with `k' = 2·k + 1` and
`g' = g + 4·k + 2`. The induced map `D ↦ 2·D + 1` preserves the residue
`D ≡ 2 (mod 3)`; the residues `D ≡ 0` (which would halt) and `D ≡ 1` are never
reached. The size register `D` roughly doubles every macro-step and the counter `E`
grows without bound, so the machine runs forever. This machine is matrix-similar to
#239 (it is #239 with fractions `539/2` and `2/21` swapped), so it visits the same
canonical states, but the rule-priority swap changes the internal micro-trajectory:
the `b`-drain here is a single `R2,R3` alternation rather than #239's three-phase
drain.

## Proof structure

Each macro-step `(0,0,0,3k+2,g+k+1) ⊢⁺ (0,0,0,6k+5,g+6k+4)` decomposes into four
reusable phase lemmas: an `R4` chain draining `d` into `c`, a `R5,R1,R1` super-round
(with `R5,R1` tail) that burns `c`/`e` while growing `b`, and a final `R2,R3`
alternation that drains `b` while refilling `d` and `e`. `cycle` assembles these and
`progress_nonhalt` turns the transition into `¬halts`.

Author: Claude Opus 4.8
Tokens used: 54356
-/

namespace Sz23_694_unofficial_243

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b, c+1, d, e⟩ => some ⟨a, b+3, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+2, e+1⟩
  | ⟨a, b+1, c, d+1, e⟩ => some ⟨a+1, b, c, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c+1, d, e+1⟩ => some ⟨a+2, b, c, d, e⟩
  | _ => none

/-- `R4` chain: drains all of `d` into `c`. -/
theorem phaseR4 : ∀ n c e, (⟨0, 0, c, n, e⟩ : Q) [fm]⊢* ⟨0, 0, c + n, 0, e⟩ := by
  intro n; induction n with
  | zero => intro c e; rw [show c + 0 = c from by ring]; finish
  | succ n ih =>
    intro c e
    step fm
    apply stepStar_trans (ih (c + 1) e)
    rw [show (c + 1) + n = c + (n + 1) from by ring]; finish

/-- `c`/`e`-drain super-round (`R5,R1,R1`): each round burns three units of `c` and
one of `e` while producing six units of `b`. -/
theorem phase2super : ∀ m b c e, (⟨0, b, c + 3 * m, 0, e + m⟩ : Q) [fm]⊢* ⟨0, b + 6 * m, c, 0, e⟩ := by
  intro m; induction m with
  | zero => intro b c e; rw [show c + 3 * 0 = c from by ring, show e + 0 = e from by ring,
      show b + 6 * 0 = b from by ring]; finish
  | succ m ih =>
    intro b c e
    rw [show c + 3 * (m + 1) = (c + 3 * m) + 3 from by ring,
      show e + (m + 1) = (e + m) + 1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (b + 6) c e)
    rw [show (b + 6) + 6 * m = b + 6 * (m + 1) from by ring]; finish

/-- `c`/`e`-drain finish (`R5,R1`): the last two units of `c` are cleared. -/
theorem phase2tail (b e : ℕ) : (⟨0, b, 2, 0, e + 1⟩ : Q) [fm]⊢⁺ ⟨1, b + 3, 0, 0, e⟩ := by
  step fm; step fm; finish

/-- `b`-drain (`R2,R3` alternation): each round spends one unit of `b` while growing
`d` and `e`; the final `R2` clears `a` and lands on the next canonical state. -/
theorem phaseC : ∀ b d e, (⟨1, b, 0, d, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, d + b + 2, e + b + 1⟩ := by
  intro b; induction b with
  | zero =>
    intro d e
    step fm
    rw [show d + 0 + 2 = d + 2 from by ring, show e + 0 + 1 = e + 1 from by ring]; finish
  | succ b ih =>
    intro d e
    step fm; step fm
    apply stepStar_trans (ih (d + 1) (e + 1))
    rw [show (d + 1) + b + 2 = d + (b + 1) + 2 from by ring,
      show (e + 1) + b + 1 = e + (b + 1) + 1 from by ring]; finish

/-- Canonical advance: `(0,0,0,3k+2,g+k+1) ⊢⁺ (0,0,0,6k+5,g+6k+4)`. -/
theorem cycle (k g : ℕ) :
    (⟨0, 0, 0, 3 * k + 2, g + k + 1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 6 * k + 5, g + 6 * k + 4⟩ := by
  have h1 : (⟨0, 0, 0, 3 * k + 2, g + k + 1⟩ : Q) [fm]⊢* ⟨0, 0, 3 * k + 2, 0, g + k + 1⟩ := by
    have h := phaseR4 (3 * k + 2) 0 (g + k + 1)
    rw [show (0 + (3 * k + 2) : ℕ) = 3 * k + 2 from by ring] at h
    exact h
  have h2 : (⟨0, 0, 3 * k + 2, 0, g + k + 1⟩ : Q) [fm]⊢* ⟨0, 6 * k, 2, 0, g + 1⟩ := by
    have h := phase2super k 0 2 (g + 1)
    rw [show (2 + 3 * k : ℕ) = 3 * k + 2 from by ring,
      show ((g + 1) + k : ℕ) = g + k + 1 from by ring,
      show (0 + 6 * k : ℕ) = 6 * k from by ring] at h
    exact h
  have h3 : (⟨0, 6 * k, 2, 0, g + 1⟩ : Q) [fm]⊢⁺ ⟨1, 6 * k + 3, 0, 0, g⟩ := phase2tail (6 * k) g
  have h4 : (⟨1, 6 * k + 3, 0, 0, g⟩ : Q) [fm]⊢* ⟨0, 0, 0, 6 * k + 5, g + 6 * k + 4⟩ := by
    have h := phaseC (6 * k + 3) 0 g
    rw [show (0 + (6 * k + 3) + 2 : ℕ) = 6 * k + 5 from by ring,
      show (g + (6 * k + 3) + 1 : ℕ) = g + 6 * k + 4 from by ring] at h
    exact h
  refine stepStar_stepPlus_stepPlus (stepStar_trans h1 h2) ?_
  exact stepPlus_stepStar_stepPlus h3 h4

/-- The machine does not halt. -/
theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨0, 0, 0, 2, 1⟩ : Q)) (by execute fm 1)
  apply progress_nonhalt (fun q => ∃ k g, q = (⟨0, 0, 0, 3 * k + 2, g + k + 1⟩ : Q))
  · rintro q ⟨k, g, rfl⟩
    refine ⟨⟨0, 0, 0, 3 * (2 * k + 1) + 2, (g + 4 * k + 2) + (2 * k + 1) + 1⟩,
      ⟨2 * k + 1, g + 4 * k + 2, rfl⟩, ?_⟩
    have h := cycle k g
    rw [show (3 * (2 * k + 1) + 2 : ℕ) = 6 * k + 5 from by ring,
      show ((g + 4 * k + 2) + (2 * k + 1) + 1 : ℕ) = g + 6 * k + 4 from by ring]
    exact h
  · exact ⟨0, 0, rfl⟩

end Sz23_694_unofficial_243
