import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #239: [27/10, 2/21, 539/2, 5/7, 4/55]

Vector representation:
```
-1  3 -1  0  0
 1 -1  0 -1  0
-1  0  0  2  1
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
#222 (swap the `c`/`d` registers), but its rule priorities make the internal
micro-trajectory diverge, so the phase decomposition differs.

## Proof structure

Each macro-step `(0,0,0,3k+2,g+k+1) ⊢⁺ (0,0,0,6k+5,g+6k+4)` decomposes into six
reusable phase lemmas: an `R4` chain draining `d` into `c`, a `R5,R1,R1` super-round
(with `R5,R1` tail) that burns `c`/`e` while growing `b`, a `R3,R2,R2` super-round
(with `R3,R2` tail) that drains `b` while growing `a`, and a final `R3` `a`-drain
that refills `d`. `cycle` assembles these and `progress_nonhalt` turns the transition
into `¬halts`.

Author: Claude Opus 4.8
Tokens used: 74836
-/

namespace Sz23_694_unofficial_239

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b, c+1, d, e⟩ => some ⟨a, b+3, c, d, e⟩
  | ⟨a, b+1, c, d+1, e⟩ => some ⟨a+1, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+2, e+1⟩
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

/-- `b`-drain super-round (`R3,R2,R2`): each round spends two units of `b` while
growing `a` and `e`. -/
theorem phase3super : ∀ m a b e, (⟨a + 1, b + 2 * m, 0, 0, e⟩ : Q) [fm]⊢* ⟨a + 1 + m, b, 0, 0, e + m⟩ := by
  intro m; induction m with
  | zero => intro a b e; rw [show b + 2 * 0 = b from by ring, show a + 1 + 0 = a + 1 from by ring,
      show e + 0 = e from by ring]; finish
  | succ m ih =>
    intro a b e
    rw [show b + 2 * (m + 1) = (b + 2 * m) + 2 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (a + 1) b (e + 1))
    rw [show (a + 1) + 1 + m = a + 1 + (m + 1) from by ring,
      show (e + 1) + m = e + (m + 1) from by ring]; finish

/-- `b`-drain tail (`R3,R2`): clears the last unit of `b`, seeding one unit of `d`. -/
theorem phase3tail (a e : ℕ) : (⟨a + 1, 1, 0, 0, e⟩ : Q) [fm]⊢⁺ ⟨a + 1, 0, 0, 1, e + 1⟩ := by
  step fm; step fm; finish

/-- `a`-drain (`R3` repeated): all of `a` is consumed to grow `d` and `e`. -/
theorem phase3c : ∀ n d e, (⟨n, 0, 0, d, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, d + 2 * n, e + n⟩ := by
  intro n; induction n with
  | zero => intro d e; rw [show d + 2 * 0 = d from by ring, show e + 0 = e from by ring]; finish
  | succ n ih =>
    intro d e
    step fm
    apply stepStar_trans (ih (d + 2) (e + 1))
    rw [show (d + 2) + 2 * n = d + 2 * (n + 1) from by ring,
      show (e + 1) + n = e + (n + 1) from by ring]; finish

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
  have h4 : (⟨1, 6 * k + 3, 0, 0, g⟩ : Q) [fm]⊢* ⟨3 * k + 2, 1, 0, 0, g + 3 * k + 1⟩ := by
    have h := phase3super (3 * k + 1) 0 1 g
    rw [show (1 + 2 * (3 * k + 1) : ℕ) = 6 * k + 3 from by ring,
      show (0 + 1 + (3 * k + 1) : ℕ) = 3 * k + 2 from by ring,
      show (g + (3 * k + 1) : ℕ) = g + 3 * k + 1 from by ring] at h
    exact h
  have h5 : (⟨3 * k + 2, 1, 0, 0, g + 3 * k + 1⟩ : Q) [fm]⊢⁺ ⟨3 * k + 2, 0, 0, 1, g + 3 * k + 2⟩ := by
    have h := phase3tail (3 * k + 1) (g + 3 * k + 1)
    rw [show ((3 * k + 1) + 1 : ℕ) = 3 * k + 2 from by ring,
      show ((g + 3 * k + 1) + 1 : ℕ) = g + 3 * k + 2 from by ring] at h
    exact h
  have h6 : (⟨3 * k + 2, 0, 0, 1, g + 3 * k + 2⟩ : Q) [fm]⊢* ⟨0, 0, 0, 6 * k + 5, g + 6 * k + 4⟩ := by
    have h := phase3c (3 * k + 2) 1 (g + 3 * k + 2)
    rw [show (1 + 2 * (3 * k + 2) : ℕ) = 6 * k + 5 from by ring,
      show ((g + 3 * k + 2) + (3 * k + 2) : ℕ) = g + 6 * k + 4 from by ring] at h
    exact h
  refine stepStar_stepPlus_stepPlus (stepStar_trans h1 h2) ?_
  refine stepPlus_trans h3 ?_
  refine stepStar_stepPlus_stepPlus h4 ?_
  exact stepPlus_stepStar_stepPlus h5 h6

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

end Sz23_694_unofficial_239
