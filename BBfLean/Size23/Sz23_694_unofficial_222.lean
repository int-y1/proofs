import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #222: [2/15, 27/14, 275/2, 7/5, 4/77]

Vector representation:
```
 1 -1 -1  0  0
-1  3  0 -1  0
-1  0  2  0  1
 0  0 -1  1  0
 2  0  0 -1 -1
```

This Fractran program does NOT halt.

## Orbit structure

The reachable orbit runs through the canonical family `(0, 0, 0, D, E)`. Sampling
only `(D, E)` gives a Collatz-like map, but widening with a carry exposes a clean
odometer: writing `D = 3·k + 2` and `E = g + k + 1`, every canonical state advances
by one macro-step to `(0, 0, 0, 3·k'+2, g'+k'+1)` with `k' = 2·k + 1` and
`g' = g + 4·k + 2`. Crucially the induced map `D ↦ 2·D + 1` preserves the residue
`D ≡ 2 (mod 3)`; the two other residues (`D ≡ 0`, which would halt, and `D ≡ 1`)
are never reached. The size register `D` roughly doubles every macro-step and the
counter `E` grows without bound, so the machine runs forever.

## Proof structure

Each macro-step `(0,0,0,3k+2,g+k+1) ⊢⁺ (0,0,0,6k+5,g+6k+4)` decomposes into six
reusable phase lemmas: a `d`-drain super-round (`R5,R2,R2`), its two-step finish, a
`b`-drain super-round (`R3,R1,R1`) with a `R3,R1` tail, an `a`-drain (`R3` repeated),
and the `R4` escalator that refills `d`. `cycle` assembles these and
`progress_nonhalt` turns the transition into `¬halts`.

Author: Claude Opus 4.8
Tokens used: 135248
-/

namespace Sz23_694_unofficial_222

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+1, b, c, d, e⟩
  | ⟨a+1, b, c, d+1, e⟩ => some ⟨a, b+3, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+2, d, e+1⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b, c, d+1, e+1⟩ => some ⟨a+2, b, c, d, e⟩
  | _ => none

/-- `d`-drain super-round (`R5,R2,R2`): each round moves three units of `d` and one
of `e` into six units of `b`. -/
theorem phase1a : ∀ n b d e, (⟨0, b, 0, d + 3 * n, e + n⟩ : Q) [fm]⊢* ⟨0, b + 6 * n, 0, d, e⟩ := by
  intro n; induction n with
  | zero => intro b d e; rw [show d + 3 * 0 = d from by ring, show e + 0 = e from by ring,
      show b + 6 * 0 = b from by ring]; finish
  | succ n ih =>
    intro b d e
    rw [show d + 3 * (n + 1) = (d + 3 * n) + 3 from by ring,
      show e + (n + 1) = (e + n) + 1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (b + 6) d e)
    rw [show (b + 6) + 6 * n = b + 6 * (n + 1) from by ring]; finish

/-- `d`-drain finish (`R5,R2`): the last two units of `d` are cleared. -/
theorem phase1b (b e : ℕ) : (⟨0, b, 0, 2, e + 1⟩ : Q) [fm]⊢⁺ ⟨1, b + 3, 0, 0, e⟩ := by
  step fm; step fm; finish

/-- `b`-drain super-round (`R3,R1,R1`): each round spends one unit of `a` and two of
`b` while growing `a` and `e`. -/
theorem phase2 : ∀ m a b e, (⟨a + 1, b + 2 * m, 0, 0, e⟩ : Q) [fm]⊢* ⟨a + 1 + m, b, 0, 0, e + m⟩ := by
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

/-- `b`-drain tail (`R3,R1`): clears the last unit of `b`, seeding one unit of `c`. -/
theorem phase2tail (a e : ℕ) : (⟨a + 1, 1, 0, 0, e⟩ : Q) [fm]⊢* ⟨a + 1, 0, 1, 0, e + 1⟩ := by
  step fm; step fm; finish

/-- `a`-drain (`R3` repeated): all of `a` is consumed to grow `c` and `e`. -/
theorem phase3 : ∀ n c e, (⟨n, 0, c, 0, e⟩ : Q) [fm]⊢* ⟨0, 0, c + 2 * n, 0, e + n⟩ := by
  intro n; induction n with
  | zero => intro c e; rw [show c + 2 * 0 = c from by ring, show e + 0 = e from by ring]; finish
  | succ n ih =>
    intro c e
    step fm
    apply stepStar_trans (ih (c + 2) (e + 1))
    rw [show (c + 2) + 2 * n = c + 2 * (n + 1) from by ring,
      show (e + 1) + n = e + (n + 1) from by ring]; finish

/-- Escalator (`R4` repeated): moves all of `c` into `d`, refilling the size register. -/
theorem phase4 : ∀ n d e, (⟨0, 0, n, d, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, d + n, e⟩ := by
  intro n; induction n with
  | zero => intro d e; rw [show d + 0 = d from by ring]; finish
  | succ n ih =>
    intro d e
    step fm
    apply stepStar_trans (ih (d + 1) e)
    rw [show (d + 1) + n = d + (n + 1) from by ring]; finish

/-- Canonical advance: `(0,0,0,3k+2,g+k+1) ⊢⁺ (0,0,0,6k+5,g+6k+4)`. -/
theorem cycle (k g : ℕ) :
    (⟨0, 0, 0, 3 * k + 2, g + k + 1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 6 * k + 5, g + 6 * k + 4⟩ := by
  have h1 : (⟨0, 0, 0, 3 * k + 2, g + k + 1⟩ : Q) [fm]⊢* ⟨0, 6 * k, 0, 2, g + 1⟩ := by
    have h := phase1a k 0 2 (g + 1)
    rw [show (2 + 3 * k : ℕ) = 3 * k + 2 from by ring,
      show ((g + 1) + k : ℕ) = g + k + 1 from by ring,
      show (0 + 6 * k : ℕ) = 6 * k from by ring] at h
    exact h
  have h2 : (⟨0, 6 * k, 0, 2, g + 1⟩ : Q) [fm]⊢⁺ ⟨1, 6 * k + 3, 0, 0, g⟩ := phase1b (6 * k) g
  have h3 : (⟨1, 6 * k + 3, 0, 0, g⟩ : Q) [fm]⊢* ⟨3 * k + 2, 1, 0, 0, g + 3 * k + 1⟩ := by
    have h := phase2 (3 * k + 1) 0 1 g
    rw [show (1 + 2 * (3 * k + 1) : ℕ) = 6 * k + 3 from by ring,
      show (0 + 1 + (3 * k + 1) : ℕ) = 3 * k + 2 from by ring,
      show (g + (3 * k + 1) : ℕ) = g + 3 * k + 1 from by ring] at h
    exact h
  have h4 : (⟨3 * k + 2, 1, 0, 0, g + 3 * k + 1⟩ : Q) [fm]⊢* ⟨3 * k + 2, 0, 1, 0, g + 3 * k + 2⟩ := by
    have h := phase2tail (3 * k + 1) (g + 3 * k + 1)
    rw [show ((3 * k + 1) + 1 : ℕ) = 3 * k + 2 from by ring,
      show ((g + 3 * k + 1) + 1 : ℕ) = g + 3 * k + 2 from by ring] at h
    exact h
  have h5 : (⟨3 * k + 2, 0, 1, 0, g + 3 * k + 2⟩ : Q) [fm]⊢* ⟨0, 0, 6 * k + 5, 0, g + 6 * k + 4⟩ := by
    have h := phase3 (3 * k + 2) 1 (g + 3 * k + 2)
    rw [show (1 + 2 * (3 * k + 2) : ℕ) = 6 * k + 5 from by ring,
      show ((g + 3 * k + 2) + (3 * k + 2) : ℕ) = g + 6 * k + 4 from by ring] at h
    exact h
  have h6 : (⟨0, 0, 6 * k + 5, 0, g + 6 * k + 4⟩ : Q) [fm]⊢* ⟨0, 0, 0, 6 * k + 5, g + 6 * k + 4⟩ := by
    have h := phase4 (6 * k + 5) 0 (g + 6 * k + 4)
    rw [show (0 + (6 * k + 5) : ℕ) = 6 * k + 5 from by ring] at h
    exact h
  refine stepStar_stepPlus_stepPlus h1 ?_
  refine stepPlus_stepStar_stepPlus h2 ?_
  exact stepStar_trans h3 (stepStar_trans h4 (stepStar_trans h5 h6))

/-- The machine does not halt. -/
theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨0, 0, 0, 2, 1⟩ : Q)) (by execute fm 3)
  apply progress_nonhalt (fun q => ∃ k g, q = (⟨0, 0, 0, 3 * k + 2, g + k + 1⟩ : Q))
  · rintro q ⟨k, g, rfl⟩
    refine ⟨⟨0, 0, 0, 3 * (2 * k + 1) + 2, (g + 4 * k + 2) + (2 * k + 1) + 1⟩,
      ⟨2 * k + 1, g + 4 * k + 2, rfl⟩, ?_⟩
    have h := cycle k g
    rw [show (3 * (2 * k + 1) + 2 : ℕ) = 6 * k + 5 from by ring,
      show ((g + 4 * k + 2) + (2 * k + 1) + 1 : ℕ) = g + 6 * k + 4 from by ring]
    exact h
  · exact ⟨0, 0, rfl⟩

end Sz23_694_unofficial_222
