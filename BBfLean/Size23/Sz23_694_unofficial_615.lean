import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #615: [9/10, 4/147, 3773/2, 5/11, 3/7]

Vector representation:
```
-1  2 -1  0  0
 2 -1  0 -2  0
-1  0  0  3  1
 0  0  1  0 -1
 0  1  0 -1  0
```

This Fractran program doesn't halt.

## Orbit structure

The reachable orbit runs through the canonical family of states `(0, 0, 0, d, e)`.
Writing `d = 4k+3` and `e = 4j+1` with `j ≤ k ≤ 4j+1`, one macro-step maps the pair
`(k, j) ↦ (k + 5j + 2, 3j + 1)`, i.e. `d ↦ d + 5e + 3` and `e ↦ 3e + 2`; both
registers grow without bound, so the machine never halts.  Each macro decomposes
into phases: an `R4` chain draining `e` into `c`; a single `R5` seeding `b`; a
`c,d` super-round (`R2,R1,R1`) draining `c` and `d` together while growing `b`,
followed by a short cap and a pure-`R2` drain of the remaining `d`; and a final
`R3/R2` phase draining `b` (with a pure-`R3` tail draining `a`) that lands on the
next canonical state `(0, 0, 0, 3a+4b, a+2b)`.  The interleaving keeps the residues
`d ≡ 3 (mod 4)` and `e ≡ 1 (mod 4)`, and the inequalities `j ≤ k ≤ 4j+1` are
preserved, so the family is closed.  The bootstrap `(1,0,0,0,0) ⊢* (0,0,0,11,5)`
enters the family at `(k, j) = (2, 1)`.  (This machine is a register relabel of
#350 with the top two fractions swapped in priority, so the macro map matches while
the internal phase lemmas are re-derived here.)

Author: Claude
Tokens used: 137349
-/

namespace Sz23_694_unofficial_615

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b, c+1, d, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b+1, c, d+2, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+3, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+1, c, d, e⟩
  | _ => none

/-- Transport a `⊢*` fact along componentwise equalities of the endpoints. -/
theorem starCongr {a b c d e a' b' c' d' e' A B C D E A' B' C' D' E' : ℕ}
    (h : (a, b, c, d, e) [fm]⊢* (a', b', c', d', e'))
    (h1 : A = a) (h2 : B = b) (h3 : C = c) (h4 : D = d) (h5 : E = e)
    (h6 : A' = a') (h7 : B' = b') (h8 : C' = c') (h9 : D' = d') (h10 : E' = e') :
    (A, B, C, D, E) [fm]⊢* (A', B', C', D', E') := by
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact h

/-- Convenience: all ten endpoint equalities discharged by `omega`. -/
macro "star " h:term : tactic =>
  `(tactic| exact starCongr $h (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega))

/-! ## Single-step lemmas (one per relevant match arm). -/

/-- `R1`: fires when `a ≥ 1` and `c ≥ 1`. -/
theorem stepR1 (a b c d e : ℕ) : (a+1, b, c+1, d, e) [fm]⊢ (a, b+2, c, d, e) := rfl

/-- `R2` when `a = 0` (arm 1 fails on the zero `a`). -/
theorem stepR2a0 (b c d e : ℕ) : (0, b+1, c, d+2, e) [fm]⊢ (2, b, c, d, e) := rfl

/-- `R2` when `c = 0` (arm 1 fails on the zero `c`). -/
theorem stepR2c0 (a b d e : ℕ) : (a, b+1, 0, d+2, e) [fm]⊢ (a+2, b, 0, d, e) := by
  rcases a with _ | a <;> rfl

/-- `R3` when `c = 0`, `d = 0`. -/
theorem stepR3d0 (a b e : ℕ) : (a+1, b, 0, 0, e) [fm]⊢ (a, b, 0, 3, e+1) := by
  rcases b with _ | b <;> rfl

/-- `R3` when `c = 0`, `d = 1`. -/
theorem stepR3d1 (a b e : ℕ) : (a+1, b, 0, 1, e) [fm]⊢ (a, b, 0, 4, e+1) := by
  rcases b with _ | b <;> rfl

/-- `R3` when `b = 0`, `c = 0` (any `d`). -/
theorem stepR3b0 (a d e : ℕ) : (a+1, 0, 0, d, e) [fm]⊢ (a, 0, 0, d+3, e+1) := by
  rcases d with _ | _ | d <;> rfl

/-- `R4` when `a = b = 0`. -/
theorem stepR4 (c d e : ℕ) : (0, 0, c, d, e+1) [fm]⊢ (0, 0, c+1, d, e) := rfl

/-- `R5` when `a = b = e = 0`. -/
theorem stepR5 (c d : ℕ) : (0, 0, c, d+1, 0) [fm]⊢ (0, 1, c, d, 0) := rfl

/-! ## Phase lemmas. -/

/-- Phase A: `R4` chain draining `e` into `c`. -/
theorem phaseA : ∀ (e c d : ℕ), (0, 0, c, d, e) [fm]⊢* (0, 0, c+e, d, 0) := by
  intro e
  induction' e with e ih <;> intro c d
  · star (show (0, 0, c, d, 0) [fm]⊢* (0, 0, c, d, 0) from ⟨0, rfl⟩)
  · refine stepStar_trans (step_stepStar (stepR4 c d e)) ?_
    star (ih (c+1) d)

/-- Pure `R3` drain of `a` into `d` and `e`. -/
theorem pureR3 : ∀ (a d e : ℕ), (a, 0, 0, d, e) [fm]⊢* (0, 0, 0, d+3*a, e+a) := by
  intro a
  induction' a with a ih <;> intro d e
  · star (show (0, 0, 0, d, e) [fm]⊢* (0, 0, 0, d, e) from ⟨0, rfl⟩)
  · refine stepStar_trans (step_stepStar (stepR3b0 a d e)) ?_
    star (ih (d+3) (e+1))

/-- Pure `R2` drain of `d` into `a` (with `c = 0`). -/
theorem pureR2drain : ∀ (T a b : ℕ), (a, b+T, 0, 2*T, 0) [fm]⊢* (a+2*T, b, 0, 0, 0) := by
  intro T
  induction' T with T ih <;> intro a b
  · star (show (a, b, 0, 0, 0) [fm]⊢* (a, b, 0, 0, 0) from ⟨0, rfl⟩)
  · have h1 : (a, b+(T+1), 0, 2*(T+1), 0) [fm]⊢* (a+2, b+T, 0, 2*T, 0) := by
      star (step_stepStar (stepR2c0 a (b+T) (2*T) 0))
    refine stepStar_trans h1 ?_
    star (ih (a+2) b)

/-- One super-round `R2,R1,R1` draining `c` and `d` by two each, growing `b` by four. -/
theorem oneRound (b c d : ℕ) : (0, b+1, c+2, d+2, 0) [fm]⊢* (0, b+4, c, d, 0) := by
  have h1 : (0, b+1, c+2, d+2, 0) [fm]⊢* (2, b, c+2, d, 0) := by
    star (step_stepStar (stepR2a0 b (c+2) d 0))
  have h2 : (2, b, c+2, d, 0) [fm]⊢* (1, b+2, c+1, d, 0) := by
    star (step_stepStar (stepR1 1 b (c+1) d 0))
  have h3 : (1, b+2, c+1, d, 0) [fm]⊢* (0, b+4, c, d, 0) := by
    star (step_stepStar (stepR1 0 (b+2) c d 0))
  exact stepStar_trans h1 (stepStar_trans h2 h3)

/-- `r` super-rounds draining `c` and `d` by `2r` each. -/
theorem cdRounds : ∀ (r b c d : ℕ),
    (0, b+1, c+2*r, d+2*r, 0) [fm]⊢* (0, b+1+3*r, c, d, 0) := by
  intro r
  induction' r with r ih <;> intro b c d
  · star (show (0, b+1, c, d, 0) [fm]⊢* (0, b+1, c, d, 0) from ⟨0, rfl⟩)
  · have h1 : (0, b+1, c+2*(r+1), d+2*(r+1), 0) [fm]⊢* (0, b+4, c+2*r, d+2*r, 0) := by
      star (oneRound b (c+2*r) (d+2*r))
    refine stepStar_trans h1 ?_
    star (ih (b+3) c d)

/-- One `R3/R2` super-round of the final drain: `(a+1, b+3) ↦ (a+5, b)`. -/
theorem oneRoundC (a b e : ℕ) : (a+1, b+3, 0, 0, e) [fm]⊢* (a+5, b, 0, 0, e+2) := by
  have h1 : (a+1, b+3, 0, 0, e) [fm]⊢* (a, b+3, 0, 3, e+1) :=
    step_stepStar (stepR3d0 a (b+3) e)
  have h2 : (a, b+3, 0, 3, e+1) [fm]⊢* (a+2, b+2, 0, 1, e+1) := by
    star (step_stepStar (stepR2c0 a (b+2) 1 (e+1)))
  have h3 : (a+2, b+2, 0, 1, e+1) [fm]⊢* (a+1, b+2, 0, 4, e+2) :=
    step_stepStar (stepR3d1 (a+1) (b+2) (e+1))
  have h4 : (a+1, b+2, 0, 4, e+2) [fm]⊢* (a+3, b+1, 0, 2, e+2) := by
    star (step_stepStar (stepR2c0 (a+1) (b+1) 2 (e+2)))
  have h5 : (a+3, b+1, 0, 2, e+2) [fm]⊢* (a+5, b, 0, 0, e+2) := by
    star (step_stepStar (stepR2c0 (a+3) b 0 (e+2)))
  exact stepStar_trans h1 (stepStar_trans h2 (stepStar_trans h3 (stepStar_trans h4 h5)))

/-- Phase C: drain `b` via `R3/R2` and then `a` via pure `R3`, landing canonical. -/
theorem phaseC : ∀ (b a e : ℕ),
    (a+1, b, 0, 0, e) [fm]⊢* (0, 0, 0, 3*(a+1)+4*b, (a+1)+2*b+e) := by
  intro b
  induction' b using Nat.strongRecOn with b ih
  intro a e
  rcases b with _ | _ | _ | b
  · star (pureR3 (a+1) 0 e)
  · have g1 : (a+1, 1, 0, 0, e) [fm]⊢* (a, 1, 0, 3, e+1) :=
      step_stepStar (stepR3d0 a 1 e)
    have g2 : (a, 1, 0, 3, e+1) [fm]⊢* (a+2, 0, 0, 1, e+1) := by
      star (step_stepStar (stepR2c0 a 0 1 (e+1)))
    refine stepStar_trans g1 (stepStar_trans g2 ?_)
    star (pureR3 (a+2) 1 (e+1))
  · have g1 : (a+1, 2, 0, 0, e) [fm]⊢* (a, 2, 0, 3, e+1) :=
      step_stepStar (stepR3d0 a 2 e)
    have g2 : (a, 2, 0, 3, e+1) [fm]⊢* (a+2, 1, 0, 1, e+1) := by
      star (step_stepStar (stepR2c0 a 1 1 (e+1)))
    have g3 : (a+2, 1, 0, 1, e+1) [fm]⊢* (a+1, 1, 0, 4, e+2) :=
      step_stepStar (stepR3d1 (a+1) 1 (e+1))
    have g4 : (a+1, 1, 0, 4, e+2) [fm]⊢* (a+3, 0, 0, 2, e+2) := by
      star (step_stepStar (stepR2c0 (a+1) 0 2 (e+2)))
    refine stepStar_trans g1 (stepStar_trans g2 (stepStar_trans g3 (stepStar_trans g4 ?_)))
    star (pureR3 (a+3) 2 (e+2))
  · refine stepStar_trans (oneRoundC a b e) ?_
    star (ih b (by omega) (a+4) (e+2))

/-! ## Canonical macro. -/

theorem macroStep (k j : ℕ) (hjk : j ≤ k) (hk : k ≤ 4*j+1) :
    (0, 0, 0, 4*k+3, 4*j+1) [fm]⊢⁺ (0, 0, 0, 4*(k+5*j+2)+3, 4*(3*j+1)+1) := by
  obtain ⟨t, rfl⟩ : ∃ t, k = j + t := ⟨k - j, by omega⟩
  obtain ⟨s, hs⟩ : ∃ s, s + t = 3*j+1 := ⟨3*j+1 - t, by omega⟩
  have hA : (0, 0, 0, 4*(j+t)+3, 4*j+1) [fm]⊢* (0, 0, 4*j+1, 4*(j+t)+3, 0) := by
    star (phaseA (4*j+1) 0 (4*(j+t)+3))
  have hB : (0, 0, 4*j+1, 4*(j+t)+3, 0) [fm]⊢* (0, 1, 4*j+1, 4*(j+t)+2, 0) := by
    star (step_stepStar (stepR5 (4*j+1) (4*(j+t)+2)))
  have hC : (0, 1, 4*j+1, 4*(j+t)+2, 0) [fm]⊢* (0, 6*j+1, 1, 4*t+2, 0) := by
    star (cdRounds (2*j) 0 1 (4*t+2))
  have hD : (0, 6*j+1, 1, 4*t+2, 0) [fm]⊢* (1, 6*j+2, 0, 4*t, 0) := by
    have g1 : (0, 6*j+1, 1, 4*t+2, 0) [fm]⊢* (2, 6*j, 1, 4*t, 0) := by
      star (step_stepStar (stepR2a0 (6*j) 1 (4*t) 0))
    have g2 : (2, 6*j, 1, 4*t, 0) [fm]⊢* (1, 6*j+2, 0, 4*t, 0) := by
      star (step_stepStar (stepR1 1 (6*j) 0 (4*t) 0))
    exact stepStar_trans g1 g2
  have hE : (1, 6*j+2, 0, 4*t, 0) [fm]⊢* (4*t+1, 2*s, 0, 0, 0) := by
    star (pureR2drain (2*t) 1 (2*s))
  have hF : (4*t+1, 2*s, 0, 0, 0) [fm]⊢*
      (0, 0, 0, 4*((j+t)+5*j+2)+3, 4*(3*j+1)+1) := by
    star (phaseC (2*s) (4*t) 0)
  have chain := stepStar_trans hA (stepStar_trans hB (stepStar_trans hC
    (stepStar_trans hD (stepStar_trans hE hF))))
  refine stepStar_stepPlus chain (fun h => ?_)
  have he : (4*j+1 : ℕ) = 4*(3*j+1)+1 := congrArg (fun q => q.2.2.2.2) h
  omega

theorem nonhalt : ¬halts fm c₀ := by
  have boot : c₀ [fm]⊢* (0, 0, 0, 11, 5) := by unfold c₀; execute fm 12
  apply stepStar_not_halts_not_halts boot
  apply progress_nonhalt
    (fun q => ∃ k j, q = ((0:ℕ), (0:ℕ), (0:ℕ), 4*k+3, 4*j+1) ∧ j ≤ k ∧ k ≤ 4*j+1)
  · rintro q ⟨k, j, rfl, hjk, hk⟩
    exact ⟨(0, 0, 0, 4*(k+5*j+2)+3, 4*(3*j+1)+1),
      ⟨k+5*j+2, 3*j+1, rfl, by omega, by omega⟩, macroStep k j hjk hk⟩
  · exact ⟨2, 1, rfl, by omega, by omega⟩

end Sz23_694_unofficial_615
