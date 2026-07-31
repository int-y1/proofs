import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #412: [5/6, 539/2, 8/35, 3/7, 14/33]

Vector representation:
```
-1 -1  1  0  0
-1  0  0  2  1
 3  0 -1 -1  0
 0  1  0 -1  0
 1 -1  0  1 -1
```

This Fractran program doesn't halt.

## Orbit structure

The reachable orbit runs through the canonical family `(0, 0, 0, d, e)` with `a`, `b`,
`c` empty. The register `d` triples on every macro-step (`d ↦ 3·d`), starting from
`d = 2`, so `d = 2·3^n` and in particular `d` is never divisible by `5`; writing
`d = 5·m + r` the reachable residue `r ∈ {1, 2, 3, 4}` cycles `2 → 1 → 3 → 4 → 2`.
Parameterizing `e = m + (g + 1)` (which encodes the invariant `e ≥ m + 1` that keeps
the counter register positive throughout each macro), every canonical state advances
by a clean affine map dispatched on `r`, and `e` strictly grows. Since `d` strictly
grows on every macro-step and never collapses, the machine runs forever.

Each macro-step decomposes into four phases:
* **Phase A** (`phaseA_gen`, `R4` repeated): drains `d` into `b`.
* **Phase B** (`roundChain` of 6-step `round`s): each round removes `(5, 1)` from
  `(b, e)` and adds `3` to `c`, leaving `b = r` and `e = g + 1`.
* **Tail** (`tail1..tail4`): an `r`-specific finish that seeds the escalator entry.
* **Escalator** (`escChain` of 4-step `escRound`s): each round converts one unit of
  `c` into `+5` on `d` and `+3` on `e`, returning to the canonical family.

Author: Claude
Tokens used: 137487
-/

namespace Sz23_694_unofficial_412

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+2, e+1⟩
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a+3, b, c, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a, b+1, c, d, e+1⟩ => some ⟨a+1, b, c, d+1, e⟩
  | _ => none

/-- Phase A: `R4` drains `d` into `b`. -/
theorem phaseA_gen : ∀ n b e, (⟨0, b, 0, n, e⟩ : Q) [fm]⊢* ⟨0, n+b, 0, 0, e⟩ := by
  intro n; induction' n with j ih <;> intro b e
  · rw [Nat.zero_add]; finish
  · step fm
    apply stepStar_trans (ih (b+1) e)
    ring_nf; finish

/-- One Phase-B round: removes `(5, 1)` from `(b, e)`, adds `3` to `c` (6 steps). -/
theorem round : ∀ b c e, (⟨0, b+5, c, 0, e+1⟩ : Q) [fm]⊢⁺ ⟨0, b, c+3, 0, e⟩ := by
  intro b c e
  step fm; step fm; step fm; step fm; step fm; step fm
  ring_nf; finish

/-- Phase B: `m` rounds. -/
theorem roundChain : ∀ m r c E, (⟨0, 5*m + r, c, 0, m + E⟩ : Q) [fm]⊢* ⟨0, r, c + 3*m, 0, E⟩ := by
  intro m; induction' m with k ih <;> intro r c E
  · simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero]; finish
  · rw [show 5*(k+1)+r = (5*k+r)+5 from by ring, show (k+1)+E = (k+E)+1 from by ring]
    apply stepStar_trans (stepPlus_stepStar (round (5*k+r) c (k+E)))
    apply stepStar_trans (ih r (c+3) E)
    ring_nf; finish

/-- Tail for `r = 1`. -/
theorem tail1 : ∀ c f, (⟨0, 1, c, 0, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, c, 3, f+1⟩ := by
  intro c f; step fm; step fm; ring_nf; finish

/-- Tail for `r = 2`. -/
theorem tail2 : ∀ c f, (⟨0, 2, c, 0, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, c+1, 1, f⟩ := by
  intro c f; step fm; step fm; ring_nf; finish

/-- Tail for `r = 3`. -/
theorem tail3 : ∀ c f, (⟨0, 3, c, 0, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, c+1, 4, f+2⟩ := by
  intro c f; step fm; step fm; step fm; step fm; step fm; step fm; ring_nf; finish

/-- Tail for `r = 4`. -/
theorem tail4 : ∀ c f, (⟨0, 4, c, 0, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, c+2, 2, f+1⟩ := by
  intro c f; step fm; step fm; step fm; step fm; step fm; step fm; ring_nf; finish

/-- One escalator round: converts one unit of `c` into `+5` on `d`, `+3` on `e` (4 steps). -/
theorem escRound : ∀ k d e, (⟨0, 0, k+1, d+1, e⟩ : Q) [fm]⊢⁺ ⟨0, 0, k, d+6, e+3⟩ := by
  intro k d e
  step fm; step fm; step fm; step fm
  ring_nf; finish

/-- Escalator: `k` rounds drain `c` into `d` and `e`. -/
theorem escChain : ∀ k d e, (⟨0, 0, k, d+1, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, d+1+5*k, e+3*k⟩ := by
  intro k; induction' k with j ih <;> intro d e
  · ring_nf; finish
  · apply stepStar_trans (stepPlus_stepStar (escRound j d e))
    rw [show d+6 = (d+5)+1 from by ring]
    apply stepStar_trans (ih (d+5) (e+3))
    ring_nf; finish

/-- Macro for `r = 1` (`d ≡ 1 mod 5`), landing on the `r = 3` canonical state. -/
theorem macro1 : ∀ m g, (⟨0, 0, 0, 5*m+1, m+(g+1)⟩ : Q) [fm]⊢⁺
    ⟨0, 0, 0, 5*(3*m)+3, (3*m)+((6*m+g)+1)⟩ := by
  intro m g
  apply stepStar_stepPlus_stepPlus (phaseA_gen (5*m+1) 0 (m+(g+1)))
  apply stepStar_stepPlus_stepPlus (roundChain m 1 0 (g+1))
  apply stepPlus_stepStar_stepPlus (tail1 (0+3*m) g)
  apply stepStar_trans (escChain (0+3*m) 2 (g+1))
  ring_nf; finish

/-- Macro for `r = 2` (`d ≡ 2 mod 5`), landing on the `r = 1` canonical state. -/
theorem macro2 : ∀ m g, (⟨0, 0, 0, 5*m+2, m+(g+1)⟩ : Q) [fm]⊢⁺
    ⟨0, 0, 0, 5*(3*m+1)+1, (3*m+1)+((6*m+1+g)+1)⟩ := by
  intro m g
  apply stepStar_stepPlus_stepPlus (phaseA_gen (5*m+2) 0 (m+(g+1)))
  apply stepStar_stepPlus_stepPlus (roundChain m 2 0 (g+1))
  apply stepPlus_stepStar_stepPlus (tail2 (0+3*m) g)
  apply stepStar_trans (escChain ((0+3*m)+1) 0 g)
  ring_nf; finish

/-- Macro for `r = 3` (`d ≡ 3 mod 5`), landing on the `r = 4` canonical state. -/
theorem macro3 : ∀ m g, (⟨0, 0, 0, 5*m+3, m+(g+1)⟩ : Q) [fm]⊢⁺
    ⟨0, 0, 0, 5*(3*m+1)+4, (3*m+1)+((6*m+3+g)+1)⟩ := by
  intro m g
  apply stepStar_stepPlus_stepPlus (phaseA_gen (5*m+3) 0 (m+(g+1)))
  apply stepStar_stepPlus_stepPlus (roundChain m 3 0 (g+1))
  apply stepPlus_stepStar_stepPlus (tail3 (0+3*m) g)
  apply stepStar_trans (escChain ((0+3*m)+1) 3 (g+2))
  ring_nf; finish

/-- Macro for `r = 4` (`d ≡ 4 mod 5`), landing on the `r = 2` canonical state. -/
theorem macro4 : ∀ m g, (⟨0, 0, 0, 5*m+4, m+(g+1)⟩ : Q) [fm]⊢⁺
    ⟨0, 0, 0, 5*(3*m+2)+2, (3*m+2)+((6*m+4+g)+1)⟩ := by
  intro m g
  apply stepStar_stepPlus_stepPlus (phaseA_gen (5*m+4) 0 (m+(g+1)))
  apply stepStar_stepPlus_stepPlus (roundChain m 4 0 (g+1))
  apply stepPlus_stepStar_stepPlus (tail4 (0+3*m) g)
  apply stepStar_trans (escChain ((0+3*m)+2) 1 (g+1))
  ring_nf; finish

/-- The machine does not halt. -/
theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨0, 0, 0, 2, 1⟩ : Q)) (by execute fm 1)
  refine progress_nonhalt (fun q => ∃ m g,
      q = (⟨0, 0, 0, 5*m+1, m+(g+1)⟩ : Q) ∨ q = (⟨0, 0, 0, 5*m+2, m+(g+1)⟩ : Q) ∨
      q = (⟨0, 0, 0, 5*m+3, m+(g+1)⟩ : Q) ∨ q = (⟨0, 0, 0, 5*m+4, m+(g+1)⟩ : Q)) ?_ ?_
  · intro c hc
    obtain ⟨m, g, h | h | h | h⟩ := hc
    · exact ⟨_, ⟨3*m, 6*m+g, Or.inr (Or.inr (Or.inl rfl))⟩, h ▸ macro1 m g⟩
    · exact ⟨_, ⟨3*m+1, 6*m+1+g, Or.inl rfl⟩, h ▸ macro2 m g⟩
    · exact ⟨_, ⟨3*m+1, 6*m+3+g, Or.inr (Or.inr (Or.inr rfl))⟩, h ▸ macro3 m g⟩
    · exact ⟨_, ⟨3*m+2, 6*m+4+g, Or.inr (Or.inl rfl)⟩, h ▸ macro4 m g⟩
  · exact ⟨0, 0, Or.inr (Or.inl rfl)⟩

end Sz23_694_unofficial_412
