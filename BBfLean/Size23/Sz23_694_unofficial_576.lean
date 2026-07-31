import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #576: [8/15, 3/14, 275/2, 7/5, 10/77]

Vector representation:
```
 3 -1 -1  0  0
-1  1  0 -1  0
-1  0  2  0  1
 0  0 -1  1  0
 1  0  1 -1 -1
```

This Fractran program doesn't halt.

## Orbit structure

The reachable orbit runs through the canonical family `(a, 0, 0, 0, e)` with `b`, `c`,
`d` empty. The register `a` triples on every macro-step (`a ↦ 3·a`), starting from
`a = 1`, so `a = 3^n` and in particular `a` is never divisible by `5`; writing
`a = 5·m + r` the reachable residue `r ∈ {1, 2, 3, 4}` cycles `1 → 3 → 4 → 2 → 1`
(and any `a ≡ 0 (mod 5)` would halt, but that residue is never reached). Since `a`
strictly triples on every macro-step and never collapses, the machine runs forever.
The clean preserved invariant is simply `a % 5 ≠ 0`, so no bound on `e` is needed.

Each macro-step from `(5m+r, 0, 0, 0, e)` decomposes into five phases:
* **Phase A** (`phaseA`, `R3` repeated): drains `a` into `c` and `e`, reaching
  `(0, 0, 2a, 0, e+a)`.
* **Phase B** (`phaseB`, `R4` repeated): moves `c` into `d`, reaching `(0, 0, 0, 2a, e+a)`.
* **Phase C1** (`roundChain` of 6-step `round`s): each round removes `5` from `d`,
  adds `3` to `b` and consumes `1` of `e`, leaving `d = 2a mod 5`.
* **Tail** (`tailR1..tailR4`): an `r`-specific finish that seeds the escalator entry
  with an even `b`.
* **Escalator** (`escChain` of 3-step `escRound`s): each round converts two units of
  `b` into `+5` on `a` and `+1` on `e`, returning to the canonical family with `a ↦ 3a`.

Author: Claude
Tokens used: 118245
-/

namespace Sz23_694_unofficial_576

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+3, b, c, d, e⟩
  | ⟨a+1, b, c, d+1, e⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+2, d, e+1⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b, c, d+1, e+1⟩ => some ⟨a+1, b, c+1, d, e⟩
  | _ => none

/-- Phase A: `R3` drains `a` into `c` and `e`. -/
theorem phaseA : ∀ n c e, (⟨n, 0, c, 0, e⟩ : Q) [fm]⊢* ⟨0, 0, 2*n+c, 0, e+n⟩ := by
  intro n; induction' n with j ih <;> intro c e
  · simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero]; finish
  · step fm
    apply stepStar_trans (ih (c+2) (e+1))
    ring_nf; finish

/-- Phase B: `R4` moves `c` into `d`. -/
theorem phaseB : ∀ c d e, (⟨0, 0, c, d, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, c+d, e⟩ := by
  intro c; induction' c with j ih <;> intro d e
  · simp only [Nat.zero_add]; finish
  · step fm
    apply stepStar_trans (ih (d+1) e)
    ring_nf; finish

/-- One Phase-C1 round: removes `5` from `d`, adds `3` to `b`, consumes `1` of `e`. -/
theorem round : ∀ b d e, (⟨0, b, 0, d+5, e+1⟩ : Q) [fm]⊢⁺ ⟨0, b+3, 0, d, e⟩ := by
  intro b d e
  rcases b with _ | b'
  · step fm; step fm; step fm; step fm; step fm; step fm; ring_nf; finish
  · step fm; step fm; step fm; step fm; step fm; step fm; ring_nf; finish

/-- Phase C1: `k` rounds drain `d` down by `5*k`. -/
theorem roundChain : ∀ k b d e, (⟨0, b, 0, d+5*k, e+k⟩ : Q) [fm]⊢* ⟨0, b+3*k, 0, d, e⟩ := by
  intro k; induction' k with j ih <;> intro b d e
  · simp only [Nat.mul_zero, Nat.add_zero]; finish
  · rw [show d+5*(j+1) = (d+5*j)+5 from by ring, show e+(j+1) = (e+j)+1 from by ring]
    apply stepStar_trans (stepPlus_stepStar (round b (d+5*j) (e+j)))
    apply stepStar_trans (ih (b+3) d e)
    ring_nf; finish

/-- Tail for `d ≡ 2 (mod 5)` (residue `r = 1`). -/
theorem tailR1 : ∀ b e, (⟨0, b, 0, 2, e+1⟩ : Q) [fm]⊢⁺ ⟨3, b, 0, 0, e⟩ := by
  intro b e
  rcases b with _ | b'
  · step fm; step fm; step fm; ring_nf; finish
  · step fm; step fm; step fm; ring_nf; finish

/-- Tail for `d ≡ 4 (mod 5)` (residue `r = 2`). -/
theorem tailR2 : ∀ b e, (⟨0, b, 0, 4, e+1⟩ : Q) [fm]⊢⁺ ⟨1, b+2, 0, 0, e⟩ := by
  intro b e
  rcases b with _ | b'
  · step fm; step fm; step fm; step fm; step fm; ring_nf; finish
  · step fm; step fm; step fm; step fm; step fm; ring_nf; finish

/-- Tail for `d ≡ 1 (mod 5)` (residue `r = 3`). -/
theorem tailR3 : ∀ b e, (⟨0, b+1, 0, 1, e+1⟩ : Q) [fm]⊢⁺ ⟨4, b, 0, 0, e⟩ := by
  intro b e; step fm; step fm; ring_nf; finish

/-- Tail for `d ≡ 3 (mod 5)` (residue `r = 4`). -/
theorem tailR4 : ∀ b e, (⟨0, b+1, 0, 3, e+1⟩ : Q) [fm]⊢⁺ ⟨2, b+2, 0, 0, e⟩ := by
  intro b e; step fm; step fm; step fm; step fm; ring_nf; finish

/-- One escalator round: converts two units of `b` into `+5` on `a`, `+1` on `e`. -/
theorem escRound : ∀ a b e, (⟨a+1, b+2, 0, 0, e⟩ : Q) [fm]⊢⁺ ⟨a+6, b, 0, 0, e+1⟩ := by
  intro a b e; step fm; step fm; step fm; ring_nf; finish

/-- Escalator: `j` rounds drain `b` into `a` and `e`. -/
theorem escChain : ∀ j a e, (⟨a+1, 2*j, 0, 0, e⟩ : Q) [fm]⊢* ⟨a+1+5*j, 0, 0, 0, e+j⟩ := by
  intro j; induction' j with i ih <;> intro a e
  · simp only [Nat.mul_zero, Nat.add_zero]; finish
  · rw [show 2*(i+1) = (2*i)+2 from by ring]
    apply stepStar_trans (stepPlus_stepStar (escRound a (2*i) e))
    rw [show a+6 = (a+5)+1 from by ring]
    apply stepStar_trans (ih (a+5) (e+1))
    ring_nf; finish

/-- Macro for `a ≡ 1 (mod 5)`, landing on the `a ≡ 3` canonical state. -/
theorem macro1 : ∀ m e, (⟨5*m+1, 0, 0, 0, e⟩ : Q) [fm]⊢⁺ ⟨15*m+3, 0, 0, 0, e+6*m⟩ := by
  intro m e
  apply stepStar_stepPlus_stepPlus (phaseA (5*m+1) 0 e)
  apply stepStar_stepPlus_stepPlus (phaseB (2*(5*m+1)+0) 0 (e+(5*m+1)))
  rw [show (2*(5*m+1)+0)+0 = 2+5*(2*m) from by ring, show e+(5*m+1) = (e+3*m+1)+2*m from by ring]
  apply stepStar_stepPlus_stepPlus (roundChain (2*m) 0 2 (e+3*m+1))
  apply stepPlus_stepStar_stepPlus (tailR1 (0+3*(2*m)) (e+3*m))
  rw [show (0+3*(2*m) : ℕ) = 2*(3*m) from by ring]
  apply stepStar_trans (escChain (3*m) 2 (e+3*m))
  ring_nf; finish

/-- Macro for `a ≡ 2 (mod 5)`, landing on the `a ≡ 1` canonical state. -/
theorem macro2 : ∀ m e, (⟨5*m+2, 0, 0, 0, e⟩ : Q) [fm]⊢⁺ ⟨15*m+6, 0, 0, 0, e+6*m+2⟩ := by
  intro m e
  apply stepStar_stepPlus_stepPlus (phaseA (5*m+2) 0 e)
  apply stepStar_stepPlus_stepPlus (phaseB (2*(5*m+2)+0) 0 (e+(5*m+2)))
  rw [show (2*(5*m+2)+0)+0 = 4+5*(2*m) from by ring, show e+(5*m+2) = (e+3*m+2)+2*m from by ring]
  apply stepStar_stepPlus_stepPlus (roundChain (2*m) 0 4 (e+3*m+2))
  apply stepPlus_stepStar_stepPlus (tailR2 (0+3*(2*m)) (e+3*m+1))
  rw [show (0+3*(2*m))+2 = 2*(3*m+1) from by ring]
  apply stepStar_trans (escChain (3*m+1) 0 (e+3*m+1))
  ring_nf; finish

/-- Macro for `a ≡ 3 (mod 5)`, landing on the `a ≡ 4` canonical state. -/
theorem macro3 : ∀ m e, (⟨5*m+3, 0, 0, 0, e⟩ : Q) [fm]⊢⁺ ⟨15*m+9, 0, 0, 0, e+6*m+2⟩ := by
  intro m e
  apply stepStar_stepPlus_stepPlus (phaseA (5*m+3) 0 e)
  apply stepStar_stepPlus_stepPlus (phaseB (2*(5*m+3)+0) 0 (e+(5*m+3)))
  rw [show (2*(5*m+3)+0)+0 = 1+5*(2*m+1) from by ring, show e+(5*m+3) = (e+3*m+2)+(2*m+1) from by ring]
  apply stepStar_stepPlus_stepPlus (roundChain (2*m+1) 0 1 (e+3*m+2))
  rw [show 0+3*(2*m+1) = (6*m+2)+1 from by ring]
  apply stepPlus_stepStar_stepPlus (tailR3 (6*m+2) (e+3*m+1))
  rw [show (6*m+2 : ℕ) = 2*(3*m+1) from by ring]
  apply stepStar_trans (escChain (3*m+1) 3 (e+3*m+1))
  ring_nf; finish

/-- Macro for `a ≡ 4 (mod 5)`, landing on the `a ≡ 2` canonical state. -/
theorem macro4 : ∀ m e, (⟨5*m+4, 0, 0, 0, e⟩ : Q) [fm]⊢⁺ ⟨15*m+12, 0, 0, 0, e+6*m+4⟩ := by
  intro m e
  apply stepStar_stepPlus_stepPlus (phaseA (5*m+4) 0 e)
  apply stepStar_stepPlus_stepPlus (phaseB (2*(5*m+4)+0) 0 (e+(5*m+4)))
  rw [show (2*(5*m+4)+0)+0 = 3+5*(2*m+1) from by ring, show e+(5*m+4) = (e+3*m+3)+(2*m+1) from by ring]
  apply stepStar_stepPlus_stepPlus (roundChain (2*m+1) 0 3 (e+3*m+3))
  rw [show 0+3*(2*m+1) = (6*m+2)+1 from by ring]
  apply stepPlus_stepStar_stepPlus (tailR4 (6*m+2) (e+3*m+2))
  rw [show (6*m+2)+2 = 2*(3*m+2) from by ring]
  apply stepStar_trans (escChain (3*m+2) 1 (e+3*m+2))
  ring_nf; finish

/-- The machine does not halt. -/
theorem nonhalt : ¬halts fm c₀ := by
  refine progress_nonhalt (P := fun q => ∃ a e, q = (⟨a, 0, 0, 0, e⟩ : Q) ∧ a % 5 ≠ 0)
    ?_ ⟨1, 0, rfl, by omega⟩
  rintro c ⟨a, e, rfl, har⟩
  have hr : a % 5 = 1 ∨ a % 5 = 2 ∨ a % 5 = 3 ∨ a % 5 = 4 := by omega
  rcases hr with h | h | h | h
  · obtain ⟨m, rfl⟩ : ∃ m, a = 5*m+1 := ⟨a/5, by omega⟩
    exact ⟨(⟨15*m+3, 0, 0, 0, e+6*m⟩ : Q), ⟨15*m+3, e+6*m, rfl, by omega⟩, macro1 m e⟩
  · obtain ⟨m, rfl⟩ : ∃ m, a = 5*m+2 := ⟨a/5, by omega⟩
    exact ⟨(⟨15*m+6, 0, 0, 0, e+6*m+2⟩ : Q), ⟨15*m+6, e+6*m+2, rfl, by omega⟩, macro2 m e⟩
  · obtain ⟨m, rfl⟩ : ∃ m, a = 5*m+3 := ⟨a/5, by omega⟩
    exact ⟨(⟨15*m+9, 0, 0, 0, e+6*m+2⟩ : Q), ⟨15*m+9, e+6*m+2, rfl, by omega⟩, macro3 m e⟩
  · obtain ⟨m, rfl⟩ : ∃ m, a = 5*m+4 := ⟨a/5, by omega⟩
    exact ⟨(⟨15*m+12, 0, 0, 0, e+6*m+4⟩ : Q), ⟨15*m+12, e+6*m+4, rfl, by omega⟩, macro4 m e⟩

end Sz23_694_unofficial_576
