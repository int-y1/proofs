import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #426: [5/6, 8/35, 539/2, 3/7, 14/33]

Vector representation:
```
-1 -1  1  0  0
 3  0 -1 -1  0
-1  0  0  2  1
 0  1  0 -1  0
 1 -1  0  1 -1
```

This Fractran program doesn't halt.

## Orbit structure

The reachable orbit runs through the canonical family `(0, 0, 0, d, e)` with `a`, `b`,
`c` empty. The register `d` triples on every macro-step (`d ↦ 3·d`), starting from
`d = 2`, so `d = 2·3^n`; writing `d = 5·m + r` the reachable residue `r ∈ {1, 2, 3, 4}`
cycles `2 → 1 → 3 → 4 → 2`, exactly as in #412 (this machine is #412 with the `8/35` and
`539/2` fractions swapped in priority). The two machines therefore induce the *same* clean
affine map on the canonical family, but the path between canonical states is different: the
higher priority of `8/35` interleaves `c`/`d`-consumption differently, producing an extra
escalator plus a linear drain. Along the reachable orbit the parity of `m` is locked to the
residue (`r ∈ {2,4} ⇒ m` even, `r ∈ {1,3} ⇒ m` odd), which is exactly what keeps the
escalator's `c` register even; we bake this parity in by writing `m = 2k` or `m = 2k+1` in
each of the four canonical forms. Parameterizing `e = m + (g + 1)` keeps the counter
register positive throughout. Since `d` strictly grows on every macro-step, the machine
runs forever.

Each macro-step decomposes into five phases:
* **Phase A** (`phaseA_gen`, `R4` repeated): drains `d` into `b`.
* **Phase B** (`roundChain` of 6-step `round`s): each round removes `(5, 1)` from
  `(b, e)` and adds `3` to `c`, leaving `b = r`.
* **Tail** (`tail1..tail4`): an `r`-specific finish that clears the last `b = r` and seeds
  the escalator with an even `c` and a positive `a`.
* **Escalator** (`escChain` of 3-step `escRound`s): each round converts two units of `c`
  into `+5` on `a` and `+1` on `e`, emptying `c`.
* **Drain** (`phaseD_gen`, `R3` repeated): drains `a` into `d` (`+2` each) and `e` (`+1`
  each), returning to the canonical family with `d` tripled.

Author: Claude
Tokens used: 98360
-/

namespace Sz23_694_unofficial_426

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a+3, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+2, e+1⟩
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

/-- Tail for `r = 1` (2 steps). -/
theorem tail1 : ∀ C e, (⟨0, 1, C+1, 0, e+1⟩ : Q) [fm]⊢⁺ ⟨4, 0, C, 0, e⟩ := by
  intro C e; step fm; step fm; ring_nf; finish

/-- Tail for `r = 2` (3 steps). -/
theorem tail2 : ∀ C e, (⟨0, 2, C, 0, e+1⟩ : Q) [fm]⊢⁺ ⟨3, 0, C, 0, e⟩ := by
  intro C e; step fm; step fm; step fm; ring_nf; finish

/-- Tail for `r = 3` (4 steps). -/
theorem tail3 : ∀ C e, (⟨0, 3, C, 0, e+1⟩ : Q) [fm]⊢⁺ ⟨2, 0, C+1, 0, e⟩ := by
  intro C e; step fm; step fm; step fm; step fm; ring_nf; finish

/-- Tail for `r = 4` (5 steps). -/
theorem tail4 : ∀ C e, (⟨0, 4, C, 0, e+1⟩ : Q) [fm]⊢⁺ ⟨1, 0, C+2, 0, e⟩ := by
  intro C e; step fm; step fm; step fm; step fm; step fm; ring_nf; finish

/-- One escalator round: converts two units of `c` into `+5` on `a`, `+1` on `e` (3 steps). -/
theorem escRound : ∀ a c e, (⟨a+1, 0, c+2, 0, e⟩ : Q) [fm]⊢⁺ ⟨a+6, 0, c, 0, e+1⟩ := by
  intro a c e
  step fm; step fm; step fm
  ring_nf; finish

/-- Escalator: `j` rounds drain an even `c` into `a` and `e`. -/
theorem escChain : ∀ j a e, (⟨a+1, 0, 2*j, 0, e⟩ : Q) [fm]⊢* ⟨a+1+5*j, 0, 0, 0, e+j⟩ := by
  intro j; induction' j with i ih <;> intro a e
  · simp only [Nat.mul_zero, Nat.add_zero]; finish
  · rw [show 2*(i+1) = (2*i)+2 from by ring]
    apply stepStar_trans (stepPlus_stepStar (escRound a (2*i) e))
    rw [show a+6 = (a+5)+1 from by ring]
    apply stepStar_trans (ih (a+5) (e+1))
    ring_nf; finish

/-- Drain: `R3` drains `a` into `d` (`+2` each) and `e` (`+1` each). -/
theorem phaseD_gen : ∀ a d e, (⟨a, 0, 0, d, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, d+2*a, e+a⟩ := by
  intro a; induction' a with j ih <;> intro d e
  · simp only [Nat.mul_zero, Nat.add_zero]; finish
  · step fm
    apply stepStar_trans (ih (d+2) (e+1))
    ring_nf; finish

/-- Macro for `r = 1` (`m = 2k+1` odd), landing on the `r = 3` canonical state. -/
theorem macro1 : ∀ k g, (⟨0, 0, 0, 5*(2*k+1)+1, (2*k+1)+(g+1)⟩ : Q) [fm]⊢⁺
    ⟨0, 0, 0, 5*(2*(3*k+1)+1)+3, (2*(3*k+1)+1)+((12*k+6+g)+1)⟩ := by
  intro k g
  apply stepStar_stepPlus_stepPlus (phaseA_gen (5*(2*k+1)+1) 0 ((2*k+1)+(g+1)))
  apply stepStar_stepPlus_stepPlus (roundChain (2*k+1) 1 0 (g+1))
  rw [show (0:ℕ) + 3*(2*k+1) = (6*k+2)+1 from by ring]
  apply stepPlus_stepStar_stepPlus (tail1 (6*k+2) g)
  rw [show 6*k+2 = 2*(3*k+1) from by ring]
  apply stepStar_trans (escChain (3*k+1) 3 g)
  apply stepStar_trans (phaseD_gen (4+5*(3*k+1)) 0 (g+(3*k+1)))
  ring_nf; finish

/-- Macro for `r = 2` (`m = 2k` even), landing on the `r = 1` canonical state. -/
theorem macro2 : ∀ k g, (⟨0, 0, 0, 5*(2*k)+2, (2*k)+(g+1)⟩ : Q) [fm]⊢⁺
    ⟨0, 0, 0, 5*(2*(3*k)+1)+1, (2*(3*k)+1)+((12*k+1+g)+1)⟩ := by
  intro k g
  apply stepStar_stepPlus_stepPlus (phaseA_gen (5*(2*k)+2) 0 ((2*k)+(g+1)))
  apply stepStar_stepPlus_stepPlus (roundChain (2*k) 2 0 (g+1))
  rw [show (0:ℕ) + 3*(2*k) = 6*k from by ring]
  apply stepPlus_stepStar_stepPlus (tail2 (6*k) g)
  rw [show 6*k = 2*(3*k) from by ring]
  apply stepStar_trans (escChain (3*k) 2 g)
  apply stepStar_trans (phaseD_gen (3+5*(3*k)) 0 (g+3*k))
  ring_nf; finish

/-- Macro for `r = 3` (`m = 2k+1` odd), landing on the `r = 4` canonical state. -/
theorem macro3 : ∀ k g, (⟨0, 0, 0, 5*(2*k+1)+3, (2*k+1)+(g+1)⟩ : Q) [fm]⊢⁺
    ⟨0, 0, 0, 5*(2*(3*k+2))+4, (2*(3*k+2))+((12*k+9+g)+1)⟩ := by
  intro k g
  apply stepStar_stepPlus_stepPlus (phaseA_gen (5*(2*k+1)+3) 0 ((2*k+1)+(g+1)))
  apply stepStar_stepPlus_stepPlus (roundChain (2*k+1) 3 0 (g+1))
  rw [show (0:ℕ) + 3*(2*k+1) = 6*k+3 from by ring]
  apply stepPlus_stepStar_stepPlus (tail3 (6*k+3) g)
  rw [show (6*k+3)+1 = 2*(3*k+2) from by ring]
  apply stepStar_trans (escChain (3*k+2) 1 g)
  apply stepStar_trans (phaseD_gen (2+5*(3*k+2)) 0 (g+(3*k+2)))
  ring_nf; finish

/-- Macro for `r = 4` (`m = 2k` even), landing on the `r = 2` canonical state. -/
theorem macro4 : ∀ k g, (⟨0, 0, 0, 5*(2*k)+4, (2*k)+(g+1)⟩ : Q) [fm]⊢⁺
    ⟨0, 0, 0, 5*(2*(3*k+1))+2, (2*(3*k+1))+((12*k+4+g)+1)⟩ := by
  intro k g
  apply stepStar_stepPlus_stepPlus (phaseA_gen (5*(2*k)+4) 0 ((2*k)+(g+1)))
  apply stepStar_stepPlus_stepPlus (roundChain (2*k) 4 0 (g+1))
  rw [show (0:ℕ) + 3*(2*k) = 6*k from by ring]
  apply stepPlus_stepStar_stepPlus (tail4 (6*k) g)
  rw [show 6*k+2 = 2*(3*k+1) from by ring]
  apply stepStar_trans (escChain (3*k+1) 0 g)
  apply stepStar_trans (phaseD_gen (1+5*(3*k+1)) 0 (g+(3*k+1)))
  ring_nf; finish

/-- The machine does not halt. -/
theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨0, 0, 0, 2, 1⟩ : Q)) (by execute fm 1)
  refine progress_nonhalt (fun q => ∃ k g,
      q = (⟨0, 0, 0, 5*(2*k+1)+1, (2*k+1)+(g+1)⟩ : Q) ∨
      q = (⟨0, 0, 0, 5*(2*k)+2, (2*k)+(g+1)⟩ : Q) ∨
      q = (⟨0, 0, 0, 5*(2*k+1)+3, (2*k+1)+(g+1)⟩ : Q) ∨
      q = (⟨0, 0, 0, 5*(2*k)+4, (2*k)+(g+1)⟩ : Q)) ?_ ?_
  · intro c hc
    obtain ⟨k, g, h | h | h | h⟩ := hc
    · exact ⟨_, ⟨3*k+1, 12*k+6+g, Or.inr (Or.inr (Or.inl rfl))⟩, h ▸ macro1 k g⟩
    · exact ⟨_, ⟨3*k, 12*k+1+g, Or.inl rfl⟩, h ▸ macro2 k g⟩
    · exact ⟨_, ⟨3*k+2, 12*k+9+g, Or.inr (Or.inr (Or.inr rfl))⟩, h ▸ macro3 k g⟩
    · exact ⟨_, ⟨3*k+1, 12*k+4+g, Or.inr (Or.inl rfl)⟩, h ▸ macro4 k g⟩
  · exact ⟨0, 0, Or.inr (Or.inl rfl)⟩

end Sz23_694_unofficial_426
