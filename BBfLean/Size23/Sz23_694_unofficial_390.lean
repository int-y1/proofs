import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #390: [5/6, 4/105, 3773/2, 3/7, 14/11]

Vector representation:
```
-1 -1  1  0  0
 2 -1 -1 -1  0
-1  0  0  3  1
 0  1  0 -1  0
 1  0  0  1 -1
```

This Fractran program doesn't halt.

## Orbit structure

This machine is behaviorally identical to #385: the only difference in the rule
list is that the `⟨a,b+1,c+1,d+1,e⟩` rule and the `⟨a+1,…⟩` rule are swapped in
priority, but they can never both be applicable without the top `⟨a+1,b+1,…⟩`
rule (which needs `a ≥ 1 ∧ b ≥ 1`) firing first, so the semantics coincide.

The reachable orbit runs through the canonical family `(0, 0, 0, d, e)` with
registers `a`, `b`, `c` empty and `d ≡ 3 (mod 4)`. Writing `d = 4·m + 3` and
`e = m + 1 + g`, every canonical state advances by a clean affine map
`(m, g) ↦ (2·m + 1, 2·m + 1 + g)`, i.e. `d ↦ 2·d + 1` and `e ↦ e + 3·m + 2`.
Since `m` (hence `d`) strictly grows on every macro-step and never collapses, the
machine runs forever (`d` doubles each round — exponential growth).

Each macro-step decomposes into four phases:
* **Phase B** (`phaseB`, `R4` repeated): with `a = c = 0`, all of `d` moves into
  `b`, then `R5` seeds `a = d' = 1` and spends one unit of `e`.
* **Phase C** (`phaseC`, `R1,R3,R1,R1,R5` per block): the `b` register drains four
  units at a time into `c` (two per block), spending one unit of `e` per block.
* **Tail** (`tailC`, `R1,R3,R1,R2`): the last three units of `b` finish the drain,
  `R2` reseeds `d = 3` and grows `e`.
* **Phase A** (`phaseA`, `R4,R3,R2,R2` per block): every unit of `c` grows `d` by
  four and `e` by two, returning to the canonical family.

Author: Claude
Tokens used: 41224
-/

namespace Sz23_694_unofficial_390

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b+1, c+1, d+1, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+3, e+1⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a+1, b, c, d+1, e⟩
  | _ => none

/-- Single `R4` step, generic over the (symbolic) `b` register. -/
theorem stepR4 (b k e : ℕ) : (⟨0, b, 0, k + 1, e⟩ : Q) [fm]⊢ ⟨0, b + 1, 0, k, e⟩ := by
  rcases b with _ | b <;> rfl

/-- Phase B (`R4` repeated): with `a = c = 0`, all of `d` moves into `b`. -/
theorem phaseB : ∀ k b e, (⟨0, b, 0, k, e⟩ : Q) [fm]⊢* ⟨0, b + k, 0, 0, e⟩ := by
  intro k; induction k with
  | zero => intro b e; rw [show b + 0 = b from by ring]; finish
  | succ k ih =>
    intro b e
    apply stepStar_trans (step_stepStar (stepR4 b k e))
    apply stepStar_trans (ih (b + 1) e)
    rw [show b + 1 + k = b + (k + 1) from by ring]; finish

/-- Phase C (`R1,R3,R1,R1,R5` per block): with `a = 1`, `d = 1`, the register `b`
drains four at a time into `c` (`+2` per block), spending one `e` per block. -/
theorem phaseC : ∀ q c e, (⟨1, 4 * q + 3, c, 1, e + q⟩ : Q) [fm]⊢* ⟨1, 3, c + 2 * q, 1, e⟩ := by
  intro q; induction q with
  | zero =>
    intro c e
    rw [show 4 * 0 + 3 = 3 from by ring, show e + 0 = e from by ring,
        show c + 2 * 0 = c from by ring]
    finish
  | succ q ih =>
    intro c e
    rw [show 4 * (q + 1) + 3 = 4 * q + 3 + 4 from by ring,
        show e + (q + 1) = e + q + 1 from by ring]
    step fm; step fm; step fm; step fm; step fm
    apply stepStar_trans (ih (c + 2) e)
    rw [show c + 2 + 2 * q = c + 2 * (q + 1) from by ring]; finish

/-- Tail of the `b`-drain (`R1,R3,R1,R2`): from `b = 3` seed `c+1`, `d = 3`. -/
theorem tailC : ∀ c e, (⟨1, 3, c, 1, e⟩ : Q) [fm]⊢* ⟨0, 0, c + 1, 3, e + 1⟩ := by
  intro c e; step fm; step fm; step fm; step fm; finish

/-- Phase A (`R4,R3,R2,R2` per block): every unit of `c` grows `d` by four and
`e` by two. -/
theorem phaseA : ∀ C d e, (⟨0, 0, C, d + 2, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, d + 2 + 4 * C, e + 2 * C⟩ := by
  intro C; induction C with
  | zero =>
    intro d e
    rw [show d + 2 + 4 * 0 = d + 2 from by ring, show e + 2 * 0 = e from by ring]
    finish
  | succ C ih =>
    intro d e
    step fm; step fm; step fm; step fm
    apply stepStar_trans (ih (d + 4) (e + 2))
    rw [show d + 4 + 2 + 4 * C = d + 2 + 4 * (C + 1) from by ring,
        show e + 2 + 2 * C = e + 2 * (C + 1) from by ring]; finish

/-- Canonical macro-step: `(0,0,0,4m+3,m+1+g) ⊢⁺ (0,0,0,8m+7,4m+3+g)`. -/
theorem macroStep (m G : ℕ) :
    (⟨0, 0, 0, 4 * m + 3, m + 1 + G⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 8 * m + 7, 4 * m + 3 + G⟩ := by
  apply stepStar_stepPlus_stepPlus (phaseB (4 * m + 3) 0 (m + 1 + G))
  rw [show (0 : ℕ) + (4 * m + 3) = 4 * m + 3 from by ring,
      show m + 1 + G = m + G + 1 from by ring]
  refine step_stepStar_stepPlus (c₂ := (⟨1, 4 * m + 3, 0, 1, m + G⟩ : Q)) (by rfl) ?_
  rw [show m + G = G + m from by ring]
  apply stepStar_trans (phaseC m 0 G)
  rw [show (0 : ℕ) + 2 * m = 2 * m from by ring]
  apply stepStar_trans (tailC (2 * m) G)
  apply stepStar_trans (phaseA (2 * m + 1) 1 (G + 1))
  rw [show 1 + 2 + 4 * (2 * m + 1) = 8 * m + 7 from by ring,
      show G + 1 + 2 * (2 * m + 1) = 4 * m + 3 + G from by ring]; finish

/-- The machine does not halt. -/
theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨0, 0, 0, 3, 1⟩ : Q)) (by execute fm 1)
  apply progress_nonhalt_simple (fm := fm) (A := ℕ × ℕ)
    (fun p => (⟨0, 0, 0, 4 * p.1 + 3, p.1 + 1 + p.2⟩ : Q)) (0, 0)
  rintro ⟨m, G⟩
  refine ⟨(2 * m + 1, 2 * m + 1 + G), ?_⟩
  show (⟨0, 0, 0, 4 * m + 3, m + 1 + G⟩ : Q) [fm]⊢⁺
    ⟨0, 0, 0, 4 * (2 * m + 1) + 3, (2 * m + 1) + 1 + (2 * m + 1 + G)⟩
  rw [show 4 * (2 * m + 1) + 3 = 8 * m + 7 from by ring,
      show (2 * m + 1) + 1 + (2 * m + 1 + G) = 4 * m + 3 + G from by ring]
  exact macroStep m G

end Sz23_694_unofficial_390
