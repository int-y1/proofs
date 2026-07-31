import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #427: [5/6, 8/35, 77/2, 3/7, 20/33]

Vector representation:
```
-1 -1  1  0  0
 3  0 -1 -1  0
-1  0  0  1  1
 0  1  0 -1  0
 2 -1  1  0 -1
```

This Fractran program doesn't halt.

This machine has the same five rules as #418 but with the `(c,d)↦a+3` and
`a↦(d,e)` rules swapped in priority. The orbit is nonetheless recurrent on the same
canonical family `C(g,f) = (0, 0, 0, 3g+1, g+1+f)`. From each canonical state the
orbit runs four phases: an `R4` chain that empties `d` into `b`, an `R5/R1/R1` drain
that turns `b` into `c` while consuming `e`, an alternating `Ra/Rc` phase that (because
the `(c,d)↦a+3` rule now outranks `a↦(d,e)`) immediately empties `c` back into `a`
(net `+2` to `a`, `+1` to `e` per unit of `c`), and finally an `Ra` chain that pours
`a` into `d` and `e`. One macro maps `C(g,f) ⊢⁺ C(2g+1, f+7g+3)`, so `d = 3g+1`
roughly doubles each round (`1,4,10,22,46,…`) and `e` grows exponentially
(`1,5,17,45,105,…`). Since the family is closed under this macro and the size
registers grow without bound, the machine never halts.

Author: Claude
Tokens used: 56738
-/

namespace Sz23_694_unofficial_427

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a+3, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+1, e+1⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a, b+1, c, d, e+1⟩ => some ⟨a+2, b, c+1, d, e⟩
  | _ => none

/-- Phase A (`R4` chain): each step moves one unit of `d` into `b`. -/
theorem fillA : ∀ d b e, (⟨0, b, 0, d, e⟩ : Q) [fm]⊢* ⟨0, b + d, 0, 0, e⟩ := by
  intro d; induction d with
  | zero => intro b e; rw [show b + 0 = b from by ring]; exists 0
  | succ d ih =>
    intro b e
    step fm
    apply stepStar_trans (ih (b + 1) e)
    rw [show (b + 1) + d = b + (d + 1) from by ring]; finish

/-- Phase B drain rounds (`R5`, `R1`, `R1`): each round removes 3 from `b`, adds 3 to
`c`, and consumes one unit of `e`. -/
theorem roundChain : ∀ g b c e, (⟨0, b + 3 * g, c, 0, e + g⟩ : Q) [fm]⊢* ⟨0, b, c + 3 * g, 0, e⟩ := by
  intro g; induction g with
  | zero =>
    intro b c e
    rw [show b + 3 * 0 = b from by ring, show c + 3 * 0 = c from by ring,
        show e + 0 = e from by ring]; exists 0
  | succ g ih =>
    intro b c e
    rw [show b + 3 * (g + 1) = (b + 3 * g) + 3 from by ring,
        show e + (g + 1) = (e + g) + 1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih b (c + 3) e)
    rw [show (c + 3) + 3 * g = c + 3 * (g + 1) from by ring]; finish

/-- Single `R5` step, generic over `c` (which may be a non-variable term). -/
theorem r5step (b c e : ℕ) : (⟨0, b + 1, c, 0, e + 1⟩ : Q) [fm]⊢ ⟨2, b, c + 1, 0, e⟩ := by
  rcases c with _ | c <;> rfl

/-- Phase B: from `(0, 3g+1, 0, 0, g+1+f)` reach `(2, 0, 3g+1, 0, f)`. -/
theorem phaseB (g f : ℕ) : (⟨0, 3 * g + 1, 0, 0, g + 1 + f⟩ : Q) [fm]⊢⁺ ⟨2, 0, 3 * g + 1, 0, f⟩ := by
  have hr := roundChain g 1 0 (1 + f)
  rw [show (1 : ℕ) + 3 * g = 3 * g + 1 from by ring,
      show (1 + f) + g = g + 1 + f from by ring,
      show (0 : ℕ) + 3 * g = 3 * g from by ring] at hr
  have h5 := r5step 0 (3 * g) f
  rw [show (0 : ℕ) + 1 = 1 from by ring, show f + 1 = 1 + f from by ring] at h5
  exact stepStar_step_stepPlus hr h5

/-- Phase C (`Ra`, `Rc` pairs): because `Rc` outranks `Ra`, each unit of `c` is emptied
back into `a` (net `+2` to `a`, `+1` to `e`). -/
theorem cPairChain : ∀ C a e, (⟨a + 1, 0, C, 0, e⟩ : Q) [fm]⊢* ⟨a + 1 + 2 * C, 0, 0, 0, e + C⟩ := by
  intro C; induction C with
  | zero =>
    intro a e
    rw [show a + 1 + 2 * 0 = a + 1 from by ring, show e + 0 = e from by ring]; exists 0
  | succ C ih =>
    intro a e
    step fm; step fm
    apply stepStar_trans (ih (a + 2) (e + 1))
    rw [show (a + 2) + 1 + 2 * C = a + 1 + 2 * (C + 1) from by ring,
        show (e + 1) + C = e + (C + 1) from by ring]; finish

/-- Phase D (`Ra` chain): each step pours one unit of `a` into `d` and `e`. -/
theorem drainA : ∀ A d e, (⟨A, 0, 0, d, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, d + A, e + A⟩ := by
  intro A; induction A with
  | zero =>
    intro d e
    rw [show d + 0 = d from by ring, show e + 0 = e from by ring]; exists 0
  | succ A ih =>
    intro d e
    step fm
    apply stepStar_trans (ih (d + 1) (e + 1))
    rw [show (d + 1) + A = d + (A + 1) from by ring,
        show (e + 1) + A = e + (A + 1) from by ring]; finish

/-- Full canonical macro: `C(g,f) ⊢⁺ C(2g+1, f+7g+3)`. -/
theorem macroStep (g f : ℕ) :
    (⟨0, 0, 0, 3 * g + 1, g + 1 + f⟩ : Q) [fm]⊢⁺
      ⟨0, 0, 0, 3 * (2 * g + 1) + 1, (2 * g + 1) + 1 + (f + 7 * g + 3)⟩ := by
  have h1 : (⟨0, 0, 0, 3 * g + 1, g + 1 + f⟩ : Q) [fm]⊢* ⟨0, 3 * g + 1, 0, 0, g + 1 + f⟩ := by
    have h := fillA (3 * g + 1) 0 (g + 1 + f)
    rwa [show (0 : ℕ) + (3 * g + 1) = 3 * g + 1 from by ring] at h
  have h2 := phaseB g f
  have h3 : (⟨2, 0, 3 * g + 1, 0, f⟩ : Q) [fm]⊢* ⟨6 * g + 4, 0, 0, 0, f + 3 * g + 1⟩ := by
    have h := cPairChain (3 * g + 1) 1 f
    rw [show (1 : ℕ) + 1 = 2 from by ring,
        show (1 : ℕ) + 1 + 2 * (3 * g + 1) = 6 * g + 4 from by ring,
        show f + (3 * g + 1) = f + 3 * g + 1 from by ring] at h
    exact h
  have h4 : (⟨6 * g + 4, 0, 0, 0, f + 3 * g + 1⟩ : Q) [fm]⊢* ⟨0, 0, 0, 6 * g + 4, f + 9 * g + 5⟩ := by
    have h := drainA (6 * g + 4) 0 (f + 3 * g + 1)
    rw [show (0 : ℕ) + (6 * g + 4) = 6 * g + 4 from by ring,
        show (f + 3 * g + 1) + (6 * g + 4) = f + 9 * g + 5 from by ring] at h
    exact h
  have hfull : (⟨0, 0, 0, 3 * g + 1, g + 1 + f⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 6 * g + 4, f + 9 * g + 5⟩ :=
    stepStar_stepPlus_stepPlus h1
      (stepPlus_stepStar_stepPlus (stepPlus_stepStar_stepPlus h2 h3) h4)
  rwa [show 3 * (2 * g + 1) + 1 = 6 * g + 4 from by ring,
       show (2 * g + 1) + 1 + (f + 7 * g + 3) = f + 9 * g + 5 from by ring]

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨0, 0, 0, 1, 1⟩) (by execute fm 1)
  apply progress_nonhalt_simple (fm := fm) (A := ℕ × ℕ)
    (fun p ↦ (⟨0, 0, 0, 3 * p.1 + 1, p.1 + 1 + p.2⟩ : Q)) (0, 0)
  intro p
  exact ⟨(2 * p.1 + 1, p.2 + 7 * p.1 + 3), macroStep p.1 p.2⟩

end Sz23_694_unofficial_427
