import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #577: [8/15, 3/14, 55/2, 7/5, 12/77]

Vector representation:
```
 3 -1 -1  0  0
-1  1  0 -1  0
-1  0  1  0  1
 0  0 -1  1  0
 2  1  0 -1 -1
```

This Fractran program doesn't halt.

The orbit is recurrent on the canonical family `C(g,f) = (0, 0, 3g+1, 0, g+1+f)`
(the register-relabelling of the already-proven cluster member #418, with the same
macro table but different rule priority, so the phase lemmas are re-derived). From each
canonical state the orbit runs five phases: an `R4` chain that empties `c` into `d`, a
`R5/R2/R2` drain that pours `d` into `b` while consuming `e`, a single `R5` escalator,
an `R3/R1` pump that converts `b` into `a`, and an `R3` chain that empties `a` back into
`c`/`e`. One such macro maps `C(g,f) ⊢⁺ C(2g+1, f+7g+3)`, so `c = 3g+1` roughly doubles
each round (`1,4,10,22,46,…`) and `e` grows exponentially (`1,5,17,45,…`). Since the
family is closed under this macro and the size registers grow without bound, the machine
never halts.

Author: Claude
Tokens used: 64151
-/

namespace Sz23_694_unofficial_577

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+3, b, c, d, e⟩
  | ⟨a+1, b, c, d+1, e⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+1, d, e+1⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b, c, d+1, e+1⟩ => some ⟨a+2, b+1, c, d, e⟩
  | _ => none

/-- Phase 1 (`R4` chain): each step moves one unit of `c` into `d`. -/
theorem chainC : ∀ c d e, (⟨0, 0, c, d, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, d + c, e⟩ := by
  intro c; induction c with
  | zero => intro d e; rw [show d + 0 = d from by ring]; exists 0
  | succ c ih =>
    intro d e
    step fm
    apply stepStar_trans (ih (d + 1) e)
    rw [show (d + 1) + c = d + (c + 1) from by ring]; finish

/-- One `R5/R2/R2` drain round: removes 3 from `d`, adds 3 to `b`, consumes 1 from `e`. -/
theorem round1 (b d e : ℕ) : (⟨0, b, 0, d + 3, e + 1⟩ : Q) [fm]⊢* ⟨0, b + 3, 0, d, e⟩ := by
  step fm; step fm; step fm; finish

/-- Phase 2 (`g` drain rounds): `(0,b,0,d+3g,e+g) ⊢* (0,b+3g,0,d,e)`. -/
theorem roundChain : ∀ g b d e, (⟨0, b, 0, d + 3 * g, e + g⟩ : Q) [fm]⊢* ⟨0, b + 3 * g, 0, d, e⟩ := by
  intro g; induction g with
  | zero =>
    intro b d e
    rw [show d + 3 * 0 = d from by ring, show e + 0 = e from by ring,
        show b + 3 * 0 = b from by ring]; exists 0
  | succ g ih =>
    intro b d e
    rw [show d + 3 * (g + 1) = (d + 3 * g) + 3 from by ring,
        show e + (g + 1) = (e + g) + 1 from by ring]
    apply stepStar_trans (round1 b (d + 3 * g) (e + g))
    have h := ih (b + 3) d e
    rw [show (b + 3) + 3 * g = b + 3 * (g + 1) from by ring] at h
    exact h

/-- Phase 3 (`R5` escalator): `(0,b,0,1,f+1) ⊢ (2,b+1,0,0,f)`. -/
theorem r5single (b f : ℕ) : (⟨0, b, 0, 1, f + 1⟩ : Q) [fm]⊢ ⟨2, b + 1, 0, 0, f⟩ := by
  rcases b with _ | b <;> rfl

/-- Phase 4 (`R3/R1` pump): each pair adds 2 to `a`, removes 1 from `b`, adds 1 to `e`. -/
theorem r3r1chain : ∀ B a e, (⟨a + 1, B, 0, 0, e⟩ : Q) [fm]⊢* ⟨a + 1 + 2 * B, 0, 0, 0, e + B⟩ := by
  intro B; induction B with
  | zero =>
    intro a e
    rw [show a + 1 + 2 * 0 = a + 1 from by ring, show e + 0 = e from by ring]; exists 0
  | succ B ih =>
    intro a e
    step fm; step fm
    have h := ih (a + 2) (e + 1)
    rw [show (a + 2) + 1 + 2 * B = a + 1 + 2 * (B + 1) from by ring,
        show (e + 1) + B = e + (B + 1) from by ring] at h
    exact h

/-- Phase 5 (`R3` chain): each step moves one unit of `a` into `c`, adding 1 to `e`. -/
theorem r3drain : ∀ A c e, (⟨A, 0, c, 0, e⟩ : Q) [fm]⊢* ⟨0, 0, c + A, 0, e + A⟩ := by
  intro A; induction A with
  | zero =>
    intro c e
    rw [show c + 0 = c from by ring, show e + 0 = e from by ring]; exists 0
  | succ A ih =>
    intro c e
    step fm
    have h := ih (c + 1) (e + 1)
    rw [show (c + 1) + A = c + (A + 1) from by ring,
        show (e + 1) + A = e + (A + 1) from by ring] at h
    exact h

/-- Full canonical macro: `C(g,f) ⊢⁺ C(2g+1, f+7g+3)`. -/
theorem macroStep (g f : ℕ) :
    (⟨0, 0, 3 * g + 1, 0, g + 1 + f⟩ : Q) [fm]⊢⁺
      ⟨0, 0, 3 * (2 * g + 1) + 1, 0, (2 * g + 1) + 1 + (f + 7 * g + 3)⟩ := by
  have h1 : (⟨0, 0, 3 * g + 1, 0, g + 1 + f⟩ : Q) [fm]⊢* ⟨0, 0, 0, 3 * g + 1, g + 1 + f⟩ := by
    have h := chainC (3 * g + 1) 0 (g + 1 + f)
    rwa [show (0 : ℕ) + (3 * g + 1) = 3 * g + 1 from by ring] at h
  have h2 : (⟨0, 0, 0, 3 * g + 1, g + 1 + f⟩ : Q) [fm]⊢* ⟨0, 3 * g, 0, 1, f + 1⟩ := by
    have h := roundChain g 0 1 (f + 1)
    rw [show (1 : ℕ) + 3 * g = 3 * g + 1 from by ring,
        show (f + 1) + g = g + 1 + f from by ring,
        show (0 : ℕ) + 3 * g = 3 * g from by ring] at h
    exact h
  have h3 := r5single (3 * g) f
  have h4 : (⟨2, 3 * g + 1, 0, 0, f⟩ : Q) [fm]⊢* ⟨6 * g + 4, 0, 0, 0, f + 3 * g + 1⟩ := by
    have h := r3r1chain (3 * g + 1) 1 f
    rw [show (1 : ℕ) + 1 = 2 from by ring,
        show (1 : ℕ) + 1 + 2 * (3 * g + 1) = 6 * g + 4 from by ring,
        show f + (3 * g + 1) = f + 3 * g + 1 from by ring] at h
    exact h
  have h5 : (⟨6 * g + 4, 0, 0, 0, f + 3 * g + 1⟩ : Q) [fm]⊢* ⟨0, 0, 6 * g + 4, 0, f + 9 * g + 5⟩ := by
    have h := r3drain (6 * g + 4) 0 (f + 3 * g + 1)
    rw [show (0 : ℕ) + (6 * g + 4) = 6 * g + 4 from by ring,
        show (f + 3 * g + 1) + (6 * g + 4) = f + 9 * g + 5 from by ring] at h
    exact h
  have h123 : (⟨0, 0, 3 * g + 1, 0, g + 1 + f⟩ : Q) [fm]⊢⁺ ⟨2, 3 * g + 1, 0, 0, f⟩ :=
    stepStar_step_stepPlus (stepStar_trans h1 h2) h3
  have hfull : (⟨0, 0, 3 * g + 1, 0, g + 1 + f⟩ : Q) [fm]⊢⁺ ⟨0, 0, 6 * g + 4, 0, f + 9 * g + 5⟩ :=
    stepPlus_stepStar_stepPlus h123 (stepStar_trans h4 h5)
  rwa [show 3 * (2 * g + 1) + 1 = 6 * g + 4 from by ring,
       show (2 * g + 1) + 1 + (f + 7 * g + 3) = f + 9 * g + 5 from by ring]

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨0, 0, 1, 0, 1⟩) (by execute fm 1)
  apply progress_nonhalt_simple (fm := fm) (A := ℕ × ℕ)
    (fun p ↦ (⟨0, 0, 3 * p.1 + 1, 0, p.1 + 1 + p.2⟩ : Q)) (0, 0)
  intro p
  exact ⟨(2 * p.1 + 1, p.2 + 7 * p.1 + 3), macroStep p.1 p.2⟩

end Sz23_694_unofficial_577
