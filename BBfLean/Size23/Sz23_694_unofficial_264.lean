import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #264: [28/45, 35/22, 27/2, 11/7, 5/3]

Vector representation:
```
 2 -2 -1  1  0
-1  0  1  1 -1
-1  3  0  0  0
 0  0  0 -1  1
 0 -1  1  0  0
```

This Fractran program doesn't halt.

After a 61-step bootstrap the orbit settles onto the canonical family
`C(u,j) = (0, 2u+4j+6, 0, 2u+2j+3, 0)` (states with `a=c=e=0`). Each canonical state
runs a single macro `C(u,j) ⊢⁺ C(2u+j+1, j+1)`: an `R4` drain of `d` into `e`, one
`R5`, a super-round phase (`R1,R2` peeling `b` down while shifting `d,e`), an `R2`
drain of the remaining `e`, and a final `R1/R3` interleave draining `c` and refilling
`b`. The size register `d` follows the exact odometer `d ↦ 2d+1` (so `d = 2^n-1` grows
without bound) while `b` grows super-linearly, so the machine never halts.

Author: Claude Code (Opus 4.8)
Tokens used: 171101
-/

namespace Sz23_694_unofficial_264

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+2, c+1, d, e⟩ => some ⟨a+2, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e+1⟩ => some ⟨a, b, c+1, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+3, c, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | _ => none

/-! ## Single-step lemmas (guarded so the `fm` match reduces). -/

theorem hR1 (a b c d e : ℕ) : (⟨a, b+2, c+1, d, e⟩ : Q) [fm]⊢ ⟨a+2, b, c, d+1, e⟩ := rfl

theorem hR2c0 (a b d e : ℕ) : (⟨a+1, b, 0, d, e+1⟩ : Q) [fm]⊢ ⟨a, b, 1, d+1, e⟩ := by
  rcases b with _ | _ | b <;> rfl

theorem hR2b1 (a c d e : ℕ) : (⟨a+1, 1, c, d, e+1⟩ : Q) [fm]⊢ ⟨a, 1, c+1, d+1, e⟩ := rfl

theorem hR3c0 (a b d : ℕ) : (⟨a+1, b, 0, d, 0⟩ : Q) [fm]⊢ ⟨a, b+3, 0, d, 0⟩ := by
  rcases b with _ | _ | b <;> rfl

theorem hR3b0 (a c d : ℕ) : (⟨a+1, 0, c, d, 0⟩ : Q) [fm]⊢ ⟨a, 3, c, d, 0⟩ := rfl

theorem hR3b1 (a c d : ℕ) : (⟨a+1, 1, c, d, 0⟩ : Q) [fm]⊢ ⟨a, 4, c, d, 0⟩ := rfl

theorem hR4 (b d e : ℕ) : (⟨0, b, 0, d+1, e⟩ : Q) [fm]⊢ ⟨0, b, 0, d, e+1⟩ := by
  rcases b with _ | _ | b <;> simp [fm]

theorem hR5 (b e : ℕ) : (⟨0, b+1, 0, 0, e⟩ : Q) [fm]⊢ ⟨0, b, 1, 0, e⟩ := by
  rcases b with _ | _ | b <;> simp [fm]

/-! ## Phase lemmas. -/

/-- Phase 1: drain `d` into `e` via `R4`. -/
theorem p1 (d : ℕ) : ∀ b e, (⟨0, b, 0, d, e⟩ : Q) [fm]⊢* ⟨0, b, 0, 0, d + e⟩ := by
  induction d with
  | zero => intro b e; rw [Nat.zero_add]; exists 0
  | succ d ih =>
    intro b e
    apply stepStar_trans (step_stepStar (hR4 b d e))
    have := ih b (e + 1)
    rwa [show d + (e + 1) = (d + 1) + e from by ring] at this

/-- A single super-round: `R1` then `R2`. -/
theorem sr (a b d e : ℕ) : (⟨a, b+2, 1, d, e+1⟩ : Q) [fm]⊢* ⟨a+1, b, 1, d+2, e⟩ := by
  apply stepStar_trans (step_stepStar (hR1 a b 0 d (e+1)))
  exact step_stepStar (hR2c0 (a+1) b (d+1) e)

/-- Phase 3: `k` super-rounds. -/
theorem p3 (k : ℕ) : ∀ a b d e,
    (⟨a, b + 2*k, 1, d, e + k⟩ : Q) [fm]⊢* ⟨a + k, b, 1, d + 2*k, e⟩ := by
  induction k with
  | zero =>
    intro a b d e
    rw [show b + 2*0 = b from by ring, show e + 0 = e from by ring,
        show a + 0 = a from by ring, show d + 2*0 = d from by ring]; exists 0
  | succ k ih =>
    intro a b d e
    rw [show b + 2*(k+1) = (b + 2*k) + 2 from by ring,
        show e + (k+1) = (e + k) + 1 from by ring,
        show a + (k+1) = (a+1) + k from by ring,
        show d + 2*(k+1) = (d+2) + 2*k from by ring]
    apply stepStar_trans (sr a (b + 2*k) d (e + k))
    exact ih (a+1) b (d+2) e

/-- Phase 4: drain the remaining `e` via `R2` (with `b = 1`). -/
theorem p4 (s : ℕ) : ∀ a c d,
    (⟨a + s, 1, c, d, s⟩ : Q) [fm]⊢* ⟨a, 1, c + s, d + s, 0⟩ := by
  induction s with
  | zero =>
    intro a c d
    rw [show a + 0 = a from by ring, show c + 0 = c from by ring,
        show d + 0 = d from by ring]; exists 0
  | succ s ih =>
    intro a c d
    rw [show a + (s+1) = (a + s) + 1 from by ring,
        show c + (s+1) = (c+1) + s from by ring,
        show d + (s+1) = (d+1) + s from by ring]
    apply stepStar_trans (step_stepStar (hR2b1 (a+s) c d s))
    exact ih a (c+1) (d+1)

/-- Phase 5: `R1/R3` interleave draining `c` (and then `a`), measured by `a + 3c`. -/
theorem p5 (M : ℕ) : ∀ a b c d, a + 3 * c = M → (2 * a + b ≥ 2 ∨ c = 0) →
    (⟨a, b, c, d, 0⟩ : Q) [fm]⊢* ⟨0, b + 3 * a + 4 * c, 0, d + c, 0⟩ := by
  induction M using Nat.strongRecOn with
  | ind M ih =>
    intro a b c d hM hcond
    rcases c with _ | c
    · rcases a with _ | a
      · rw [show b + 3 * 0 + 4 * 0 = b from by ring, show d + 0 = d from by ring]; exists 0
      · have hih := ih a (by omega) a (b+3) 0 d (by ring) (Or.inr rfl)
        rw [show b + 3 * (a+1) + 4 * 0 = (b+3) + 3 * a + 4 * 0 from by ring]
        exact stepStar_trans (step_stepStar (hR3c0 a b d)) hih
    · have hb2 : 2 * a + b ≥ 2 := by omega
      rcases b with _ | _ | b
      · rcases a with _ | a
        · omega
        · have hih := ih (a + 3*(c+1)) (by omega) a 3 (c+1) d (by ring) (Or.inl (by omega))
          rw [show (0:ℕ) + 3 * (a+1) + 4 * (c+1) = 3 + 3 * a + 4 * (c+1) from by ring]
          exact stepStar_trans (step_stepStar (hR3b0 a (c+1) d)) hih
      · rcases a with _ | a
        · omega
        · have hih := ih (a + 3*(c+1)) (by omega) a 4 (c+1) d (by ring) (Or.inl (by omega))
          rw [show (1:ℕ) + 3 * (a+1) + 4 * (c+1) = 4 + 3 * a + 4 * (c+1) from by ring]
          exact stepStar_trans (step_stepStar (hR3b1 a (c+1) d)) hih
      · have hih := ih ((a+2) + 3*c) (by omega) (a+2) b c (d+1) (by ring) (Or.inl (by omega))
        rw [show (b+2) + 3 * a + 4 * (c+1) = b + 3 * (a+2) + 4 * c from by ring,
            show d + (c+1) = (d+1) + c from by ring]
        exact stepStar_trans (step_stepStar (hR1 a b c d 0)) hih

/-! ## The canonical macro. -/

theorem macroStep (u j : ℕ) :
    (⟨0, 2*u + 4*j + 6, 0, 2*u + 2*j + 3, 0⟩ : Q) [fm]⊢⁺
      ⟨0, 4*u + 6*j + 12, 0, 4*u + 4*j + 7, 0⟩ := by
  have e0 : (⟨0, 2*u+4*j+6, 0, 2*u+2*j+3, 0⟩ : Q) [fm]⊢*
      ⟨0, 2*u+4*j+6, 0, 0, 2*u+2*j+3⟩ := by
    have h := p1 (2*u+2*j+3) (2*u+4*j+6) 0
    rwa [show (2*u+2*j+3) + 0 = 2*u+2*j+3 from by ring] at h
  have e1 : (⟨0, 2*u+4*j+6, 0, 0, 2*u+2*j+3⟩ : Q) [fm]⊢
      ⟨0, 2*u+4*j+5, 1, 0, 2*u+2*j+3⟩ := by
    have h := hR5 (2*u+4*j+5) (2*u+2*j+3)
    rwa [show (2*u+4*j+5) + 1 = 2*u+4*j+6 from by ring] at h
  have e2 : (⟨0, 2*u+4*j+5, 1, 0, 2*u+2*j+3⟩ : Q) [fm]⊢*
      ⟨u+2*j+2, 1, 1, 2*u+4*j+4, u+1⟩ := by
    have h := p3 (u+2*j+2) 0 1 0 (u+1)
    rwa [show 1 + 2*(u+2*j+2) = 2*u+4*j+5 from by ring,
         show (u+1) + (u+2*j+2) = 2*u+2*j+3 from by ring,
         show 0 + (u+2*j+2) = u+2*j+2 from by ring,
         show 0 + 2*(u+2*j+2) = 2*u+4*j+4 from by ring] at h
  have e3 : (⟨u+2*j+2, 1, 1, 2*u+4*j+4, u+1⟩ : Q) [fm]⊢*
      ⟨2*j+1, 1, u+2, 3*u+4*j+5, 0⟩ := by
    have h := p4 (u+1) (2*j+1) 1 (2*u+4*j+4)
    rwa [show (2*j+1) + (u+1) = u+2*j+2 from by ring,
         show 1 + (u+1) = u+2 from by ring,
         show (2*u+4*j+4) + (u+1) = 3*u+4*j+5 from by ring] at h
  have e4 : (⟨2*j+1, 1, u+2, 3*u+4*j+5, 0⟩ : Q) [fm]⊢*
      ⟨0, 4*u+6*j+12, 0, 4*u+4*j+7, 0⟩ := by
    have h := p5 ((2*j+1) + 3*(u+2)) (2*j+1) 1 (u+2) (3*u+4*j+5) rfl (Or.inl (by omega))
    rwa [show 1 + 3 * (2*j+1) + 4 * (u+2) = 4*u+6*j+12 from by ring,
         show (3*u+4*j+5) + (u+2) = 4*u+4*j+7 from by ring] at h
  exact stepStar_stepPlus_stepPlus e0
    (stepPlus_stepStar_stepPlus (step_stepPlus e1)
      (stepStar_trans e2 (stepStar_trans e3 e4)))

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨0, 26, 0, 15, 0⟩) (by execute fm 61)
  apply progress_nonhalt_simple (fm := fm) (A := ℕ × ℕ)
    (fun p ↦ (⟨0, 2*p.1 + 4*p.2 + 6, 0, 2*p.1 + 2*p.2 + 3, 0⟩ : Q)) (2, 4)
  intro p
  refine ⟨(2*p.1 + p.2 + 1, p.2 + 1), ?_⟩
  obtain ⟨u, j⟩ := p
  show (⟨0, 2*u + 4*j + 6, 0, 2*u + 2*j + 3, 0⟩ : Q) [fm]⊢⁺
       ⟨0, 2*(2*u+j+1) + 4*(j+1) + 6, 0, 2*(2*u+j+1) + 2*(j+1) + 3, 0⟩
  rw [show 2*(2*u+j+1) + 4*(j+1) + 6 = 4*u + 6*j + 12 from by ring,
      show 2*(2*u+j+1) + 2*(j+1) + 3 = 4*u + 4*j + 7 from by ring]
  exact macroStep u j

end Sz23_694_unofficial_264
