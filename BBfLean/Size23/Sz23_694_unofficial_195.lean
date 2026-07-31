import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #195: [16/15, 3/14, 55/2, 7/5, 10/77]

Vector representation:
```
 4 -1 -1  0  0
-1  1  0 -1  0
-1  0  1  0  1
 0  0 -1  1  0
 1  0  1 -1 -1
```

This Fractran program doesn't halt.

The reachable orbit funnels into the canonical family `(a, 0, 0, 0, e)` where `a`
doubles on every macro step. Tracked in that single family the `e`-increment looks
Collatz-like (`5,5,8,8,11,11,…`), because the macro consumes the register `d = a` in
blocks of six. Widening the family by writing `a = 6q + r` with `r ∈ {2,4}` (a base-6
odometer carry) makes the map a clean piecewise-affine odometer:
`(6q+2,0,0,0,e) ⊢⁺ (12q+4,0,0,0,e+9q+1)` and `(6q+4,0,0,0,e) ⊢⁺ (12q+8,0,0,0,e+9q+5)`.
Since `2·(6q+2)=6·(2q)+4` and `2·(6q+4)=6·(2q+1)+2`, the residue alternates between
`2` and `4` and `q` stays `≥ 1`, so the orbit is closed under `⊢⁺` and never reaches
the dead states `(0,b,0,0,e)` (which would occur only if `a ≡ 0 (mod 6)`, impossible
for the powers of two the orbit visits). Hence the machine never halts.

Author: Claude (Opus 4.8)
Tokens used: 143770
-/

namespace Sz23_694_unofficial_195

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+4, b, c, d, e⟩
  | ⟨a+1, b, c, d+1, e⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+1, d, e+1⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b, c, d+1, e+1⟩ => some ⟨a+1, b, c+1, d, e⟩
  | _ => none

/-- Phase A: `R3` drains register `a` into `c` and `e`. -/
theorem phaseA : ∀ a c e, (⟨a, 0, c, 0, e⟩ : Q) [fm]⊢* ⟨0, 0, c + a, 0, e + a⟩ := by
  intro a
  induction' a with a ih <;> intro c e
  · finish
  · step fm
    apply stepStar_trans (ih (c + 1) (e + 1))
    rw [show c + (a + 1) = (c + 1) + a from by omega, show e + (a + 1) = (e + 1) + a from by omega]
    finish

theorem phaseA0 (a e : ℕ) : (⟨a, 0, 0, 0, e⟩ : Q) [fm]⊢* ⟨0, 0, a, 0, e + a⟩ := by
  have h := phaseA a 0 e
  rwa [Nat.zero_add] at h

/-- Phase B: `R4` drains register `c` into `d`. -/
theorem phaseB : ∀ c d e, (⟨0, 0, c, d, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, d + c, e⟩ := by
  intro c
  induction' c with c ih <;> intro d e
  · finish
  · step fm
    apply stepStar_trans (ih (d + 1) e)
    rw [show d + (c + 1) = (d + 1) + c from by omega]
    finish

/-- One base-6 round: consume 6 from `d`, add 4 to `b`, decrement `e`. -/
theorem round (B d E : ℕ) : (⟨0, B, 0, d + 6, E + 1⟩ : Q) [fm]⊢⁺ ⟨0, B + 4, 0, d, E⟩ := by
  rcases B with _ | B'
  · execute fm 7
  · execute fm 7

/-- Chain of `m` rounds. -/
theorem chainC : ∀ m B d E, (⟨0, B, 0, 6 * m + d, E + m⟩ : Q) [fm]⊢* ⟨0, B + 4 * m, 0, d, E⟩ := by
  intro m
  induction' m with m ih <;> intro B d E
  · simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero]; finish
  · rw [show 6 * (m + 1) + d = (6 * m + d) + 6 from by ring,
        show E + (m + 1) = (E + m) + 1 from by omega]
    apply stepStar_trans (stepPlus_stepStar (round B (6 * m + d) (E + m)))
    apply stepStar_trans (ih (B + 4) d E)
    rw [show B + 4 * (m + 1) = (B + 4) + 4 * m from by ring]
    finish

/-- Drain phase: `R3`,`R1` alternation empties `b` into `a`. -/
theorem drain : ∀ B a e, (⟨a + 1, B, 0, 0, e⟩ : Q) [fm]⊢* ⟨a + 1 + 3 * B, 0, 0, 0, e + B⟩ := by
  intro B
  induction' B with B ih <;> intro a e
  · simp only [Nat.mul_zero, Nat.add_zero]; finish
  · step fm; step fm
    apply stepStar_trans (ih (a + 3) (e + 1))
    rw [show a + 1 + 3 * (B + 1) = (a + 3) + 1 + 3 * B from by ring,
        show e + (B + 1) = (e + 1) + B from by omega]
    finish

/-- Tail for residue `r = 2`. -/
theorem tailR2 (B E : ℕ) : (⟨0, B + 1, 0, 2, E + 1⟩ : Q) [fm]⊢⁺ ⟨3 * B + 7, 0, 0, 0, E + B + 1⟩ := by
  step fm; step fm; step fm
  apply stepStar_trans (drain (B + 1) 3 E)
  rw [show 3 * B + 7 = 3 + 1 + 3 * (B + 1) from by ring, show E + B + 1 = E + (B + 1) from by omega]
  finish

/-- Tail for residue `r = 4`. -/
theorem tailR4 (B E : ℕ) : (⟨0, B + 1, 0, 4, E + 1⟩ : Q) [fm]⊢⁺ ⟨3 * B + 11, 0, 0, 0, E + B + 3⟩ := by
  step fm; step fm; step fm; step fm; step fm
  apply stepStar_trans (drain (B + 3) 1 E)
  rw [show 3 * B + 11 = 1 + 1 + 3 * (B + 3) from by ring, show E + B + 3 = E + (B + 3) from by omega]
  finish

/-- Macro for residue `r = 2` (with `q = q' + 1 ≥ 1`). -/
theorem macro2 (q' e : ℕ) :
    (⟨6 * (q' + 1) + 2, 0, 0, 0, e⟩ : Q) [fm]⊢⁺ ⟨12 * (q' + 1) + 4, 0, 0, 0, e + 9 * (q' + 1) + 1⟩ := by
  apply stepStar_stepPlus_stepPlus (phaseA0 (6 * (q' + 1) + 2) e)
  apply stepStar_stepPlus_stepPlus (phaseB (6 * (q' + 1) + 2) 0 (e + (6 * (q' + 1) + 2)))
  rw [show 0 + (6 * (q' + 1) + 2) = 6 * (q' + 1) + 2 from by omega,
      show e + (6 * (q' + 1) + 2) = (e + 5 * (q' + 1) + 2) + (q' + 1) from by ring]
  apply stepStar_stepPlus_stepPlus (chainC (q' + 1) 0 2 (e + 5 * (q' + 1) + 2))
  rw [show 0 + 4 * (q' + 1) = (4 * q' + 3) + 1 from by ring,
      show e + 5 * (q' + 1) + 2 = (e + 5 * (q' + 1) + 1) + 1 from by omega,
      show 12 * (q' + 1) + 4 = 3 * (4 * q' + 3) + 7 from by ring,
      show e + 9 * (q' + 1) + 1 = (e + 5 * (q' + 1) + 1) + (4 * q' + 3) + 1 from by ring]
  exact tailR2 (4 * q' + 3) (e + 5 * (q' + 1) + 1)

/-- Macro for residue `r = 4` (with `q = q' + 1 ≥ 1`). -/
theorem macro4 (q' e : ℕ) :
    (⟨6 * (q' + 1) + 4, 0, 0, 0, e⟩ : Q) [fm]⊢⁺ ⟨12 * (q' + 1) + 8, 0, 0, 0, e + 9 * (q' + 1) + 5⟩ := by
  apply stepStar_stepPlus_stepPlus (phaseA0 (6 * (q' + 1) + 4) e)
  apply stepStar_stepPlus_stepPlus (phaseB (6 * (q' + 1) + 4) 0 (e + (6 * (q' + 1) + 4)))
  rw [show 0 + (6 * (q' + 1) + 4) = 6 * (q' + 1) + 4 from by omega,
      show e + (6 * (q' + 1) + 4) = (e + 5 * (q' + 1) + 4) + (q' + 1) from by ring]
  apply stepStar_stepPlus_stepPlus (chainC (q' + 1) 0 4 (e + 5 * (q' + 1) + 4))
  rw [show 0 + 4 * (q' + 1) = (4 * q' + 3) + 1 from by ring,
      show e + 5 * (q' + 1) + 4 = (e + 5 * (q' + 1) + 3) + 1 from by omega,
      show 12 * (q' + 1) + 8 = 3 * (4 * q' + 3) + 11 from by ring,
      show e + 9 * (q' + 1) + 5 = (e + 5 * (q' + 1) + 3) + (4 * q' + 3) + 3 from by ring]
  exact tailR4 (4 * q' + 3) (e + 5 * (q' + 1) + 3)

/-- The widened canonical family. -/
def P : Q → Prop := fun s ↦ ∃ q e, s = ⟨6 * (q + 1) + 2, 0, 0, 0, e⟩ ∨ s = ⟨6 * (q + 1) + 4, 0, 0, 0, e⟩

theorem progress : ∀ s, P s → ∃ s', P s' ∧ s [fm]⊢⁺ s' := by
  rintro s ⟨q, e, h | h⟩ <;> subst h
  · refine ⟨⟨12 * (q + 1) + 4, 0, 0, 0, e + 9 * (q + 1) + 1⟩, ⟨2 * q + 1, e + 9 * (q + 1) + 1, ?_⟩,
      macro2 q e⟩
    right
    rw [show 12 * (q + 1) + 4 = 6 * (2 * q + 1 + 1) + 4 from by ring]
  · refine ⟨⟨12 * (q + 1) + 8, 0, 0, 0, e + 9 * (q + 1) + 5⟩, ⟨2 * q + 2, e + 9 * (q + 1) + 5, ?_⟩,
      macro4 q e⟩
    left
    rw [show 12 * (q + 1) + 8 = 6 * (2 * q + 2 + 1) + 2 from by ring]

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨8, 0, 0, 0, 5⟩) (by execute fm 26)
  exact progress_nonhalt P progress ⟨0, 5, Or.inl rfl⟩

end Sz23_694_unofficial_195
