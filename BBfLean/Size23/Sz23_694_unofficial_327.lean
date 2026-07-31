import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #327: [4/15, 27/14, 55/2, 7/5, 15/77]

Vector representation:
```
 2 -1 -1  0  0
-1  3  0 -1  0
-1  0  1  0  1
 0  0 -1  1  0
 0  1  1 -1 -1
```

This Fractran program doesn't halt.

## Orbit structure

The reachable orbit runs through the canonical family `(a, 0, 0, 0, e)` and simply
*doubles* `a` on every macro-step, `a = 1, 2, 4, 8, 16, …`, while the counter `e`
grows.  Each macro decomposes into four phases: an `R3` run pushing all of `a` into
`c` (raising `e`), an `R4` run moving `c` into `d`, an `R5,R1,R2,R2` super-round
that drains `d` in blocks of three (growing `b`), and a final `R3,R1` run that
drains `b` back into `a`.  The behaviour of the short tail of the `d`-drain depends
only on `a mod 3`, giving two macros:

* `a = 3m+1` : `(3m+1,0,0,0,e) ⊢⁺ (6m+2,0,0,0,e+8m)`
* `a = 3m+2` : `(3m+2,0,0,0,e) ⊢⁺ (6m+4,0,0,0,e+8m+4)`

A canonical state with `a ≡ 0 (mod 3)` would halt (the `d`-drain would strand the
machine with `e = 0, d > 0`), but the orbit only ever visits `a = 2ᵏ`, and `2ᵏ mod
3` alternates `1, 2, 1, 2, …`, never `0`.  Since `{1,2}` is closed under doubling,
the two macros above cover every reachable canonical state, so the machine runs
forever.  (This machine is #240 with registers `c` and `d` interchanged.)

Author: Claude
Tokens used: 76559
-/

namespace Sz23_694_unofficial_327

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d+1, e⟩ => some ⟨a, b+3, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+1, d, e+1⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b, c, d+1, e+1⟩ => some ⟨a, b+1, c+1, d, e⟩
  | _ => none

/-! ## Single-rule step lemmas (with the context that selects each rule) -/

/-- `R2` fires whenever `a ≥ 1` and `d ≥ 1` (with `c = 0`, so the higher-priority
`R1` cannot fire). -/
theorem sR1 (a b c e : ℕ) : (⟨a+1, b, 0, c+1, e⟩ : Q) [fm]⊢ ⟨a, b+3, 0, c, e⟩ := by
  rcases b with _ | b <;> rfl

/-- `R3` at `b = d = 0` (the `a`-run of phase A). -/
theorem sR3 (a c e : ℕ) : (⟨a+1, 0, c, 0, e⟩ : Q) [fm]⊢ ⟨a, 0, c+1, 0, e+1⟩ := by
  rcases c with _ | c <;> rfl

/-- `R3` at `c = d = 0` (a step of the `b`-drain, phase D). -/
theorem sR3' (a b e : ℕ) : (⟨a+1, b, 0, 0, e⟩ : Q) [fm]⊢ ⟨a, b, 1, 0, e+1⟩ := by
  rcases b with _ | b <;> rfl

/-- `R4` at `a = b = 0` (the `c`-run of phase B). -/
theorem sR4 (c d e : ℕ) : (⟨0, 0, d+1, c, e⟩ : Q) [fm]⊢ ⟨0, 0, d, c+1, e⟩ := by
  rcases c with _ | c <;> rfl

/-- `R5` at `a = c = 0`. -/
theorem sR5 (b c e : ℕ) : (⟨0, b, 0, c+1, e+1⟩ : Q) [fm]⊢ ⟨0, b+1, 1, c, e⟩ := by
  rcases b with _ | b <;> rfl

/-- `R1` at `a = 0, c = 1`. -/
theorem sR2z (b c e : ℕ) : (⟨0, b+1, 1, c, e⟩ : Q) [fm]⊢ ⟨2, b, 0, c, e⟩ := by rfl

/-- `R1` at `d = 0, c = 1` (a step of the `b`-drain, phase D). -/
theorem sR2a (a b e : ℕ) : (⟨a, b+1, 1, 0, e⟩ : Q) [fm]⊢ ⟨a+2, b, 0, 0, e⟩ := by
  rcases a with _ | a <;> rfl

/-! ## Phase lemmas -/

/-- Phase A (`R3` run): push all of `a` into `c`, raising `e`. -/
theorem phaseA : ∀ a c e, (⟨a, 0, c, 0, e⟩ : Q) [fm]⊢* ⟨0, 0, c+a, 0, e+a⟩ := by
  intro a; induction a with
  | zero => intro c e; exists 0
  | succ a ih =>
    intro c e
    apply stepStar_trans (step_stepStar (sR3 a c e))
    apply stepStar_trans (ih (c+1) (e+1))
    rw [show (c+1)+a = c+(a+1) from by ring, show (e+1)+a = e+(a+1) from by ring]; finish

/-- Phase B (`R4` run): move all of `c` into `d`. -/
theorem phaseB : ∀ c d e, (⟨0, 0, c, d, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, d+c, e⟩ := by
  intro c; induction c with
  | zero => intro d e; exists 0
  | succ c ih =>
    intro d e
    apply stepStar_trans (step_stepStar (sR4 d c e))
    apply stepStar_trans (ih (d+1) e)
    rw [show (d+1)+c = d+(c+1) from by ring]; finish

/-- Phase C super-round (`R5, R1, R2, R2`): each round removes three from `d`,
adds six to `b`, and spends one unit of `e`. -/
theorem sround : ∀ k B C E, (⟨0, B, 0, C+3*k, E+k⟩ : Q) [fm]⊢* ⟨0, B+6*k, 0, C, E⟩ := by
  intro k; induction k with
  | zero => intro B C E; exists 0
  | succ k ih =>
    intro B C E
    rw [show C+3*(k+1) = (C+3*k)+3 from by ring, show E+(k+1) = (E+k)+1 from by ring]
    apply stepStar_trans (step_stepStar (sR5 B ((C+3*k)+2) (E+k)))
    apply stepStar_trans (step_stepStar (sR2z B ((C+3*k)+2) (E+k)))
    apply stepStar_trans (step_stepStar (sR1 1 B ((C+3*k)+1) (E+k)))
    apply stepStar_trans (step_stepStar (sR1 0 (B+3) (C+3*k) (E+k)))
    apply stepStar_trans (ih (B+6) C E)
    rw [show (B+6)+6*k = B+6*(k+1) from by ring]; finish

/-- Phase D (`R3, R1` run): drain all of `b` back into `a`, raising `e`. -/
theorem phaseD : ∀ B A E, (⟨A+1, B, 0, 0, E⟩ : Q) [fm]⊢* ⟨A+1+B, 0, 0, 0, E+B⟩ := by
  intro B; induction B with
  | zero => intro A E; exists 0
  | succ B ih =>
    intro A E
    apply stepStar_trans (step_stepStar (sR3' A (B+1) E))
    apply stepStar_trans (step_stepStar (sR2a A B (E+1)))
    apply stepStar_trans (ih (A+1) (E+1))
    rw [show (A+1)+1+B = A+1+(B+1) from by ring, show (E+1)+B = E+(B+1) from by ring]; finish

/-! ## Canonical macro-steps (one per residue class `a mod 3 ∈ {1,2}`) -/

/-- `a ≡ 1 (mod 3)` macro: `(3m+1,0,0,0,e) ⊢⁺ (6m+2,0,0,0,e+8m)`. -/
theorem macro1 (m e : ℕ) :
    (⟨3*m+1, 0, 0, 0, e⟩ : Q) [fm]⊢⁺ ⟨6*m+2, 0, 0, 0, e+8*m⟩ := by
  have hA : (⟨3*m+1, 0, 0, 0, e⟩ : Q) [fm]⊢* ⟨0, 0, 3*m+1, 0, e+(3*m+1)⟩ := by
    have h := phaseA (3*m+1) 0 e
    rwa [show (0:ℕ)+(3*m+1) = 3*m+1 from by ring] at h
  have hB : (⟨0, 0, 3*m+1, 0, e+(3*m+1)⟩ : Q) [fm]⊢* ⟨0, 0, 0, 3*m+1, e+(3*m+1)⟩ := by
    have h := phaseB (3*m+1) 0 (e+(3*m+1))
    rwa [show (0:ℕ)+(3*m+1) = 3*m+1 from by ring] at h
  have hC : (⟨0, 0, 0, 3*m+1, e+(3*m+1)⟩ : Q) [fm]⊢* ⟨0, 6*m, 0, 1, e+2*m+1⟩ := by
    have h := sround m 0 1 (e+2*m+1)
    rwa [show (1:ℕ)+3*m = 3*m+1 from by ring, show (e+2*m+1)+m = e+(3*m+1) from by ring,
         show (0:ℕ)+6*m = 6*m from by ring] at h
  have hT : (⟨0, 6*m, 0, 1, e+2*m+1⟩ : Q) [fm]⊢⁺ ⟨2, 6*m, 0, 0, e+2*m⟩ :=
    step_stepPlus_stepPlus (sR5 (6*m) 0 (e+2*m)) (step_stepPlus (sR2z (6*m) 0 (e+2*m)))
  have hD : (⟨2, 6*m, 0, 0, e+2*m⟩ : Q) [fm]⊢* ⟨6*m+2, 0, 0, 0, e+8*m⟩ := by
    have h := phaseD (6*m) 1 (e+2*m)
    rwa [show (1:ℕ)+1 = 2 from by ring, show (1:ℕ)+1+6*m = 6*m+2 from by ring,
         show (e+2*m)+6*m = e+8*m from by ring] at h
  exact stepStar_stepPlus_stepPlus hA
    (stepStar_stepPlus_stepPlus hB
      (stepStar_stepPlus_stepPlus hC (stepPlus_stepStar_stepPlus hT hD)))

/-- `a ≡ 2 (mod 3)` macro: `(3m+2,0,0,0,e) ⊢⁺ (6m+4,0,0,0,e+8m+4)`. -/
theorem macro2 (m e : ℕ) :
    (⟨3*m+2, 0, 0, 0, e⟩ : Q) [fm]⊢⁺ ⟨6*m+4, 0, 0, 0, e+8*m+4⟩ := by
  have hA : (⟨3*m+2, 0, 0, 0, e⟩ : Q) [fm]⊢* ⟨0, 0, 3*m+2, 0, e+(3*m+2)⟩ := by
    have h := phaseA (3*m+2) 0 e
    rwa [show (0:ℕ)+(3*m+2) = 3*m+2 from by ring] at h
  have hB : (⟨0, 0, 3*m+2, 0, e+(3*m+2)⟩ : Q) [fm]⊢* ⟨0, 0, 0, 3*m+2, e+(3*m+2)⟩ := by
    have h := phaseB (3*m+2) 0 (e+(3*m+2))
    rwa [show (0:ℕ)+(3*m+2) = 3*m+2 from by ring] at h
  have hC : (⟨0, 0, 0, 3*m+2, e+(3*m+2)⟩ : Q) [fm]⊢* ⟨0, 6*m, 0, 2, e+2*m+2⟩ := by
    have h := sround m 0 2 (e+2*m+2)
    rwa [show (2:ℕ)+3*m = 3*m+2 from by ring, show (e+2*m+2)+m = e+(3*m+2) from by ring,
         show (0:ℕ)+6*m = 6*m from by ring] at h
  have hT : (⟨0, 6*m, 0, 2, e+2*m+2⟩ : Q) [fm]⊢⁺ ⟨1, 6*m+3, 0, 0, e+2*m+1⟩ :=
    step_stepPlus_stepPlus (sR5 (6*m) 1 (e+2*m+1))
      (step_stepPlus_stepPlus (sR2z (6*m) 1 (e+2*m+1))
        (step_stepPlus (sR1 1 (6*m) 0 (e+2*m+1))))
  have hD : (⟨1, 6*m+3, 0, 0, e+2*m+1⟩ : Q) [fm]⊢* ⟨6*m+4, 0, 0, 0, e+8*m+4⟩ := by
    have h := phaseD (6*m+3) 0 (e+2*m+1)
    rwa [show (0:ℕ)+1 = 1 from by ring, show (0:ℕ)+1+(6*m+3) = 6*m+4 from by ring,
         show (e+2*m+1)+(6*m+3) = e+8*m+4 from by ring] at h
  exact stepStar_stepPlus_stepPlus hA
    (stepStar_stepPlus_stepPlus hB
      (stepStar_stepPlus_stepPlus hC (stepPlus_stepStar_stepPlus hT hD)))

/-! ## Non-halting -/

theorem nonhalt : ¬halts fm c₀ := by
  apply progress_nonhalt
    (fun q => (∃ m e, q = (⟨3*m+1, 0, 0, 0, e⟩ : Q)) ∨ (∃ m e, q = (⟨3*m+2, 0, 0, 0, e⟩ : Q)))
  · rintro q (⟨m, e, rfl⟩ | ⟨m, e, rfl⟩)
    · refine ⟨⟨6*m+2, 0, 0, 0, e+8*m⟩, Or.inr ⟨2*m, e+8*m, ?_⟩, macro1 m e⟩
      rw [show 3*(2*m)+2 = 6*m+2 from by ring]
    · refine ⟨⟨6*m+4, 0, 0, 0, e+8*m+4⟩, Or.inl ⟨2*m+1, e+8*m+4, ?_⟩, macro2 m e⟩
      rw [show 3*(2*m+1)+1 = 6*m+4 from by ring]
  · exact Or.inl ⟨0, 0, rfl⟩

end Sz23_694_unofficial_327
