import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #244: [27/10, 77/2, 4/21, 5/7, 21/55]

Vector representation:
```
-1  3 -1  0  0
-1  0  0  1  1
 2 -1  0 -1  0
 0  0  1 -1  0
 0  1 -1  1 -1
```

This Fractran program doesn't halt.

## Orbit structure

This machine is matrix-similar to #240 (same five rules, but the priority of the
`a→d` rule and the `b,d→a` rule is swapped).  The swap moves the "size" register
from `a` to `d`: the reachable orbit runs through the canonical family
`(0, 0, 0, d, e)` and *doubles* `d` on every macro-step, `d = 1, 2, 4, 8, 16, …`,
while the counter `e` grows.  Each macro decomposes into three phases: an `R4` run
pushing all of `d` into `c`, a `R5,R3,R1,R1` super-round draining `c` in blocks of
three (growing `b`, spending `e`), and a final `R3,R2,R2` run that drains `b` back
into `d` (raising `e`).  The behaviour of the short tail of the `c`-drain depends
only on `d mod 3`, giving two macros:

* `d = 3m+1` : `(0,0,0,3m+1,e) ⊢⁺ (0,0,0,6m+2,e+11m+1)`
* `d = 3m+2` : `(0,0,0,3m+2,e) ⊢⁺ (0,0,0,6m+4,e+11m+6)`

A canonical state with `d ≡ 0 (mod 3)` would halt (the `c`-drain would strand the
machine at `(0,6k,0,0,·)`), but the orbit only ever visits `d = 2ᵏ`, and `2ᵏ mod 3`
alternates `1, 2, 1, 2, …`, never `0`.  Since `{1,2}` is closed under doubling, the
two macros above cover every reachable canonical state, so the machine runs forever.

Author: Claude Code (Opus 4.8)
Tokens used: 81941
-/

namespace Sz23_694_unofficial_244

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b, c+1, d, e⟩ => some ⟨a, b+3, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+1, e+1⟩
  | ⟨a, b+1, c, d+1, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c+1, d, e+1⟩ => some ⟨a, b+1, c, d+1, e⟩
  | _ => none

/-! ## Single-rule step lemmas (named by action; the guard is the enabling context) -/

/-- `R1` fires whenever `a ≥ 1` and `c ≥ 1`. -/
theorem sR1 (a b c d e : ℕ) : (⟨a+1, b, c+1, d, e⟩ : Q) [fm]⊢ ⟨a, b+3, c, d, e⟩ := by rfl

/-- `R2` (`a→d`) at `c = 0`. -/
theorem sR2 (a b d e : ℕ) : (⟨a+1, b, 0, d, e⟩ : Q) [fm]⊢ ⟨a, b, 0, d+1, e+1⟩ := by
  rcases b with _ | b <;> rcases d with _ | d <;> rfl

/-- `R3` (`b,d→a`) at `a = 0`. -/
theorem sR3 (b c d e : ℕ) : (⟨0, b+1, c, d+1, e⟩ : Q) [fm]⊢ ⟨2, b, c, d, e⟩ := by rfl

/-- `R4` (`d→c`) at `a = b = 0`. -/
theorem sR4 (c d e : ℕ) : (⟨0, 0, c, d+1, e⟩ : Q) [fm]⊢ ⟨0, 0, c+1, d, e⟩ := by rfl

/-- `R5` (`c,e→b,d`) at `a = d = 0`. -/
theorem sR5 (b c e : ℕ) : (⟨0, b, c+1, 0, e+1⟩ : Q) [fm]⊢ ⟨0, b+1, c, 1, e⟩ := by
  rcases b with _ | b <;> rfl

/-! ## Phase lemmas -/

/-- Phase A (`R4` run): move all of `d` into `c`. -/
theorem phaseA : ∀ d c e, (⟨0, 0, c, d, e⟩ : Q) [fm]⊢* ⟨0, 0, c+d, 0, e⟩ := by
  intro d; induction d with
  | zero => intro c e; exists 0
  | succ d ih =>
    intro c e
    apply stepStar_trans (step_stepStar (sR4 c d e))
    apply stepStar_trans (ih (c+1) e)
    rw [show (c+1)+d = c+(d+1) from by ring]; finish

/-- Phase B super-round (`R5, R3, R1, R1`): each round removes three from `c`,
adds six to `b`, and spends one unit of `e`. -/
theorem sround : ∀ k B C E, (⟨0, B, C+3*k, 0, E+k⟩ : Q) [fm]⊢* ⟨0, B+6*k, C, 0, E⟩ := by
  intro k; induction k with
  | zero => intro B C E; exists 0
  | succ k ih =>
    intro B C E
    rw [show C+3*(k+1) = (C+3*k)+3 from by ring, show E+(k+1) = (E+k)+1 from by ring]
    apply stepStar_trans (step_stepStar (sR5 B ((C+3*k)+2) (E+k)))
    apply stepStar_trans (step_stepStar (sR3 B ((C+3*k)+2) 0 (E+k)))
    apply stepStar_trans (step_stepStar (sR1 1 B ((C+3*k)+1) 0 (E+k)))
    apply stepStar_trans (step_stepStar (sR1 0 (B+3) (C+3*k) 0 (E+k)))
    apply stepStar_trans (ih (B+6) C E)
    rw [show (B+6)+6*k = B+6*(k+1) from by ring]; finish

/-- Phase C (`R3, R2, R2` run): drain all of `b` back into `d`, raising `e`. -/
theorem bdrain : ∀ B D E, (⟨0, B, 0, D+1, E⟩ : Q) [fm]⊢* ⟨0, 0, 0, D+1+B, E+2*B⟩ := by
  intro B; induction B with
  | zero => intro D E; rw [show D+1+0 = D+1 from by ring, show E+2*0 = E from by ring]; exists 0
  | succ B ih =>
    intro D E
    apply stepStar_trans (step_stepStar (sR3 B 0 D E))
    apply stepStar_trans (step_stepStar (sR2 1 B D E))
    apply stepStar_trans (step_stepStar (sR2 0 B (D+1) (E+1)))
    apply stepStar_trans (ih (D+1) (E+2))
    rw [show (D+1)+1+B = D+1+(B+1) from by ring, show (E+2)+2*B = E+2*(B+1) from by ring]; finish

/-! ## Canonical macro-steps (one per residue class `d mod 3 ∈ {1,2}`) -/

/-- `d ≡ 1 (mod 3)` macro: `(0,0,0,3m+1,m+1+g) ⊢⁺ (0,0,0,6m+2,12m+2+g)`. -/
theorem macro1 (m g : ℕ) :
    (⟨0, 0, 0, 3*m+1, m+1+g⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 6*m+2, 12*m+2+g⟩ := by
  have hA : (⟨0, 0, 0, 3*m+1, m+1+g⟩ : Q) [fm]⊢* ⟨0, 0, 3*m+1, 0, m+1+g⟩ := by
    have h := phaseA (3*m+1) 0 (m+1+g)
    rwa [show (0:ℕ)+(3*m+1) = 3*m+1 from by ring] at h
  have hB : (⟨0, 0, 3*m+1, 0, m+1+g⟩ : Q) [fm]⊢* ⟨0, 6*m, 1, 0, 1+g⟩ := by
    have h := sround m 0 1 (1+g)
    rwa [show (1:ℕ)+3*m = 3*m+1 from by ring, show (1+g)+m = m+1+g from by ring,
         show (0:ℕ)+6*m = 6*m from by ring] at h
  have hT : (⟨0, 6*m, 1, 0, 1+g⟩ : Q) [fm]⊢⁺ ⟨0, 6*m+1, 0, 1, g⟩ :=
    step_stepPlus (by
      have h := sR5 (6*m) 0 g
      rwa [show (0:ℕ)+1 = 1 from by ring, show g+1 = 1+g from by ring] at h)
  have hC : (⟨0, 6*m+1, 0, 1, g⟩ : Q) [fm]⊢* ⟨0, 0, 0, 6*m+2, 12*m+2+g⟩ := by
    have h := bdrain (6*m+1) 0 g
    rwa [show (0:ℕ)+1+(6*m+1) = 6*m+2 from by ring,
         show g+2*(6*m+1) = 12*m+2+g from by ring] at h
  exact stepStar_stepPlus_stepPlus hA
    (stepStar_stepPlus_stepPlus hB (stepPlus_stepStar_stepPlus hT hC))

/-- `d ≡ 2 (mod 3)` macro: `(0,0,0,3m+2,m+1+g) ⊢⁺ (0,0,0,6m+4,12m+7+g)`. -/
theorem macro2 (m g : ℕ) :
    (⟨0, 0, 0, 3*m+2, m+1+g⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 6*m+4, 12*m+7+g⟩ := by
  have hA : (⟨0, 0, 0, 3*m+2, m+1+g⟩ : Q) [fm]⊢* ⟨0, 0, 3*m+2, 0, m+1+g⟩ := by
    have h := phaseA (3*m+2) 0 (m+1+g)
    rwa [show (0:ℕ)+(3*m+2) = 3*m+2 from by ring] at h
  have hB : (⟨0, 0, 3*m+2, 0, m+1+g⟩ : Q) [fm]⊢* ⟨0, 6*m, 2, 0, 1+g⟩ := by
    have h := sround m 0 2 (1+g)
    rwa [show (2:ℕ)+3*m = 3*m+2 from by ring, show (1+g)+m = m+1+g from by ring,
         show (0:ℕ)+6*m = 6*m from by ring] at h
  have hT : (⟨0, 6*m, 2, 0, 1+g⟩ : Q) [fm]⊢⁺ ⟨0, 6*m+3, 0, 1, g+1⟩ := by
    have s5 : (⟨0, 6*m, 2, 0, 1+g⟩ : Q) [fm]⊢ ⟨0, 6*m+1, 1, 1, g⟩ := by
      have h := sR5 (6*m) 1 g
      rwa [show (1:ℕ)+1 = 2 from by ring, show g+1 = 1+g from by ring] at h
    have s3 : (⟨0, 6*m+1, 1, 1, g⟩ : Q) [fm]⊢ ⟨2, 6*m, 1, 0, g⟩ := sR3 (6*m) 1 0 g
    have s1 : (⟨2, 6*m, 1, 0, g⟩ : Q) [fm]⊢ ⟨1, 6*m+3, 0, 0, g⟩ := sR1 1 (6*m) 0 0 g
    have s2 : (⟨1, 6*m+3, 0, 0, g⟩ : Q) [fm]⊢ ⟨0, 6*m+3, 0, 1, g+1⟩ := sR2 0 (6*m+3) 0 g
    exact step_stepPlus_stepPlus s5 (step_stepPlus_stepPlus s3
      (step_stepPlus_stepPlus s1 (step_stepPlus s2)))
  have hC : (⟨0, 6*m+3, 0, 1, g+1⟩ : Q) [fm]⊢* ⟨0, 0, 0, 6*m+4, 12*m+7+g⟩ := by
    have h := bdrain (6*m+3) 0 (g+1)
    rwa [show (0:ℕ)+1+(6*m+3) = 6*m+4 from by ring,
         show (g+1)+2*(6*m+3) = 12*m+7+g from by ring] at h
  exact stepStar_stepPlus_stepPlus hA
    (stepStar_stepPlus_stepPlus hB (stepPlus_stepStar_stepPlus hT hC))

/-! ## Non-halting -/

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨0, 0, 0, 1, 1⟩) (by execute fm 1)
  apply progress_nonhalt
    (fun q => (∃ m g, q = (⟨0, 0, 0, 3*m+1, m+1+g⟩ : Q)) ∨
              (∃ m g, q = (⟨0, 0, 0, 3*m+2, m+1+g⟩ : Q)))
  · rintro q (⟨m, g, rfl⟩ | ⟨m, g, rfl⟩)
    · refine ⟨⟨0, 0, 0, 6*m+2, 12*m+2+g⟩, Or.inr ⟨2*m, 10*m+1+g, ?_⟩, macro1 m g⟩
      rw [show 3*(2*m)+2 = 6*m+2 from by ring, show (2*m)+1+(10*m+1+g) = 12*m+2+g from by ring]
    · refine ⟨⟨0, 0, 0, 6*m+4, 12*m+7+g⟩, Or.inl ⟨2*m+1, 10*m+5+g, ?_⟩, macro2 m g⟩
      rw [show 3*(2*m+1)+1 = 6*m+4 from by ring,
          show (2*m+1)+1+(10*m+5+g) = 12*m+7+g from by ring]
  · exact Or.inl ⟨0, 0, rfl⟩

end Sz23_694_unofficial_244
