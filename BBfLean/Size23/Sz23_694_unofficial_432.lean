import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #432: [5/6, 9/35, 8/55, 7/2, 605/7]

Vector representation:
```
-1 -1  1  0  0
 0  2 -1 -1  0
 3  0 -1  0 -1
-1  0  0  1  0
 0  0  1 -1  2
```

This Fractran program doesn't halt.

## Orbit structure

The reachable orbit runs through the canonical family of states `(0, 0, 0, d, e)`
with `d` odd. Writing `d = 2m+1`, one macro-step is the clean exponential map
`(m, e) ↦ (2m+1, e+1)`, i.e. `d ↦ 2d+1` while the counter `e` increments by one, so
`d` runs `1, 3, 7, 15, 31, …` forever and the machine never halts. Each macro
decomposes into: an `(R5, R2)` pair-chain draining the odd `d` into `b` while
doubling growth is stored in `e` (`(0,0,0,2m+1,e) ⊢* (0,2m,1,0,e+2m+2)`); a single
`R3` bridge to `(3,2m,0,0,e+2m+1)`; an interleaved `R1`/`R3` drain of `b` and `c`
into `a` (`(3,2m,0,0,e+2m+1) ⊢* (4m+3,0,0,0,e+1)`), which is affine because the two
quantities `a+c+2e` and `b+c-e` are conserved throughout, so it is proven by a
single strong induction on the measure `4(b+c)+a`; and a final `R4` chain refilling
`d` (`(4m+3,0,0,0,e+1) ⊢* (0,0,0,4m+3,e+1)`). The bootstrap `(1,0,0,0,0) ⊢ (0,0,0,1,0)`
enters the family at `d = 1`, `e = 0`.

Author: Claude
Tokens used: 113546
-/

namespace Sz23_694_unofficial_432

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b, c+1, d, e+1⟩ => some ⟨a+3, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+1, d, e+2⟩
  | _ => none

/-- Transport a `⊢*` fact along componentwise equalities of the endpoints. -/
theorem starCongr {a b c d e a' b' c' d' e' A B C D E A' B' C' D' E' : ℕ}
    (h : (a, b, c, d, e) [fm]⊢* (a', b', c', d', e'))
    (h1 : A = a) (h2 : B = b) (h3 : C = c) (h4 : D = d) (h5 : E = e)
    (h6 : A' = a') (h7 : B' = b') (h8 : C' = c') (h9 : D' = d') (h10 : E' = e') :
    (A, B, C, D, E) [fm]⊢* (A', B', C', D', E') := by
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; exact h

/-- Convenience: all ten endpoint equalities discharged by `omega`. -/
macro "star " h:term : tactic =>
  `(tactic| exact starCongr $h (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega))

/-- Zero-step reflexivity. -/
theorem srefl (a b c d e : ℕ) : (a, b, c, d, e) [fm]⊢* (a, b, c, d, e) := ⟨0, rfl⟩

/-- Single-step rule lemmas. -/
theorem stepR1 (a b c d e : ℕ) : (a+1, b+1, c, d, e) [fm]⊢ (a, b, c+1, d, e) := by rfl
theorem stepR2 (b d e : ℕ) : (0, b, 1, d+1, e) [fm]⊢ (0, b+2, 0, d, e) := by rfl
theorem stepR3a (b c e : ℕ) : (0, b, c+1, 0, e+1) [fm]⊢ (3, b, c, 0, e) := by rfl
theorem stepR3b (a c e : ℕ) : (a+1, 0, c+1, 0, e+1) [fm]⊢ (a+4, 0, c, 0, e) := by rfl
theorem stepR4 (a d e : ℕ) : (a+1, 0, 0, d, e) [fm]⊢ (a, 0, 0, d+1, e) := by rfl
theorem stepR5 (b d e : ℕ) : (0, b, 0, d+1, e) [fm]⊢ (0, b, 1, d, e+2) := by rfl

/-- Phase A: `(R5, R2)` pair-chain draining the odd register into `b`. -/
theorem phaseA : ∀ k b e, (0, b, 0, 2*k+1, e) [fm]⊢* (0, b+2*k, 1, 0, e+2*k+2) := by
  intro k
  induction' k with k ih <;> intro b e
  · star (step_stepStar (stepR5 b 0 e))
  · refine stepStar_trans (?_ : (0, b, 0, 2*(k+1)+1, e) [fm]⊢* (0, b+2, 0, 2*k+1, e+2)) ?_
    · refine stepStar_trans
        (?_ : (0, b, 0, 2*(k+1)+1, e) [fm]⊢* (0, b, 1, 2*k+2, e+2)) ?_
      · star (step_stepStar (stepR5 b (2*k+2) e))
      · star (step_stepStar (stepR2 b (2*k+1) (e+2)))
    · star (ih (b+2) (e+2))

/-- Phase B: interleaved `R1`/`R3` drain of `b` and `c` into `a`.  Proven by strong
induction on the measure `4(b+c)+a`, using the two conserved quantities
`a+c+2e` and `b+c-e`. -/
theorem phaseB : ∀ M a b c F, 4*(b+c)+a = M → (1 ≤ a ∨ 1 ≤ c) →
    (a, b, c, 0, (b+c)+F) [fm]⊢* (a+2*b+3*c, 0, 0, 0, F) := by
  intro M
  induction' M using Nat.strongRecOn with M ih
  intro a b c F hM hJ
  rcases a with _ | a'
  · rcases c with _ | c'
    · exfalso; omega
    · refine stepStar_trans
        (?_ : (0, b, c'+1, 0, (b+(c'+1))+F) [fm]⊢* (3, b, c', 0, (b+c')+F)) ?_
      · star (step_stepStar (stepR3a b c' ((b+c')+F)))
      · star (ih (4*(b+c')+3) (by omega) 3 b c' F (by ring) (by omega))
  · rcases b with _ | b'
    · rcases c with _ | c'
      · star (srefl (a'+1) 0 0 0 F)
      · refine stepStar_trans
          (?_ : (a'+1, 0, c'+1, 0, (0+(c'+1))+F) [fm]⊢* (a'+4, 0, c', 0, (0+c')+F)) ?_
        · star (step_stepStar (stepR3b a' c' ((0+c')+F)))
        · star (ih (4*(0+c')+(a'+4)) (by omega) (a'+4) 0 c' F (by ring) (by omega))
    · refine stepStar_trans
        (?_ : (a'+1, b'+1, c, 0, ((b'+1)+c)+F) [fm]⊢* (a', b', c+1, 0, (b'+(c+1))+F)) ?_
      · star (step_stepStar (stepR1 a' b' c 0 (((b'+1)+c)+F)))
      · star (ih (4*(b'+(c+1))+a') (by omega) a' b' (c+1) F (by ring) (by omega))

/-- Phase C: `R4` chain refilling `d`. -/
theorem phaseC : ∀ a d e, (a, 0, 0, d, e) [fm]⊢* (0, 0, 0, a+d, e) := by
  intro a
  induction' a with a ih <;> intro d e
  · star (srefl 0 0 0 d e)
  · refine stepStar_trans (?_ : (a+1, 0, 0, d, e) [fm]⊢* (a, 0, 0, d+1, e)) ?_
    · star (step_stepStar (stepR4 a d e))
    · star (ih (d+1) e)

/-- The canonical macro-step `(0,0,0,2m+1,e) ⊢⁺ (0,0,0,2(2m+1)+1,e+1)`. -/
theorem macroStep (m e : ℕ) :
    (0, 0, 0, 2*m+1, e) [fm]⊢⁺ (0, 0, 0, 2*(2*m+1)+1, e+1) := by
  have hA : (0, 0, 0, 2*m+1, e) [fm]⊢* (0, 2*m, 1, 0, e+2*m+2) := by star (phaseA m 0 e)
  have hR3 : (0, 2*m, 1, 0, e+2*m+2) [fm]⊢⁺ (3, 2*m, 0, 0, e+2*m+1) :=
    step_stepPlus (stepR3a (2*m) 0 (e+2*m+1))
  have hB : (3, 2*m, 0, 0, e+2*m+1) [fm]⊢* (4*m+3, 0, 0, 0, e+1) := by
    star (phaseB (4*(2*m+0)+3) 3 (2*m) 0 (e+1) (by ring) (by omega))
  have hC : (4*m+3, 0, 0, 0, e+1) [fm]⊢* (0, 0, 0, 2*(2*m+1)+1, e+1) := by
    star (phaseC (4*m+3) 0 (e+1))
  exact stepStar_stepPlus_stepPlus hA (stepPlus_stepStar_stepPlus hR3 (stepStar_trans hB hC))

theorem nonhalt : ¬halts fm c₀ := by
  have boot : c₀ [fm]⊢* (0, 0, 0, 1, 0) := by
    unfold c₀; star (step_stepStar (stepR4 0 0 0))
  apply stepStar_not_halts_not_halts boot
  refine progress_nonhalt_simple (fun p : ℕ × ℕ => ((0, 0, 0, 2*p.1+1, p.2) : Q)) (0, 0) ?_
  rintro ⟨m, e⟩
  exact ⟨(2*m+1, e+1), macroStep m e⟩

end Sz23_694_unofficial_432
