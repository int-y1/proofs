import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #624: [9/10, 5/21, 343/55, 2/7, 605/2]

Vector representation:
```
-1  2 -1  0  0
 0 -1  1 -1  0
 0  0 -1  3 -1
 1  0  0 -1  0
-1  0  1  0  2
```

This Fractran program doesn't halt.

## Orbit structure

The reachable orbit runs through the canonical family of states `(0, 0, 0, d, e)`
with `d` odd. Writing `d = 2m+1`, one macro-step is the clean exponential map
`(m, e) ↦ (2m+1, e+1)`, i.e. `d ↦ 2d+1` while the counter `e` increments by one, so
`d` runs `3, 7, 15, 31, …` forever and the machine never halts. Each macro
decomposes into four phases: an `R4` chain draining `d` into `a`
(`(0,0,0,2m+1,e) ⊢* (2m+1,0,0,0,e)`); an interleaved `R5`/`R1` alternation that
consumes the odd `a` while accumulating `b` and doubling growth into `e`
(`(2m+1,0,0,0,e) ⊢* (0,2m,1,0,e+2m+2)`); a single `R3` bridge to `(0,2m,0,3,e+2m+1)`;
and a coupled `R2`/`R3` drain of `b` and `c` into `d` and `e`
(`(0,b,c,d,(b+c)+F) ⊢* (0,0,0,d+2b+3c,F)`), which is proven by strong induction on
the measure `2b+c` (both rules decrease it) with the invariant that `c=0 ∧ d=0`
never coincides with `b≥1`, so the drain never stalls. Composing them yields
`(0,0,0,2m+1,e) ⊢⁺ (0,0,0,2(2m+1)+1,e+1)`. The bootstrap `(1,0,0,0,0) ⊢ (0,0,1,0,2)
⊢ (0,0,0,3,1)` enters the family at `d = 3`, `e = 1`.

Note: this machine is the `a↔d` register relabel of #432, sharing the same canonical
family and macro map, but the relabel flips the R1/R2 rule priority so the internal
phase lemmas are re-derived here rather than ported verbatim.

Author: Claude
Tokens used: 82706
-/

namespace Sz23_694_unofficial_624

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b, c+1, d, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b+1, c, d+1, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c+1, d, e+1⟩ => some ⟨a, b, c, d+3, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a+1, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+1, d, e+2⟩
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

/-- Single-step rule lemmas (each valid because higher-priority rules cannot fire). -/
theorem stepR1 (a b c d e : ℕ) : (a+1, b, c+1, d, e) [fm]⊢ (a, b+2, c, d, e) := by rfl
theorem stepR2 (b c d e : ℕ) : (0, b+1, c, d+1, e) [fm]⊢ (0, b, c+1, d, e) := by rfl
theorem stepR3_d0 (b c e : ℕ) : (0, b, c+1, 0, e+1) [fm]⊢ (0, b, c, 3, e) := by
  rcases b with _ | b <;> rfl
theorem stepR3_b0 (c d e : ℕ) : (0, 0, c+1, d, e+1) [fm]⊢ (0, 0, c, d+3, e) := by rfl
theorem stepR4 (a d e : ℕ) : (a, 0, 0, d+1, e) [fm]⊢ (a+1, 0, 0, d, e) := by
  rcases a with _ | a <;> rfl
theorem stepR5 (a b e : ℕ) : (a+1, b, 0, 0, e) [fm]⊢ (a, b, 1, 0, e+2) := by rfl

/-- Phase 1: `R4` chain draining `d` into `a`. -/
theorem phase1 : ∀ d a e, (a, 0, 0, d, e) [fm]⊢* (a+d, 0, 0, 0, e) := by
  intro d
  induction' d with d ih <;> intro a e
  · star (srefl a 0 0 0 e)
  · refine stepStar_trans (?_ : (a, 0, 0, d+1, e) [fm]⊢* (a+1, 0, 0, d, e)) ?_
    · star (step_stepStar (stepR4 a d e))
    · star (ih (a+1) e)

/-- Phase 2: interleaved `R5`/`R1` alternation consuming the odd register. -/
theorem phase2 : ∀ k b e, (2*k+1, b, 0, 0, e) [fm]⊢* (0, b+2*k, 1, 0, e+2*k+2) := by
  intro k
  induction' k with k ih <;> intro b e
  · star (step_stepStar (stepR5 0 b e))
  · refine stepStar_trans (?_ : (2*(k+1)+1, b, 0, 0, e) [fm]⊢* (2*k+1, b+2, 0, 0, e+2)) ?_
    · refine stepStar_trans
        (?_ : (2*(k+1)+1, b, 0, 0, e) [fm]⊢* (2*k+2, b, 1, 0, e+2)) ?_
      · star (step_stepStar (stepR5 (2*k+2) b e))
      · star (step_stepStar (stepR1 (2*k+1) b 0 0 (e+2)))
    · star (ih (b+2) (e+2))

/-- Phase 4: coupled `R2`/`R3` drain of `b`, `c` into `d`, `e`.  Proven by strong
induction on the measure `2b+c`, which both rules strictly decrease; the invariant
`¬(1 ≤ b ∧ c = 0 ∧ d = 0)` (established because R2 always leaves `c ≥ 1` and R3
always leaves `d ≥ 3`) guarantees the drain never stalls. -/
theorem phaseD : ∀ M b c d F, 2*b+c = M → ¬(1 ≤ b ∧ c = 0 ∧ d = 0) →
    (0, b, c, d, (b+c)+F) [fm]⊢* (0, 0, 0, d+2*b+3*c, F) := by
  intro M
  induction' M using Nat.strongRecOn with M ih
  intro b c d F hM hstuck
  rcases b with _ | b'
  · rcases c with _ | c'
    · star (srefl 0 0 0 d F)
    · refine stepStar_trans
        (?_ : (0, 0, c'+1, d, (0+(c'+1))+F) [fm]⊢* (0, 0, c', d+3, (0+c')+F)) ?_
      · star (step_stepStar (stepR3_b0 c' d ((0+c')+F)))
      · star (ih c' (by omega) 0 c' (d+3) F (by ring) (by omega))
  · rcases d with _ | d'
    · rcases c with _ | c'
      · exact absurd ⟨by omega, rfl, rfl⟩ hstuck
      · refine stepStar_trans
          (?_ : (0, b'+1, c'+1, 0, ((b'+1)+(c'+1))+F) [fm]⊢*
                (0, b'+1, c', 3, ((b'+1)+c')+F)) ?_
        · star (step_stepStar (stepR3_d0 (b'+1) c' (((b'+1)+c')+F)))
        · star (ih (2*(b'+1)+c') (by omega) (b'+1) c' 3 F (by ring) (by omega))
    · refine stepStar_trans
        (?_ : (0, b'+1, c, d'+1, ((b'+1)+c)+F) [fm]⊢* (0, b', c+1, d', (b'+(c+1))+F)) ?_
      · star (step_stepStar (stepR2 b' c d' (((b'+1)+c)+F)))
      · star (ih (2*b'+(c+1)) (by omega) b' (c+1) d' F (by ring) (by omega))

/-- The canonical macro-step `(0,0,0,2m+1,e) ⊢⁺ (0,0,0,2(2m+1)+1,e+1)`. -/
theorem macroStep (m e : ℕ) :
    (0, 0, 0, 2*m+1, e) [fm]⊢⁺ (0, 0, 0, 2*(2*m+1)+1, e+1) := by
  have hA : (0, 0, 0, 2*m+1, e) [fm]⊢* (2*m+1, 0, 0, 0, e) := by star (phase1 (2*m+1) 0 e)
  have hB : (2*m+1, 0, 0, 0, e) [fm]⊢* (0, 2*m, 1, 0, e+2*m+2) := by star (phase2 m 0 e)
  have hBridge : (0, 2*m, 1, 0, e+2*m+2) [fm]⊢⁺ (0, 2*m, 0, 3, e+2*m+1) :=
    step_stepPlus (stepR3_d0 (2*m) 0 (e+2*m+1))
  have hD : (0, 2*m, 0, 3, e+2*m+1) [fm]⊢* (0, 0, 0, 2*(2*m+1)+1, e+1) := by
    star (phaseD (2*(2*m)+0) (2*m) 0 3 (e+1) (by ring) (by omega))
  exact stepStar_stepPlus_stepPlus hA
    (stepStar_stepPlus_stepPlus hB (stepPlus_stepStar_stepPlus hBridge hD))

theorem nonhalt : ¬halts fm c₀ := by
  have boot : c₀ [fm]⊢* (0, 0, 0, 2*1+1, 1) := by
    unfold c₀
    refine stepStar_trans (?_ : (1, 0, 0, 0, 0) [fm]⊢* (0, 0, 1, 0, 2)) ?_
    · star (step_stepStar (stepR5 0 0 0))
    · star (step_stepStar (stepR3_b0 0 0 1))
  apply stepStar_not_halts_not_halts boot
  refine progress_nonhalt_simple (fun p : ℕ × ℕ => ((0, 0, 0, 2*p.1+1, p.2) : Q)) (1, 1) ?_
  rintro ⟨m, e⟩
  exact ⟨(2*m+1, e+1), macroStep m e⟩

end Sz23_694_unofficial_624
