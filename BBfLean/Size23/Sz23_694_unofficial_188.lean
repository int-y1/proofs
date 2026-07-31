import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #188: [14/15, 9/242, 1375/2, 11/7, 3/5]

Vector representation:
```
 1 -1 -1  1  0
-1  2  0  0 -2
-1  0  3  0  1
 0  0  0 -1  1
 0  1 -1  0  0
```

This Fractran program doesn't halt.

## Orbit structure

The registers correspond to primes `a=2, b=3, c=5, d=7, e=11`. From `c₀` the orbit
settles into the canonical family `(0,0,C,0,E)` (only `c` and `e` nonzero). Writing
`E = 2F+1` (the fuel register `e` is always odd at a canonical state) and
`C = F+G+2`, one macro-step maps `(C,E) ↦ (C+E, 2E+1)`, i.e. `(F,G) ↦ (2F+1, F+G)`:
`e` doubles (`E ↦ 2E+1`) and `c` grows by `E`, so the orbit grows without bound.

Each macro round opens with `R5,R1` (`(0,0,C,0,E) ⊢ (1,0,C-2,1,E)`), then runs a single
interleaved drain in which `R2` (`a-1,b+2,e-2`), `R1` (`a+1,b-1,c-1,d+1`) and `R3`
(`a-1,c+3,e+1`) fire by priority, consuming `a`/`e` and rebuilding `c`; this whole drain
is captured by one strong-induction lemma `GDRAIN`, which from a fuelled state
(`a+c ≥ ⌊e/2⌋+1`, and a small recovery condition on `a+b`) reaches
`(0,0, 4a+3b+c+e-2, d+2a+3b+2e-4, 2)`, decreasing the measure `9a+9b+c+5e` at every step.
Applied to the post-opener state `(1,0,C-2,1,E)` it yields `(0,0, C+E, 2E-1, 2)`, whose
`d` register is then drained into `e` by `R4` to reach the next canonical `(0,0,C+E,0,2E+1)`.
The precondition reduces to `2C ≥ E+3`, preserved by the macro, so `progress_nonhalt_simple`
closes the goal.

Author: Claude Code (Opus 4.8)
Tokens used: 204515
-/

namespace Sz23_694_unofficial_188

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+1, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e+2⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+3, d, e+1⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b+1, c, d, e⟩
  | _ => none

/-- Opener: `R5` then `R1` seed the interleaved drain. -/
theorem opener (c e : ℕ) : (⟨0,0,c+2,0,e⟩:Q) [fm]⊢⁺ ⟨1,0,c,1,e⟩ := by
  step fm
  step fm
  finish

/-- Final descent: register `d` drains into `e` (rule `R4`). -/
theorem descent : ∀ D c e, (⟨0,0,c,D,e⟩:Q) [fm]⊢* ⟨0,0,c,0,e+D⟩ := by
  intro D; induction D with
  | zero => intro c e; finish
  | succ D ih =>
    intro c e
    step fm
    rw [show e+(D+1) = (e+1)+D from by ring]
    exact ih c (e+1)

/-- The interleaved drain. From any fuelled state (`a+c ≥ ⌊e/2⌋+1`, `1 ≤ a+b`, and
`e = 0 → 2 ≤ a+b`) the machine reaches `(0,0,c',d',2)` where `c'+2 = 4a+3b+c+e` and
`d'+4 = d+2a+3b+2e`. Proved by induction on a bound `N` on the strictly decreasing
measure `9a+9b+c+5e`. -/
theorem GDRAIN : ∀ N a b c d e c' d',
    9*a+9*b+c+5*e ≤ N →
    a + c ≥ e/2 + 1 →
    1 ≤ a + b →
    (e = 0 → 2 ≤ a + b) →
    c' + 2 = 4*a+3*b+c+e →
    d' + 4 = d+2*a+3*b+2*e →
    (⟨a,b,c,d,e⟩:Q) [fm]⊢* ⟨0,0,c',d',2⟩ := by
  intro N
  induction N with
  | zero => intro a b c d e c' d' hN hF1 h1 h3 hc hd; exfalso; omega
  | succ N ih =>
    intro a b c d e c' d' hN hF1 h1 h3 hc hd
    rcases b with _ | b
    · rcases c with _ | c
      · -- b=0, c=0
        rcases a with _ | a
        · exfalso; omega
        · rcases e with _ | e
          · -- e=0 : R3
            have hb := h3 rfl
            step fm
            apply stepStar_trans (ih a 0 3 d 1 c' d' (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega))
            finish
          · rcases e with _ | e
            · -- e=1 : R3, possibly terminal
              rcases a with _ | a
              · step fm
                rw [show c' = 3 from by omega, show d' = d from by omega]
                finish
              · step fm
                apply stepStar_trans (ih (a+1) 0 3 d 2 c' d' (by omega) (by omega) (by omega)
                  (by omega) (by omega) (by omega))
                finish
            · -- e=e+2 : R2
              step fm
              apply stepStar_trans (ih a 2 0 d e c' d' (by omega) (by omega) (by omega)
                (by omega) (by omega) (by omega))
              finish
      · -- b=0, c=c+1
        rcases a with _ | a
        · exfalso; omega
        · rcases e with _ | e
          · -- e=0 : R3
            have hb := h3 rfl
            step fm
            apply stepStar_trans (ih a 0 (c+4) d 1 c' d' (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega))
            finish
          · rcases e with _ | e
            · -- e=1 : R3, possibly terminal
              rcases a with _ | a
              · step fm
                rw [show c' = c+4 from by omega, show d' = d from by omega]
                finish
              · step fm
                apply stepStar_trans (ih (a+1) 0 (c+4) d 2 c' d' (by omega) (by omega) (by omega)
                  (by omega) (by omega) (by omega))
                finish
            · -- e=e+2 : R2
              step fm
              apply stepStar_trans (ih a 2 (c+1) d e c' d' (by omega) (by omega) (by omega)
                (by omega) (by omega) (by omega))
              finish
    · rcases c with _ | c
      · -- b=b+1, c=0
        rcases a with _ | a
        · exfalso; omega
        · rcases e with _ | e
          · -- e=0 : R3
            step fm
            apply stepStar_trans (ih a (b+1) 3 d 1 c' d' (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega))
            finish
          · rcases e with _ | e
            · -- e=1 : R3
              step fm
              apply stepStar_trans (ih a (b+1) 3 d 2 c' d' (by omega) (by omega) (by omega)
                (by omega) (by omega) (by omega))
              finish
            · -- e=e+2 : R2
              step fm
              apply stepStar_trans (ih a (b+3) 0 d e c' d' (by omega) (by omega) (by omega)
                (by omega) (by omega) (by omega))
              finish
      · -- b=b+1, c=c+1 : R1
        step fm
        apply stepStar_trans (ih (a+1) b c (d+1) e c' d' (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega))
        finish

/-- Canonical → canonical macro `(F,G) ↦ (2F+1, F+G)`. -/
theorem macroStep (F G : ℕ) :
    (⟨0,0,F+G+2,0,2*F+1⟩:Q) [fm]⊢⁺ ⟨0,0,3*F+G+3,0,4*F+3⟩ := by
  have hop : (⟨0,0,F+G+2,0,2*F+1⟩:Q) [fm]⊢⁺ ⟨1,0,F+G,1,2*F+1⟩ := opener (F+G) (2*F+1)
  have hdr : (⟨1,0,F+G,1,2*F+1⟩:Q) [fm]⊢* ⟨0,0,3*F+G+3,4*F+1,2⟩ :=
    GDRAIN (9*1+9*0+(F+G)+5*(2*F+1)) 1 0 (F+G) 1 (2*F+1) (3*F+G+3) (4*F+1)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hde : (⟨0,0,3*F+G+3,4*F+1,2⟩:Q) [fm]⊢* ⟨0,0,3*F+G+3,0,4*F+3⟩ := by
    have h := descent (4*F+1) (3*F+G+3) 2
    rwa [show 2+(4*F+1) = 4*F+3 from by ring] at h
  exact stepPlus_stepStar_stepPlus hop (stepStar_trans hdr hde)

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨0,0,3,0,1⟩:Q)) (by execute fm 1)
  apply progress_nonhalt_simple (fm := fm) (A := ℕ × ℕ)
    (fun p => (⟨0, 0, p.1 + p.2 + 2, 0, 2 * p.1 + 1⟩ : Q)) (0, 1)
  intro i
  obtain ⟨F, G⟩ := i
  refine ⟨(2 * F + 1, F + G), ?_⟩
  show (⟨0,0,F+G+2,0,2*F+1⟩:Q) [fm]⊢⁺ ⟨0,0,(2*F+1)+(F+G)+2,0,2*(2*F+1)+1⟩
  rw [show (2*F+1)+(F+G)+2 = 3*F+G+3 from by ring, show 2*(2*F+1)+1 = 4*F+3 from by ring]
  exact macroStep F G

end Sz23_694_unofficial_188
