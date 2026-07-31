import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #193: [154/15, 9/26, 875/2, 13/11, 3/7]

Vector representation:
```
 1 -1 -1  1  1  0
-1  2  0  0  0 -1
-1  0  3  1  0  0
 0  0  0  0 -1  1
 0  1  0 -1  0  0
```

This Fractran program doesn't halt.

## Orbit structure

The registers correspond to primes `a=2, b=3, c=5, d=7, e=11, f=13`. From `c₀` the
orbit settles (after one step) into the canonical family `(0,0,C,D,0,F)` (only `c`, `d`
and the counter `f` nonzero). One macro-step maps `(C,D,F) ↦ (C+F+2, D+3F+1, 2F+1)`:
the counter `f` doubles (`F ↦ 2F+1`), `c` grows by `F+2`, and `d` grows by `3F+1`. The
invariant `C ≥ F+1 ∧ D ≥ 1` is preserved (`C+F+2 ≥ (2F+1)+1 ⇐ C ≥ F` and `D+3F+1 ≥ 1`),
so the family is closed and the orbit grows without bound.

Each macro round opens with one `R5` (`d-1, b+1`) followed by `R1` (`a+1,b-1,c-1,d+1,e+1`),
seeding an interleaved drain in which `R2` (`a-1, b+2, f-1`) and `R1` alternate, consuming
both `c` and the counter `f`; whichever runs out first, the remainder is flushed by `R3`
(`a-1, c+3, d+1`). This whole drain is captured by one strong-induction lemma `GDRAIN`:
from any `(a,b,c,d,e,f)` with `a+c ≥ f+1` (and no spurious `R4`/`R5` trigger) the machine
reaches `(0,0, 3a+2b+c+f, d+a+2b+3f, e+b+2f, 0)` — the accumulators `c`, `d`, `e` grow by
the firing counts of `R3`, `R1`+`R3`, `R1` respectively. Applied to the post-opener state
`(1,0,C-1,D,1,F)` this yields `(0,0, C+F+2, D+3F+1, 2F+1, 0)`; a final `R4` chain
(`phaseE`) drains `e = 2F+1` into the counter `f`, giving the next canonical state. The
precondition `a+c ≥ f+1` reduces to `C ≥ F+1`, which the invariant guarantees.

Author: Claude Code (Opus 4.8)
Tokens used: 101839
-/

namespace Sz23_694_unofficial_193

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e, f⟩ => some ⟨a+1, b, c, d+1, e+1, f⟩
  | ⟨a+1, b, c, d, e, f+1⟩ => some ⟨a, b+2, c, d, e, f⟩
  | ⟨a+1, b, c, d, e, f⟩ => some ⟨a, b, c+3, d+1, e, f⟩
  | ⟨a, b, c, d, e+1, f⟩ => some ⟨a, b, c, d, e, f+1⟩
  | ⟨a, b, c, d+1, e, f⟩ => some ⟨a, b+1, c, d, e, f⟩
  | _ => none

/-- Phase E: drain register `e` into the counter `f` (rule `R4`). -/
theorem phaseE : ∀ e c d f, (⟨0,0,c,d,e,f⟩:Q) [fm]⊢* ⟨0,0,c,d,0,f+e⟩ := by
  intro e; induction e with
  | zero => intro c d f; finish
  | succ e ih =>
    intro c d f
    step fm
    rw [show f+(e+1) = (f+1)+e from by ring]
    exact ih c d (f+1)

/-- The interleaved drain. From any state with `a+c ≥ f+1` (and, while `f ≥ 1`,
`a+b ≥ 1` so no spurious lower-priority rule fires) the machine reaches its canonical
end `(0,0, 3a+2b+c+f, d+a+2b+3f, e+b+2f, 0)`. Proved by induction on the bound `N` on
the strictly decreasing measure `4a+4b+c+5f`. -/
theorem GDRAIN : ∀ N a b c d e f, 4*a+4*b+c+5*f ≤ N → a+c ≥ f+1 → (f = 0 ∨ 1 ≤ a+b) →
    (⟨a,b,c,d,e,f⟩:Q) [fm]⊢* ⟨0,0,3*a+2*b+c+f, d+a+2*b+3*f, e+b+2*f, 0⟩ := by
  intro N; induction N with
  | zero => intro a b c d e f hN hpre hh; exfalso; omega
  | succ N ih =>
    intro a b c d e f hN hpre hh
    rcases b with _ | b
    · rcases c with _ | c
      · rcases f with _ | f
        · rcases a with _ | a
          · exfalso; omega
          · step fm
            apply stepStar_trans (ih a 0 3 (d+1) e 0 (by omega) (by omega) (by omega))
            rw [show 3*a+2*0+3+0 = 3*(a+1)+2*0+0+0 from by ring,
                show (d+1)+a+2*0+3*0 = d+(a+1)+2*0+3*0 from by ring]
            finish
        · rcases a with _ | a
          · exfalso; omega
          · step fm
            apply stepStar_trans (ih a 2 0 d e f (by omega) (by omega) (by omega))
            rw [show 3*a+2*2+0+f = 3*(a+1)+2*0+0+(f+1) from by ring,
                show d+a+2*2+3*f = d+(a+1)+2*0+3*(f+1) from by ring,
                show e+2+2*f = e+0+2*(f+1) from by ring]
            finish
      · rcases f with _ | f
        · rcases a with _ | a
          · rw [show 3*0+2*0+(c+1)+0 = c+1 from by ring, show d+0+2*0+3*0 = d from by ring,
                show e+0+2*0 = e from by ring]
            finish
          · step fm
            apply stepStar_trans (ih a 0 (c+4) (d+1) e 0 (by omega) (by omega) (by omega))
            rw [show 3*a+2*0+(c+4)+0 = 3*(a+1)+2*0+(c+1)+0 from by ring,
                show (d+1)+a+2*0+3*0 = d+(a+1)+2*0+3*0 from by ring]
            finish
        · rcases a with _ | a
          · exfalso; omega
          · step fm
            apply stepStar_trans (ih a 2 (c+1) d e f (by omega) (by omega) (by omega))
            rw [show 3*a+2*2+(c+1)+f = 3*(a+1)+2*0+(c+1)+(f+1) from by ring,
                show d+a+2*2+3*f = d+(a+1)+2*0+3*(f+1) from by ring,
                show e+2+2*f = e+0+2*(f+1) from by ring]
            finish
    · rcases c with _ | c
      · rcases f with _ | f
        · rcases a with _ | a
          · exfalso; omega
          · step fm
            apply stepStar_trans (ih a (b+1) 3 (d+1) e 0 (by omega) (by omega) (by omega))
            rw [show 3*a+2*(b+1)+3+0 = 3*(a+1)+2*(b+1)+0+0 from by ring,
                show (d+1)+a+2*(b+1)+3*0 = d+(a+1)+2*(b+1)+3*0 from by ring]
            finish
        · rcases a with _ | a
          · exfalso; omega
          · step fm
            apply stepStar_trans (ih a (b+3) 0 d e f (by omega) (by omega) (by omega))
            rw [show 3*a+2*(b+3)+0+f = 3*(a+1)+2*(b+1)+0+(f+1) from by ring,
                show d+a+2*(b+3)+3*f = d+(a+1)+2*(b+1)+3*(f+1) from by ring,
                show e+(b+3)+2*f = e+(b+1)+2*(f+1) from by ring]
            finish
      · step fm
        apply stepStar_trans (ih (a+1) b c (d+1) (e+1) f (by omega) (by omega) (by omega))
        rw [show 3*(a+1)+2*b+c+f = 3*a+2*(b+1)+(c+1)+f from by ring,
            show (d+1)+(a+1)+2*b+3*f = d+a+2*(b+1)+3*f from by ring,
            show (e+1)+b+2*f = e+(b+1)+2*f from by ring]
        finish

/-- Canonical → canonical macro on the invariant region `C ≥ F+1`, `D ≥ 1`. -/
theorem macroStep : ∀ C D F, F+1 ≤ C → 1 ≤ D →
    (⟨0,0,C,D,0,F⟩:Q) [fm]⊢⁺ ⟨0,0,C+F+2,D+3*F+1,0,2*F+1⟩ := by
  intro C D F hCF hD
  obtain ⟨c, rfl⟩ : ∃ c, C = c+1 := ⟨C-1, by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, D = d+1 := ⟨D-1, by omega⟩
  have hO : (⟨0,0,c+1,d+1,0,F⟩:Q) [fm]⊢* ⟨1,0,c,d+1,1,F⟩ := by
    step fm
    step fm
    finish
  have hG : (⟨1,0,c,d+1,1,F⟩:Q) [fm]⊢* ⟨0,0,c+F+3,d+3*F+2,2*F+1,0⟩ := by
    have h := GDRAIN (4*1+4*0+c+5*F) 1 0 c (d+1) 1 F (by omega) (by omega) (by omega)
    rw [show 3*1+2*0+c+F = c+F+3 from by ring,
        show (d+1)+1+2*0+3*F = d+3*F+2 from by ring,
        show 1+0+2*F = 2*F+1 from by ring] at h
    exact h
  have hE : (⟨0,0,c+F+3,d+3*F+2,2*F+1,0⟩:Q) [fm]⊢* ⟨0,0,c+F+3,d+3*F+2,0,2*F+1⟩ := by
    have h := phaseE (2*F+1) (c+F+3) (d+3*F+2) 0
    rwa [show (0:ℕ)+(2*F+1) = 2*F+1 from by ring] at h
  have hstar : (⟨0,0,c+1,d+1,0,F⟩:Q) [fm]⊢* ⟨0,0,c+F+3,d+3*F+2,0,2*F+1⟩ :=
    stepStar_trans hO (stepStar_trans hG hE)
  rw [show (c+1)+F+2 = c+F+3 from by ring, show (d+1)+3*F+1 = d+3*F+2 from by ring]
  exact stepStar_stepPlus hstar (by intro h; simp only [Prod.mk.injEq] at h; omega)

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨0,0,3,1,0,0⟩:Q)) (by execute fm 1)
  apply progress_nonhalt (fm := fm)
    (P := fun q ↦ ∃ C D F, q = (⟨0,0,C,D,0,F⟩:Q) ∧ F+1 ≤ C ∧ 1 ≤ D)
  · intro q hq
    obtain ⟨C, D, F, rfl, hCF, hD⟩ := hq
    exact ⟨⟨0,0,C+F+2,D+3*F+1,0,2*F+1⟩, ⟨C+F+2, D+3*F+1, 2*F+1, rfl, by omega, by omega⟩,
      macroStep C D F hCF hD⟩
  · exact ⟨3, 1, 0, rfl, by omega, by omega⟩

end Sz23_694_unofficial_193
