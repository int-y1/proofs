import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #610: [9/10, 22/21, 4459/2, 5/11, 33/13]

Vector representation:
```
-1  2 -1  0  0  0
 1 -1  0 -1  1  0
-1  0  0  3  0  1
 0  0  1  0 -1  0
 0  1  0  0  1 -1
```

This Fractran program doesn't halt.

## Orbit structure

The registers correspond to primes `a=2, b=3, c=5, d=7, e=11, f=13`. From `c₀` the
orbit settles into the canonical family `(0,0,0,C,D,F)` (only `d`, `e` and the counter
`f` nonzero). One macro-step maps `(C,D,F) ↦ (C+D+2, 2D+2, F+D)`: register `e` doubles
(`D ↦ 2D+2`), register `d` grows linearly, and the counter `f` grows by `D`. The
invariant `C ≥ D+1` is preserved (`C+D+2 ≥ (2D+2)+1 ⇐ C ≥ D+1`), and `F ≥ 1` is
preserved (`F+D ≥ 1`), so the family is closed and the orbit grows without bound.

Each macro round first drains `e` into `c` (rule `R4`), then opens with one `R5`
(consuming a unit of the counter `f` into `b`, also bumping `e`) followed by `R2`, then
runs a single interleaved drain in which `R1` (`a-1, b+2, c-1`) and `R2` (`a+1, b-1,
d-1, e+1`) alternate, consuming both `c` and `d`; whichever runs out first, the
remainder is flushed by `R3` (`a-1, d+3, f+1`), which also refills the counter. This
whole drain is captured by one strong-induction lemma `GDRAIN`: from any `(a,b,c,d,e,f)`
with `a+d ≥ c+1` (and no spurious `R4`/`R5` trigger) the machine reaches
`(0,0,0, 3a+2b+c+d, b+2c+e, f+a+b+c)` — the counter grows by the number of `R3`
firings, which equals `a+b+c`. Applied to the post-opener state `(1,0,D,C-1,2,F-1)`
this yields exactly `(0,0,0, C+D+2, 2D+2, F+D)`. The precondition `a+d ≥ c+1` reduces
to `C ≥ D+1`, which the invariant guarantees.

Author: Claude
Tokens used: 87874
-/

namespace Sz23_694_unofficial_610

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b, c+1, d, e, f⟩ => some ⟨a, b+2, c, d, e, f⟩
  | ⟨a, b+1, c, d+1, e, f⟩ => some ⟨a+1, b, c, d, e+1, f⟩
  | ⟨a+1, b, c, d, e, f⟩ => some ⟨a, b, c, d+3, e, f+1⟩
  | ⟨a, b, c, d, e+1, f⟩ => some ⟨a, b, c+1, d, e, f⟩
  | ⟨a, b, c, d, e, f+1⟩ => some ⟨a, b+1, c, d, e+1, f⟩
  | _ => none

/-- Phase A: drain register `e` into register `c` (rule `R4`). -/
theorem phaseA : ∀ e c d f, (⟨0,0,c,d,e,f⟩:Q) [fm]⊢* ⟨0,0,c+e,d,0,f⟩ := by
  intro e; induction e with
  | zero => intro c d f; rw [show c+0 = c from by ring]; finish
  | succ e ih =>
    intro c d f
    step fm
    rw [show c+(e+1) = (c+1)+e from by ring]
    exact ih (c+1) d f

/-- Opener: `R5` (drain one unit of `f` into `b`, bumping `e`) then `R2` seed the
interleaved drain. -/
theorem opener : ∀ D cc ff, (⟨0,0,D,cc+1,0,ff+1⟩:Q) [fm]⊢* ⟨1,0,D,cc,2,ff⟩ := by
  intro D cc ff
  step fm
  step fm
  finish

/-- The interleaved drain. From any state with `a+d ≥ c+1` (and, while `c ≥ 1`,
`a+b ≥ 1` so no spurious lower-priority rule fires) the machine reaches its canonical
end `(0,0,0, 3a+2b+c+d, b+2c+e, f+a+b+c)`. The counter `f` grows by the number of `R3`
firings, which equals `a+b+c`. Proved by induction on the bound `N` on the strictly
decreasing measure `4a+4b+5c+d`. -/
theorem GDRAIN : ∀ N a b c d e f, 4*a+4*b+5*c+d ≤ N → a+d ≥ c+1 → (c = 0 ∨ 1 ≤ a+b) →
    (⟨a,b,c,d,e,f⟩:Q) [fm]⊢* ⟨0,0,0, 3*a+2*b+c+d, b+2*c+e, f+a+b+c⟩ := by
  intro N; induction N with
  | zero => intro a b c d e f hN hpre hh; exfalso; omega
  | succ N ih =>
    intro a b c d e f hN hpre hh
    rcases a with _ | a
    · rcases b with _ | b
      · rcases hh with hc | hb
        · subst hc
          rw [show 3*0+2*0+0+d = d from by ring, show 0+2*0+e = e from by ring,
              show f+0+0+0 = f from by ring]
          finish
        · exfalso; omega
      · rcases d with _ | d
        · exfalso; omega
        · step fm
          apply stepStar_trans (ih 1 b c d (e+1) f (by omega) (by omega) (by omega))
          rw [show 3*1+2*b+c+d = 3*0+2*(b+1)+c+(d+1) from by ring,
              show b+2*c+(e+1) = (b+1)+2*c+e from by ring,
              show f+1+b+c = f+0+(b+1)+c from by ring]
          finish
    · rcases c with _ | c
      · rcases b with _ | b
        · step fm
          apply stepStar_trans (ih a 0 0 (d+3) e (f+1) (by omega) (by omega) (by omega))
          rw [show 3*a+2*0+0+(d+3) = 3*(a+1)+2*0+0+d from by ring,
              show f+1+a+0+0 = f+(a+1)+0+0 from by ring]
          finish
        · rcases d with _ | d
          · step fm
            apply stepStar_trans (ih a (b+1) 0 3 e (f+1) (by omega) (by omega) (by omega))
            rw [show 3*a+2*(b+1)+0+3 = 3*(a+1)+2*(b+1)+0+0 from by ring,
                show f+1+a+(b+1)+0 = f+(a+1)+(b+1)+0 from by ring]
            finish
          · step fm
            apply stepStar_trans (ih (a+2) b 0 d (e+1) f (by omega) (by omega) (by omega))
            rw [show 3*(a+2)+2*b+0+d = 3*(a+1)+2*(b+1)+0+(d+1) from by ring,
                show b+2*0+(e+1) = (b+1)+2*0+e from by ring,
                show f+(a+2)+b+0 = f+(a+1)+(b+1)+0 from by ring]
            finish
      · step fm
        apply stepStar_trans (ih a (b+2) c d e f (by omega) (by omega) (by omega))
        rw [show 3*a+2*(b+2)+c+d = 3*(a+1)+2*b+(c+1)+d from by ring,
            show (b+2)+2*c+e = b+2*(c+1)+e from by ring,
            show f+a+(b+2)+c = f+(a+1)+b+(c+1) from by ring]
        finish

/-- Canonical → canonical macro on the invariant region `C ≥ D+1`, `F ≥ 1`. -/
theorem macroStep : ∀ C D F, D+1 ≤ C → 1 ≤ F →
    (⟨0,0,0,C,D,F⟩:Q) [fm]⊢⁺ ⟨0,0,0,C+D+2,2*D+2,F+D⟩ := by
  intro C D F hCD hF
  obtain ⟨cc, rfl⟩ : ∃ cc, C = cc+1 := ⟨C-1, by omega⟩
  obtain ⟨ff, rfl⟩ : ∃ ff, F = ff+1 := ⟨F-1, by omega⟩
  have hA : (⟨0,0,0,cc+1,D,ff+1⟩:Q) [fm]⊢* ⟨0,0,D,cc+1,0,ff+1⟩ := by
    have h := phaseA D 0 (cc+1) (ff+1)
    rwa [show (0:ℕ)+D = D from by ring] at h
  have hO : (⟨0,0,D,cc+1,0,ff+1⟩:Q) [fm]⊢* ⟨1,0,D,cc,2,ff⟩ := opener D cc ff
  have hG : (⟨1,0,D,cc,2,ff⟩:Q) [fm]⊢* ⟨0,0,0,cc+D+3,2*D+2,ff+D+1⟩ := by
    have h := GDRAIN (4*1+4*0+5*D+cc) 1 0 D cc 2 ff (by omega) (by omega) (by omega)
    rw [show 3*1+2*0+D+cc = cc+D+3 from by ring, show 0+2*D+2 = 2*D+2 from by ring,
        show ff+1+0+D = ff+D+1 from by ring] at h
    exact h
  have hstar : (⟨0,0,0,cc+1,D,ff+1⟩:Q) [fm]⊢* ⟨0,0,0,cc+D+3,2*D+2,ff+D+1⟩ :=
    stepStar_trans hA (stepStar_trans hO hG)
  rw [show (cc+1)+D+2 = cc+D+3 from by ring, show (ff+1)+D = ff+D+1 from by ring]
  exact stepStar_stepPlus hstar (by intro h; simp only [Prod.mk.injEq] at h; omega)

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨0,0,0,3,0,1⟩:Q)) (by execute fm 1)
  apply progress_nonhalt (fm := fm)
    (P := fun q ↦ ∃ C D F, q = (⟨0,0,0,C,D,F⟩:Q) ∧ D+1 ≤ C ∧ 1 ≤ F)
  · intro q hq
    obtain ⟨C, D, F, rfl, hCD, hF⟩ := hq
    exact ⟨⟨0,0,0,C+D+2,2*D+2,F+D⟩, ⟨C+D+2, 2*D+2, F+D, rfl, by omega, by omega⟩,
      macroStep C D F hCD hF⟩
  · exact ⟨3, 0, 1, rfl, by omega, by omega⟩

end Sz23_694_unofficial_610
