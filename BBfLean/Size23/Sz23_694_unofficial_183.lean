import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #183: [14/15, 9/22, 21125/2, 11/7, 3/13]

Vector representation:
```
 1 -1 -1  1  0  0
-1  2  0  0 -1  0
-1  0  3  0  0  2
 0  0  0 -1  1  0
 0  1  0  0  0 -1
```

This Fractran program doesn't halt.

## Orbit structure

This machine is matrix-similar to the already-proven holdout #180; the only difference
is the third rule (`21125/2 = 5^3·13^2/2` rather than `1625/2 = 5^3·13/2`), so rule `R3`
adds `2` to the counter `f` per firing instead of `1`. The registers correspond to primes
`a=2, b=3, c=5, d=7, e=11, f=13`. From `c₀` the orbit settles into the canonical family
`(0,0,C,D,0,F)` (only `c`, `d` and the counter `f` nonzero). One macro-step maps
`(C,D,F) ↦ (C+D+2, 2D+1, F+2D+1)`: register `d` doubles (`D ↦ 2D+1`), `c` grows linearly,
and the counter `f` grows by `2D+1`. The invariant `C ≥ D+1` is preserved
(`C+D+2 ≥ (2D+1)+1 ⇐ C ≥ D`), and `F ≥ 1` is preserved (`F+2D+1 ≥ 1`), so the family is
closed and the orbit grows without bound.

Each macro round first drains `d` into `e` (rule `R4`), then opens with one `R5`
(consuming a unit of the counter `f` into `b`) followed by `R1`, then runs a single
interleaved drain in which `R2` (`a-1, b+2, e-1`) and `R1` (`a+1, b-1, c-1, d+1`)
alternate, consuming both `c` and `e`; whichever runs out first, the remainder is
flushed by `R3` (`a-1, c+3, f+2`), which also refills the counter by `2` per firing. This
whole drain is captured by one strong-induction lemma `GDRAIN`: from any `(a,b,c,d,e,f)`
with `a+c ≥ e+1` (and no spurious `R4`/`R5` trigger) the machine reaches
`(0,0, 3a+2b+c+e, d+b+2e, 0, f+2a+2b+2e)` — the counter grows by twice the number of `R3`
firings, which equals `2(a+b+e)`. Applied to the post-opener state `(1,0,C-1,1,D,F-1)`
this yields exactly `(0,0, C+D+2, 2D+1, 0, F+2D+1)`. The precondition `a+c ≥ e+1` reduces
to `C ≥ D+1`, which the invariant guarantees.

Author: Claude Code (Opus 4.8)
Tokens used: 55971
-/

namespace Sz23_694_unofficial_183

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e, f⟩ => some ⟨a+1, b, c, d+1, e, f⟩
  | ⟨a+1, b, c, d, e+1, f⟩ => some ⟨a, b+2, c, d, e, f⟩
  | ⟨a+1, b, c, d, e, f⟩ => some ⟨a, b, c+3, d, e, f+2⟩
  | ⟨a, b, c, d+1, e, f⟩ => some ⟨a, b, c, d, e+1, f⟩
  | ⟨a, b, c, d, e, f+1⟩ => some ⟨a, b+1, c, d, e, f⟩
  | _ => none

/-- Phase A: drain register `d` into register `e` (rule `R4`). -/
theorem phaseA : ∀ d c e f, (⟨0,0,c,d,e,f⟩:Q) [fm]⊢* ⟨0,0,c,0,e+d,f⟩ := by
  intro d; induction d with
  | zero => intro c e f; finish
  | succ d ih =>
    intro c e f
    step fm
    rw [show e+(d+1) = (e+1)+d from by ring]
    exact ih c (e+1) f

/-- Opener: `R5` (drain one unit of `f` into `b`) then `R1` seed the interleaved drain. -/
theorem opener : ∀ c D f, (⟨0,0,c+1,0,D,f+1⟩:Q) [fm]⊢* ⟨1,0,c,1,D,f⟩ := by
  intro c D f
  step fm
  step fm
  finish

/-- The interleaved drain. From any state with `a+c ≥ e+1` (and, while `e ≥ 1`,
`a+b ≥ 1` so no spurious lower-priority rule fires) the machine reaches its canonical
end `(0,0, 3a+2b+c+e, d+b+2e, 0, f+2a+2b+2e)`. The counter `f` grows by twice the number
of `R3` firings, which equals `2(a+b+e)`. Proved by induction on the bound `N` on the
strictly decreasing measure `4a+4b+c+5e`. -/
theorem GDRAIN : ∀ N a b c d e f, 4*a+4*b+c+5*e ≤ N → a+c ≥ e+1 → (e = 0 ∨ 1 ≤ a+b) →
    (⟨a,b,c,d,e,f⟩:Q) [fm]⊢* ⟨0,0,3*a+2*b+c+e, d+b+2*e, 0, f+2*a+2*b+2*e⟩ := by
  intro N; induction N with
  | zero => intro a b c d e f hN hpre hh; exfalso; omega
  | succ N ih =>
    intro a b c d e f hN hpre hh
    rcases b with _ | b
    · rcases c with _ | c
      · rcases e with _ | e
        · rcases a with _ | a
          · exfalso; omega
          · step fm
            apply stepStar_trans (ih a 0 3 d 0 (f+2) (by omega) (by omega) (by omega))
            rw [show 3*a+2*0+3+0 = 3*(a+1)+2*0+0+0 from by ring,
                show f+2+2*a+2*0+2*0 = f+2*(a+1)+2*0+2*0 from by ring]
            finish
        · rcases a with _ | a
          · exfalso; omega
          · step fm
            apply stepStar_trans (ih a 2 0 d e f (by omega) (by omega) (by omega))
            rw [show 3*a+2*2+0+e = 3*(a+1)+2*0+0+(e+1) from by ring,
                show d+2+2*e = d+0+2*(e+1) from by ring,
                show f+2*a+2*2+2*e = f+2*(a+1)+2*0+2*(e+1) from by ring]
            finish
      · rcases e with _ | e
        · rcases a with _ | a
          · rw [show 3*0+2*0+(c+1)+0 = c+1 from by ring, show d+0+2*0 = d from by ring,
                show f+2*0+2*0+2*0 = f from by ring]
            finish
          · step fm
            apply stepStar_trans (ih a 0 (c+4) d 0 (f+2) (by omega) (by omega) (by omega))
            rw [show 3*a+2*0+(c+4)+0 = 3*(a+1)+2*0+(c+1)+0 from by ring,
                show f+2+2*a+2*0+2*0 = f+2*(a+1)+2*0+2*0 from by ring]
            finish
        · rcases a with _ | a
          · exfalso; omega
          · step fm
            apply stepStar_trans (ih a 2 (c+1) d e f (by omega) (by omega) (by omega))
            rw [show 3*a+2*2+(c+1)+e = 3*(a+1)+2*0+(c+1)+(e+1) from by ring,
                show d+2+2*e = d+0+2*(e+1) from by ring,
                show f+2*a+2*2+2*e = f+2*(a+1)+2*0+2*(e+1) from by ring]
            finish
    · rcases c with _ | c
      · rcases e with _ | e
        · rcases a with _ | a
          · exfalso; omega
          · step fm
            apply stepStar_trans (ih a (b+1) 3 d 0 (f+2) (by omega) (by omega) (by omega))
            rw [show 3*a+2*(b+1)+3+0 = 3*(a+1)+2*(b+1)+0+0 from by ring,
                show f+2+2*a+2*(b+1)+2*0 = f+2*(a+1)+2*(b+1)+2*0 from by ring]
            finish
        · rcases a with _ | a
          · exfalso; omega
          · step fm
            apply stepStar_trans (ih a (b+3) 0 d e f (by omega) (by omega) (by omega))
            rw [show 3*a+2*(b+3)+0+e = 3*(a+1)+2*(b+1)+0+(e+1) from by ring,
                show d+(b+3)+2*e = d+(b+1)+2*(e+1) from by ring,
                show f+2*a+2*(b+3)+2*e = f+2*(a+1)+2*(b+1)+2*(e+1) from by ring]
            finish
      · step fm
        apply stepStar_trans (ih (a+1) b c (d+1) e f (by omega) (by omega) (by omega))
        rw [show 3*(a+1)+2*b+c+e = 3*a+2*(b+1)+(c+1)+e from by ring,
            show (d+1)+b+2*e = d+(b+1)+2*e from by ring,
            show f+2*(a+1)+2*b+2*e = f+2*a+2*(b+1)+2*e from by ring]
        finish

/-- Canonical → canonical macro on the invariant region `C ≥ D+1`, `F ≥ 1`. -/
theorem macroStep : ∀ C D F, D+1 ≤ C → 1 ≤ F →
    (⟨0,0,C,D,0,F⟩:Q) [fm]⊢⁺ ⟨0,0,C+D+2,2*D+1,0,F+2*D+1⟩ := by
  intro C D F hCD hF
  obtain ⟨c, rfl⟩ : ∃ c, C = c+1 := ⟨C-1, by omega⟩
  obtain ⟨f, rfl⟩ : ∃ f, F = f+1 := ⟨F-1, by omega⟩
  have hA : (⟨0,0,c+1,D,0,f+1⟩:Q) [fm]⊢* ⟨0,0,c+1,0,D,f+1⟩ := by
    have h := phaseA D (c+1) 0 (f+1)
    rwa [show (0:ℕ)+D = D from by ring] at h
  have hO : (⟨0,0,c+1,0,D,f+1⟩:Q) [fm]⊢* ⟨1,0,c,1,D,f⟩ := opener c D f
  have hG : (⟨1,0,c,1,D,f⟩:Q) [fm]⊢* ⟨0,0,c+D+3,2*D+1,0,f+2*D+2⟩ := by
    have h := GDRAIN (4*1+4*0+c+5*D) 1 0 c 1 D f (by omega) (by omega) (by omega)
    rw [show 3*1+2*0+c+D = c+D+3 from by ring, show 1+0+2*D = 2*D+1 from by ring,
        show f+2*1+2*0+2*D = f+2*D+2 from by ring] at h
    exact h
  have hstar : (⟨0,0,c+1,D,0,f+1⟩:Q) [fm]⊢* ⟨0,0,c+D+3,2*D+1,0,f+2*D+2⟩ :=
    stepStar_trans hA (stepStar_trans hO hG)
  rw [show (c+1)+D+2 = c+D+3 from by ring, show (f+1)+2*D+1 = f+2*D+2 from by ring]
  exact stepStar_stepPlus hstar (by intro h; simp only [Prod.mk.injEq] at h; omega)

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨0,0,3,0,0,2⟩:Q)) (by execute fm 1)
  apply progress_nonhalt (fm := fm)
    (P := fun q ↦ ∃ C D F, q = (⟨0,0,C,D,0,F⟩:Q) ∧ D+1 ≤ C ∧ 1 ≤ F)
  · intro q hq
    obtain ⟨C, D, F, rfl, hCD, hF⟩ := hq
    exact ⟨⟨0,0,C+D+2,2*D+1,0,F+2*D+1⟩, ⟨C+D+2, 2*D+1, F+2*D+1, rfl, by omega, by omega⟩,
      macroStep C D F hCD hF⟩
  · exact ⟨3, 0, 2, rfl, by omega, by omega⟩

end Sz23_694_unofficial_183
