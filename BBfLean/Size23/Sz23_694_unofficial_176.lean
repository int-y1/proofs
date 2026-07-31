import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #176: [14/15, 9/22, 125/2, 11/7, 6/5]

Vector representation:
```
 1 -1 -1  1  0
-1  2  0  0 -1
-1  0  3  0  0
 0  0  0 -1  1
 1  1 -1  0  0
```

This Fractran program doesn't halt.

## Orbit structure

The registers correspond to primes `a=2, b=3, c=5, d=7, e=11`. From `c₀` the orbit
settles into the canonical family `(0,0,c,d,0)` (only `c` and `d` nonzero). One
macro-step maps `(c,d) ↦ (c+d+4, 2d+1)`: register `d` doubles (`d ↦ 2d+1`) while `c`
grows linearly. The invariant `c ≥ d+2` is preserved (`c+d+4 ≥ (2d+1)+2 ⇐ c ≥ d-1`),
so the family is closed and the orbit grows without bound.

Each macro round first drains `d` into `e` (rule `R4`), opens with `R5,R1`, then runs a
single interleaved drain in which `R2` (`a-1, b+2, e-1`) and `R1` (`a+1, b-1, c-1, d+1`)
alternate, consuming both `c` and `e`; whichever runs out first, the remainder is
flushed by `R3` (`a-1, c+3`). This whole drain is captured by one strong-induction lemma
`GDRAIN`: from any `(a,b,c,d,e)` with `a+c ≥ e+1` (and no spurious `R5` trigger) the
machine reaches `(0,0, 3a+2b+c+e, d+b+2e, 0)`. Applied to the post-opener state
`(2,0,c-2,1,d)` this yields exactly `(0,0, c+d+4, 2d+1, 0)`. The precondition
`a+c ≥ e+1` reduces to `c ≥ d+1`, which the invariant `c ≥ d+2` guarantees.

Author: Claude Code (Opus 4.8)
Tokens used: 128035
-/

namespace Sz23_694_unofficial_176

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+1, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e+1⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+3, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+1, b+1, c, d, e⟩
  | _ => none

/-- Phase A: drain register `d` into register `e` (rule `R4`). -/
theorem phaseA : ∀ d c e, (⟨0,0,c,d,e⟩:Q) [fm]⊢* ⟨0,0,c,0,e+d⟩ := by
  intro d; induction d with
  | zero => intro c e; finish
  | succ d ih =>
    intro c e
    step fm
    rw [show e+(d+1) = (e+1)+d from by ring]
    exact ih c (e+1)

/-- Opener: `R5` then `R1` seed the interleaved drain. -/
theorem opener : ∀ c e, (⟨0,0,c+2,0,e⟩:Q) [fm]⊢* ⟨2,0,c,1,e⟩ := by
  intro c e
  step fm
  step fm
  finish

/-- The interleaved drain. From any state with `a+c ≥ e+1` (and, while `e ≥ 1`,
`a+b ≥ 1` so no spurious `R5` fires) the machine reaches its canonical end
`(0,0, 3a+2b+c+e, d+b+2e, 0)`. Proved by induction on the bound `N` on the strictly
decreasing measure `4a+4b+c+5e`. -/
theorem GDRAIN : ∀ N a b c d e, 4*a+4*b+c+5*e ≤ N → a+c ≥ e+1 → (e = 0 ∨ 1 ≤ a+b) →
    (⟨a,b,c,d,e⟩:Q) [fm]⊢* ⟨0,0,3*a+2*b+c+e, d+b+2*e, 0⟩ := by
  intro N; induction N with
  | zero => intro a b c d e hN hpre hh; exfalso; omega
  | succ N ih =>
    intro a b c d e hN hpre hh
    rcases b with _ | b
    · rcases c with _ | c
      · rcases e with _ | e
        · rcases a with _ | a
          · exfalso; omega
          · step fm
            apply stepStar_trans (ih a 0 3 d 0 (by omega) (by omega) (by omega))
            rw [show 3*a+2*0+3+0 = 3*(a+1)+2*0+0+0 from by ring]
            finish
        · rcases a with _ | a
          · exfalso; omega
          · step fm
            apply stepStar_trans (ih a 2 0 d e (by omega) (by omega) (by omega))
            rw [show 3*a+2*2+0+e = 3*(a+1)+2*0+0+(e+1) from by ring,
                show d+2+2*e = d+0+2*(e+1) from by ring]
            finish
      · rcases e with _ | e
        · rcases a with _ | a
          · rw [show 3*0+2*0+(c+1)+0 = c+1 from by ring, show d+0+2*0 = d from by ring]
            finish
          · step fm
            apply stepStar_trans (ih a 0 (c+4) d 0 (by omega) (by omega) (by omega))
            rw [show 3*a+2*0+(c+4)+0 = 3*(a+1)+2*0+(c+1)+0 from by ring]
            finish
        · rcases a with _ | a
          · exfalso; omega
          · step fm
            apply stepStar_trans (ih a 2 (c+1) d e (by omega) (by omega) (by omega))
            rw [show 3*a+2*2+(c+1)+e = 3*(a+1)+2*0+(c+1)+(e+1) from by ring,
                show d+2+2*e = d+0+2*(e+1) from by ring]
            finish
    · rcases c with _ | c
      · rcases e with _ | e
        · rcases a with _ | a
          · exfalso; omega
          · step fm
            apply stepStar_trans (ih a (b+1) 3 d 0 (by omega) (by omega) (by omega))
            rw [show 3*a+2*(b+1)+3+0 = 3*(a+1)+2*(b+1)+0+0 from by ring]
            finish
        · rcases a with _ | a
          · exfalso; omega
          · step fm
            apply stepStar_trans (ih a (b+3) 0 d e (by omega) (by omega) (by omega))
            rw [show 3*a+2*(b+3)+0+e = 3*(a+1)+2*(b+1)+0+(e+1) from by ring,
                show d+(b+3)+2*e = d+(b+1)+2*(e+1) from by ring]
            finish
      · step fm
        apply stepStar_trans (ih (a+1) b c (d+1) e (by omega) (by omega) (by omega))
        rw [show 3*(a+1)+2*b+c+e = 3*a+2*(b+1)+(c+1)+e from by ring,
            show (d+1)+b+2*e = d+(b+1)+2*e from by ring]
        finish

/-- Canonical → canonical macro on the invariant region `c ≥ d+2`. -/
theorem macroStep : ∀ c d, d+2 ≤ c →
    (⟨0,0,c,d,0⟩:Q) [fm]⊢⁺ ⟨0,0,c+d+4,2*d+1,0⟩ := by
  intro c d hcd
  obtain ⟨c', rfl⟩ : ∃ c', c = c'+2 := ⟨c-2, by omega⟩
  have hA : (⟨0,0,c'+2,d,0⟩:Q) [fm]⊢* ⟨0,0,c'+2,0,d⟩ := by
    have h := phaseA d (c'+2) 0
    rwa [show (0:ℕ)+d = d from by ring] at h
  have hO : (⟨0,0,c'+2,0,d⟩:Q) [fm]⊢* ⟨2,0,c',1,d⟩ := opener c' d
  have hG : (⟨2,0,c',1,d⟩:Q) [fm]⊢* ⟨0,0,c'+d+6,2*d+1,0⟩ := by
    have h := GDRAIN (4*2+4*0+c'+5*d) 2 0 c' 1 d (by omega) (by omega) (by omega)
    rw [show 3*2+2*0+c'+d = c'+d+6 from by ring, show 1+0+2*d = 2*d+1 from by ring] at h
    exact h
  have hstar : (⟨0,0,c'+2,d,0⟩:Q) [fm]⊢* ⟨0,0,c'+d+6,2*d+1,0⟩ :=
    stepStar_trans hA (stepStar_trans hO hG)
  rw [show (c'+2)+d+4 = c'+d+6 from by ring]
  exact stepStar_stepPlus hstar (by intro h; simp only [Prod.mk.injEq] at h; omega)

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨0,0,3,0,0⟩:Q)) (by execute fm 1)
  apply progress_nonhalt (fm := fm)
    (P := fun q ↦ ∃ c d, q = (⟨0,0,c,d,0⟩:Q) ∧ d+2 ≤ c)
  · intro q hq
    obtain ⟨c, d, rfl, hcd⟩ := hq
    exact ⟨⟨0,0,c+d+4,2*d+1,0⟩, ⟨c+d+4, 2*d+1, rfl, by omega⟩, macroStep c d hcd⟩
  · exact ⟨3, 0, rfl, by omega⟩

end Sz23_694_unofficial_176
