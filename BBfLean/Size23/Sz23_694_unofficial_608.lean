import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #608: [9/10, 22/21, 4459/2, 5/11, 15/13]

Vector representation:
```
-1  2 -1  0  0  0
 1 -1  0 -1  1  0
-1  0  0  3  0  1
 0  0  1  0 -1  0
 0  1  1  0  0 -1
```

This Fractran program doesn't halt.

## Orbit structure

The registers correspond to primes `a=2, b=3, c=5, d=7, e=11, f=13`. From `c₀` one step
reaches the canonical family `(0,0,C,C+3,0,F)` (only `c`, `d` and the counter `f`
nonzero, with the invariant `D = C+3`). One macro-step maps `(C,F) ↦ (2C+3, C+F+1)`:
register `d` doubles (`C+3 ↦ 2C+6`), `c` grows as `C ↦ 2C+3`, and the counter `f` grows
by `C+1`. The invariant `D = C+3` and `F ≥ 1` are preserved, so the family is closed and
the orbit grows without bound.

Each macro round opens with one `R5` (spending a unit of the counter `f` into `b` and
`c`). Then an interleaved `R2,R1` drain (`R2 = a+1,b-1,d-1,e+1`; `R1 = a-1,b+2,c-1`)
alternately consumes `c` and `d`, moving both into `b` and `e` until `c` hits `0`
(`phase1`). From there a single strong-induction lemma `P3` handles the remaining
`c = 0` interplay of `R2` and `R3` (`R3 = a-1,d+3,f+1`, the escalator that refills `d`
and grows the counter), draining `a` and `b` to `0` and landing on
`(0,0,0, 2C+6, 2C+3, C+F+1)`; each `R3` firing (there are `a+b` of them) grows the
counter. Finally `R4` (`e-1,c+1`) flushes `e = 2C+3` back into `c` (`phase4`), producing
the next canonical state `(0,0, 2C+3, 2C+6, 0, C+F+1)`.

Author: Claude (Opus 4.8)
Tokens used: 128149
-/

namespace Sz23_694_unofficial_608

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b, c+1, d, e, f⟩ => some ⟨a, b+2, c, d, e, f⟩
  | ⟨a, b+1, c, d+1, e, f⟩ => some ⟨a+1, b, c, d, e+1, f⟩
  | ⟨a+1, b, c, d, e, f⟩ => some ⟨a, b, c, d+3, e, f+1⟩
  | ⟨a, b, c, d, e+1, f⟩ => some ⟨a, b, c+1, d, e, f⟩
  | ⟨a, b, c, d, e, f+1⟩ => some ⟨a, b+1, c+1, d, e, f⟩
  | _ => none

/-- Opener: one `R5` spends a unit of the counter `f` into `b` and `c`. -/
theorem opener : ∀ C D F, (⟨0,0,C,D,0,F+1⟩:Q) [fm]⊢* ⟨0,1,C+1,D,0,F⟩ := by
  intro C D F; step fm; finish

/-- Phase 1: the interleaved `R2,R1` drain removes one unit of `c` and one unit of `d`
per round, moving them into `b` and `e`, until `c` is exhausted. -/
theorem phase1 : ∀ c b d e f, (⟨0,b+1,c,d+c,e,f⟩:Q) [fm]⊢* ⟨0,b+1+c,0,d,e+c,f⟩ := by
  intro c
  induction c with
  | zero => intro b d e f; finish
  | succ c ih =>
    intro b d e f
    step fm
    step fm
    rw [show b+2 = b+1+1 from by ring, show b+1+(c+1) = b+1+1+c from by ring,
        show e+(c+1) = e+1+c from by ring]
    exact ih (b+1) d (e+1) f

/-- The `c = 0` drain: with `c = 0` only `R2` (`b≥1,d≥1`) and `R3` (`a≥1`) can fire.
From any state satisfying `a ≥ 1 ∨ b = 0 ∨ d ≥ 1` the machine drains `a` and `b` to `0`,
reaching `(0,0,0, d+3a+2b, e+b, f+a+b)`. The counter grows by the number of `R3`
firings, which equals `a+b`. Proved by induction on a bound `N` on the measure
`4a+4b+d`. -/
theorem P3 : ∀ N a b d e f, 4*a+4*b+d ≤ N → (a ≥ 1 ∨ b = 0 ∨ d ≥ 1) →
    (⟨a,b,0,d,e,f⟩:Q) [fm]⊢* ⟨0,0,0,d+3*a+2*b,e+b,f+a+b⟩ := by
  intro N; induction N with
  | zero =>
    intro a b d e f hN _
    obtain ⟨rfl, rfl, rfl⟩ : a = 0 ∧ b = 0 ∧ d = 0 := by omega
    finish
  | succ N ih =>
    intro a b d e f hN hpre
    rcases b with _ | b
    · rcases a with _ | a
      · finish
      · step fm
        have h := ih a 0 (d+3) e (f+1) (by omega) (by omega)
        rw [show d+3*(a+1)+2*0 = (d+3)+3*a+2*0 from by ring,
            show f+(a+1)+0 = (f+1)+a+0 from by ring]
        exact h
    · rcases d with _ | d
      · rcases a with _ | a
        · exfalso; omega
        · step fm
          have h := ih a (b+1) 3 e (f+1) (by omega) (by omega)
          rw [show 0+3*(a+1)+2*(b+1) = 3+3*a+2*(b+1) from by ring,
              show f+(a+1)+(b+1) = (f+1)+a+(b+1) from by ring]
          exact h
      · step fm
        have h := ih (a+1) b d (e+1) f (by omega) (by omega)
        rw [show (d+1)+3*a+2*(b+1) = d+3*(a+1)+2*b from by ring,
            show e+(b+1) = (e+1)+b from by ring,
            show f+a+(b+1) = f+(a+1)+b from by ring]
        exact h

/-- Phase 4: `R4` flushes the whole of `e` back into `c`. -/
theorem phase4 : ∀ e c d f, (⟨0,0,c,d,e,f⟩:Q) [fm]⊢* ⟨0,0,c+e,d,0,f⟩ := by
  intro e
  induction e with
  | zero => intro c d f; finish
  | succ e ih =>
    intro c d f
    step fm
    rw [show c+(e+1) = (c+1)+e from by ring]
    exact ih (c+1) d f

/-- Canonical → canonical macro on the family `(0,0,C,C+3,0,F)` with `F ≥ 1`. -/
theorem macroStep : ∀ C f, (⟨0,0,C,C+3,0,f+1⟩:Q) [fm]⊢⁺ ⟨0,0,2*C+3,2*C+6,0,C+f+2⟩ := by
  intro C f
  have h1 : (⟨0,0,C,C+3,0,f+1⟩:Q) [fm]⊢* ⟨0,1,C+1,C+3,0,f⟩ := opener C (C+3) f
  have h2 : (⟨0,1,C+1,C+3,0,f⟩:Q) [fm]⊢* ⟨0,C+2,0,2,C+1,f⟩ := by
    have h := phase1 (C+1) 0 2 0 f
    simp only [Nat.zero_add] at h
    rw [show 2+(C+1) = C+3 from by ring, show 1+(C+1) = C+2 from by ring] at h
    exact h
  have h3 : (⟨0,C+2,0,2,C+1,f⟩:Q) [fm]⊢* ⟨0,0,0,2*C+6,2*C+3,C+f+2⟩ := by
    have h := P3 (4*(C+2)+2) 0 (C+2) 2 (C+1) f (by omega) (by omega)
    rw [show 2+3*0+2*(C+2) = 2*C+6 from by ring, show (C+1)+(C+2) = 2*C+3 from by ring,
        show f+0+(C+2) = C+f+2 from by ring] at h
    exact h
  have h4 : (⟨0,0,0,2*C+6,2*C+3,C+f+2⟩:Q) [fm]⊢* ⟨0,0,2*C+3,2*C+6,0,C+f+2⟩ := by
    have h := phase4 (2*C+3) 0 (2*C+6) (C+f+2)
    rw [Nat.zero_add] at h
    exact h
  have hstar : (⟨0,0,C,C+3,0,f+1⟩:Q) [fm]⊢* ⟨0,0,2*C+3,2*C+6,0,C+f+2⟩ :=
    stepStar_trans h1 (stepStar_trans h2 (stepStar_trans h3 h4))
  exact stepStar_stepPlus hstar (by intro h; simp only [Prod.mk.injEq] at h; omega)

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨0,0,0,3,0,1⟩:Q)) (by execute fm 1)
  apply progress_nonhalt (fm := fm) (P := fun q ↦ ∃ C f, q = (⟨0,0,C,C+3,0,f+1⟩:Q))
  · intro q hq
    obtain ⟨C, f, rfl⟩ := hq
    exact ⟨⟨0,0,2*C+3,2*C+6,0,C+f+2⟩, ⟨2*C+3, C+f+1, rfl⟩, macroStep C f⟩
  · exact ⟨0, 0, rfl⟩

end Sz23_694_unofficial_608
