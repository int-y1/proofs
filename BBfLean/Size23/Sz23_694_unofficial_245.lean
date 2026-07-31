import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #245: [27/10, 77/2, 4/21, 5/7, 4/55]

Vector representation:
```
-1  3 -1  0  0
-1  0  0  1  1
 2 -1  0 -1  0
 0  0  1 -1  0
 2  0 -1  0 -1
```

This Fractran program doesn't halt. It is matrix-similar to the proven holdout #241
(the fractions `4/21` and `77/2` are swapped), so the reachable orbit passes through
the same canonical states `(0,0,0,d,e)` where each such state reaches the next via a
clean odometer that **doubles** `d`: `d = 3m+1` gives next `(0,0,0,6m+2,e+11m+1)` and
`d = 3m+2` gives next `(0,0,0,6m+4,e+11m+6)`. The swap changes the intermediate steps
(here `77/2` outranks `4/21`, so the old "ladder + drain" fuses into a single
interleaved `77,77,21` super-round) but not the net canonical map. A canonical state
with `d ≡ 0 (mod 3)` would halt, but doubling preserves `d ≢ 0 (mod 3)` (`2·1≡2`,
`2·2≡1`) and the orbit starts at `d=1`, so `d` is always a power of two and never
divisible by `3`. The register `e` only grows, keeping the side condition `3e ≥ d`
invariant. Hence the family is closed under `⊢⁺` and the machine runs forever.

Author: Claude Code (Opus 4.8)
Tokens used: 63184
-/

namespace Sz23_694_unofficial_245

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b, c+1, d, e⟩ => some ⟨a, b+3, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+1, e+1⟩
  | ⟨a, b+1, c, d+1, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c+1, d, e+1⟩ => some ⟨a+2, b, c, d, e⟩
  | _ => none

/-! ## Explicit step lemmas (case split to reduce the stuck match). -/

/-- Rule R5 (`4/55`) in the drain context (`a=0`, `d=0`). -/
theorem sR5 (b c e : ℕ) : ((0,b,c+1,0,e+1):Q) [fm]⊢ (2,b,c,0,e) := by
  rcases b with _|b <;> rfl

/-- Rule R1 (`27/10`) in the drain context (`d=0`). -/
theorem sR1 (a b c e : ℕ) : ((a+1,b,c+1,0,e):Q) [fm]⊢ (a,b+3,c,0,e) := by
  rcases b with _|b <;> rfl

/-- Rule R77 (`77/2`) with `c=0` (fires whenever `a≥1`, `c=0`). -/
theorem sR77 (a b d e : ℕ) : ((a+1,b,0,d,e):Q) [fm]⊢ (a,b,0,d+1,e+1) := by
  rfl

/-- Rule R421 (`4/21`) with `a=0`, `c=0`. -/
theorem sR421 (b d e : ℕ) : ((0,b+1,0,d+1,e):Q) [fm]⊢ (2,b,0,d,e) := by
  rfl

/-! ## Phase A: move `d` into `c` (rule R4 repeated). -/

theorem PA : ∀ n c e, ((0,0,c,n,e):Q) [fm]⊢* (0,0,c+n,0,e) := by
  intro n; induction' n with n ih <;> intro c e
  · finish
  · step fm
    rw [show c+(n+1) = (c+1)+n from by ring]
    exact ih (c+1) e

/-! ## Phase B: drain `c` (rules R5,R1,R1), building `b`, dispatched on `c mod 3`. -/

/-- One `R5,R1,R1` super-round: removes 3 from `c`, adds 6 to `b`, 1 from `e`. -/
theorem unitB (B c e : ℕ) : ((0,B,c+3,0,e+1):Q) [fm]⊢* (0,B+6,c,0,e) := by
  refine stepStar_trans (step_stepStar (sR5 B (c+2) e)) ?_
  refine stepStar_trans (step_stepStar (sR1 1 B (c+1) e)) ?_
  exact step_stepStar (sR1 0 (B+3) c e)

/-- `c = 3m+1`: ends with an extra `R5`, leaving `a=2`. Needs `e = g+m+1`. -/
theorem formB1 : ∀ m B g, ((0,B,3*m+1,0,g+m+1):Q) [fm]⊢* (2,B+6*m,0,0,g) := by
  intro m; induction' m with m ih <;> intro B g
  · exact step_stepStar (sR5 B 0 g)
  · rw [show B+6*(m+1) = (B+6)+6*m from by ring]
    refine stepStar_trans (unitB B (3*m+1) (g+m+1)) ?_
    exact ih (B+6) g

/-- `c = 3m+2`: ends with an extra `R5,R1`, leaving `a=1`. Needs `e = g+m+1`. -/
theorem formB2 : ∀ m B g, ((0,B,3*m+2,0,g+m+1):Q) [fm]⊢* (1,B+6*m+3,0,0,g) := by
  intro m; induction' m with m ih <;> intro B g
  · refine stepStar_trans (step_stepStar (sR5 B 1 g)) ?_
    exact step_stepStar (sR1 1 B 0 g)
  · rw [show B+6*(m+1)+3 = (B+6)+6*m+3 from by ring]
    refine stepStar_trans (unitB B (3*m+2) (g+m+1)) ?_
    exact ih (B+6) g

/-! ## Phase C: the fused `R77,R77,R421` odometer draining `b` into `d`/`e`. -/

/-- From `a=2`: each round `R77,R77,R421` sends `(2,B,0,d,e) ⊢ (2,B-1,0,d+1,e+2)`;
    the final `R77,R77` (at `b=0`) drains `a` into `d`,`e`. -/
theorem PC2 : ∀ B d e, ((2,B,0,d,e):Q) [fm]⊢* (0,0,0,d+B+2,e+2*B+2) := by
  intro B; induction' B with B ih <;> intro d e
  · refine stepStar_trans (step_stepStar (sR77 1 0 d e)) ?_
    rw [show d+0+2 = d+2 from by ring, show e+2*0+2 = e+2 from by ring]
    exact step_stepStar (sR77 0 0 (d+1) (e+1))
  · refine stepStar_trans (step_stepStar (sR77 1 (B+1) d e)) ?_
    refine stepStar_trans (step_stepStar (sR77 0 (B+1) (d+1) (e+1))) ?_
    refine stepStar_trans (step_stepStar (sR421 B (d+1) (e+2))) ?_
    rw [show d+(B+1)+2 = (d+1)+B+2 from by ring,
        show e+2*(B+1)+2 = (e+2)+2*B+2 from by ring]
    exact ih (d+1) (e+2)

/-- From `a=1`: one `R77,R421` reaches the `a=2` form, then apply `PC2`. -/
theorem PC1 : ∀ B d e, ((1,B+1,0,d,e):Q) [fm]⊢* (0,0,0,d+B+2,e+2*B+3) := by
  intro B d e
  refine stepStar_trans (step_stepStar (sR77 0 (B+1) d e)) ?_
  refine stepStar_trans (step_stepStar (sR421 B d (e+1))) ?_
  rw [show e+2*B+3 = (e+1)+2*B+2 from by ring]
  exact PC2 B d (e+1)

/-! ## Canonical → canonical macros, dispatched on `d mod 3`. -/

/-- `d = 3m+1` (`e = g+m+1`)  ⟶  `d = 6m+2`, `e = g+12m+2`. -/
theorem macro1 (m g : ℕ) :
    ((0,0,0,3*m+1,g+m+1):Q) [fm]⊢⁺ (0,0,0,6*m+2,g+12*m+2) := by
  have s1 : ((0,0,0,3*m+1,g+m+1):Q) [fm]⊢* (0,0,3*m+1,0,g+m+1) := by
    have h := PA (3*m+1) 0 (g+m+1)
    rw [show (0:ℕ)+(3*m+1) = 3*m+1 from by ring] at h; exact h
  have s2 : ((0,0,3*m+1,0,g+m+1):Q) [fm]⊢* (2,6*m,0,0,g) := by
    have h := formB1 m 0 g
    rw [show (0:ℕ)+6*m = 6*m from by ring] at h; exact h
  have s3 : ((2,6*m,0,0,g):Q) [fm]⊢* (0,0,0,6*m+2,g+12*m+2) := by
    have h := PC2 (6*m) 0 g
    rw [show (0:ℕ)+6*m+2 = 6*m+2 from by ring,
        show g+2*(6*m)+2 = g+12*m+2 from by ring] at h; exact h
  refine stepStar_stepPlus (stepStar_trans s1 (stepStar_trans s2 s3)) ?_
  intro h; simp only [Prod.mk.injEq] at h; omega

/-- `d = 3m+2` (`e = g+m+1`)  ⟶  `d = 6m+4`, `e = g+12m+7`. -/
theorem macro2 (m g : ℕ) :
    ((0,0,0,3*m+2,g+m+1):Q) [fm]⊢⁺ (0,0,0,6*m+4,g+12*m+7) := by
  have s1 : ((0,0,0,3*m+2,g+m+1):Q) [fm]⊢* (0,0,3*m+2,0,g+m+1) := by
    have h := PA (3*m+2) 0 (g+m+1)
    rw [show (0:ℕ)+(3*m+2) = 3*m+2 from by ring] at h; exact h
  have s2 : ((0,0,3*m+2,0,g+m+1):Q) [fm]⊢* (1,6*m+3,0,0,g) := by
    have h := formB2 m 0 g
    rw [show (0:ℕ)+6*m+3 = 6*m+3 from by ring] at h; exact h
  have s3 : ((1,6*m+3,0,0,g):Q) [fm]⊢* (0,0,0,6*m+4,g+12*m+7) := by
    have h := PC1 (6*m+2) 0 g
    rw [show (6*m+2)+1 = 6*m+3 from by ring,
        show (0:ℕ)+(6*m+2)+2 = 6*m+4 from by ring,
        show g+2*(6*m+2)+3 = g+12*m+7 from by ring] at h; exact h
  refine stepStar_stepPlus (stepStar_trans s1 (stepStar_trans s2 s3)) ?_
  intro h; simp only [Prod.mk.injEq] at h; omega

/-! ## Main theorem -/

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (0,0,0,1,1)) (by execute fm 1)
  apply progress_nonhalt (fm := fm)
    (P := fun q ↦ ∃ d e, q = ((0,0,0,d,e) : Q) ∧ d % 3 ≠ 0 ∧ 3*e ≥ d)
  · intro q hq
    obtain ⟨d, e, hq, hmod, hge⟩ := hq
    subst hq
    have h3 : d % 3 = 1 ∨ d % 3 = 2 := by omega
    rcases h3 with h|h
    · obtain ⟨m, rfl⟩ : ∃ m, d = 3*m+1 := ⟨d/3, by omega⟩
      obtain ⟨g, rfl⟩ : ∃ g, e = g+m+1 := ⟨e-(m+1), by omega⟩
      exact ⟨(0,0,0,6*m+2,g+12*m+2), ⟨6*m+2, g+12*m+2, rfl, by omega, by omega⟩, macro1 m g⟩
    · obtain ⟨m, rfl⟩ : ∃ m, d = 3*m+2 := ⟨d/3, by omega⟩
      obtain ⟨g, rfl⟩ : ∃ g, e = g+m+1 := ⟨e-(m+1), by omega⟩
      exact ⟨(0,0,0,6*m+4,g+12*m+7), ⟨6*m+4, g+12*m+7, rfl, by omega, by omega⟩, macro2 m g⟩
  · exact ⟨1, 1, rfl, by omega, by omega⟩

end Sz23_694_unofficial_245
