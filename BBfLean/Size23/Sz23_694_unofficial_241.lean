import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #241: [27/10, 4/21, 77/2, 5/7, 4/55]

Vector representation:
```
-1  3 -1  0  0
 2 -1  0 -1  0
-1  0  0  1  1
 0  0  1 -1  0
 2  0 -1  0 -1
```

This Fractran program doesn't halt. The reachable orbit passes through canonical
states `(0,0,0,d,e)` and each such state reaches the next via a clean two-residue
odometer that **doubles** `d`: writing `d = 3m+1` gives next `(0,0,0,6m+2,e+11m+1)`
and `d = 3m+2` gives next `(0,0,0,6m+4,e+11m+6)`. A canonical state with `d ≡ 0
(mod 3)` would halt (draining `c` leaves `a=0,d=0` stuck), but doubling preserves
`d ≢ 0 (mod 3)` (`2·1≡2`, `2·2≡1`), and the orbit starts at `d=1`, so `d` is always a
power of two and never divisible by `3`. The register `e` only grows, keeping the
side condition `3e ≥ d` (needed so the `c`-drain never exhausts `e`) invariant. Hence
the family is closed under `⊢⁺` and the machine runs forever.

Author: Claude Code (Opus 4.8)
Tokens used: 137519
-/

namespace Sz23_694_unofficial_241

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b, c+1, d, e⟩ => some ⟨a, b+3, c, d, e⟩
  | ⟨a, b+1, c, d+1, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+1, e+1⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c+1, d, e+1⟩ => some ⟨a+2, b, c, d, e⟩
  | _ => none

/-! ## Explicit step lemmas (case split on `b` to reduce the stuck match). -/

/-- Rule R5 in the drain context (`a=0`, `d=0`). -/
theorem sR5 (b c e : ℕ) : ((0,b,c+1,0,e+1):Q) [fm]⊢ (2,b,c,0,e) := by
  rcases b with _|b <;> rfl

/-- Rule R1 in the drain context (`d=0`). -/
theorem sR1 (a b c e : ℕ) : ((a+1,b,c+1,0,e):Q) [fm]⊢ (a,b+3,c,0,e) := by
  rcases b with _|b <;> rfl

/-- Rule R2 in the ladder context (`c=0`, `d=1`); `a` is a bare variable. -/
theorem sR2 (a n E : ℕ) : ((a,n+1,0,1,E):Q) [fm]⊢ (a+2,n,0,0,E) := by
  rcases a with _|a <;> rfl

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

/-! ## Phase C: the R3/R2 ladder, draining `b` into `a`. -/

theorem LAD : ∀ n A E, ((A+1,n,0,0,E):Q) [fm]⊢* (A+1+n,0,0,0,E+n) := by
  intro n; induction' n with n ih <;> intro A E
  · finish
  · step fm
    refine stepStar_trans (step_stepStar (sR2 A n (E+1))) ?_
    rw [show A+1+(n+1) = (A+1)+1+n from by ring, show E+(n+1) = (E+1)+n from by ring]
    exact ih (A+1) (E+1)

/-! ## Phase D: drain `a` into `d` and `e` (rule R3 repeated). -/

theorem PD : ∀ a d E, ((a,0,0,d,E):Q) [fm]⊢* (0,0,0,d+a,E+a) := by
  intro a; induction' a with a ih <;> intro d E
  · finish
  · step fm
    rw [show d+(a+1) = (d+1)+a from by ring, show E+(a+1) = (E+1)+a from by ring]
    exact ih (d+1) (E+1)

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
  have s3 : ((2,6*m,0,0,g):Q) [fm]⊢* (6*m+2,0,0,0,g+6*m) := by
    have h := LAD (6*m) 1 g
    rw [show (1:ℕ)+1 = 2 from by ring, show 1+1+6*m = 6*m+2 from by ring] at h; exact h
  have s4 : ((6*m+2,0,0,0,g+6*m):Q) [fm]⊢* (0,0,0,6*m+2,g+12*m+2) := by
    have h := PD (6*m+2) 0 (g+6*m)
    rw [show (0:ℕ)+(6*m+2) = 6*m+2 from by ring,
        show (g+6*m)+(6*m+2) = g+12*m+2 from by ring] at h; exact h
  refine stepStar_stepPlus (stepStar_trans s1 (stepStar_trans s2 (stepStar_trans s3 s4))) ?_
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
  have s3 : ((1,6*m+3,0,0,g):Q) [fm]⊢* (6*m+4,0,0,0,g+6*m+3) := by
    have h := LAD (6*m+3) 0 g
    rw [show (0:ℕ)+1 = 1 from by ring, show 0+1+(6*m+3) = 6*m+4 from by ring,
        show g+(6*m+3) = g+6*m+3 from by ring] at h; exact h
  have s4 : ((6*m+4,0,0,0,g+6*m+3):Q) [fm]⊢* (0,0,0,6*m+4,g+12*m+7) := by
    have h := PD (6*m+4) 0 (g+6*m+3)
    rw [show (0:ℕ)+(6*m+4) = 6*m+4 from by ring,
        show (g+6*m+3)+(6*m+4) = g+12*m+7 from by ring] at h; exact h
  refine stepStar_stepPlus (stepStar_trans s1 (stepStar_trans s2 (stepStar_trans s3 s4))) ?_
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

end Sz23_694_unofficial_241
