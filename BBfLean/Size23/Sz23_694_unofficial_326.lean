import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #326: [4/15, 11/14, 39/2, 77/3, 5/11, 3/13]

Vector representation:
```
 2 -1 -1  0  0  0
-1  0  0 -1  1  0
-1  1  0  0  0  1
 0 -1  0  1  1  0
 0  0  1  0 -1  0
 0  1  0  0  0 -1
```

This Fractran program doesn't halt.

The reachable orbit revisits "peak" states of the form `⟨0, B, 0, 0, e, f⟩` with
`1 ≤ B ≤ f` and a carry bit `e`.  Each peak runs the same macro: pour `b` into
`d` and `e` (`R4`), pour `e` into `c` (`R5`), drain `d` in rounds of six
(`R6,R1,R2,R2,R5,R5`, each removing `2` from `d` and adding `1` to `c`), then
rebuild by draining `c` into `a` (`R3,R1`) and `a` into `b` (`R3`).  The b-peak
grows by roughly `3/2` each cycle; widening the family with the carry bit `e`
turns this Collatz-looking growth into a clean piecewise-affine odometer:
`B = 2n+1 ↦ (e+3n+1, e'=1)` and `B = 2n ↦ (e+3n+1, e'=0)`, always keeping
`1 ≤ B` and `B ≤ f`.  The family is closed and `B` grows without bound, so the
machine never halts.

Author: Claude
Tokens used: 122412
-/

namespace Sz23_694_unofficial_326

def Q := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e, f⟩ => some ⟨a+2, b, c, d, e, f⟩
  | ⟨a+1, b, c, d+1, e, f⟩ => some ⟨a, b, c, d, e+1, f⟩
  | ⟨a+1, b, c, d, e, f⟩ => some ⟨a, b+1, c, d, e, f+1⟩
  | ⟨a, b+1, c, d, e, f⟩ => some ⟨a, b, c, d+1, e+1, f⟩
  | ⟨a, b, c, d, e+1, f⟩ => some ⟨a, b, c+1, d, e, f⟩
  | ⟨a, b, c, d, e, f+1⟩ => some ⟨a, b+1, c, d, e, f⟩
  | _ => none

/-!
## Phase primitives
-/

/-- Pour `b` into `d` and `e` via `R4`. -/
theorem phaseA : ∀ B d e f, (⟨0, B, 0, d, e, f⟩ : Q) [fm]⊢* ⟨0, 0, 0, d+B, e+B, f⟩ := by
  intro B; induction' B with B ih <;> intro d e f
  · rw [show d+0 = d from by ring, show e+0 = e from by ring]; exists 0
  · step fm
    rw [show d+(B+1) = (d+1)+B from by ring, show e+(B+1) = (e+1)+B from by ring]
    exact ih (d+1) (e+1) f

/-- Pour `e` into `c` via `R5`. -/
theorem phaseB : ∀ E c d f, (⟨0, 0, c, d, E, f⟩ : Q) [fm]⊢* ⟨0, 0, c+E, d, 0, f⟩ := by
  intro E; induction' E with E ih <;> intro c d f
  · rw [show c+0 = c from by ring]; exists 0
  · step fm
    rw [show c+(E+1) = (c+1)+E from by ring]
    exact ih (c+1) d f

/-- Drain `d` in rounds of six (`R6,R1,R2,R2,R5,R5`): each round removes `2` from
`d`, adds `1` to `c`, and consumes one `f`. -/
theorem dloop : ∀ n c d f, (⟨0, 0, c+1, d+2*n, 0, f+n⟩ : Q) [fm]⊢* ⟨0, 0, c+1+n, d, 0, f⟩ := by
  intro n; induction' n with n ih <;> intro c d f
  · rw [show d+2*0 = d from by ring, show f+0 = f from by ring, show c+1+0 = c+1 from by ring]
    exists 0
  · rw [show d+2*(n+1) = (d+2*n)+2 from by ring, show f+(n+1) = (f+n)+1 from by ring]
    step fm; step fm; step fm; step fm; step fm; step fm
    rw [show c+1+(n+1) = (c+1)+1+n from by ring]
    exact ih (c+1) d f

/-- Drain `c` into `a` via `R3,R1`. -/
theorem cloop : ∀ n a c e f, (⟨a+1, 0, c+n, 0, e, f⟩ : Q) [fm]⊢* ⟨a+1+n, 0, c, 0, e, f+n⟩ := by
  intro n; induction' n with n ih <;> intro a c e f
  · rw [show c+0 = c from by ring, show a+1+0 = a+1 from by ring, show f+0 = f from by ring]
    exists 0
  · rw [show c+(n+1) = (c+n)+1 from by ring]
    step fm; step fm
    rw [show a+1+(n+1) = (a+1)+1+n from by ring, show f+(n+1) = (f+1)+n from by ring]
    exact ih (a+1) c e (f+1)

/-- Drain `a` into `b` via `R3`. -/
theorem adrain : ∀ A b e f, (⟨A, b, 0, 0, e, f⟩ : Q) [fm]⊢* ⟨0, b+A, 0, 0, e, f+A⟩ := by
  intro A; induction' A with A ih <;> intro b e f
  · rw [show b+0 = b from by ring, show f+0 = f from by ring]; exists 0
  · step fm
    rw [show b+(A+1) = (b+1)+A from by ring, show f+(A+1) = (f+1)+A from by ring]
    exact ih (b+1) e (f+1)

/-- Rebuild opening for the odd branch (drain `d = 1`). -/
theorem openOdd : ∀ C s, (⟨0, 0, C+1, 1, 0, s+1⟩ : Q) [fm]⊢⁺ ⟨1, 0, C, 0, 1, s⟩ := by
  intro C s; step fm; step fm; step fm; finish

/-- Rebuild opening for the even branch (drain `d = 0`). -/
theorem openEven : ∀ C s, (⟨0, 0, C+1, 0, 0, s+1⟩ : Q) [fm]⊢⁺ ⟨2, 0, C, 0, 0, s⟩ := by
  intro C s; step fm; step fm; finish

/-- Full rebuild tail for the odd branch. -/
theorem tailOdd : ∀ C s, (⟨0, 0, C+1, 1, 0, s+1⟩ : Q) [fm]⊢⁺ ⟨0, C+1, 0, 0, 1, s+2*C+1⟩ := by
  intro C s
  apply stepPlus_stepStar_stepPlus (openOdd C s)
  have hc : (⟨1, 0, C, 0, 1, s⟩ : Q) [fm]⊢* ⟨1+C, 0, 0, 0, 1, s+C⟩ := by
    have h := cloop C 0 0 1 s
    rwa [show (0:ℕ)+1 = 1 from by ring, show (0:ℕ)+C = C from by ring,
         show (0:ℕ)+1+C = 1+C from by ring] at h
  have ha : (⟨1+C, 0, 0, 0, 1, s+C⟩ : Q) [fm]⊢* ⟨0, C+1, 0, 0, 1, s+2*C+1⟩ := by
    have h := adrain (1+C) 0 1 (s+C)
    rwa [show (0:ℕ)+(1+C) = C+1 from by ring, show (s+C)+(1+C) = s+2*C+1 from by ring] at h
  exact stepStar_trans hc ha

/-- Full rebuild tail for the even branch. -/
theorem tailEven : ∀ C s, (⟨0, 0, C+1, 0, 0, s+1⟩ : Q) [fm]⊢⁺ ⟨0, C+2, 0, 0, 0, s+2*C+2⟩ := by
  intro C s
  apply stepPlus_stepStar_stepPlus (openEven C s)
  have hc : (⟨2, 0, C, 0, 0, s⟩ : Q) [fm]⊢* ⟨2+C, 0, 0, 0, 0, s+C⟩ := by
    have h := cloop C 1 0 0 s
    rwa [show (1:ℕ)+1 = 2 from by ring, show (0:ℕ)+C = C from by ring,
         show (1:ℕ)+1+C = 2+C from by ring] at h
  have ha : (⟨2+C, 0, 0, 0, 0, s+C⟩ : Q) [fm]⊢* ⟨0, C+2, 0, 0, 0, s+2*C+2⟩ := by
    have h := adrain (2+C) 0 0 (s+C)
    rwa [show (0:ℕ)+(2+C) = C+2 from by ring, show (s+C)+(2+C) = s+2*C+2 from by ring] at h
  exact stepStar_trans hc ha

/-!
## Macro transitions between peak states
-/

/-- Odd branch: `B = 2n+1 ↦ (e+3n+1, e'=1)`. -/
theorem macroOdd : ∀ n e s,
    (⟨0, 2*n+1, 0, 0, e, n+1+s⟩ : Q) [fm]⊢⁺ ⟨0, e+3*n+1, 0, 0, 1, s+2*e+6*n+1⟩ := by
  intro n e s
  have h1 : (⟨0, 2*n+1, 0, 0, e, n+1+s⟩ : Q) [fm]⊢* ⟨0, 0, 0, 2*n+1, e+2*n+1, n+1+s⟩ := by
    have h := phaseA (2*n+1) 0 e (n+1+s)
    rwa [show 0+(2*n+1) = 2*n+1 from by ring, show e+(2*n+1) = e+2*n+1 from by ring] at h
  have h2 : (⟨0, 0, 0, 2*n+1, e+2*n+1, n+1+s⟩ : Q) [fm]⊢* ⟨0, 0, e+2*n+1, 2*n+1, 0, n+1+s⟩ := by
    have h := phaseB (e+2*n+1) 0 (2*n+1) (n+1+s)
    rwa [show 0+(e+2*n+1) = e+2*n+1 from by ring] at h
  have h3 : (⟨0, 0, e+2*n+1, 2*n+1, 0, n+1+s⟩ : Q) [fm]⊢* ⟨0, 0, e+3*n+1, 1, 0, 1+s⟩ := by
    have h := dloop n (e+2*n) 1 (1+s)
    rwa [show 1+2*n = 2*n+1 from by ring, show (1+s)+n = n+1+s from by ring,
         show e+2*n+1+n = e+3*n+1 from by ring] at h
  have h4 : (⟨0, 0, e+3*n+1, 1, 0, 1+s⟩ : Q) [fm]⊢⁺ ⟨0, e+3*n+1, 0, 0, 1, s+2*e+6*n+1⟩ := by
    have h := tailOdd (e+3*n) s
    rwa [show s+1 = 1+s from by ring, show s+2*(e+3*n)+1 = s+2*e+6*n+1 from by ring] at h
  exact stepStar_stepPlus_stepPlus (stepStar_trans (stepStar_trans h1 h2) h3) h4

/-- Even branch: `B = 2m+2 ↦ (e+3m+4, e'=0)`. -/
theorem macroEven : ∀ m e s,
    (⟨0, 2*m+2, 0, 0, e, m+2+s⟩ : Q) [fm]⊢⁺ ⟨0, e+3*m+4, 0, 0, 0, s+2*e+6*m+6⟩ := by
  intro m e s
  have h1 : (⟨0, 2*m+2, 0, 0, e, m+2+s⟩ : Q) [fm]⊢* ⟨0, 0, 0, 2*m+2, e+2*m+2, m+2+s⟩ := by
    have h := phaseA (2*m+2) 0 e (m+2+s)
    rwa [show 0+(2*m+2) = 2*m+2 from by ring, show e+(2*m+2) = e+2*m+2 from by ring] at h
  have h2 : (⟨0, 0, 0, 2*m+2, e+2*m+2, m+2+s⟩ : Q) [fm]⊢* ⟨0, 0, e+2*m+2, 2*m+2, 0, m+2+s⟩ := by
    have h := phaseB (e+2*m+2) 0 (2*m+2) (m+2+s)
    rwa [show 0+(e+2*m+2) = e+2*m+2 from by ring] at h
  have h3 : (⟨0, 0, e+2*m+2, 2*m+2, 0, m+2+s⟩ : Q) [fm]⊢* ⟨0, 0, e+3*m+3, 0, 0, 1+s⟩ := by
    have h := dloop (m+1) (e+2*m+1) 0 (1+s)
    rwa [show (e+2*m+1)+1 = e+2*m+2 from by ring, show 0+2*(m+1) = 2*m+2 from by ring,
         show (1+s)+(m+1) = m+2+s from by ring,
         show (e+2*m+1)+1+(m+1) = e+3*m+3 from by ring] at h
  have h4 : (⟨0, 0, e+3*m+3, 0, 0, 1+s⟩ : Q) [fm]⊢⁺ ⟨0, e+3*m+4, 0, 0, 0, s+2*e+6*m+6⟩ := by
    have h := tailEven (e+3*m+2) s
    rwa [show (e+3*m+2)+1 = e+3*m+3 from by ring, show s+1 = 1+s from by ring,
         show (e+3*m+2)+2 = e+3*m+4 from by ring,
         show s+2*(e+3*m+2)+2 = s+2*e+6*m+6 from by ring] at h
  exact stepStar_stepPlus_stepPlus (stepStar_trans (stepStar_trans h1 h2) h3) h4

/-!
## Non-halting
-/

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨0, 1, 0, 0, 0, 1⟩ : Q)) (by unfold c₀; execute fm 1)
  apply progress_nonhalt (fun q => ∃ B e f, q = (⟨0, B, 0, 0, e, f⟩ : Q) ∧ 1 ≤ B ∧ B ≤ f)
  · rintro q ⟨B, e, f, rfl, hB, hf⟩
    rcases (by omega : B % 2 = 1 ∨ B % 2 = 0) with hmod | hmod
    · obtain ⟨n, rfl⟩ : ∃ n, B = 2*n+1 := ⟨B/2, by omega⟩
      obtain ⟨s, rfl⟩ : ∃ s, f = n+1+s := ⟨f-(n+1), by omega⟩
      refine ⟨⟨0, e+3*n+1, 0, 0, 1, s+2*e+6*n+1⟩,
        ⟨e+3*n+1, 1, s+2*e+6*n+1, rfl, by omega, by omega⟩, macroOdd n e s⟩
    · obtain ⟨n, rfl⟩ : ∃ n, B = 2*n := ⟨B/2, by omega⟩
      obtain ⟨m, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
      obtain ⟨s, rfl⟩ : ∃ s, f = m+2+s := ⟨f-(m+2), by omega⟩
      refine ⟨⟨0, e+3*m+4, 0, 0, 0, s+2*e+6*m+6⟩,
        ⟨e+3*m+4, 0, s+2*e+6*m+6, rfl, by omega, by omega⟩, ?_⟩
      have h := macroEven m e s
      rwa [show 2*m+2 = 2*(m+1) from by ring] at h
  · exact ⟨1, 0, 1, rfl, by omega, by omega⟩

end Sz23_694_unofficial_326
