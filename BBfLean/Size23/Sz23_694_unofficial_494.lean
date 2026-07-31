import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #494: [7/15, 4/3, 9/14, 275/2, 9/55]

Vector representation:
```
 0 -1 -1  1  0
 2 -1  0  0  0
-1  2  0 -1  0
-1  0  2  0  1
 0  2 -1  0 -1
```

This Fractran program doesn't halt.

The reachable orbit funnels into canonical states `(0,0,c,0,e)` with `c ≡ 1` or
`2 (mod 3)` and `e ≥ (c+2)/3`. From such a state the machine first grinds `c` into
`d` via `R5,R1,R1` rounds (each round `c -= 3`, `d += 2`, `e -= 1`) down to a short
`c ∈ {1,2}` residue tail that leaves `(a,0,0,d,e')`; it then drains `d` into `a` via
`R3,R2,R2` rounds (each `a += 3`, `d -= 1`, conserving nothing but growing `a`), and
finally converts all of `a` back into a fresh `c` through `R4` steps (`a -= 1`,
`c += 2`, `e += 1`). The two canonical-to-canonical macros are
`(0,0,3m+1,0,e) ⊢⁺ (0,0,3(4m+2)+2,0,e+5m+3)` and
`(0,0,3m+2,0,e) ⊢⁺ (0,0,3(4m+3)+1,0,e+5m+4)`, so `c` follows the autonomous odometer
`c ↦ 4c+4` (when `c ≡ 1`) or `c ↦ 4c+2` (when `c ≡ 2`); the residue alternates
`2,1,2,1,…` and never reaches `0`, the guard `e ≥ (c+2)/3` is preserved, so `c` grows
without bound and the machine never halts.

Author: Claude
Tokens used: 91520
-/

namespace Sz23_694_unofficial_494

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d+1, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+2, d, e+1⟩
  | ⟨a, b, c+1, d, e+1⟩ => some ⟨a, b+2, c, d, e⟩
  | _ => none

/-! ### Atomic step lemmas (each generic over its symbolic registers). -/

/-- `R1`: `b,c -= 1`, `d += 1`. -/
theorem r1step : ∀ a b c d e, (⟨a, b+1, c+1, d, e⟩ : Q) [fm]⊢ ⟨a, b, c, d+1, e⟩ := by
  intro a b c d e; rfl

/-- `R2`: `b -= 1`, `a += 2` (fires when `c = 0`). -/
theorem r2step : ∀ a b d e, (⟨a, b+1, 0, d, e⟩ : Q) [fm]⊢ ⟨a+2, b, 0, d, e⟩ := by
  intro a b d e; rfl

/-- `R3`: `a,d -= 1`, `b += 2` (fires when `b = 0`). -/
theorem r3step : ∀ a c d e, (⟨a+1, 0, c, d+1, e⟩ : Q) [fm]⊢ ⟨a, 2, c, d, e⟩ := by
  intro a c d e; rfl

/-- `R4`: `a -= 1`, `c += 2`, `e += 1` (fires when `b = d = 0`). -/
theorem r4step : ∀ a c e, (⟨a+1, 0, c, 0, e⟩ : Q) [fm]⊢ ⟨a, 0, c+2, 0, e+1⟩ := by
  intro a c e; rfl

/-- `R5`: `c,e -= 1`, `b += 2` (fires when `a = b = 0`). -/
theorem r5step : ∀ c d e, (⟨0, 0, c+1, d, e+1⟩ : Q) [fm]⊢ ⟨0, 2, c, d, e⟩ := by
  intro c d e; rcases d with _ | d <;> rfl

/-! ### Phase A: grind `c` into `d` via `R5,R1,R1` rounds. -/

/-- One `R5,R1,R1` round: `c -= 3`, `d += 2`, `e -= 1`. -/
theorem roundA : ∀ C D E, (⟨0, 0, C+3, D, E+1⟩ : Q) [fm]⊢* ⟨0, 0, C, D+2, E⟩ := by
  intro C D E
  apply stepStar_trans (step_stepStar (r5step (C+2) D E))
  apply stepStar_trans (step_stepStar (r1step 0 1 (C+1) D E))
  exact step_stepStar (r1step 0 0 C (D+1) E)

theorem buildA : ∀ k C D E, (⟨0, 0, C+3*k, D, E+k⟩ : Q) [fm]⊢* ⟨0, 0, C, D+2*k, E⟩ := by
  intro k; induction k with
  | zero =>
    intro C D E
    rw [show C+3*0 = C from by ring, show E+0 = E from by ring, show D+2*0 = D from by ring]
    finish
  | succ k ih =>
    intro C D E
    rw [show C+3*(k+1) = (C+3*k)+3 from by ring, show E+(k+1) = (E+k)+1 from by ring]
    apply stepStar_trans (roundA (C+3*k) D (E+k))
    have h := ih C (D+2) E
    rw [show (D+2)+2*k = D+2*(k+1) from by ring] at h
    exact h

/-- `c ≡ 1` residue tail: from `(0,0,1,2m,g+1)` reach `(4,0,0,2m,g)`. -/
theorem tail1 : ∀ m g, (⟨0, 0, 1, 2*m, g+1⟩ : Q) [fm]⊢⁺ ⟨4, 0, 0, 2*m, g⟩ := by
  intro m g
  apply stepPlus_stepStar_stepPlus (step_stepPlus (r5step 0 (2*m) g))
  apply stepStar_trans (step_stepStar (r2step 0 1 (2*m) g))
  exact step_stepStar (r2step 2 0 (2*m) g)

/-- `c ≡ 2` residue tail: from `(0,0,2,2m,g+1)` reach `(2,0,0,2m+1,g)`. -/
theorem tail2 : ∀ m g, (⟨0, 0, 2, 2*m, g+1⟩ : Q) [fm]⊢⁺ ⟨2, 0, 0, 2*m+1, g⟩ := by
  intro m g
  apply stepPlus_stepStar_stepPlus (step_stepPlus (r5step 1 (2*m) g))
  apply stepStar_trans (step_stepStar (r1step 0 1 0 (2*m) g))
  exact step_stepStar (r2step 0 0 (2*m+1) g)

/-! ### Phase B: drain `d` into `a` via `R3,R2,R2` rounds (`a += 3`, `d -= 1`). -/

theorem buildB : ∀ D A E, (⟨A+1, 0, 0, D, E⟩ : Q) [fm]⊢* ⟨A+1+3*D, 0, 0, 0, E⟩ := by
  intro D; induction D with
  | zero => intro A E; rw [show A+1+3*0 = A+1 from by ring]; finish
  | succ D ih =>
    intro A E
    apply stepStar_trans (step_stepStar (r3step A 0 D E))
    apply stepStar_trans (step_stepStar (r2step A 1 D E))
    apply stepStar_trans (step_stepStar (r2step (A+2) 0 D E))
    have h := ih (A+3) E
    rw [show (A+3)+1+3*D = A+1+3*(D+1) from by ring] at h
    exact h

/-! ### Phase C: convert all of `a` into a fresh `c` via `R4` (`a -= 1`, `c += 2`). -/

theorem buildC : ∀ A C E, (⟨A, 0, C, 0, E⟩ : Q) [fm]⊢* ⟨0, 0, C+2*A, 0, E+A⟩ := by
  intro A; induction A with
  | zero => intro C E; rw [show C+2*0 = C from by ring, show E+0 = E from by ring]; finish
  | succ A ih =>
    intro C E
    apply stepStar_trans (step_stepStar (r4step A C E))
    have h := ih (C+2) (E+1)
    rw [show (C+2)+2*A = C+2*(A+1) from by ring, show (E+1)+A = E+(A+1) from by ring] at h
    exact h

/-! ### Canonical-to-canonical macros. -/

theorem macro1 : ∀ m g,
    (⟨0, 0, 3*m+1, 0, m+1+g⟩ : Q) [fm]⊢⁺ ⟨0, 0, 3*(4*m+2)+2, 0, (4*m+2)+1+(2*m+1+g)⟩ := by
  intro m g
  have h1 := buildA m 1 0 (g+1)
  rw [show (1:ℕ)+3*m = 3*m+1 from by ring, show (g+1)+m = m+1+g from by ring,
      show (0:ℕ)+2*m = 2*m from by ring] at h1
  have h2 := tail1 m g
  have h3 := buildB (2*m) 3 g
  rw [show (3:ℕ)+1+3*(2*m) = 6*m+4 from by ring] at h3
  have h4 := buildC (6*m+4) 0 g
  rw [show (0:ℕ)+2*(6*m+4) = 3*(4*m+2)+2 from by ring,
      show g+(6*m+4) = (4*m+2)+1+(2*m+1+g) from by ring] at h4
  exact stepStar_stepPlus_stepPlus h1 (stepPlus_stepStar_stepPlus h2 (stepStar_trans h3 h4))

theorem macro2 : ∀ m g,
    (⟨0, 0, 3*m+2, 0, m+1+g⟩ : Q) [fm]⊢⁺ ⟨0, 0, 3*(4*m+3)+1, 0, (4*m+3)+1+(2*m+1+g)⟩ := by
  intro m g
  have h1 := buildA m 2 0 (g+1)
  rw [show (2:ℕ)+3*m = 3*m+2 from by ring, show (g+1)+m = m+1+g from by ring,
      show (0:ℕ)+2*m = 2*m from by ring] at h1
  have h2 := tail2 m g
  have h3 := buildB (2*m+1) 1 g
  rw [show (1:ℕ)+1+3*(2*m+1) = 6*m+5 from by ring] at h3
  have h4 := buildC (6*m+5) 0 g
  rw [show (0:ℕ)+2*(6*m+5) = 3*(4*m+3)+1 from by ring,
      show g+(6*m+5) = (4*m+3)+1+(2*m+1+g) from by ring] at h4
  exact stepStar_stepPlus_stepPlus h1 (stepPlus_stepStar_stepPlus h2 (stepStar_trans h3 h4))

/-! ### Non-halting. -/

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨0, 0, 2, 0, 1⟩ : Q)) (by execute fm 1)
  apply progress_nonhalt (P := fun q ↦
    (∃ m g, q = (⟨0, 0, 3*m+1, 0, m+1+g⟩ : Q)) ∨ (∃ m g, q = (⟨0, 0, 3*m+2, 0, m+1+g⟩ : Q)))
  · rintro q (⟨m, g, rfl⟩ | ⟨m, g, rfl⟩)
    · exact ⟨_, Or.inr ⟨4*m+2, 2*m+1+g, rfl⟩, macro1 m g⟩
    · exact ⟨_, Or.inl ⟨4*m+3, 2*m+1+g, rfl⟩, macro2 m g⟩
  · exact Or.inr ⟨0, 0, rfl⟩

end Sz23_694_unofficial_494
