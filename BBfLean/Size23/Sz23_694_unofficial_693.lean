import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #693: [99/35, 5/66, 7/3, 4/7, 105/2]

Vector representation:
```
 0  2 -1 -1  1
-1 -1  1  0 -1
 0 -1  0  1  0
 2  0  0 -1  0
-1  1  1  1  0
```

This Fractran program doesn't halt.

The orbit visits canonical states `(0, 0, 0, D, e)` with `D = e + 1 + s` for some slack
`s ≥ 0`, where the "size" register is `e` and it evolves by the deterministic, strictly
increasing recurrence `e ↦ ⌊3e/2⌋ + 1`. Each macro first drains `d` into `a` (via `R4`,
giving `a = 2D`), then repeatedly runs the super-round `R5,R1,R2,R2,R2` which turns
`(a+4, 0, c, 0, e+2)` into `(a, 0, c+3, 0, e)` — draining the size `e` by 2 and `a` by 4
while growing `c` by 3 per round. A short parity-specific opening then handles the last
unit of `e` (even `e` via `R5,R1`, odd `e` via `R5,R1,R2,R2`), a drain cycle empties the
remaining `a`, and the grind `R3,R1` transfers `c` into `e` and `b`. A final `R3` chain
empties `b` into `d`, producing the next canonical state: even `e = 2m ↦ (0,0,0,3m+3,3m+1)`,
odd `e = 2m+1 ↦ (0,0,0,3m+3,3m+2)`. This machine shares the exact `⌊3·/2⌋+1` index map with
the #532/#513 cluster, but the rule priorities and register roles differ (the size lives in
`e`, the fuel in `d`), so the phases were re-derived directly. Since every canonical state
maps totally to a strictly larger canonical state, the machine never halts.

Author: Claude (Opus 4.8)
Tokens used: 108104
-/

namespace Sz23_694_unofficial_693

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a, b+2, c, d, e+1⟩
  | ⟨a+1, b+1, c, d, e+1⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c+1, d+1, e⟩
  | _ => none

/-! ## Atomic step lemmas -/

/-- `R4`: drain one unit of `d` into `a`. -/
theorem sR4 : ∀ a d e, (⟨a, 0, 0, d+1, e⟩ : Q) [fm]⊢ ⟨a+2, 0, 0, d, e⟩ := by
  intro a d e; rcases a with _ | a <;> rcases e with _ | e <;> rfl

/-- One super-round `R5,R1,R2,R2,R2`: `(a+4,0,c,0,e+2) ⊢* (a,0,c+3,0,e)`. -/
theorem sround : ∀ a c e, (⟨a+4, 0, c, 0, e+2⟩ : Q) [fm]⊢* ⟨a, 0, c+3, 0, e⟩ := by
  intro a c e; execute fm 5

/-- Even opening `R5,R1`: `(a+1,0,c,0,0) ⊢* (a,3,c,0,1)`. -/
theorem sEvenOpen : ∀ a c, (⟨a+1, 0, c, 0, 0⟩ : Q) [fm]⊢* ⟨a, 3, c, 0, 1⟩ := by
  intro a c; execute fm 2

/-- Odd opening `R5,R1,R2,R2`: `(a+3,0,c,0,1) ⊢* (a,1,c+2,0,0)`. -/
theorem sOddOpen : ∀ a c, (⟨a+3, 0, c, 0, 1⟩ : Q) [fm]⊢* ⟨a, 1, c+2, 0, 0⟩ := by
  intro a c; execute fm 4

/-! ## Phase lemmas -/

/-- Phase A: `R4` chain drains `d` into `a` (each unit adds 2 to `a`). -/
theorem phaseA : ∀ d a e, (⟨a, 0, 0, d, e⟩ : Q) [fm]⊢* ⟨a + 2*d, 0, 0, 0, e⟩ := by
  intro d
  induction' d with d ih <;> intro a e
  · finish
  · have h := sR4 a d e
    have ih2 := ih (a+2) e
    rw [show (a+2) + 2*d = a + 2*(d+1) from by ring] at ih2
    exact stepStar_trans (step_stepStar h) ih2

/-- Bulk of `j` super-rounds. -/
theorem bulk : ∀ j a c e, (⟨a + 4*j, 0, c, 0, e + 2*j⟩ : Q) [fm]⊢* ⟨a, 0, c + 3*j, 0, e⟩ := by
  intro j
  induction' j with j ih <;> intro a c e
  · finish
  · rw [show a + 4*(j+1) = (a + 4*j) + 4 from by ring,
        show e + 2*(j+1) = (e + 2*j) + 2 from by ring,
        show c + 3*(j+1) = (c+3) + 3*j from by ring]
    exact stepStar_trans (sround (a + 4*j) c (e + 2*j)) (ih a (c+3) e)

/-- Even a-drain via `R2,R3,R1` cycles: `(a+1,3,c,0,1) ⊢* (0,2,c+1,0,0)`. -/
theorem evenADrain : ∀ a c, (⟨a+1, 3, c, 0, 1⟩ : Q) [fm]⊢* ⟨0, 2, c+1, 0, 0⟩ := by
  intro a
  induction' a with a ih <;> intro c
  · execute fm 1
  · have h3 : (⟨a+2, 3, c, 0, 1⟩ : Q) [fm]⊢* ⟨a+1, 3, c, 0, 1⟩ := by execute fm 3
    exact stepStar_trans h3 (ih c)

/-- Odd a-drain via `R3,R1,R2` cycles: `(a,1,c+1,0,0) ⊢* (0,1,c+1,0,0)`. -/
theorem oddDrain : ∀ a c, (⟨a, 1, c+1, 0, 0⟩ : Q) [fm]⊢* ⟨0, 1, c+1, 0, 0⟩ := by
  intro a
  induction' a with a ih <;> intro c
  · finish
  · have h3 : (⟨a+1, 1, c+1, 0, 0⟩ : Q) [fm]⊢* ⟨a, 1, c+1, 0, 0⟩ := by execute fm 3
    exact stepStar_trans h3 (ih c)

/-- Grind `R3,R1`: transfer `c` into `b` and `e`. -/
theorem grind : ∀ c b e, (⟨0, b+1, c, 0, e⟩ : Q) [fm]⊢* ⟨0, b+1+c, 0, 0, e+c⟩ := by
  intro c
  induction' c with c ih <;> intro b e
  · finish
  · have h2 : (⟨0, b+1, c+1, 0, e⟩ : Q) [fm]⊢* ⟨0, b+2, c, 0, e+1⟩ := by execute fm 2
    have ih2 := ih (b+1) (e+1)
    rw [show b+1+(c+1) = (b+1)+1+c from by ring, show e+(c+1) = (e+1)+c from by ring]
    exact stepStar_trans h2 ih2

/-- `R3` chain: drain `b` into `d`. -/
theorem bDrain : ∀ b d e, (⟨0, b, 0, d, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, d+b, e⟩ := by
  intro b
  induction' b with b ih <;> intro d e
  · finish
  · have h1 : (⟨0, b+1, 0, d, e⟩ : Q) [fm]⊢ ⟨0, b, 0, d+1, e⟩ := by
      rcases d with _ | d <;> rcases e with _ | e <;> rfl
    have ih2 := ih (d+1) e
    rw [show d+(b+1) = (d+1)+b from by ring]
    exact stepStar_trans (step_stepStar h1) ih2

/-! ## Macros -/

/-- Even-`e` macro: `(0,0,0,2m+1+s,2m) ⊢* (0,0,0,3m+3,3m+1)`. -/
theorem evenMacro : ∀ m s, (⟨0, 0, 0, 2*m+1+s, 2*m⟩ : Q) [fm]⊢* ⟨0, 0, 0, 3*m+3, 3*m+1⟩ := by
  intro m s
  have h1 := phaseA (2*m+1+s) 0 (2*m)
  rw [show (0:ℕ) + 2*(2*m+1+s) = (2+2*s) + 4*m from by ring] at h1
  have h2 := bulk m (2+2*s) 0 0
  rw [show (0:ℕ) + 2*m = 2*m from by ring, show (0:ℕ) + 3*m = 3*m from by ring] at h2
  have h3 := sEvenOpen (1+2*s) (3*m)
  rw [show (1+2*s) + 1 = 2+2*s from by ring] at h3
  have h4 := evenADrain (2*s) (3*m)
  rw [show 2*s+1 = 1+2*s from by ring] at h4
  have h5 := grind (3*m+1) 1 0
  rw [show 1+1+(3*m+1) = 3*m+3 from by ring, show (0:ℕ)+(3*m+1) = 3*m+1 from by ring] at h5
  have h6 := bDrain (3*m+3) 0 (3*m+1)
  rw [show (0:ℕ)+(3*m+3) = 3*m+3 from by ring] at h6
  exact stepStar_trans h1 (stepStar_trans h2 (stepStar_trans h3
    (stepStar_trans h4 (stepStar_trans h5 h6))))

/-- Odd-`e` macro: `(0,0,0,2m+2+s,2m+1) ⊢* (0,0,0,3m+3,3m+2)`. -/
theorem oddMacro : ∀ m s, (⟨0, 0, 0, 2*m+2+s, 2*m+1⟩ : Q) [fm]⊢* ⟨0, 0, 0, 3*m+3, 3*m+2⟩ := by
  intro m s
  have h1 := phaseA (2*m+2+s) 0 (2*m+1)
  rw [show (0:ℕ) + 2*(2*m+2+s) = (4+2*s) + 4*m from by ring] at h1
  have h2 := bulk m (4+2*s) 0 1
  rw [show (1:ℕ) + 2*m = 2*m+1 from by ring, show (0:ℕ) + 3*m = 3*m from by ring] at h2
  have h3 := sOddOpen (1+2*s) (3*m)
  rw [show (1+2*s) + 3 = 4+2*s from by ring] at h3
  have h4 := oddDrain (1+2*s) (3*m+1)
  rw [show 3*m+1+1 = 3*m+2 from by ring] at h4
  have h5 := grind (3*m+2) 0 0
  rw [show 0+1+(3*m+2) = 3*m+3 from by ring, show (0:ℕ)+(3*m+2) = 3*m+2 from by ring] at h5
  have h6 := bDrain (3*m+3) 0 (3*m+2)
  rw [show (0:ℕ)+(3*m+3) = 3*m+3 from by ring] at h6
  exact stepStar_trans h1 (stepStar_trans h2 (stepStar_trans h3
    (stepStar_trans h4 (stepStar_trans h5 h6))))

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨0, 0, 0, 3, 1⟩) (by execute fm 5)
  apply progress_nonhalt (fun q => ∃ e s, 1 ≤ e ∧ q = (⟨0, 0, 0, e+1+s, e⟩ : Q))
  · rintro q ⟨e, s, he, rfl⟩
    obtain ⟨m, hm | hm⟩ : ∃ m, e = 2*m ∨ e = 2*m + 1 := ⟨e/2, by omega⟩
    · subst hm
      refine ⟨⟨0, 0, 0, 3*m+3, 3*m+1⟩, ⟨3*m+1, 1, by omega, by ring_nf⟩, ?_⟩
      exact stepStar_stepPlus (evenMacro m s)
        (by intro h; simp only [Prod.mk.injEq] at h; omega)
    · subst hm
      refine ⟨⟨0, 0, 0, 3*m+3, 3*m+2⟩, ⟨3*m+2, 0, by omega, by ring_nf⟩, ?_⟩
      have h := oddMacro m s
      rw [show 2*m+1+1+s = 2*m+2+s from by ring] at h
      exact stepStar_stepPlus h (by intro h; simp only [Prod.mk.injEq] at h; omega)
  · exact ⟨1, 1, by omega, by ring_nf⟩

end Sz23_694_unofficial_693
