import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #197: [16/15, 3/154, 35/2, 11/5, 15/7]

Vector representation:
```
 4 -1 -1  0  0
-1  1  0 -1 -1
-1  0  1  1  0
 0  0 -1  0  1
 0  1  1 -1  0
```

This Fractran program doesn't halt.

After a 151-step bootstrap the orbit enters the canonical family
`C(Q,s) = (4Q+8, 0, 0, Q+s+3, 0)` (a "peak" state with `a = 4q`, `d = g`, where
`q = Q+2` and `g = q+1+s`). Each macro runs four phases — an `R3` up-diagonal that
moves `a` into `c,d`, an `R4` drain of `c` into `e`, an `R5/R1/R2` odometer descent
that removes `5` from `d` and `4` from `e` per unit (so `e = 4q` is consumed in
exactly `q` units, leaving `d = g-q = s+1`), and an `R3/R1` growth chain that drains
`b = 4q` back into `a`. The net effect is the clean affine odometer
`C(Q,s) ⊢⁺ C(3Q+5, Q+s)`, i.e. `a` triples (`a' = 3a+4`) while `g` accumulates
(`g' = g+3q-1`). Since `g-q = s+1 ≥ 1` is preserved (`s' = Q+s`), the descent always
fires and the machine never halts.

Author: Claude Code (Opus 4.8)
Tokens used: 141726
-/

namespace Sz23_694_unofficial_197

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+4, b, c, d, e⟩
  | ⟨a+1, b, c, d+1, e+1⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+1, d+1, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+1, c+1, d, e⟩
  | _ => none

/-- Phase 0 (`R3` chain): moves all of `a` into `c` and `d`. -/
theorem phase0 : ∀ a c d, (⟨a, 0, c, d, 0⟩ : Q) [fm]⊢* ⟨0, 0, c + a, d + a, 0⟩ := by
  intro a; induction a with
  | zero => intro c d; rw [show c + 0 = c from by ring, show d + 0 = d from by ring]; exists 0
  | succ a ih =>
    intro c d
    step fm
    apply stepStar_trans (ih (c + 1) (d + 1))
    rw [show (c + 1) + a = c + (a + 1) from by ring,
        show (d + 1) + a = d + (a + 1) from by ring]; finish

/-- Phase 1 (`R4` chain): drains `c` into `e`. -/
theorem phase1 : ∀ c d e, (⟨0, 0, c, d, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, d, e + c⟩ := by
  intro c; induction c with
  | zero => intro d e; rw [show e + 0 = e from by ring]; exists 0
  | succ c ih =>
    intro d e
    step fm
    apply stepStar_trans (ih d (e + 1))
    rw [show (e + 1) + c = e + (c + 1) from by ring]; finish

/-- Phase 2 (odometer descent): each unit (`R5,R1,R2,R2,R2,R2`) removes `5` from `d`
and `4` from `e`, adding `4` to `b`. -/
theorem phase2 : ∀ m B D E,
    (⟨0, B, 0, D + 5 * m, E + 4 * m⟩ : Q) [fm]⊢* ⟨0, B + 4 * m, 0, D, E⟩ := by
  intro m; induction m with
  | zero =>
    intro B D E
    rw [show D + 5 * 0 = D from by ring, show E + 4 * 0 = E from by ring,
        show B + 4 * 0 = B from by ring]; exists 0
  | succ m ih =>
    intro B D E
    rw [show D + 5 * (m + 1) = (D + 5 * m) + 5 from by ring,
        show E + 4 * (m + 1) = (E + 4 * m) + 4 from by ring]
    step fm; step fm; step fm; step fm; step fm; step fm
    apply stepStar_trans (ih (B + 4) D E)
    rw [show (B + 4) + 4 * m = B + 4 * (m + 1) from by ring]; finish

/-- Phase 4 (`R3/R1` growth chain): drains `b` into `a` (and grows `d`). -/
theorem phase4 : ∀ B a d,
    (⟨a + 1, B, 0, d, 0⟩ : Q) [fm]⊢* ⟨a + 1 + 3 * B, 0, 0, d + B, 0⟩ := by
  intro B; induction B with
  | zero =>
    intro a d
    rw [show a + 1 + 3 * 0 = a + 1 from by ring, show d + 0 = d from by ring]; exists 0
  | succ B ih =>
    intro a d
    step fm; step fm
    apply stepStar_trans (ih (a + 3) (d + 1))
    rw [show (a + 3) + 1 + 3 * B = a + 1 + 3 * (B + 1) from by ring,
        show (d + 1) + B = d + (B + 1) from by ring]; finish

/-- Canonical macro: `C(N,s) ⊢⁺ C(3N+5, N+s)`. -/
theorem macroStep (N s : ℕ) :
    (⟨4 * N + 8, 0, 0, N + s + 3, 0⟩ : Q) [fm]⊢⁺
      ⟨4 * (3 * N + 5) + 8, 0, 0, (3 * N + 5) + (N + s) + 3, 0⟩ := by
  have h0 : (⟨4 * N + 8, 0, 0, N + s + 3, 0⟩ : Q) [fm]⊢* ⟨0, 0, 4 * N + 8, 5 * N + s + 11, 0⟩ := by
    have h := phase0 (4 * N + 8) 0 (N + s + 3)
    rwa [show (0 : ℕ) + (4 * N + 8) = 4 * N + 8 from by ring,
         show (N + s + 3) + (4 * N + 8) = 5 * N + s + 11 from by ring] at h
  have h1 : (⟨0, 0, 4 * N + 8, 5 * N + s + 11, 0⟩ : Q) [fm]⊢* ⟨0, 0, 0, 5 * N + s + 11, 4 * N + 8⟩ := by
    have h := phase1 (4 * N + 8) (5 * N + s + 11) 0
    rwa [show (0 : ℕ) + (4 * N + 8) = 4 * N + 8 from by ring] at h
  have h2 : (⟨0, 0, 0, 5 * N + s + 11, 4 * N + 8⟩ : Q) [fm]⊢* ⟨0, 4 * N + 8, 0, s + 1, 0⟩ := by
    have h := phase2 (N + 2) 0 (s + 1) 0
    rwa [show (s + 1) + 5 * (N + 2) = 5 * N + s + 11 from by ring,
         show (0 : ℕ) + 4 * (N + 2) = 4 * N + 8 from by ring] at h
  have h3 : (⟨0, 4 * N + 8, 0, s + 1, 0⟩ : Q) [fm]⊢⁺ ⟨4, 4 * N + 8, 0, s, 0⟩ := by
    step fm; step fm; finish
  have h4 : (⟨4, 4 * N + 8, 0, s, 0⟩ : Q) [fm]⊢* ⟨12 * N + 28, 0, 0, 4 * N + s + 8, 0⟩ := by
    have h := phase4 (4 * N + 8) 3 s
    rwa [show 3 + 1 + 3 * (4 * N + 8) = 12 * N + 28 from by ring,
         show s + (4 * N + 8) = 4 * N + s + 8 from by ring] at h
  have hall := stepStar_stepPlus_stepPlus h0
    (stepStar_stepPlus_stepPlus h1
      (stepStar_stepPlus_stepPlus h2
        (stepPlus_stepStar_stepPlus h3 h4)))
  rwa [show 12 * N + 28 = 4 * (3 * N + 5) + 8 from by ring,
       show 4 * N + s + 8 = (3 * N + 5) + (N + s) + 3 from by ring] at hall

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨60, 0, 0, 19, 0⟩) (by execute fm 151)
  apply progress_nonhalt_simple (fm := fm) (A := ℕ × ℕ)
    (fun p ↦ (⟨4 * p.1 + 8, 0, 0, p.1 + p.2 + 3, 0⟩ : Q)) (13, 3)
  intro p
  exact ⟨(3 * p.1 + 5, p.1 + p.2), macroStep p.1 p.2⟩

end Sz23_694_unofficial_197
