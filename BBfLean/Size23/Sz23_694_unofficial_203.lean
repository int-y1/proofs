import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #203: [198/35, 275/39, 7/3, 13/11, 15/2]

Vector representation:
```
 1  2 -1 -1  1  0
 0 -1  2  0  1 -1
 0 -1  0  1  0  0
 0  0  0  0 -1  1
-1  1  1  0  0  0
```

This Fractran program doesn't halt.

The orbit passes through a one-parameter-family of canonical states
`Cf m g = (2m+1, 0, 0, m+2g, 0, 2m+g)` (registers `b=c=e=0`), with `c₀ = Cf 0 0`.
The single linear invariant `3a+2b+c+2d-4e-4f = 3` pins the family: writing `a = 2m+1`
(the growing register `a` is always odd) and `f = 2m+g` forces `d = m+2g`. From `Cf m g`
the machine runs a fixed macro — one `R5`, then a two-counter drain of `(d,f)` using only
`R1`/`R2` (governed by the conserved quantities `c+2f-d` and `b+2d-f`), then `R3`/`R1`,
`R3`, `R4` cleanup phases — and lands on `Cf (3m+g) (g+1)`. Since the map `(m,g) ↦ (3m+g, g+1)`
is total on `ℕ × ℕ`, the machine never halts (`f` grows like `(3ⁿ-1)/2`).

Author: Claude (Opus 4.8)
Tokens used: 165727
-/

namespace Sz23_694_unofficial_203

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b, c+1, d+1, e, f⟩ => some ⟨a+1, b+2, c, d, e+1, f⟩
  | ⟨a, b+1, c, d, e, f+1⟩ => some ⟨a, b, c+2, d, e+1, f⟩
  | ⟨a, b+1, c, d, e, f⟩ => some ⟨a, b, c, d+1, e, f⟩
  | ⟨a, b, c, d, e+1, f⟩ => some ⟨a, b, c, d, e, f+1⟩
  | ⟨a+1, b, c, d, e, f⟩ => some ⟨a, b+1, c+1, d, e, f⟩
  | _ => none

/-- Canonical family. `a` is always odd (`2m+1`); `d = m+2g`, `f = 2m+g`. -/
def Cf (m g : ℕ) : Q := ⟨2*m+1, 0, 0, m+2*g, 0, 2*m+g⟩

/-- The `(d,f)` drain: only `R1`/`R2` fire, with conserved quantities `b+2d-f = K`
and `c+2f-d = L`. Reaches `d=f=0` at `(A+D, K, L, 0, E+D+F, 0)`. -/
theorem drain (K L : ℕ) (hK : 1 ≤ K) :
    ∀ N D F A B c E, D + F = N → B + 2*D = F + K → c + 2*F = D + L → 3*D + 2 ≤ L + 2*K →
      (⟨A, B, c, D, E, F⟩ : Q) [fm]⊢* ⟨A + D, K, L, 0, E + D + F, 0⟩ := by
  intro N
  induction' N using Nat.strongRecOn with N IH
  intro D F A B c E hN h1 h2 h3
  rcases D with _ | D'
  · rcases F with _ | F'
    · -- base: D = 0, F = 0
      have hBK : B = K := by omega
      have hcL : c = L := by omega
      subst hBK; subst hcL
      finish
    · -- D = 0, F = F'+1: rule R2
      rcases B with _ | B'
      · omega
      · step fm
        have key := IH (0 + F') (by omega) 0 F' A B' (c+2) (E+1) rfl (by omega) (by omega) (by omega)
        rw [show E + 0 + (F'+1) = (E+1) + 0 + F' from by ring]
        exact key
  · rcases c with _ | c'
    · -- D = D'+1, c = 0: rule R2
      rcases F with _ | F'
      · omega
      · rcases B with _ | B'
        · omega
        · step fm
          have key := IH ((D'+1) + F') (by omega) (D'+1) F' A B' 2 (E+1) rfl (by omega) (by omega) (by omega)
          rw [show E + (D'+1) + (F'+1) = (E+1) + (D'+1) + F' from by ring]
          exact key
    · -- D = D'+1, c = c'+1: rule R1
      step fm
      have key := IH (D' + F) (by omega) D' F (A+1) (B+2) c' (E+1) rfl (by omega) (by omega) (by omega)
      rw [show A + (D'+1) = (A+1) + D' from by ring, show E + (D'+1) + F = (E+1) + D' + F from by ring]
      exact key

/-- `R3`/`R1` phase: drain register `c` (moving it into `a`, `b`, `e`). -/
theorem p5 : ∀ C A B E, (⟨A, B+1, C, 0, E, 0⟩ : Q) [fm]⊢* ⟨A+C, B+1+C, 0, 0, E+C, 0⟩ := by
  intro C; induction' C with C ih <;> intro A B E
  · finish
  · step fm
    step fm
    have := ih (A+1) (B+1) (E+1)
    rw [show A+(C+1) = (A+1)+C from by ring, show B+1+(C+1) = (B+1)+1+C from by ring,
        show E+(C+1) = (E+1)+C from by ring]
    exact this

/-- `R3` phase: drain register `b` into `d`. -/
theorem p6 : ∀ B A d E, (⟨A, B, 0, d, E, 0⟩ : Q) [fm]⊢* ⟨A, 0, 0, d+B, E, 0⟩ := by
  intro B; induction' B with B ih <;> intro A d E
  · finish
  · step fm
    have := ih A (d+1) E
    rw [show d+(B+1) = (d+1)+B from by ring]
    exact this

/-- `R4` phase: drain register `e` into `f`. -/
theorem p7 : ∀ E A d f, (⟨A, 0, 0, d, E, f⟩ : Q) [fm]⊢* ⟨A, 0, 0, d, 0, f+E⟩ := by
  intro E; induction' E with E ih <;> intro A d f
  · finish
  · step fm
    have := ih A d (f+1)
    rw [show f+(E+1) = (f+1)+E from by ring]
    exact this

/-- The canonical → canonical macro. -/
theorem macroStep (m g : ℕ) : (Cf m g) [fm]⊢⁺ (Cf (3*m+g) (g+1)) := by
  simp only [Cf]
  -- R5
  step fm
  -- drain (d,f) with K = 3g+1, L = 3m+1
  refine stepStar_trans
    (drain (3*g+1) (3*m+1) (by omega) ((m+2*g)+(2*m+g)) (m+2*g) (2*m+g) (2*m) 1 1 0
      rfl (by ring) (by ring) (by omega)) ?_
  rw [show (⟨2*m + (m+2*g), 3*g+1, 3*m+1, 0, 0 + (m+2*g) + (2*m+g), 0⟩ : Q)
        = ⟨3*m+2*g, 3*g+1, 3*m+1, 0, 3*m+3*g, 0⟩ from by
        simp only [Prod.mk.injEq, and_true, true_and]; omega]
  -- p5: drain c
  refine stepStar_trans (p5 (3*m+1) (3*m+2*g) (3*g) (3*m+3*g)) ?_
  rw [show (⟨3*m+2*g + (3*m+1), 3*g+1 + (3*m+1), 0, 0, 3*m+3*g + (3*m+1), 0⟩ : Q)
        = ⟨6*m+2*g+1, 3*m+3*g+2, 0, 0, 6*m+3*g+1, 0⟩ from by
        simp only [Prod.mk.injEq, and_true, true_and]; omega]
  -- p6: drain b into d
  refine stepStar_trans (p6 (3*m+3*g+2) (6*m+2*g+1) 0 (6*m+3*g+1)) ?_
  rw [show (⟨6*m+2*g+1, 0, 0, 0 + (3*m+3*g+2), 6*m+3*g+1, 0⟩ : Q)
        = ⟨6*m+2*g+1, 0, 0, 3*m+3*g+2, 6*m+3*g+1, 0⟩ from by
        simp only [Prod.mk.injEq, and_true, true_and]; omega]
  -- p7: drain e into f
  refine stepStar_trans (p7 (6*m+3*g+1) (6*m+2*g+1) (3*m+3*g+2) 0) ?_
  rw [show (⟨6*m+2*g+1, 0, 0, 3*m+3*g+2, 0, 0 + (6*m+3*g+1)⟩ : Q)
        = (Cf (3*m+g) (g+1)) from by simp only [Cf, Prod.mk.injEq, true_and]; omega]
  finish

theorem nonhalt : ¬halts fm c₀ := by
  have h : c₀ = Cf 0 0 := by simp only [c₀, Cf]
  rw [h]
  exact progress_nonhalt_simple (fun i => Cf i.1 i.2) (0, 0)
    (fun i => ⟨(3*i.1+i.2, i.2+1), macroStep i.1 i.2⟩)

end Sz23_694_unofficial_203
