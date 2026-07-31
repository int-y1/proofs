import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #288: [35/6, 3025/2, 4/77, 3/5, 7/33]

Vector representation:
```
-1 -1  1  1  0
-1  0  2  0  2
 2  0  0 -1 -1
 0  1 -1  0  0
 0 -1  0  1 -1
```

This Fractran program doesn't halt. The reachable orbit passes through canonical
states `(0,0,C,0,E)` and each such state reaches the next canonical state via a
clean piecewise-affine macro `C ↦ 3C+1`, `E ↦ E+C+1`. The register `C` is first
poured into `b` (rule R4), then a `b`/`e` race (super-rounds R1,R1,R3) drains `b`
into `c` and `d`, and finally a `d`-drain (rounds R2,R2,R3) grows `c` and `e`. The
invariant `2E ≥ C+3` is preserved (`2E' = 2E+2C+2 ≥ C'+4`) and guarantees the
`b`-drain always finishes before `e` runs out, so no halting state (`e = 0` with
`b ≥ 1`) is ever reached. Both parities of `C` are covered (even `C` leaves a
leftover `b = 1` handled by one extra R1,R2,R3 round). Since `C` grows without
bound the orbit never terminates.

Author: Claude Code (Opus 4.8)
Tokens used: 114052
-/

namespace Sz23_694_unofficial_288

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c+1, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+2, d, e+2⟩
  | ⟨a, b, c, d+1, e+1⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a, b+1, c, d, e+1⟩ => some ⟨a, b, c, d+1, e⟩
  | _ => none

/-! ## Phase lemmas -/

/-- Phase A: pour all of `c` into `b` via R4. -/
theorem phaseA : ∀ (C b e : ℕ), ((0,b,C,0,e):Q) [fm]⊢* (0,b+C,0,0,e) := by
  intro C; induction' C with C ih <;> intro b e
  · finish
  · step fm
    rw [show b+(C+1) = (b+1)+C from by ring]
    exact ih (b+1) e

/-- Phase B: opening R5,R3 turning `(0,B+1,0,0,E+2)` into `(2,B,0,0,E)`. -/
theorem phaseB (B E : ℕ) : ((0,B+1,0,0,E+2):Q) [fm]⊢* (2,B,0,0,E) := by
  step fm; step fm; finish

/-- Phase C: `j` super-rounds (R1,R1,R3), each removing 2 from `b`, adding 2 to `c`,
1 to `d`, removing 1 from `e`. Peels `2*j` off `b`, leaving `b0`. -/
theorem phaseC : ∀ (j b0 c d e0 : ℕ),
    ((2, b0+2*j, c, d, e0+j):Q) [fm]⊢* (2, b0, c+2*j, d+j, e0) := by
  intro j; induction' j with j ih <;> intro b0 c d e0
  · finish
  · rw [show b0+2*(j+1) = (b0+2*j)+1+1 from by ring,
        show e0+(j+1) = (e0+j)+1 from by ring]
    step fm; step fm; step fm
    rw [show c+2*(j+1) = (c+2)+2*j from by ring,
        show d+(j+1) = (d+1)+j from by ring]
    exact ih b0 (c+2) (d+1) e0

/-- Leftover round for even `C`: consume the last `b = 1`. -/
theorem phaseLeftover (c d e : ℕ) : ((2,1,c,d,e):Q) [fm]⊢* (2,0,c+3,d,e+1) := by
  step fm; step fm; step fm; finish

/-- Phase D: `d` rounds (R2,R2,R3), each adding 4 to `c`, 3 to `e`, removing 1 from `d`. -/
theorem phaseD : ∀ (d c e : ℕ), ((2,0,c,d,e):Q) [fm]⊢* (2,0,c+4*d,0,e+3*d) := by
  intro d; induction' d with d ih <;> intro c e
  · finish
  · step fm; step fm; step fm
    rw [show c+4*(d+1) = (c+4)+4*d from by ring,
        show e+3*(d+1) = (e+3)+3*d from by ring]
    exact ih (c+4) (e+3)

/-- Final two R2 steps closing on the next canonical state. -/
theorem phaseFinal (c e : ℕ) : ((2,0,c,0,e):Q) [fm]⊢* (0,0,c+4,0,e+4) := by
  step fm; step fm; finish

/-! ## Canonical → canonical macros -/

/-- Odd `C = 2k+1`, `E = k+2+g`. -/
theorem macroOdd (k g : ℕ) :
    ((0,0,2*k+1,0,k+2+g):Q) [fm]⊢⁺ (0,0,6*k+4,0,3*k+4+g) := by
  have hA : ((0,0,2*k+1,0,k+2+g):Q) [fm]⊢* (0,2*k+1,0,0,k+2+g) := by
    have h := phaseA (2*k+1) 0 (k+2+g); rwa [Nat.zero_add] at h
  have hB : ((0,2*k+1,0,0,k+2+g):Q) [fm]⊢* (2,2*k,0,0,k+g) := by
    have h := phaseB (2*k) (k+g)
    rw [show (k+g)+2 = k+2+g from by ring] at h; exact h
  have hC : ((2,2*k,0,0,k+g):Q) [fm]⊢* (2,0,2*k,k,g) := by
    have h := phaseC k 0 0 0 g
    simp only [Nat.zero_add] at h
    rw [show g+k = k+g from by ring] at h; exact h
  have hD : ((2,0,2*k,k,g):Q) [fm]⊢* (2,0,6*k,0,g+3*k) := by
    have h := phaseD k (2*k) g
    rw [show 2*k+4*k = 6*k from by ring] at h; exact h
  have hF : ((2,0,6*k,0,g+3*k):Q) [fm]⊢* (0,0,6*k+4,0,3*k+4+g) := by
    have h := phaseFinal (6*k) (g+3*k)
    rw [show (g+3*k)+4 = 3*k+4+g from by ring] at h; exact h
  have hall := stepStar_trans hA (stepStar_trans hB (stepStar_trans hC (stepStar_trans hD hF)))
  exact stepStar_stepPlus hall (by intro h; simp only [Prod.mk.injEq] at h; omega)

/-- Even `C = 2k+2`, `E = k+3+g`. -/
theorem macroEven (k g : ℕ) :
    ((0,0,2*k+2,0,k+3+g):Q) [fm]⊢⁺ (0,0,6*k+7,0,3*k+6+g) := by
  have hA : ((0,0,2*k+2,0,k+3+g):Q) [fm]⊢* (0,2*k+2,0,0,k+3+g) := by
    have h := phaseA (2*k+2) 0 (k+3+g); rwa [Nat.zero_add] at h
  have hB : ((0,2*k+2,0,0,k+3+g):Q) [fm]⊢* (2,2*k+1,0,0,k+1+g) := by
    have h := phaseB (2*k+1) (k+1+g)
    rw [show (2*k+1)+1 = 2*k+2 from by ring, show (k+1+g)+2 = k+3+g from by ring] at h
    exact h
  have hC : ((2,2*k+1,0,0,k+1+g):Q) [fm]⊢* (2,1,2*k,k,1+g) := by
    have h := phaseC k 1 0 0 (1+g)
    simp only [Nat.zero_add] at h
    rw [show 1+2*k = 2*k+1 from by ring, show (1+g)+k = k+1+g from by ring] at h
    exact h
  have hL : ((2,1,2*k,k,1+g):Q) [fm]⊢* (2,0,2*k+3,k,g+2) := by
    have h := phaseLeftover (2*k) k (1+g)
    rw [show (1+g)+1 = g+2 from by ring] at h; exact h
  have hD : ((2,0,2*k+3,k,g+2):Q) [fm]⊢* (2,0,6*k+3,0,g+3*k+2) := by
    have h := phaseD k (2*k+3) (g+2)
    rw [show (2*k+3)+4*k = 6*k+3 from by ring, show (g+2)+3*k = g+3*k+2 from by ring] at h
    exact h
  have hF : ((2,0,6*k+3,0,g+3*k+2):Q) [fm]⊢* (0,0,6*k+7,0,3*k+6+g) := by
    have h := phaseFinal (6*k+3) (g+3*k+2)
    rw [show (6*k+3)+4 = 6*k+7 from by ring, show (g+3*k+2)+4 = 3*k+6+g from by ring] at h
    exact h
  have hall := stepStar_trans hA (stepStar_trans hB (stepStar_trans hC
    (stepStar_trans hL (stepStar_trans hD hF))))
  exact stepStar_stepPlus hall (by intro h; simp only [Prod.mk.injEq] at h; omega)

/-! ## Main theorem -/

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (0,0,7,0,5)) (by execute fm 10)
  apply progress_nonhalt (fm := fm)
    (P := fun q ↦ ∃ C E, q = ((0,0,C,0,E):Q) ∧ 2*E ≥ C+3 ∧ C ≥ 1)
  · intro q hq
    obtain ⟨C, E, rfl, hinv, hC1⟩ := hq
    obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' C
    · obtain ⟨k', rfl⟩ : ∃ k', C = 2*k'+2 := ⟨k-1, by omega⟩
      obtain ⟨g, rfl⟩ : ∃ g, E = k'+3+g := ⟨E-(k'+3), by omega⟩
      exact ⟨_, ⟨6*k'+7, 3*k'+6+g, rfl, by omega, by omega⟩, macroEven k' g⟩
    · subst hk
      obtain ⟨g, rfl⟩ : ∃ g, E = k+2+g := ⟨E-(k+2), by omega⟩
      exact ⟨_, ⟨6*k+4, 3*k+4+g, rfl, by omega, by omega⟩, macroOdd k g⟩
  · exact ⟨7, 5, rfl, by omega, by omega⟩

end Sz23_694_unofficial_288
