import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #414: [5/6, 5929/2, 8/105, 3/11, 5/3]

Vector representation:
```
-1 -1  1  0  0
-1  0  0  2  2
 3 -1 -1 -1  0
 0  1  0  0 -1
 0 -1  1  0  0
```

This Fractran program doesn't halt. The register `e` is always even; writing `e = 2f`,
the reachable orbit passes through canonical states `(0,0,0,d,2f)` with `f ≥ 1` and the
invariant `d ≥ f`. Each such state reaches the next canonical state by a clean macro (an
odometer of ratio `5/2`): `f' = ⌊5f/2⌋ + 1` (autonomously), while `d` grows by
`3(f'-f) - 1`. Concretely, for `f = 2m+1` the macro is
`(0,0,0,d,4m+2) ⊢⁺ (0,0,0,d+9m+5,10m+6)`, and for `f = 2m'+2` it is
`(0,0,0,d,4m'+4) ⊢⁺ (0,0,0,d+9m'+11,10m'+12)`; both preserve `d ≥ f` and keep `f' ≥ 1`.
The macro drains `e` into `b`, sweeps `b` into `c` while decrementing `d`, then refills
`d` and `e` from `a` (ratio `5/2`). The only halting states have `a = b = e = 0`, which
the orbit never reaches because every canonical state has `e = 2f ≥ 2 > 0`, and the
invariant `d ≥ f` guarantees the drain never underflows `d`.

Author: Claude
Tokens used: 117293
-/

namespace Sz23_694_unofficial_414

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+2, e+2⟩
  | ⟨a, b+1, c+1, d+1, e⟩ => some ⟨a+3, b, c, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | _ => none

/-! ## Elementary step lemmas -/

/-- R1: `a,b → c`. -/
theorem t_R1 (a b c d e : ℕ) : ((a+1,b+1,c,d,e) : Q) [fm]⊢ (a,b,c+1,d,e) := by rfl

/-- R2: `a → d,e` (`+2` each), valid while `b = 0`. -/
theorem t_R2 (a c d e : ℕ) : ((a+1,0,c,d,e) : Q) [fm]⊢ (a,0,c,d+2,e+2) := by rfl

/-- R3: `b,c,d → a` (`a += 3`). -/
theorem t_R3 (b c d e : ℕ) : ((0,b+1,c+1,d+1,e) : Q) [fm]⊢ (3,b,c,d,e) := by rfl

/-- R4: `e → b`, valid while `a = b = 0` (any `c`). -/
theorem t_R4z (c d e : ℕ) : ((0,0,c,d,e+1) : Q) [fm]⊢ (0,1,c,d,e) := by rfl

/-- R4: `e → b`, valid while `a = c = 0` (any `b`). -/
theorem t_R4c0 (b d e : ℕ) : ((0,b,0,d,e+1) : Q) [fm]⊢ (0,b+1,0,d,e) := by
  rcases b with _|b <;> rcases d with _|d <;> rfl

/-- R5: `b → c`, valid while `a = c = e = 0`. -/
theorem t_R5 (b d : ℕ) : ((0,b+1,0,d,0) : Q) [fm]⊢ (0,b,1,d,0) := by
  rcases d with _|d <;> rfl

/-! ## Phase lemmas -/

/-- Phase A: drain `e` (= `E`) into `b`, keeping `a = c = 0`. -/
theorem PHA : ∀ E b d : ℕ, ((0,b,0,d,E) : Q) [fm]⊢* (0,b+E,0,d,0) := by
  intro E; induction' E with E ih <;> intro b d
  · finish
  · refine stepStar_trans (step_stepStar (t_R4c0 b d E)) ?_
    rw [show b+(E+1) = (b+1)+E from by ring]
    exact ih (b+1) d

/-- One super-round `R3 R1 R1 R1`: `b -= 4`, `c += 2`, `d -= 1`. -/
theorem t_SR (b cc D : ℕ) : ((0,b+4,cc+1,D+1,0) : Q) [fm]⊢* (0,b,cc+3,D,0) := by
  step fm; step fm; step fm; step fm; finish

/-- Phase SR: `k` super-rounds. -/
theorem PHSR : ∀ k b cc D : ℕ,
    ((0,b+4*k,cc+1,D+k,0) : Q) [fm]⊢* (0,b,cc+1+2*k,D,0) := by
  intro k; induction' k with k ih <;> intro b cc D
  · simp only [Nat.mul_zero, Nat.add_zero]; finish
  · rw [show b+4*(k+1) = (b+4*k)+4 from by ring, show D+(k+1) = (D+k)+1 from by ring]
    refine stepStar_trans (t_SR (b+4*k) cc (D+k)) ?_
    rw [show cc+1+2*(k+1) = (cc+2)+1+2*k from by ring]
    exact ih b (cc+2) D

/-- One drain-round `R2 R2 R2 R4 R3`: `c -= 1`, `d += 5`, `e += 5`. -/
theorem t_unitB (cc D E : ℕ) : ((3,0,cc+1,D,E) : Q) [fm]⊢* (3,0,cc,D+5,E+5) := by
  step fm; step fm; step fm; step fm; step fm; finish

/-- Phase B: `C` drain-rounds. -/
theorem PHB : ∀ C cc D E : ℕ,
    ((3,0,cc+C,D,E) : Q) [fm]⊢* (3,0,cc,D+5*C,E+5*C) := by
  intro C; induction' C with C ih <;> intro cc D E
  · simp only [Nat.mul_zero, Nat.add_zero]; finish
  · rw [show cc+(C+1) = (cc+C)+1 from by ring]
    refine stepStar_trans (t_unitB (cc+C) D E) ?_
    rw [show D+5*(C+1) = (D+5)+5*C from by ring, show E+5*(C+1) = (E+5)+5*C from by ring]
    exact ih cc (D+5) (E+5)

/-- Final drain of the residual `a = 3` via `R2 R2 R2`. -/
theorem t_fin (D E : ℕ) : ((3,0,0,D,E) : Q) [fm]⊢* (0,0,0,D+6,E+6) := by
  step fm; step fm; step fm; finish

/-! ## Canonical → canonical macros, dispatched on the parity of `f` (`e = 2f`) -/

/-- Odd `f = 2m+1` (`e = 4m+2`), `d = m+1+g` ⟶ `d' = g+10m+6`, `e' = 10m+6`. -/
theorem macroOdd (m g : ℕ) :
    ((0,0,0,m+1+g,4*m+2) : Q) [fm]⊢⁺ (0,0,0,g+10*m+6,10*m+6) := by
  have s1 : ((0,0,0,m+1+g,4*m+2) : Q) [fm]⊢* (0,4*m+2,0,m+1+g,0) := by
    have h := PHA (4*m+2) 0 (m+1+g)
    rw [show 0+(4*m+2) = 4*m+2 from by ring] at h; exact h
  have s2 : ((0,4*m+2,0,m+1+g,0) : Q) [fm]⊢* (0,4*m+1,1,m+1+g,0) := by
    have h := t_R5 (4*m+1) (m+1+g)
    rw [show (4*m+1)+1 = 4*m+2 from by ring] at h; exact step_stepStar h
  have s3 : ((0,4*m+1,1,m+1+g,0) : Q) [fm]⊢* (0,1,2*m+1,g+1,0) := by
    have h := PHSR m 1 0 (g+1)
    rw [show 1+4*m = 4*m+1 from by ring, show (g+1)+m = m+1+g from by ring,
        show 0+1+2*m = 2*m+1 from by ring] at h
    exact h
  have s4 : ((0,1,2*m+1,g+1,0) : Q) [fm]⊢* (3,0,2*m,g,0) := by
    have h := t_R3 0 (2*m) g 0
    rw [show (0:ℕ)+1 = 1 from by ring] at h; exact step_stepStar h
  have s5 : ((3,0,2*m,g,0) : Q) [fm]⊢* (3,0,0,g+10*m,10*m) := by
    have h := PHB (2*m) 0 g 0
    rw [show 0+2*m = 2*m from by ring, show g+5*(2*m) = g+10*m from by ring,
        show 0+5*(2*m) = 10*m from by ring] at h
    exact h
  have s6 : ((3,0,0,g+10*m,10*m) : Q) [fm]⊢* (0,0,0,g+10*m+6,10*m+6) :=
    t_fin (g+10*m) (10*m)
  refine stepStar_stepPlus (stepStar_trans s1 (stepStar_trans s2 (stepStar_trans s3
    (stepStar_trans s4 (stepStar_trans s5 s6))))) ?_
  intro h; simp only [Prod.mk.injEq] at h; omega

/-- Even `f = 2m'+2` (`e = 4m'+4`), `d = m'+1+g` ⟶ `d' = g+10m'+12`, `e' = 10m'+12`. -/
theorem macroEven (m g : ℕ) :
    ((0,0,0,m+1+g,4*m+4) : Q) [fm]⊢⁺ (0,0,0,g+10*m+12,10*m+12) := by
  have s1 : ((0,0,0,m+1+g,4*m+4) : Q) [fm]⊢* (0,4*m+4,0,m+1+g,0) := by
    have h := PHA (4*m+4) 0 (m+1+g)
    rw [show 0+(4*m+4) = 4*m+4 from by ring] at h; exact h
  have s2 : ((0,4*m+4,0,m+1+g,0) : Q) [fm]⊢* (0,4*m+3,1,m+1+g,0) := by
    have h := t_R5 (4*m+3) (m+1+g)
    rw [show (4*m+3)+1 = 4*m+4 from by ring] at h; exact step_stepStar h
  have s3 : ((0,4*m+3,1,m+1+g,0) : Q) [fm]⊢* (0,3,2*m+1,g+1,0) := by
    have h := PHSR m 3 0 (g+1)
    rw [show 3+4*m = 4*m+3 from by ring, show (g+1)+m = m+1+g from by ring,
        show 0+1+2*m = 2*m+1 from by ring] at h
    exact h
  have s4 : ((0,3,2*m+1,g+1,0) : Q) [fm]⊢* (3,0,2*m+1,g+1,1) := by
    refine stepStar_trans (step_stepStar (t_R3 2 (2*m) g 0)) ?_
    refine stepStar_trans (step_stepStar (t_R1 2 1 (2*m) g 0)) ?_
    refine stepStar_trans (step_stepStar (t_R1 1 0 (2*m+1) g 0)) ?_
    refine stepStar_trans (step_stepStar (t_R2 0 (2*m+2) g 0)) ?_
    refine stepStar_trans (step_stepStar (t_R4z (2*m+2) (g+2) 1)) ?_
    have h := t_R3 0 (2*m+1) (g+1) 1
    rw [show (2*m+1)+1 = 2*m+2 from by ring, show (g+1)+1 = g+2 from by ring] at h
    exact step_stepStar h
  have s5 : ((3,0,2*m+1,g+1,1) : Q) [fm]⊢* (3,0,0,g+10*m+6,10*m+6) := by
    have h := PHB (2*m+1) 0 (g+1) 1
    rw [show 0+(2*m+1) = 2*m+1 from by ring, show (g+1)+5*(2*m+1) = g+10*m+6 from by ring,
        show 1+5*(2*m+1) = 10*m+6 from by ring] at h
    exact h
  have s6 : ((3,0,0,g+10*m+6,10*m+6) : Q) [fm]⊢* (0,0,0,g+10*m+12,10*m+12) := by
    have h := t_fin (g+10*m+6) (10*m+6)
    rw [show (g+10*m+6)+6 = g+10*m+12 from by ring,
        show (10*m+6)+6 = 10*m+12 from by ring] at h
    exact h
  refine stepStar_stepPlus (stepStar_trans s1 (stepStar_trans s2 (stepStar_trans s3
    (stepStar_trans s4 (stepStar_trans s5 s6))))) ?_
  intro h; simp only [Prod.mk.injEq] at h; omega

/-! ## Main theorem -/

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (0,0,0,2,2)) (by execute fm 1)
  apply progress_nonhalt (fm := fm)
    (P := fun q ↦ ∃ D f, q = ((0,0,0,D,2*f) : Q) ∧ f ≥ 1 ∧ D ≥ f)
  · intro q hq
    obtain ⟨D, f, hq, hf, hD⟩ := hq
    subst hq
    rcases Nat.even_or_odd f with ⟨m, hm⟩ | ⟨m, hm⟩
    · -- even: f = m + m, with m ≥ 1
      obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      obtain ⟨g, rfl⟩ : ∃ g, D = m + 1 + g := ⟨D - (m + 1), by omega⟩
      refine ⟨(0,0,0,g+10*m+12,2*(5*m+6)), ⟨g+10*m+12, 5*m+6, rfl, by omega, by omega⟩, ?_⟩
      have hmac := macroEven m g
      rw [show 2*f = 4*m+4 from by omega, show (2:ℕ)*(5*m+6) = 10*m+12 from by ring]
      exact hmac
    · -- odd: f = 2m+1
      obtain ⟨g, rfl⟩ : ∃ g, D = m + 1 + g := ⟨D - (m + 1), by omega⟩
      refine ⟨(0,0,0,g+10*m+6,2*(5*m+3)), ⟨g+10*m+6, 5*m+3, rfl, by omega, by omega⟩, ?_⟩
      have hmac := macroOdd m g
      rw [show 2*f = 4*m+2 from by omega, show (2:ℕ)*(5*m+3) = 10*m+6 from by ring]
      exact hmac
  · exact ⟨2, 1, rfl, by omega, by omega⟩

end Sz23_694_unofficial_414
