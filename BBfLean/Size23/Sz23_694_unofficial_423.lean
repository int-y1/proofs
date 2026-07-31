import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #423: [5/6, 8/105, 5929/2, 3/11, 5/3]

Vector representation:
```
-1 -1  1  0  0
 3 -1 -1 -1  0
-1  0  0  2  2
 0  1  0  0 -1
 0 -1  1  0  0
```

This Fractran program doesn't halt. The reachable orbit passes through canonical
states `(0,0,0,D,E)` with `E` even, `E ≥ 2` and `D ≥ E`. Each such state reaches the
next canonical state via a clean piecewise-affine macro dispatched on `E mod 4`. The
macro first drains `E` into `b` (rule R4), then runs `⌊(E-1)/4⌋` interleaved
super-rounds `R2 R1 R1 R1` (each moving `b` into `c` while shaving one off `d`), a
short residue tail, and finally a `c`-drain of rounds `R4 R2 R3 R3 R3` (each adding
`5` to both `d` and `e`). Writing `E = 4k+2` the next state is `(D+9k+5, 10k+6)`, and
writing `E = 4k+4` it is `(D+9k+11, 10k+12)`. Both keep `E` even and preserve
`D ≥ E`, so the family is closed and `E` grows without bound. The only halting states
have `a = b = e = 0`, which the orbit never reaches because every canonical state has
`e = E ≥ 2 > 0` (so rule R4 always fires).

Author: Claude
Tokens used: 130235
-/

namespace Sz23_694_unofficial_423

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b+1, c+1, d+1, e⟩ => some ⟨a+3, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+2, e+2⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | _ => none

/-! ## Elementary step lemmas -/

/-- `e → b` transfer step (R4), valid while `c = 0`. -/
theorem eR4 (b d e : ℕ) : ((0,b,0,d,e+1) : Q) [fm]⊢ (0,b+1,0,d,e) := by
  rcases b with _|b <;> rfl

/-- Open a fresh `c` (R5), valid while `c = 0`. -/
theorem eR5 (b d : ℕ) : ((0,b+1,0,d,0) : Q) [fm]⊢ (0,b,1,d,0) := by rfl

/-! ## Phase lemmas -/

/-- Phase A: drain `e` (= `n`) into `b`, keeping `c = 0`. -/
theorem PHA : ∀ n b d : ℕ, ((0,b,0,d,n) : Q) [fm]⊢* (0,b+n,0,d,0) := by
  intro n; induction' n with n ih <;> intro b d
  · rw [show b+0 = b from by ring]; finish
  · refine stepStar_trans (step_stepStar (eR4 b d n)) ?_
    rw [show b+(n+1) = (b+1)+n from by ring]
    exact ih (b+1) d

/-- One super-round `R2 R1 R1 R1`: `b -= 4`, `c += 2`, `d -= 1`. -/
theorem superRound (b c d : ℕ) : ((0,b+4,c+1,d+1,0) : Q) [fm]⊢* (0,b,c+3,d,0) := by
  step fm; step fm; step fm; step fm; finish

/-- Phase C: `k` super-rounds. -/
theorem PHC : ∀ k b c d : ℕ, ((0, b+4*k, c+1, d+k, 0) : Q) [fm]⊢* (0, b, c+2*k+1, d, 0) := by
  intro k; induction' k with k ih <;> intro b c d
  · rw [show b+4*0 = b from by ring, show d+0 = d from by ring,
        show c+2*0+1 = c+1 from by ring]
    finish
  · rw [show b+4*(k+1) = (b+4*k)+4 from by ring, show d+(k+1) = (d+k)+1 from by ring]
    refine stepStar_trans (superRound (b+4*k) c (d+k)) ?_
    rw [show c+2*(k+1)+1 = (c+2)+2*k+1 from by ring]
    exact ih b (c+2) d

/-- Odd tail (`b = 1` left) `R2 R3 R3 R3`. -/
theorem tailA (c d : ℕ) : ((0,1,c+1,d+1,0) : Q) [fm]⊢* (0,0,c,d+6,6) := by
  step fm; step fm; step fm; step fm; finish

/-- Even tail (`b = 3` left) `R2 R1 R1 R3`. -/
theorem tailB (c d : ℕ) : ((0,3,c+1,d+1,0) : Q) [fm]⊢* (0,0,c+2,d+2,2) := by
  step fm; step fm; step fm; step fm; finish

/-- One `c`-drain round `R4 R2 R3 R3 R3`: `c -= 1`, `d += 5`, `e += 5`. -/
theorem cDrainRound (c d e : ℕ) : ((0,0,c+1,d+1,e+1) : Q) [fm]⊢* (0,0,c,d+6,e+6) := by
  step fm; step fm; step fm; step fm; step fm; finish

/-- Phase D: drain `c` (= `n`) into `d` and `e` (`+5` each). -/
theorem PHD : ∀ n c d e : ℕ, ((0,0,c+n,d+1,e+1) : Q) [fm]⊢* (0,0,c,d+1+5*n,e+1+5*n) := by
  intro n; induction' n with n ih <;> intro c d e
  · rw [show c+0 = c from by ring, show d+1+5*0 = d+1 from by ring,
        show e+1+5*0 = e+1 from by ring]
    finish
  · rw [show c+(n+1) = (c+n)+1 from by ring]
    refine stepStar_trans (cDrainRound (c+n) d e) ?_
    rw [show d+1+5*(n+1) = (d+5)+1+5*n from by ring,
        show e+1+5*(n+1) = (e+5)+1+5*n from by ring]
    exact ih c (d+5) (e+5)

/-! ## Canonical → canonical macros, dispatched on `E mod 4` -/

/-- `E = 4k+2` ⟶ `(D', E') = (D+9k+5, 10k+6)` with `D = k+1+s`. -/
theorem macroA (k s : ℕ) :
    ((0,0,0,k+1+s,4*k+2) : Q) [fm]⊢⁺ (0,0,0,10*k+6+s,10*k+6) := by
  have s1 : ((0,0,0,k+1+s,4*k+2) : Q) [fm]⊢* (0,4*k+2,0,k+1+s,0) := by
    have h := PHA (4*k+2) 0 (k+1+s)
    rw [show (0:ℕ)+(4*k+2) = 4*k+2 from by ring] at h; exact h
  have s2 : ((0,4*k+2,0,k+1+s,0) : Q) [fm]⊢* (0,4*k+1,1,k+1+s,0) := by
    have h := eR5 (4*k+1) (k+1+s)
    rw [show (4*k+1)+1 = 4*k+2 from by ring] at h; exact step_stepStar h
  have s3 : ((0,4*k+1,1,k+1+s,0) : Q) [fm]⊢* (0,1,2*k+1,1+s,0) := by
    have h := PHC k 1 0 (1+s)
    rw [show 1+4*k = 4*k+1 from by ring, show (0:ℕ)+1 = 1 from by ring,
        show (1+s)+k = k+1+s from by ring, show (0:ℕ)+2*k+1 = 2*k+1 from by ring] at h
    exact h
  have s4 : ((0,1,2*k+1,1+s,0) : Q) [fm]⊢* (0,0,2*k,s+6,6) := by
    have h := tailA (2*k) s
    rw [show s+1 = 1+s from by ring] at h; exact h
  have s5 : ((0,0,2*k,s+6,6) : Q) [fm]⊢* (0,0,0,10*k+6+s,10*k+6) := by
    have h := PHD (2*k) 0 (s+5) 5
    rw [show (0:ℕ)+2*k = 2*k from by ring, show (s+5)+1 = s+6 from by ring,
        show (5:ℕ)+1 = 6 from by ring, show (s+5)+1+5*(2*k) = 10*k+6+s from by ring,
        show (5:ℕ)+1+5*(2*k) = 10*k+6 from by ring] at h
    exact h
  refine stepStar_stepPlus (stepStar_trans s1 (stepStar_trans s2 (stepStar_trans s3
    (stepStar_trans s4 s5)))) ?_
  intro h; simp only [Prod.mk.injEq] at h; omega

/-- `E = 4k+4` ⟶ `(D', E') = (D+9k+11, 10k+12)` with `D = k+1+s`. -/
theorem macroB (k s : ℕ) :
    ((0,0,0,k+1+s,4*k+4) : Q) [fm]⊢⁺ (0,0,0,10*k+12+s,10*k+12) := by
  have s1 : ((0,0,0,k+1+s,4*k+4) : Q) [fm]⊢* (0,4*k+4,0,k+1+s,0) := by
    have h := PHA (4*k+4) 0 (k+1+s)
    rw [show (0:ℕ)+(4*k+4) = 4*k+4 from by ring] at h; exact h
  have s2 : ((0,4*k+4,0,k+1+s,0) : Q) [fm]⊢* (0,4*k+3,1,k+1+s,0) := by
    have h := eR5 (4*k+3) (k+1+s)
    rw [show (4*k+3)+1 = 4*k+4 from by ring] at h; exact step_stepStar h
  have s3 : ((0,4*k+3,1,k+1+s,0) : Q) [fm]⊢* (0,3,2*k+1,1+s,0) := by
    have h := PHC k 3 0 (1+s)
    rw [show 3+4*k = 4*k+3 from by ring, show (0:ℕ)+1 = 1 from by ring,
        show (1+s)+k = k+1+s from by ring, show (0:ℕ)+2*k+1 = 2*k+1 from by ring] at h
    exact h
  have s4 : ((0,3,2*k+1,1+s,0) : Q) [fm]⊢* (0,0,2*k+2,s+2,2) := by
    have h := tailB (2*k) s
    rw [show s+1 = 1+s from by ring] at h; exact h
  have s5 : ((0,0,2*k+2,s+2,2) : Q) [fm]⊢* (0,0,0,10*k+12+s,10*k+12) := by
    have h := PHD (2*k+2) 0 (s+1) 1
    rw [show (0:ℕ)+(2*k+2) = 2*k+2 from by ring, show (s+1)+1 = s+2 from by ring,
        show (1:ℕ)+1 = 2 from by ring, show (s+1)+1+5*(2*k+2) = 10*k+12+s from by ring,
        show (1:ℕ)+1+5*(2*k+2) = 10*k+12 from by ring] at h
    exact h
  refine stepStar_stepPlus (stepStar_trans s1 (stepStar_trans s2 (stepStar_trans s3
    (stepStar_trans s4 s5)))) ?_
  intro h; simp only [Prod.mk.injEq] at h; omega

/-! ## Main theorem -/

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (0,0,0,2,2)) (by execute fm 1)
  apply progress_nonhalt (fm := fm)
    (P := fun q ↦ ∃ D f : ℕ, q = ((0,0,0,D,2*f) : Q) ∧ 1 ≤ f ∧ 2*f ≤ D)
  · intro q hq
    obtain ⟨D, f, hq, hf, hDf⟩ := hq
    subst hq
    obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' f
    · -- `f` even, `f ≥ 1`, so `f = 2*(j+1)` and `E = 4*j+4`
      obtain ⟨j, rfl⟩ : ∃ j, k = j+1 := ⟨k-1, by omega⟩
      subst hk
      obtain ⟨s, rfl⟩ : ∃ s, D = j+1+s := ⟨D-(j+1), by omega⟩
      refine ⟨(0,0,0,10*j+12+s,10*j+12),
        ⟨10*j+12+s, 5*j+6, by rw [show (2:ℕ)*(5*j+6) = 10*j+12 from by ring],
          by omega, by omega⟩, ?_⟩
      rw [show (2:ℕ)*(2*(j+1)) = 4*j+4 from by ring]
      exact macroB j s
    · -- `f` odd, `f = 2*k+1`, so `E = 4*k+2`
      subst hk
      obtain ⟨s, rfl⟩ : ∃ s, D = k+1+s := ⟨D-(k+1), by omega⟩
      refine ⟨(0,0,0,10*k+6+s,10*k+6),
        ⟨10*k+6+s, 5*k+3, by rw [show (2:ℕ)*(5*k+3) = 10*k+6 from by ring],
          by omega, by omega⟩, ?_⟩
      rw [show (2:ℕ)*(2*k+1) = 4*k+2 from by ring]
      exact macroA k s
  · exact ⟨2, 1, rfl, by omega, by omega⟩

end Sz23_694_unofficial_423
