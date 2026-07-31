import BBfLean.FM
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# sz23_694_unofficial #580: [8/15, 3/154, 35/2, 11/5, 20/7]

Vector representation:
```
 3 -1 -1  0  0
-1  1  0 -1 -1
-1  0  1  1  0
 0  0 -1  0  1
 2  0  1 -1  0
```

This Fractran program does NOT halt.

## Orbit structure

The reachable orbit runs through the canonical family `(0, 0, 0, D, E)` (registers
`a`, `b`, `c` empty). Writing `E = 5·q + r`, every canonical state with a large
enough `D` advances by a clean affine map that depends only on `r = E mod 5`:
`(0,0,0,D,E) ⊢⁺ (0,0,0, D + 6q + r + 1, 8q + r + 3)`. The size register `E` grows
by a factor `≈ 8/5` on each macro-step while `D` grows even faster (asymptotically
`D → 2E`), so the machine runs forever. A naive projection onto `(D,E)` looks
Collatz-like because the residue `r` follows an irregular sequence, but on the full
family the macro is a clean base-5 odometer. The macro decomposes into: a chain of
`(R5,R1,R2⁵)` "segments" that move `5` units of `E` at a time into a carry `b`
(`first`/`seg`/`alpha`), a residue-`r` tail (`tail0`..`tail4`) that drains the last
`r` units of `E`, a `(R3,R1)` carry-drain (`bpair`), an `R3` escalator (`adrain`),
and an `R4` refill (`cdrain`). Some canonical states with small `D` actually halt,
but the invariant `5D ≥ 6E + 7 ∧ E ≥ 10` (forward-invariant, established after an
86-step opening at `(0,0,0,17,13)`) keeps the orbit clear of that halting region.

Author: Claude
Tokens used: 212192
-/

namespace Sz23_694_unofficial_580

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+3, b, c, d, e⟩
  | ⟨a+1, b, c, d+1, e+1⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+1, d+1, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a+2, b, c+1, d, e⟩
  | _ => none

/-- One "segment" (`R5,R1,R2⁵`): moves `5` units of `e` and `6` units of `d` into
the carry `b` (grows by `4`). Requires `b ≥ 1`. -/
theorem seg (B DD e : ℕ) : (⟨0, B+1, 0, DD+6, e+5⟩ : Q) [fm]⊢* ⟨0, B+5, 0, DD, e⟩ := by
  step fm; step fm; step fm; step fm; step fm; step fm; step fm; finish

/-- The first segment (`R5,R2,R1,R2⁴`): same net effect as `seg` but starting from
`b = 0`. -/
theorem first (D E : ℕ) : (⟨0, 0, 0, D+6, E+5⟩ : Q) [fm]⊢* ⟨0, 4, 0, D, E⟩ := by
  step fm; step fm; step fm; step fm; step fm; step fm; step fm; finish

/-- A chain of `k` segments. -/
theorem alpha : ∀ k B DD e, (⟨0, B+1, 0, DD+6*k, e+5*k⟩ : Q) [fm]⊢* ⟨0, B+1+4*k, 0, DD, e⟩ := by
  intro k; induction k with
  | zero => intro B DD e; rw [show DD+6*0 = DD from by ring, show e+5*0 = e from by ring,
      show B+1+4*0 = B+1 from by ring]; finish
  | succ k ih =>
    intro B DD e
    rw [show DD+6*(k+1) = (DD+6*k)+6 from by ring, show e+5*(k+1) = (e+5*k)+5 from by ring]
    apply stepStar_trans (seg B (DD+6*k) (e+5*k))
    apply stepStar_trans (ih (B+4) DD e)
    rw [show (B+4)+1+4*k = B+1+4*(k+1) from by ring]; finish

/-- `first` followed by `k` more segments: consumes `q = k+1` full segments. -/
theorem alphaFull (q DD e : ℕ) :
    (⟨0, 0, 0, DD+6*(q+1), e+5*(q+1)⟩ : Q) [fm]⊢* ⟨0, 4*(q+1), 0, DD, e⟩ := by
  rw [show DD+6*(q+1) = (DD+6*q)+6 from by ring, show e+5*(q+1) = (e+5*q)+5 from by ring]
  apply stepStar_trans (first (DD+6*q) (e+5*q))
  apply stepStar_trans (alpha q 3 DD e)
  rw [show 3+1+4*q = 4*(q+1) from by ring]; finish

/-- Carry-drain super-round (`R3,R1` repeated): removes all of `b` into `a` and `d`. -/
theorem bpair : ∀ k A d, (⟨A+1, k, 0, d, 0⟩ : Q) [fm]⊢* ⟨A+1+2*k, 0, 0, d+k, 0⟩ := by
  intro k; induction k with
  | zero => intro A d; rw [show A+1+2*0 = A+1 from by ring, show d+0 = d from by ring]; finish
  | succ k ih =>
    intro A d
    step fm; step fm
    apply stepStar_trans (ih (A+2) (d+1))
    rw [show A+2+1+2*k = A+1+2*(k+1) from by ring, show d+1+k = d+(k+1) from by ring]; finish

/-- `a`-escalator (`R3` repeated): drains `a` into `c` and `d`. -/
theorem adrain : ∀ A c d, (⟨A, 0, c, d, 0⟩ : Q) [fm]⊢* ⟨0, 0, c+A, d+A, 0⟩ := by
  intro A; induction A with
  | zero => intro c d; rw [show c+0 = c from by ring, show d+0 = d from by ring]; finish
  | succ A ih =>
    intro c d
    step fm
    apply stepStar_trans (ih (c+1) (d+1))
    rw [show (c+1)+A = c+(A+1) from by ring, show (d+1)+A = d+(A+1) from by ring]; finish

/-- `c`-refill (`R4` repeated): drains `c` into `e`. -/
theorem cdrain : ∀ c d e, (⟨0, 0, c, d, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, d, e+c⟩ := by
  intro c; induction c with
  | zero => intro d e; rw [show e+0 = e from by ring]; finish
  | succ c ih =>
    intro d e
    step fm
    apply stepStar_trans (ih d (e+1))
    rw [show (e+1)+c = e+(c+1) from by ring]; finish

/-- Residue-`0` tail. -/
theorem tail0 (B DD : ℕ) : (⟨0, B+1, 0, DD+1, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, DD+3*B+5, 2*B+5⟩ := by
  step fm; step fm
  apply stepStar_trans (bpair B 4 DD)
  rw [show 4+1+2*B = 2*B+5 from by ring]
  apply stepStar_trans (adrain (2*B+5) 0 (DD+B))
  rw [show 0+(2*B+5) = 2*B+5 from by ring, show (DD+B)+(2*B+5) = DD+3*B+5 from by ring]
  apply stepStar_trans (cdrain (2*B+5) (DD+3*B+5) 0)
  rw [show 0+(2*B+5) = 2*B+5 from by ring]; finish

/-- Residue-`1` tail. -/
theorem tail1 (B DD : ℕ) : (⟨0, B+1, 0, DD+2, 1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, DD+3*B+7, 2*B+6⟩ := by
  step fm; step fm; step fm
  apply stepStar_trans (bpair (B+1) 3 DD)
  rw [show 3+1+2*(B+1) = 2*B+6 from by ring, show DD+(B+1) = DD+B+1 from by ring]
  apply stepStar_trans (adrain (2*B+6) 0 (DD+B+1))
  rw [show 0+(2*B+6) = 2*B+6 from by ring, show (DD+B+1)+(2*B+6) = DD+3*B+7 from by ring]
  apply stepStar_trans (cdrain (2*B+6) (DD+3*B+7) 0)
  rw [show 0+(2*B+6) = 2*B+6 from by ring]; finish

/-- Residue-`2` tail. -/
theorem tail2 (B DD : ℕ) : (⟨0, B+1, 0, DD+3, 2⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, DD+3*B+9, 2*B+7⟩ := by
  step fm; step fm; step fm; step fm
  apply stepStar_trans (bpair (B+2) 2 DD)
  rw [show 2+1+2*(B+2) = 2*B+7 from by ring, show DD+(B+2) = DD+B+2 from by ring]
  apply stepStar_trans (adrain (2*B+7) 0 (DD+B+2))
  rw [show 0+(2*B+7) = 2*B+7 from by ring, show (DD+B+2)+(2*B+7) = DD+3*B+9 from by ring]
  apply stepStar_trans (cdrain (2*B+7) (DD+3*B+9) 0)
  rw [show 0+(2*B+7) = 2*B+7 from by ring]; finish

/-- Residue-`3` tail. -/
theorem tail3 (B DD : ℕ) : (⟨0, B+1, 0, DD+4, 3⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, DD+3*B+11, 2*B+8⟩ := by
  step fm; step fm; step fm; step fm; step fm
  apply stepStar_trans (bpair (B+3) 1 DD)
  rw [show 1+1+2*(B+3) = 2*B+8 from by ring, show DD+(B+3) = DD+B+3 from by ring]
  apply stepStar_trans (adrain (2*B+8) 0 (DD+B+3))
  rw [show 0+(2*B+8) = 2*B+8 from by ring, show (DD+B+3)+(2*B+8) = DD+3*B+11 from by ring]
  apply stepStar_trans (cdrain (2*B+8) (DD+3*B+11) 0)
  rw [show 0+(2*B+8) = 2*B+8 from by ring]; finish

/-- Residue-`4` tail. -/
theorem tail4 (B DD : ℕ) : (⟨0, B+1, 0, DD+5, 4⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, DD+3*B+13, 2*B+9⟩ := by
  step fm; step fm; step fm; step fm; step fm; step fm
  apply stepStar_trans (bpair (B+4) 0 DD)
  rw [show 0+1+2*(B+4) = 2*B+9 from by ring, show DD+(B+4) = DD+B+4 from by ring]
  apply stepStar_trans (adrain (2*B+9) 0 (DD+B+4))
  rw [show 0+(2*B+9) = 2*B+9 from by ring, show (DD+B+4)+(2*B+9) = DD+3*B+13 from by ring]
  apply stepStar_trans (cdrain (2*B+9) (DD+3*B+13) 0)
  rw [show 0+(2*B+9) = 2*B+9 from by ring]; finish

/-- Canonical advance for `E ≡ 0 (mod 5)`. -/
theorem macro0 (q DD : ℕ) :
    (⟨0, 0, 0, 6*q+7+DD, 5*q+5⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 12*q+14+DD, 8*q+11⟩ := by
  have h1 := alphaFull q (DD+1) 0
  rw [show (DD+1)+6*(q+1) = 6*q+7+DD from by ring, show 0+5*(q+1) = 5*q+5 from by ring] at h1
  have h2 := tail0 (4*q+3) DD
  rw [show (4*q+3)+1 = 4*(q+1) from by ring, show DD+3*(4*q+3)+5 = 12*q+14+DD from by ring,
    show 2*(4*q+3)+5 = 8*q+11 from by ring] at h2
  exact stepStar_stepPlus_stepPlus h1 h2

/-- Canonical advance for `E ≡ 1 (mod 5)`. -/
theorem macro1 (q DD : ℕ) :
    (⟨0, 0, 0, 6*q+8+DD, 5*q+6⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 12*q+16+DD, 8*q+12⟩ := by
  have h1 := alphaFull q (DD+2) 1
  rw [show (DD+2)+6*(q+1) = 6*q+8+DD from by ring, show 1+5*(q+1) = 5*q+6 from by ring] at h1
  have h2 := tail1 (4*q+3) DD
  rw [show (4*q+3)+1 = 4*(q+1) from by ring, show DD+3*(4*q+3)+7 = 12*q+16+DD from by ring,
    show 2*(4*q+3)+6 = 8*q+12 from by ring] at h2
  exact stepStar_stepPlus_stepPlus h1 h2

/-- Canonical advance for `E ≡ 2 (mod 5)`. -/
theorem macro2 (q DD : ℕ) :
    (⟨0, 0, 0, 6*q+9+DD, 5*q+7⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 12*q+18+DD, 8*q+13⟩ := by
  have h1 := alphaFull q (DD+3) 2
  rw [show (DD+3)+6*(q+1) = 6*q+9+DD from by ring, show 2+5*(q+1) = 5*q+7 from by ring] at h1
  have h2 := tail2 (4*q+3) DD
  rw [show (4*q+3)+1 = 4*(q+1) from by ring, show DD+3*(4*q+3)+9 = 12*q+18+DD from by ring,
    show 2*(4*q+3)+7 = 8*q+13 from by ring] at h2
  exact stepStar_stepPlus_stepPlus h1 h2

/-- Canonical advance for `E ≡ 3 (mod 5)`. -/
theorem macro3 (q DD : ℕ) :
    (⟨0, 0, 0, 6*q+10+DD, 5*q+8⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 12*q+20+DD, 8*q+14⟩ := by
  have h1 := alphaFull q (DD+4) 3
  rw [show (DD+4)+6*(q+1) = 6*q+10+DD from by ring, show 3+5*(q+1) = 5*q+8 from by ring] at h1
  have h2 := tail3 (4*q+3) DD
  rw [show (4*q+3)+1 = 4*(q+1) from by ring, show DD+3*(4*q+3)+11 = 12*q+20+DD from by ring,
    show 2*(4*q+3)+8 = 8*q+14 from by ring] at h2
  exact stepStar_stepPlus_stepPlus h1 h2

/-- Canonical advance for `E ≡ 4 (mod 5)`. -/
theorem macro4 (q DD : ℕ) :
    (⟨0, 0, 0, 6*q+11+DD, 5*q+9⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 12*q+22+DD, 8*q+15⟩ := by
  have h1 := alphaFull q (DD+5) 4
  rw [show (DD+5)+6*(q+1) = 6*q+11+DD from by ring, show 4+5*(q+1) = 5*q+9 from by ring] at h1
  have h2 := tail4 (4*q+3) DD
  rw [show (4*q+3)+1 = 4*(q+1) from by ring, show DD+3*(4*q+3)+13 = 12*q+22+DD from by ring,
    show 2*(4*q+3)+9 = 8*q+15 from by ring] at h2
  exact stepStar_stepPlus_stepPlus h1 h2

/-- Every canonical state satisfying the invariant advances to another such state. -/
theorem step_canon (D E : ℕ) (hInv : 6*E+7 ≤ 5*D) (hE : 10 ≤ E) :
    ∃ D' E', 6*E'+7 ≤ 5*D' ∧ 10 ≤ E' ∧ (⟨0, 0, 0, D, E⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, D', E'⟩ := by
  obtain ⟨qf, r, hr, rfl⟩ : ∃ qf r, r < 5 ∧ E = 5*qf + r :=
    ⟨E/5, E%5, Nat.mod_lt _ (by norm_num), by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q, qf = q + 1 := ⟨qf - 1, by omega⟩
  obtain ⟨DD, rfl⟩ : ∃ DD, D = 6*(q+1) + r + 1 + DD := ⟨D - (6*(q+1) + r + 1), by omega⟩
  interval_cases r
  · exact ⟨12*q+14+DD, 8*q+11, by omega, by omega, by
      rw [show 6*(q+1)+0+1+DD = 6*q+7+DD from by ring, show 5*(q+1)+0 = 5*q+5 from by ring]
      exact macro0 q DD⟩
  · exact ⟨12*q+16+DD, 8*q+12, by omega, by omega, by
      rw [show 6*(q+1)+1+1+DD = 6*q+8+DD from by ring, show 5*(q+1)+1 = 5*q+6 from by ring]
      exact macro1 q DD⟩
  · exact ⟨12*q+18+DD, 8*q+13, by omega, by omega, by
      rw [show 6*(q+1)+2+1+DD = 6*q+9+DD from by ring, show 5*(q+1)+2 = 5*q+7 from by ring]
      exact macro2 q DD⟩
  · exact ⟨12*q+20+DD, 8*q+14, by omega, by omega, by
      rw [show 6*(q+1)+3+1+DD = 6*q+10+DD from by ring, show 5*(q+1)+3 = 5*q+8 from by ring]
      exact macro3 q DD⟩
  · exact ⟨12*q+22+DD, 8*q+15, by omega, by omega, by
      rw [show 6*(q+1)+4+1+DD = 6*q+11+DD from by ring, show 5*(q+1)+4 = 5*q+9 from by ring]
      exact macro4 q DD⟩

/-- Opening: `c₀` reaches the first invariant-satisfying canonical state `(0,0,0,17,13)`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 0, 17, 13⟩ : Q) := by
  execute fm 86

/-- The machine does not halt. -/
theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts bootstrap
  apply progress_nonhalt (fun q => ∃ D E, 6*E+7 ≤ 5*D ∧ 10 ≤ E ∧ q = (⟨0, 0, 0, D, E⟩ : Q))
  · rintro q ⟨D, E, hInv, hE, rfl⟩
    obtain ⟨D', E', hInv', hE', htr⟩ := step_canon D E hInv hE
    exact ⟨⟨0, 0, 0, D', E'⟩, ⟨D', E', hInv', hE', rfl⟩, htr⟩
  · exact ⟨17, 13, by norm_num, by norm_num, rfl⟩

end Sz23_694_unofficial_580
