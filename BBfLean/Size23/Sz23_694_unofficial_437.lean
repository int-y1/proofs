import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #437: [56/15, 63/22, 5/2, 11/7, 6/5]

Vector representation:
```
 3 -1 -1  1  0
-1  2  0  1 -1
-1  0  1  0  0
 0  0  0 -1  1
 1  1 -1  0  0
```

This Fractran program doesn't halt.

## Orbit structure

Starting from `c₀` the orbit settles into a canonical family `(0, 0, C, 0, E)` and each
macro-step maps `(C, E) ↦ (C + 3E + 2, 3E + 1)`, so both registers grow without bound
(`E` follows `Eₙ = (3ⁿ - 1)/2`). One macro-step runs an opening `R5,R1,R2`, then a
`R1,R1,R2` super-round that drains the size register `c` two-at-a-time while consuming
`e` (leaving `c ∈ {0,1}` depending on the parity of `C`), an `R2` drain of the remaining
`e`, an `R3,R1` drain of `b`, an `R3` copy of `a` into `c`, and finally an `R4` drain of
`d` into `e`, landing on the next canonical state. The invariant
`P = {(0,0,C,0,E) : 2 ≤ C ∧ E+1 ≤ C ∧ C ≤ 2E}` is preserved by the macro and split by
the parity of `C` into the two complete branches `EM` (even) and `OM` (odd); since every
canonical state reaches the next one in `P`, the machine never halts.

Author: Claude
Tokens used: 161725
-/

namespace Sz23_694_unofficial_437

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+3, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e+1⟩ => some ⟨a, b+2, c, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+1, b+1, c, d, e⟩
  | _ => none

/-- Super-round (`R1,R1,R2` repeated): with `b = 2`, drain `c` by `2` and `e` by `1`
per round, growing `a` by `5` and `d` by `3`. -/
theorem L_super : ∀ r a c d e,
    (⟨a, 2, c+2*r, d, e+r⟩ : Q) [fm]⊢* ⟨a+5*r, 2, c, d+3*r, e⟩ := by
  intro r
  induction r with
  | zero => intro a c d e; simp only [Nat.mul_zero, Nat.add_zero]; finish
  | succ r ih =>
    intro a c d e
    rw [show c+2*(r+1) = (c+2*r+1)+1 from by ring,
        show e+(r+1) = (e+r)+1 from by ring]
    step fm
    step fm
    step fm
    rw [show a+5*(r+1) = (a+5)+5*r from by ring,
        show d+3*(r+1) = (d+3)+3*r from by ring]
    exact ih (a+5) c (d+3) e

/-- `e`-drain (`R2` repeated) while `c = 0`: move `f` from `e` into `b` (×2) and `d`. -/
theorem L_edrain : ∀ f a b d,
    (⟨a+f, b, 0, d, f⟩ : Q) [fm]⊢* ⟨a, b+2*f, 0, d+f, 0⟩ := by
  intro f
  induction f with
  | zero => intro a b d; simp only [Nat.add_zero, Nat.mul_zero]; finish
  | succ f ih =>
    intro a b d
    rw [show a+(f+1) = (a+f)+1 from by ring]
    step fm
    apply stepStar_trans (ih a (b+2) (d+1))
    rw [show b+2*(f+1) = (b+2)+2*f from by ring,
        show d+(f+1) = (d+1)+f from by ring]
    finish

/-- `b`-drain (`R3,R1` pairs) while `c = e = 0`: move `B` from `b` into `a` (×2) and `d`. -/
theorem L_bdrain : ∀ B a d,
    (⟨a+1, B, 0, d, 0⟩ : Q) [fm]⊢* ⟨a+1+2*B, 0, 0, d+B, 0⟩ := by
  intro B
  induction B with
  | zero => intro a d; simp only [Nat.mul_zero, Nat.add_zero]; finish
  | succ B ih =>
    intro a d
    step fm
    step fm
    apply stepStar_trans (ih (a+2) (d+1))
    rw [show a+1+2*(B+1) = (a+2)+1+2*B from by ring,
        show d+(B+1) = (d+1)+B from by ring]
    finish

/-- `a`-drain (`R3` repeated) while `b = e = 0`: copy `a` into `c`. -/
theorem L_adrain : ∀ A c d,
    (⟨A, 0, c, d, 0⟩ : Q) [fm]⊢* ⟨0, 0, c+A, d, 0⟩ := by
  intro A
  induction A with
  | zero => intro c d; simp only [Nat.add_zero]; finish
  | succ A ih =>
    intro c d
    step fm
    apply stepStar_trans (ih (c+1) d)
    rw [show c+(A+1) = (c+1)+A from by ring]
    finish

/-- `d`-drain (`R4` repeated) while `a = b = 0`: move `d` into `e`. -/
theorem L_ddrain : ∀ D c e,
    (⟨0, 0, c, D, e⟩ : Q) [fm]⊢* ⟨0, 0, c, 0, e+D⟩ := by
  intro D
  induction D with
  | zero => intro c e; simp only [Nat.add_zero]; finish
  | succ D ih =>
    intro c e
    step fm
    apply stepStar_trans (ih c (e+1))
    rw [show e+(D+1) = (e+1)+D from by ring]
    finish

/-- Macro, even branch (`C = 2*f+2*g+2`, `E = 2*f+g+1`): canonical → canonical. -/
theorem EM : ∀ f g,
    (⟨0, 0, 2*f+2*g+2, 0, 2*f+g+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 8*f+5*g+7, 0, 6*f+3*g+4⟩ := by
  intro f g
  rw [show 2*f+2*g+2 = (2*f+2*g+1)+1 from by ring]
  step fm
  step fm
  step fm
  rw [show 2*f+2*g = 0+2*(f+g) from by ring,
      show 2*f+g = f+(f+g) from by ring]
  apply stepStar_trans (L_super (f+g) 3 0 2 f)
  rw [show 3+5*(f+g) = (4*f+5*g+3)+f from by ring,
      show 2+3*(f+g) = 3*f+3*g+2 from by ring]
  apply stepStar_trans (L_edrain f (4*f+5*g+3) 2 (3*f+3*g+2))
  rw [show 4*f+5*g+3 = (4*f+5*g+2)+1 from by ring,
      show 2+2*f = 2*f+2 from by ring,
      show (3*f+3*g+2)+f = 4*f+3*g+2 from by ring]
  apply stepStar_trans (L_bdrain (2*f+2) (4*f+5*g+2) (4*f+3*g+2))
  rw [show (4*f+5*g+2)+1+2*(2*f+2) = 8*f+5*g+7 from by ring,
      show (4*f+3*g+2)+(2*f+2) = 6*f+3*g+4 from by ring]
  apply stepStar_trans (L_adrain (8*f+5*g+7) 0 (6*f+3*g+4))
  rw [show 0+(8*f+5*g+7) = 8*f+5*g+7 from by ring]
  apply stepStar_trans (L_ddrain (6*f+3*g+4) (8*f+5*g+7) 0)
  rw [show 0+(6*f+3*g+4) = 6*f+3*g+4 from by ring]
  finish

/-- Macro, odd branch (`C = 2*f+2*j+3`, `E = 2*f+j+2`): canonical → canonical. -/
theorem OM : ∀ f j,
    (⟨0, 0, 2*f+2*j+3, 0, 2*f+j+2⟩ : Q) [fm]⊢⁺ ⟨0, 0, 8*f+5*j+11, 0, 6*f+3*j+7⟩ := by
  intro f j
  rw [show 2*f+2*j+3 = (2*f+2*j+2)+1 from by ring]
  step fm
  step fm
  step fm
  rw [show 2*f+2*j+1 = 1+2*(f+j) from by ring,
      show 2*f+j+1 = (f+1)+(f+j) from by ring]
  apply stepStar_trans (L_super (f+j) 3 1 2 (f+1))
  rw [show 3+5*(f+j) = 5*f+5*j+3 from by ring,
      show 2+3*(f+j) = 3*f+3*j+2 from by ring]
  step fm
  rw [show (5*f+5*j+3)+3 = (4*f+5*j+5)+(f+1) from by ring,
      show (3*f+3*j+2)+1 = 3*f+3*j+3 from by ring]
  apply stepStar_trans (L_edrain (f+1) (4*f+5*j+5) 1 (3*f+3*j+3))
  rw [show 4*f+5*j+5 = (4*f+5*j+4)+1 from by ring,
      show 1+2*(f+1) = 2*f+3 from by ring,
      show (3*f+3*j+3)+(f+1) = 4*f+3*j+4 from by ring]
  apply stepStar_trans (L_bdrain (2*f+3) (4*f+5*j+4) (4*f+3*j+4))
  rw [show (4*f+5*j+4)+1+2*(2*f+3) = 8*f+5*j+11 from by ring,
      show (4*f+3*j+4)+(2*f+3) = 6*f+3*j+7 from by ring]
  apply stepStar_trans (L_adrain (8*f+5*j+11) 0 (6*f+3*j+7))
  rw [show 0+(8*f+5*j+11) = 8*f+5*j+11 from by ring]
  apply stepStar_trans (L_ddrain (6*f+3*j+7) (8*f+5*j+11) 0)
  rw [show 0+(6*f+3*j+7) = 6*f+3*j+7 from by ring]
  finish

/-- Canonical invariant: `(0,0,C,0,E)` with `2 ≤ C`, `E+1 ≤ C`, and `C ≤ 2E`. -/
def P (q : Q) : Prop := ∃ C E, q = (⟨0, 0, C, 0, E⟩ : Q) ∧ 2 ≤ C ∧ E+1 ≤ C ∧ C ≤ 2*E

/-- Every canonical state in `P` reaches the next canonical state, still in `P`. The two
branches (parity of `C`) form a complete canonical → canonical transition table. -/
theorem progress : ∀ q, P q → ∃ q', P q' ∧ q [fm]⊢⁺ q' := by
  intro q hq
  obtain ⟨C, E, rfl, hC2, hEC, hC2E⟩ := hq
  rcases Nat.even_or_odd C with ⟨m, hm⟩ | ⟨m, hm⟩
  · obtain ⟨f, hf⟩ : ∃ f, E = m + f := ⟨E - m, by omega⟩
    obtain ⟨g, hg⟩ : ∃ g, C = E + g + 1 := ⟨C - E - 1, by omega⟩
    have hCeq : C = 2*f + 2*g + 2 := by omega
    have hEeq : E = 2*f + g + 1 := by omega
    refine ⟨⟨0, 0, 8*f+5*g+7, 0, 6*f+3*g+4⟩,
      ⟨8*f+5*g+7, 6*f+3*g+4, rfl, by omega, by omega, by omega⟩, ?_⟩
    rw [hCeq, hEeq]; exact EM f g
  · obtain ⟨f, hf⟩ : ∃ f, E = m + f + 1 := ⟨E - m - 1, by omega⟩
    obtain ⟨j, hj⟩ : ∃ j, C = E + j + 1 := ⟨C - E - 1, by omega⟩
    have hCeq : C = 2*f + 2*j + 3 := by omega
    have hEeq : E = 2*f + j + 2 := by omega
    refine ⟨⟨0, 0, 8*f+5*j+11, 0, 6*f+3*j+7⟩,
      ⟨8*f+5*j+11, 6*f+3*j+7, rfl, by omega, by omega, by omega⟩, ?_⟩
    rw [hCeq, hEeq]; exact OM f j

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨0, 0, 8, 0, 4⟩ : Q)) (by execute fm 26)
  exact progress_nonhalt P progress ⟨8, 4, rfl, by omega, by omega, by omega⟩

end Sz23_694_unofficial_437
