import BBfLean.FM
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# sz23_694_unofficial #71: [1/45, 25/14, 4/55, 99/2, 35/3]

Vector representation:
```
 0 -2 -1  0  0
-1  0  2 -1  0
 2  0 -1  0 -1
-1  2  0  0  1
 0 -1  1  1  0
```

This Fractran program doesn't halt.

## Orbit structure

The reachable orbit runs through the canonical family `(0, b, 0, 0, e)` with
`e ≥ 2` and `e ≢ 1 (mod 3)`, where `b = 2·e + (e mod 3) - 1` (so `b = 2e-1` when
`e ≡ 0` and `b = 2e+1` when `e ≡ 2`). Restricted to a single register `e` the
index map is the Collatz-like `e ↦ ⌈3e/2⌉`; but carrying the small `e mod 3`
"sign" register makes the family closed under a clean parity-driven affine map:
`e ↦ 3e/2` when `e` is even and `e ↦ (3e+1)/2` when `e` is odd, and `e ≢ 1 (mod 3)`
is preserved. Since `e` grows by a factor `≈ 3/2` at every macro-step and never
collapses, the machine runs forever.

## Proof structure

Each canonical macro-step `(0,b,0,0,e) ⊢⁺ (0,b',0,0,e')` decomposes into phases,
captured by the reusable chain lemmas `chainA`, `chainB1`, `chainB2`, `chainC1`,
`chainC2` (and `phaseA`). The four `macro{0,2,3,5}` lemmas assemble them for the
four residue classes `e mod 6 ∈ {0,2,3,5}`, `advance` dispatches on `e mod 6`,
and `progress_nonhalt` turns the covered transition table into `¬halts`.

Author: Claude Opus 4.8
Tokens used: 167257
-/

namespace Sz23_694_unofficial_71

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+2, c+1, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a+1, b, c, d+1, e⟩ => some ⟨a, b, c+2, d, e⟩
  | ⟨a, b, c+1, d, e+1⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+2, c, d, e+1⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c+1, d+1, e⟩
  | _ => none

/-- `b`-drain / `d`-build (`R5,R1` repeated): each round moves three units of `b`
down and adds one unit of `d`. -/
theorem chainA (n : ℕ) : ∀ D0 e, (⟨0, 3*n+2, 0, D0, e⟩ : Q) [fm]⊢* ⟨0, 2, 0, D0+n, e⟩ := by
  induction n with
  | zero => intro D0 e; rw [show 3*0+2 = 2 from by ring, show D0+0 = D0 from by ring]; finish
  | succ n ih =>
    intro D0 e
    rw [show 3*(n+1)+2 = (3*n+2)+3 from by ring]
    step fm; step fm
    apply stepStar_trans (ih (D0+1) e)
    rw [show D0+1+n = D0+(n+1) from by ring]; finish

/-- Phase A: from `(0,3d+2,0,0,e2+1)` reach `(2,1,0,d+1,e2)`. -/
theorem phaseA (d e2 : ℕ) : (⟨0, 3*d+2, 0, 0, e2+1⟩ : Q) [fm]⊢⁺ ⟨2, 1, 0, d+1, e2⟩ := by
  apply stepStar_stepPlus_stepPlus (chainA d 0 (e2+1))
  rw [show (0:ℕ)+d = d from by ring]
  step fm; step fm; finish

/-- Phase B1 super-round (`R2,R2,R3`): each round removes two units of `d`, adds
three units of `c`, and removes one unit of `e`. -/
theorem chainB1 (n : ℕ) : ∀ c e0, (⟨2, 1, c, 2*n, e0+n⟩ : Q) [fm]⊢* ⟨2, 1, c+3*n, 0, e0⟩ := by
  induction n with
  | zero =>
    intro c e0
    rw [show 2*0 = 0 from by ring, show e0+0 = e0 from by ring, show c+3*0 = c from by ring]
    finish
  | succ n ih =>
    intro c e0
    rw [show 2*(n+1) = (2*n)+2 from by ring, show e0+(n+1) = (e0+n)+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (c+3) e0)
    rw [show (c+3)+3*n = c+3*(n+1) from by ring]; finish

/-- Phase B2 (`R3` repeated): with `d = 0`, drain `e` into `a` and `c`. -/
theorem chainB2 (n : ℕ) : ∀ a c, (⟨a, 1, c+n, 0, n⟩ : Q) [fm]⊢* ⟨a+2*n, 1, c, 0, 0⟩ := by
  induction n with
  | zero => intro a c; rw [show c+0 = c from by ring, show a+2*0 = a from by ring]; finish
  | succ n ih =>
    intro a c
    rw [show c+(n+1) = (c+n)+1 from by ring]
    step fm
    apply stepStar_trans (ih (a+2) c)
    rw [show (a+2)+2*n = a+2*(n+1) from by ring]; finish

/-- Phase C1 round (`R4,R1,R3`): each round moves two units of `c` into one unit
of `a`. -/
theorem chainC1 (n : ℕ) : ∀ a c, (⟨a+1, 1, c+2*n, 0, 0⟩ : Q) [fm]⊢* ⟨a+1+n, 1, c, 0, 0⟩ := by
  induction n with
  | zero => intro a c; rw [show c+2*0 = c from by ring, show a+1+0 = a+1 from by ring]; finish
  | succ n ih =>
    intro a c
    rw [show c+2*(n+1) = (c+2*n)+2 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (a+1) c)
    rw [show a+1+1+n = a+1+(n+1) from by ring]; finish

/-- Phase C2 (`R4` repeated): drain `a` into `b` and `e`. -/
theorem chainC2 (n : ℕ) : ∀ b0 e0, (⟨n, b0, 0, 0, e0⟩ : Q) [fm]⊢* ⟨0, b0+2*n, 0, 0, e0+n⟩ := by
  induction n with
  | zero => intro b0 e0; rw [show b0+2*0 = b0 from by ring, show e0+0 = e0 from by ring]; finish
  | succ n ih =>
    intro b0 e0
    step fm
    apply stepStar_trans (ih (b0+2) (e0+1))
    rw [show (b0+2)+2*n = b0+2*(n+1) from by ring, show (e0+1)+n = e0+(n+1) from by ring]; finish

/-- Canonical advance for `e ≡ 0 (mod 6)`, written `e = 6k+6`. -/
theorem macro0 (k : ℕ) : (⟨0, 12*k+11, 0, 0, 6*k+6⟩ : Q) [fm]⊢⁺ ⟨0, 18*k+17, 0, 0, 9*k+9⟩ := by
  rw [show (12*k+11:ℕ) = 3*(4*k+3)+2 from by ring, show (6*k+6:ℕ) = (6*k+5)+1 from by ring]
  apply stepPlus_stepStar_stepPlus (phaseA (4*k+3) (6*k+5))
  rw [show ((4*k+3)+1:ℕ) = 2*(2*k+2) from by ring, show (6*k+5:ℕ) = (4*k+3)+(2*k+2) from by ring]
  apply stepStar_trans (chainB1 (2*k+2) 0 (4*k+3))
  rw [show (0+3*(2*k+2):ℕ) = (2*k+3)+(4*k+3) from by ring]
  apply stepStar_trans (chainB2 (4*k+3) 2 (2*k+3))
  rw [show (2+2*(4*k+3):ℕ) = (8*k+7)+1 from by ring, show (2*k+3:ℕ) = 1+2*(k+1) from by ring]
  apply stepStar_trans (chainC1 (k+1) (8*k+7) 1)
  rw [show ((8*k+7)+1+(k+1):ℕ) = (9*k+8)+1 from by ring]
  step fm; step fm
  apply stepStar_trans (chainC2 (9*k+8) 1 1)
  rw [show (1+2*(9*k+8):ℕ) = 18*k+17 from by ring, show (1+(9*k+8):ℕ) = 9*k+9 from by ring]; finish

/-- Canonical advance for `e ≡ 2 (mod 6)`, written `e = 6m+2`. -/
theorem macro2 (m : ℕ) : (⟨0, 12*m+5, 0, 0, 6*m+2⟩ : Q) [fm]⊢⁺ ⟨0, 18*m+5, 0, 0, 9*m+3⟩ := by
  rw [show (12*m+5:ℕ) = 3*(4*m+1)+2 from by ring, show (6*m+2:ℕ) = (6*m+1)+1 from by ring]
  apply stepPlus_stepStar_stepPlus (phaseA (4*m+1) (6*m+1))
  rw [show ((4*m+1)+1:ℕ) = 2*(2*m+1) from by ring, show (6*m+1:ℕ) = (4*m)+(2*m+1) from by ring]
  apply stepStar_trans (chainB1 (2*m+1) 0 (4*m))
  rw [show (0+3*(2*m+1):ℕ) = (2*m+3)+(4*m) from by ring]
  apply stepStar_trans (chainB2 (4*m) 2 (2*m+3))
  rw [show (2+2*(4*m):ℕ) = (8*m+1)+1 from by ring, show (2*m+3:ℕ) = 1+2*(m+1) from by ring]
  apply stepStar_trans (chainC1 (m+1) (8*m+1) 1)
  rw [show ((8*m+1)+1+(m+1):ℕ) = (9*m+2)+1 from by ring]
  step fm; step fm
  apply stepStar_trans (chainC2 (9*m+2) 1 1)
  rw [show (1+2*(9*m+2):ℕ) = 18*m+5 from by ring, show (1+(9*m+2):ℕ) = 9*m+3 from by ring]; finish

/-- Canonical advance for `e ≡ 3 (mod 6)`, written `e = 6m+3`. -/
theorem macro3 (m : ℕ) : (⟨0, 12*m+5, 0, 0, 6*m+3⟩ : Q) [fm]⊢⁺ ⟨0, 18*m+11, 0, 0, 9*m+5⟩ := by
  rw [show (12*m+5:ℕ) = 3*(4*m+1)+2 from by ring, show (6*m+3:ℕ) = (6*m+2)+1 from by ring]
  apply stepPlus_stepStar_stepPlus (phaseA (4*m+1) (6*m+2))
  rw [show ((4*m+1)+1:ℕ) = 2*(2*m+1) from by ring, show (6*m+2:ℕ) = (4*m+1)+(2*m+1) from by ring]
  apply stepStar_trans (chainB1 (2*m+1) 0 (4*m+1))
  rw [show (0+3*(2*m+1):ℕ) = (2*m+2)+(4*m+1) from by ring]
  apply stepStar_trans (chainB2 (4*m+1) 2 (2*m+2))
  rw [show (2+2*(4*m+1):ℕ) = (8*m+3)+1 from by ring, show (2*m+2:ℕ) = 0+2*(m+1) from by ring]
  apply stepStar_trans (chainC1 (m+1) (8*m+3) 0)
  rw [show ((8*m+3)+1+(m+1):ℕ) = 9*m+5 from by ring]
  apply stepStar_trans (chainC2 (9*m+5) 1 0)
  rw [show (1+2*(9*m+5):ℕ) = 18*m+11 from by ring, show (0+(9*m+5):ℕ) = 9*m+5 from by ring]; finish

/-- Canonical advance for `e ≡ 5 (mod 6)`, written `e = 6m+5`. -/
theorem macro5 (m : ℕ) : (⟨0, 12*m+11, 0, 0, 6*m+5⟩ : Q) [fm]⊢⁺ ⟨0, 18*m+17, 0, 0, 9*m+8⟩ := by
  rw [show (12*m+11:ℕ) = 3*(4*m+3)+2 from by ring, show (6*m+5:ℕ) = (6*m+4)+1 from by ring]
  apply stepPlus_stepStar_stepPlus (phaseA (4*m+3) (6*m+4))
  rw [show ((4*m+3)+1:ℕ) = 2*(2*m+2) from by ring, show (6*m+4:ℕ) = (4*m+2)+(2*m+2) from by ring]
  apply stepStar_trans (chainB1 (2*m+2) 0 (4*m+2))
  rw [show (0+3*(2*m+2):ℕ) = (2*m+4)+(4*m+2) from by ring]
  apply stepStar_trans (chainB2 (4*m+2) 2 (2*m+4))
  rw [show (2+2*(4*m+2):ℕ) = (8*m+5)+1 from by ring, show (2*m+4:ℕ) = 0+2*(m+2) from by ring]
  apply stepStar_trans (chainC1 (m+2) (8*m+5) 0)
  rw [show ((8*m+5)+1+(m+2):ℕ) = 9*m+8 from by ring]
  apply stepStar_trans (chainC2 (9*m+8) 1 0)
  rw [show (1+2*(9*m+8):ℕ) = 18*m+17 from by ring, show (0+(9*m+8):ℕ) = 9*m+8 from by ring]; finish

/-- Every canonical state `(0, 2e+e%3-1, 0, 0, e)` with `e ≥ 2` and `e ≢ 1 (mod 3)`
advances to another such canonical state. -/
theorem advance (e : ℕ) (he : 2 ≤ e) (hr : e % 3 ≠ 1) :
    ∃ e', 2 ≤ e' ∧ e' % 3 ≠ 1 ∧
      (⟨0, 2*e + e%3 - 1, 0, 0, e⟩ : Q) [fm]⊢⁺ ⟨0, 2*e' + e'%3 - 1, 0, 0, e'⟩ := by
  obtain ⟨m, r, hlt, rfl⟩ : ∃ m r, r < 6 ∧ e = 6*m + r :=
    ⟨e/6, e%6, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod e 6).symm⟩
  interval_cases r
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    refine ⟨9*k+9, by omega, by omega, ?_⟩
    rw [show 2*(6*(k+1)+0) + (6*(k+1)+0)%3 - 1 = 12*k+11 from by omega,
        show (6*(k+1)+0:ℕ) = 6*k+6 from by ring,
        show 2*(9*k+9) + (9*k+9)%3 - 1 = 18*k+17 from by omega]
    exact macro0 k
  · exfalso; omega
  · refine ⟨9*m+3, by omega, by omega, ?_⟩
    rw [show 2*(6*m+2) + (6*m+2)%3 - 1 = 12*m+5 from by omega,
        show 2*(9*m+3) + (9*m+3)%3 - 1 = 18*m+5 from by omega]
    exact macro2 m
  · refine ⟨9*m+5, by omega, by omega, ?_⟩
    rw [show 2*(6*m+3) + (6*m+3)%3 - 1 = 12*m+5 from by omega,
        show 2*(9*m+5) + (9*m+5)%3 - 1 = 18*m+11 from by omega]
    exact macro3 m
  · exfalso; omega
  · refine ⟨9*m+8, by omega, by omega, ?_⟩
    rw [show 2*(6*m+5) + (6*m+5)%3 - 1 = 12*m+11 from by omega,
        show 2*(9*m+8) + (9*m+8)%3 - 1 = 18*m+17 from by omega]
    exact macro5 m

/-- Opening: `c₀` reaches the first canonical state `(0,5,0,0,2) = canon 2`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 5, 0, 0, 2⟩ : Q) := by
  execute fm 9

/-- The machine does not halt. -/
theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts bootstrap
  apply progress_nonhalt (fun q => ∃ e, 2 ≤ e ∧ e % 3 ≠ 1 ∧ q = (⟨0, 2*e + e%3 - 1, 0, 0, e⟩ : Q))
  · rintro q ⟨e, he, hr, rfl⟩
    obtain ⟨e', he', hr', htr⟩ := advance e he hr
    exact ⟨_, ⟨e', he', hr', rfl⟩, htr⟩
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩

end Sz23_694_unofficial_71
