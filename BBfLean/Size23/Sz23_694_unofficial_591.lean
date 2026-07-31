import BBfLean.FM
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# sz23_694_unofficial #591: [9/10, 1/147, 4/33, 539/2, 15/7]

Vector representation:
```
-1  2 -1  0  0
 0 -1  0 -2  0
 2 -1  0  0 -1
-1  0  0  2  1
 0  1  1 -1  0
```

This Fractran program doesn't halt.

## Orbit structure

This machine is the register relabel `(a,b,c,d,e) ↦ (a,d,b,c,e)` of the proven
non-halting machine #71 (same rule set, with the priority of the two-register rules
R1/R2 swapped); the swap never manifests on the reachable orbit, so the entire macro
structure ports verbatim. The reachable orbit runs through the canonical family
`(0, 0, 0, D, e)` with `e ≥ 2` and `e ≢ 1 (mod 3)`, where `D = 2·e + (e mod 3) - 1`.
Restricted to `e` alone the index map is the Collatz-like `e ↦ ⌈3e/2⌉`; carrying the
small `e mod 3` "sign" makes the family closed under a clean parity-driven affine map
(`e ↦ 3e/2` when `e` is even, `e ↦ (3e+1)/2` when `e` is odd), with `e ≢ 1 (mod 3)`
preserved. Since `e` grows by a factor `≈ 3/2` at every macro-step and never collapses,
the machine runs forever.

## Proof structure

Each canonical macro-step `(0,0,0,D,e) ⊢⁺ (0,0,0,D',e')` decomposes into phases,
captured by the reusable chain lemmas `chainA`, `chainB1`, `chainB2`, `chainC1`,
`chainC2` (and `phaseA`). The four `macro{0,2,3,5}` lemmas assemble them for the four
residue classes `e mod 6 ∈ {0,2,3,5}`, `advance` dispatches on `e mod 6`, and
`progress_nonhalt` turns the covered transition table into `¬halts`.

Author: Claude Opus 4.8
Tokens used: 74943
-/

namespace Sz23_694_unofficial_591

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b, c+1, d, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b+1, c, d+2, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d, e+1⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+2, e+1⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+1, c+1, d, e⟩
  | _ => none

/-- `d`-drain / `c`-build (`R5,R2` repeated): each round removes three units of `d`
and adds one unit of `c`. -/
theorem chainA (n : ℕ) : ∀ D0 e, (⟨0, 0, D0, 3*n+2, e⟩ : Q) [fm]⊢* ⟨0, 0, D0+n, 2, e⟩ := by
  induction n with
  | zero => intro D0 e; rw [show 3*0+2 = 2 from by ring, show D0+0 = D0 from by ring]; finish
  | succ n ih =>
    intro D0 e
    rw [show 3*(n+1)+2 = (3*n+2)+3 from by ring]
    step fm; step fm
    apply stepStar_trans (ih (D0+1) e)
    rw [show D0+1+n = D0+(n+1) from by ring]; finish

/-- Phase A: from `(0,0,0,3d+2,e2+1)` reach `(2,0,d+1,1,e2)`. -/
theorem phaseA (d e2 : ℕ) : (⟨0, 0, 0, 3*d+2, e2+1⟩ : Q) [fm]⊢⁺ ⟨2, 0, d+1, 1, e2⟩ := by
  apply stepStar_stepPlus_stepPlus (chainA d 0 (e2+1))
  rw [show (0:ℕ)+d = d from by ring]
  step fm; step fm; finish

/-- Phase B1 super-round (`R1,R1,R3`): each round removes two units of `c`, adds
three units of `b`, and removes one unit of `e`. -/
theorem chainB1 (n : ℕ) : ∀ c e0, (⟨2, c, 2*n, 1, e0+n⟩ : Q) [fm]⊢* ⟨2, c+3*n, 0, 1, e0⟩ := by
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

/-- Phase B2 (`R3` repeated): with `c = 0`, drain `e` into `a`, consuming `b`. -/
theorem chainB2 (n : ℕ) : ∀ a c, (⟨a, c+n, 0, 1, n⟩ : Q) [fm]⊢* ⟨a+2*n, c, 0, 1, 0⟩ := by
  induction n with
  | zero => intro a c; rw [show c+0 = c from by ring, show a+2*0 = a from by ring]; finish
  | succ n ih =>
    intro a c
    rw [show c+(n+1) = (c+n)+1 from by ring]
    step fm
    apply stepStar_trans (ih (a+2) c)
    rw [show (a+2)+2*n = a+2*(n+1) from by ring]; finish

/-- Phase C1 round (`R4,R2,R3`): each round moves two units of `b` into one unit
of `a`. -/
theorem chainC1 (n : ℕ) : ∀ a c, (⟨a+1, c+2*n, 0, 1, 0⟩ : Q) [fm]⊢* ⟨a+1+n, c, 0, 1, 0⟩ := by
  induction n with
  | zero => intro a c; rw [show c+2*0 = c from by ring, show a+1+0 = a+1 from by ring]; finish
  | succ n ih =>
    intro a c
    rw [show c+2*(n+1) = (c+2*n)+2 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (a+1) c)
    rw [show a+1+1+n = a+1+(n+1) from by ring]; finish

/-- Phase C2 (`R4` repeated): drain `a` into `d` and `e`. -/
theorem chainC2 (n : ℕ) : ∀ b0 e0, (⟨n, 0, 0, b0, e0⟩ : Q) [fm]⊢* ⟨0, 0, 0, b0+2*n, e0+n⟩ := by
  induction n with
  | zero => intro b0 e0; rw [show b0+2*0 = b0 from by ring, show e0+0 = e0 from by ring]; finish
  | succ n ih =>
    intro b0 e0
    step fm
    apply stepStar_trans (ih (b0+2) (e0+1))
    rw [show (b0+2)+2*n = b0+2*(n+1) from by ring, show (e0+1)+n = e0+(n+1) from by ring]; finish

/-- Canonical advance for `e ≡ 0 (mod 6)`, written `e = 6k+6`. -/
theorem macro0 (k : ℕ) : (⟨0, 0, 0, 12*k+11, 6*k+6⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 18*k+17, 9*k+9⟩ := by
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
theorem macro2 (m : ℕ) : (⟨0, 0, 0, 12*m+5, 6*m+2⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 18*m+5, 9*m+3⟩ := by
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
theorem macro3 (m : ℕ) : (⟨0, 0, 0, 12*m+5, 6*m+3⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 18*m+11, 9*m+5⟩ := by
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
theorem macro5 (m : ℕ) : (⟨0, 0, 0, 12*m+11, 6*m+5⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 18*m+17, 9*m+8⟩ := by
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

/-- Every canonical state `(0, 0, 0, 2e+e%3-1, e)` with `e ≥ 2` and `e ≢ 1 (mod 3)`
advances to another such canonical state. -/
theorem advance (e : ℕ) (he : 2 ≤ e) (hr : e % 3 ≠ 1) :
    ∃ e', 2 ≤ e' ∧ e' % 3 ≠ 1 ∧
      (⟨0, 0, 0, 2*e + e%3 - 1, e⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 2*e' + e'%3 - 1, e'⟩ := by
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

/-- Opening: `c₀` reaches the first canonical state `(0,0,0,5,2)`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 0, 5, 2⟩ : Q) := by
  execute fm 9

/-- The machine does not halt. -/
theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts bootstrap
  apply progress_nonhalt (fun q => ∃ e, 2 ≤ e ∧ e % 3 ≠ 1 ∧ q = (⟨0, 0, 0, 2*e + e%3 - 1, e⟩ : Q))
  · rintro q ⟨e, he, hr, rfl⟩
    obtain ⟨e', he', hr', htr⟩ := advance e he hr
    exact ⟨_, ⟨e', he', hr', rfl⟩, htr⟩
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩

end Sz23_694_unofficial_591
