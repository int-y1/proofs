import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #187: [14/15, 9/22, 875/2, 11/7, 4/11]

Vector representation:
```
 1 -1 -1  1  0
-1  2  0  0 -1
-1  0  3  1  0
 0  0  0 -1  1
 2  0  0  0 -1
```

This Fractran program doesn't halt. The reachable orbit passes through canonical
states `(0,0,c,d,0)` and each round drains `d` into the fuel register `e` (rule R4),
opens with `R5`, then runs interleaved `R2,R1,R1` blocks (each moving `-2` from `c`,
`+2` to `d`, `-1` from `e`, `+1` to `a`). Which register runs out first determines
the regime. When the fuel or the shallow part of `c` runs out (`c ≥ d-2`) the round
lands cleanly on `(c+d+5, 3d-1)`, tripling `d`. When `c` runs out with fuel to spare
(`c ≤ d-3`, the "deep" regime) the leftover fuel is banked into `b`, recycled through
`R4/R5`, and drained in base-3 `R5,R2,R2` cycles; this deep step lands on the boundary
`c' = d'+2`. The deep regime halts exactly when `d ≡ 0 (mod 3)` (the base-3 drain of
`e` empties `a` at `e = 0`), but the clean map always produces `d ≡ 2 (mod 3)`, and
deep states are only ever reached right after a clean step, so every deep state the
orbit visits has `d ≡ 2 (mod 3)` and never halts. The invariant
`P = (c ≥ d-2) ∨ (d ≡ 2 mod 3)` (with `c,d ≥ 1`) is therefore closed under one round,
contains the orbit, and `progress_nonhalt` closes the goal. Only the first canonical
state `(3,1)` needs a 1-step bootstrap.

Author: Claude Code (Opus 4.8)
Tokens used: 194102
-/

namespace Sz23_694_unofficial_187

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+1, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e+1⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+3, d+1, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a+2, b, c, d, e⟩
  | _ => none

/-! ## Phase lemmas -/

/-- Phase A: drain register `d` into register `e` (rule R4), with `a = b = 0`. -/
theorem phaseA : ∀ D c e, ((0,0,c,D,e):Q) [fm]⊢* (0,0,c,0,e+D) := by
  intro D; induction' D with D ih <;> intro c e
  · finish
  · step fm
    rw [show e+(D+1) = (e+1)+D from by ring]
    exact ih c (e+1)

/-- R4 drain with `a = c = 0` (used to recycle `d` back into fuel `e`). -/
theorem R4c0 : ∀ D b e, ((0,b,0,D,e):Q) [fm]⊢* (0,b,0,0,e+D) := by
  intro D; induction' D with D ih <;> intro b e
  · finish
  · step fm
    rw [show e+(D+1) = (e+1)+D from by ring]
    exact ih b (e+1)

/-- One `R2,R1,R1` block: `-1` from `e`, `-2` from `c`, `+2` on `d`, `+1` on `a`. -/
theorem BLOCK : ∀ n a c d e, ((a+1,0,c+2*n,d,n+e):Q) [fm]⊢* (a+1+n,0,c,d+2*n,e) := by
  intro n; induction' n with k ih <;> intro a c d e
  · simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add]; finish
  · rw [show c+2*(k+1) = (c+2*k+1)+1 from by ring, show (k+1)+e = (k+e)+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (a+1) c (d+2) e)
    rw [show a+1+1+k = a+1+(k+1) from by ring, show (d+2)+2*k = d+2*(k+1) from by ring]
    finish

/-- `R3` drain: with `b = e = 0`, drain `a` into `c` (each `a` adds `3` to `c`, `1` to `d`). -/
theorem R3DRAIN : ∀ A c d, ((A,0,c,d,0):Q) [fm]⊢* (0,0,c+3*A,d+A,0) := by
  intro A; induction' A with A ih <;> intro c d
  · simp only [Nat.mul_zero, Nat.add_zero]; finish
  · step fm
    apply stepStar_trans (ih (c+3) (d+1))
    rw [show (c+3)+3*A = c+3*(A+1) from by ring, show (d+1)+A = d+(A+1) from by ring]
    finish

/-- Bank `a` (drain register `a` via `R2`, `c = 0`): each `R2` removes `1` from `a`
and `e`, adds `2` to `b`. -/
theorem bankA : ∀ a b d f, ((a,b,0,d,a+f):Q) [fm]⊢* (0,b+2*a,0,d,f) := by
  intro a; induction' a with a ih <;> intro b d f
  · simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add]; finish
  · rw [show (a+1)+f = (a+f)+1 from by ring]
    step fm
    apply stepStar_trans (ih (b+2) d f)
    rw [show (b+2)+2*a = b+2*(a+1) from by ring]
    finish

/-- Bank `e` (drain register `e` via `R2`, `c = 0`): drains `e = m` into `b`. -/
theorem bankE : ∀ m a b d, ((a+m,b,0,d,m):Q) [fm]⊢* (a,b+2*m,0,d,0) := by
  intro m; induction' m with k ih <;> intro a b d
  · simp only [Nat.add_zero, Nat.mul_zero]; finish
  · rw [show a+(k+1) = (a+k)+1 from by ring]
    step fm
    apply stepStar_trans (ih a (b+2) d)
    rw [show (b+2)+2*k = b+2*(k+1) from by ring]
    finish

/-- Base-3 drain of the fuel: `k` cycles of `R5,R2,R2` (each `-3` on `e`, `+4` on `b`)
then a final `R5,R2`, ending with `a = 1`. -/
theorem baseThree : ∀ k b, ((0,b,0,0,3*k+2):Q) [fm]⊢* (1,b+4*k+2,0,0,0) := by
  intro k; induction' k with k ih <;> intro b
  · simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero]
    step fm; step fm; finish
  · rw [show 3*(k+1)+2 = (3*k+2)+3 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (b+4))
    rw [show (b+4)+4*k+2 = b+4*(k+1)+2 from by ring]
    finish

/-- General `a`/`b` drain (`e = 0`): drain `a` and `b` into `c` and `d`. Each `R3`
refills `c` (`+3`) and `+1` on `d`; each `R1` moves `-1` on `b`, `-1` on `c`, `+1` on
`a`, `+1` on `d`. Proven by bound induction on `5*A+5*B+c`. -/
theorem GDRAIN : ∀ N A B c d, 5*A+5*B+c ≤ N → (B = 0 ∨ 1 ≤ A + c) →
    ((A,B,c,d,0):Q) [fm]⊢* (0,0,c+3*A+2*B,d+A+2*B,0) := by
  intro N; induction' N with N ih
  · intro A B c d hN _
    obtain ⟨rfl, rfl, rfl⟩ : A = 0 ∧ B = 0 ∧ c = 0 := by omega
    simp only [Nat.mul_zero, Nat.add_zero]; finish
  · intro A B c d hN hH
    rcases B with _ | B''
    · simp only [Nat.mul_zero, Nat.add_zero]
      exact R3DRAIN A c d
    · rcases c with _ | c''
      · have hA : 1 ≤ A := by rcases hH with h | h <;> omega
        obtain ⟨A'', rfl⟩ : ∃ A'', A = A'' + 1 := ⟨A-1, by omega⟩
        step fm
        apply stepStar_trans (ih A'' (B''+1) 3 (d+1) (by omega) (by omega))
        rw [show (3:ℕ)+3*A''+2*(B''+1) = 0+3*(A''+1)+2*(B''+1) from by ring,
            show (d+1)+A''+2*(B''+1) = d+(A''+1)+2*(B''+1) from by ring]
        finish
      · step fm
        apply stepStar_trans (ih (A+1) B'' c'' (d+1) (by omega) (by omega))
        rw [show c''+3*(A+1)+2*B'' = (c''+1)+3*A+2*(B''+1) from by ring,
            show (d+1)+(A+1)+2*B'' = d+A+2*(B''+1) from by ring]
        finish

/-- Flush from `(1,B,0,0,0)`: one `R3` then `GDRAIN`, landing on `c = 3+2B`,
`d = 1+2B`. -/
theorem flush : ∀ B, ((1,B,0,0,0):Q) [fm]⊢* (0,0,3+2*B,1+2*B,0) := by
  intro B
  step fm
  have h := GDRAIN (5*0+5*B+3) 0 B 3 1 (by omega) (by omega)
  rw [show (3:ℕ)+3*0+2*B = 3+2*B from by ring, show (1:ℕ)+0+2*B = 1+2*B from by ring] at h
  exact h

/-! ## Canonical → canonical macros -/

/-- Regime E (fuel runs out first, `c = 2D+g ≥ 2(d-1)`, `d = D+1`):
lands on `(c+d+5, 3d-1)`. -/
theorem macroE : ∀ D g, ((0,0,2*D+g,D+1,0):Q) [fm]⊢⁺ (0,0,3*D+g+6,3*D+2,0) := by
  intro D g
  refine stepStar_stepPlus ?_ (by intro heq; simp only [Prod.mk.injEq] at heq; omega)
  have hpa : ((0,0,2*D+g,D+1,0):Q) [fm]⊢* (0,0,2*D+g,0,D+1) := by
    have h := phaseA (D+1) (2*D+g) 0; rwa [show (0:ℕ)+(D+1) = D+1 from by ring] at h
  have hop : ((0,0,2*D+g,0,D+1):Q) [fm]⊢* (2,0,2*D+g,0,D) := by step fm; finish
  have hbl : ((2,0,2*D+g,0,D):Q) [fm]⊢* (D+2,0,g,2*D,0) := by
    have h := BLOCK D 1 g 0 0
    rw [show g+2*D = 2*D+g from by ring, show (1:ℕ)+1 = 2 from by ring,
        show D+0 = D from by ring, show (1:ℕ)+1+D = D+2 from by ring,
        show (0:ℕ)+2*D = 2*D from by ring] at h
    exact h
  have hdr : ((D+2,0,g,2*D,0):Q) [fm]⊢* (0,0,3*D+g+6,3*D+2,0) := by
    have h := R3DRAIN (D+2) g (2*D)
    rw [show g+3*(D+2) = 3*D+g+6 from by ring, show 2*D+(D+2) = 3*D+2 from by ring] at h
    exact h
  exact stepStar_trans hpa (stepStar_trans hop (stepStar_trans hbl hdr))

/-- Regime C shallow, `c` even (`c = 2n`, `d = n+2+j`, `j ≤ n`): `c` runs out, then
bank the leftover fuel into `b` and flush. Lands on `(c+d+5, 3d-1)`. -/
theorem macroCShEven : ∀ n j, j ≤ n →
    ((0,0,2*n,n+2+j,0):Q) [fm]⊢⁺ (0,0,3*n+j+7,3*n+3*j+5,0) := by
  intro n j hj
  refine stepStar_stepPlus ?_ (by intro heq; simp only [Prod.mk.injEq] at heq; omega)
  have hpa : ((0,0,2*n,n+2+j,0):Q) [fm]⊢* (0,0,2*n,0,n+2+j) := by
    have h := phaseA (n+2+j) (2*n) 0; rwa [show (0:ℕ)+(n+2+j) = n+2+j from by ring] at h
  have hop : ((0,0,2*n,0,n+2+j):Q) [fm]⊢* (2,0,2*n,0,n+1+j) := by
    rw [show n+2+j = (n+1+j)+1 from by ring]; step fm; finish
  have hbl : ((2,0,2*n,0,n+1+j):Q) [fm]⊢* (n+2,0,0,2*n,1+j) := by
    have h := BLOCK n 1 0 0 (1+j)
    rw [show (0:ℕ)+2*n = 2*n from by ring, show n+(1+j) = n+1+j from by ring,
        show (1:ℕ)+1 = 2 from by ring, show (1:ℕ)+1+n = n+2 from by ring] at h
    exact h
  have hbk : ((n+2,0,0,2*n,1+j):Q) [fm]⊢* (n+1-j,2*(1+j),0,2*n,0) := by
    have h := bankE (1+j) (n+1-j) 0 (2*n)
    rw [show (n+1-j)+(1+j) = n+2 from by omega, show (0:ℕ)+2*(1+j) = 2*(1+j) from by ring] at h
    exact h
  have hfl : ((n+1-j,2*(1+j),0,2*n,0):Q) [fm]⊢* (0,0,3*n+j+7,3*n+3*j+5,0) := by
    have h := GDRAIN (5*(n+1-j)+5*(2*(1+j))+0) (n+1-j) (2*(1+j)) 0 (2*n) (by omega) (by omega)
    rw [show (0:ℕ)+3*(n+1-j)+2*(2*(1+j)) = 3*n+j+7 from by omega,
        show 2*n+(n+1-j)+2*(2*(1+j)) = 3*n+3*j+5 from by omega] at h
    exact h
  exact stepStar_trans hpa (stepStar_trans hop (stepStar_trans hbl (stepStar_trans hbk hfl)))

/-- Regime C shallow, `c` odd (`c = 2n+1`, `d = n+2+j`, `j ≤ n+1`).
Lands on `(c+d+5, 3d-1)`. -/
theorem macroCShOdd : ∀ n j, j ≤ n+1 →
    ((0,0,2*n+1,n+2+j,0):Q) [fm]⊢⁺ (0,0,3*n+j+8,3*n+3*j+5,0) := by
  intro n j hj
  refine stepStar_stepPlus ?_ (by intro heq; simp only [Prod.mk.injEq] at heq; omega)
  have hpa : ((0,0,2*n+1,n+2+j,0):Q) [fm]⊢* (0,0,2*n+1,0,n+2+j) := by
    have h := phaseA (n+2+j) (2*n+1) 0; rwa [show (0:ℕ)+(n+2+j) = n+2+j from by ring] at h
  have hop : ((0,0,2*n+1,0,n+2+j):Q) [fm]⊢* (2,0,2*n+1,0,n+1+j) := by
    rw [show n+2+j = (n+1+j)+1 from by ring]; step fm; finish
  have hbl : ((2,0,2*n+1,0,n+1+j):Q) [fm]⊢* (n+2,0,1,2*n,1+j) := by
    have h := BLOCK n 1 1 0 (1+j)
    rw [show (1:ℕ)+2*n = 2*n+1 from by ring, show n+(1+j) = n+1+j from by ring,
        show (1:ℕ)+1 = 2 from by ring, show (1:ℕ)+1+n = n+2 from by ring,
        show (0:ℕ)+2*n = 2*n from by ring] at h
    exact h
  have hc1 : ((n+2,0,1,2*n,1+j):Q) [fm]⊢* (n+2,1,0,2*n+1,j) := by
    rw [show 1+j = j+1 from by ring]; step fm; step fm; finish
  have hbk : ((n+2,1,0,2*n+1,j):Q) [fm]⊢* (n+2-j,1+2*j,0,2*n+1,0) := by
    have h := bankE j (n+2-j) 1 (2*n+1)
    rw [show (n+2-j)+j = n+2 from by omega, show (1:ℕ)+2*j = 1+2*j from by ring] at h
    exact h
  have hfl : ((n+2-j,1+2*j,0,2*n+1,0):Q) [fm]⊢* (0,0,3*n+j+8,3*n+3*j+5,0) := by
    have h := GDRAIN (5*(n+2-j)+5*(1+2*j)+0) (n+2-j) (1+2*j) 0 (2*n+1) (by omega) (by omega)
    rw [show (0:ℕ)+3*(n+2-j)+2*(1+2*j) = 3*n+j+8 from by omega,
        show (2*n+1)+(n+2-j)+2*(1+2*j) = 3*n+3*j+5 from by omega] at h
    exact h
  exact stepStar_trans hpa (stepStar_trans hop (stepStar_trans hbl
    (stepStar_trans hc1 (stepStar_trans hbk hfl))))

/-- Regime C deep, `c` even (`c = 2n`, `d = 3M+5`, `2n ≤ 3M+2`): `c` runs out with
fuel to spare; the leftover fuel is banked, recycled through `R4`, and drained in
base-3 `R5,R2,R2` cycles. Lands on the boundary `(4n+8M+15, 4n+8M+13)`. -/
theorem macroCDeepEven : ∀ n M, 2*n ≤ 3*M+2 →
    ((0,0,2*n,3*M+5,0):Q) [fm]⊢⁺ (0,0,4*n+8*M+15,4*n+8*M+13,0) := by
  intro n M hnM
  refine stepStar_stepPlus ?_ (by intro heq; simp only [Prod.mk.injEq] at heq; omega)
  have hpa : ((0,0,2*n,3*M+5,0):Q) [fm]⊢* (0,0,2*n,0,3*M+5) := by
    have h := phaseA (3*M+5) (2*n) 0; rwa [show (0:ℕ)+(3*M+5) = 3*M+5 from by ring] at h
  have hop : ((0,0,2*n,0,3*M+5):Q) [fm]⊢* (2,0,2*n,0,3*M+4) := by
    rw [show 3*M+5 = (3*M+4)+1 from by ring]; step fm; finish
  have hbl : ((2,0,2*n,0,3*M+4):Q) [fm]⊢* (n+2,0,0,2*n,3*M+4-n) := by
    have h := BLOCK n 1 0 0 (3*M+4-n)
    rw [show (0:ℕ)+2*n = 2*n from by ring, show n+(3*M+4-n) = 3*M+4 from by omega,
        show (1:ℕ)+1 = 2 from by ring, show (1:ℕ)+1+n = n+2 from by ring] at h
    exact h
  have hbk : ((n+2,0,0,2*n,3*M+4-n):Q) [fm]⊢* (0,2*n+4,0,2*n,3*M+2-2*n) := by
    have h := bankA (n+2) 0 (2*n) (3*M+2-2*n)
    rw [show (n+2)+(3*M+2-2*n) = 3*M+4-n from by omega,
        show (0:ℕ)+2*(n+2) = 2*n+4 from by ring] at h
    exact h
  have hre : ((0,2*n+4,0,2*n,3*M+2-2*n):Q) [fm]⊢* (0,2*n+4,0,0,3*M+2) := by
    have h := R4c0 (2*n) (2*n+4) (3*M+2-2*n)
    rw [show (3*M+2-2*n)+2*n = 3*M+2 from by omega] at h
    exact h
  have hb3 : ((0,2*n+4,0,0,3*M+2):Q) [fm]⊢* (1,2*n+4*M+6,0,0,0) := by
    have h := baseThree M (2*n+4)
    rw [show (2*n+4)+4*M+2 = 2*n+4*M+6 from by ring] at h
    exact h
  have hfl : ((1,2*n+4*M+6,0,0,0):Q) [fm]⊢* (0,0,4*n+8*M+15,4*n+8*M+13,0) := by
    have h := flush (2*n+4*M+6)
    rw [show 3+2*(2*n+4*M+6) = 4*n+8*M+15 from by ring,
        show 1+2*(2*n+4*M+6) = 4*n+8*M+13 from by ring] at h
    exact h
  exact stepStar_trans hpa (stepStar_trans hop (stepStar_trans hbl
    (stepStar_trans hbk (stepStar_trans hre (stepStar_trans hb3 hfl)))))

/-- Regime C deep, `c` odd (`c = 2n+1`, `d = 3M+5`, `2n ≤ 3M+1`).
Lands on the boundary `(4n+8M+17, 4n+8M+15)`. -/
theorem macroCDeepOdd : ∀ n M, 2*n ≤ 3*M+1 →
    ((0,0,2*n+1,3*M+5,0):Q) [fm]⊢⁺ (0,0,4*n+8*M+17,4*n+8*M+15,0) := by
  intro n M hnM
  refine stepStar_stepPlus ?_ (by intro heq; simp only [Prod.mk.injEq] at heq; omega)
  have hpa : ((0,0,2*n+1,3*M+5,0):Q) [fm]⊢* (0,0,2*n+1,0,3*M+5) := by
    have h := phaseA (3*M+5) (2*n+1) 0; rwa [show (0:ℕ)+(3*M+5) = 3*M+5 from by ring] at h
  have hop : ((0,0,2*n+1,0,3*M+5):Q) [fm]⊢* (2,0,2*n+1,0,3*M+4) := by
    rw [show 3*M+5 = (3*M+4)+1 from by ring]; step fm; finish
  have hbl : ((2,0,2*n+1,0,3*M+4):Q) [fm]⊢* (n+2,0,1,2*n,3*M+4-n) := by
    have h := BLOCK n 1 1 0 (3*M+4-n)
    rw [show (1:ℕ)+2*n = 2*n+1 from by ring, show n+(3*M+4-n) = 3*M+4 from by omega,
        show (1:ℕ)+1 = 2 from by ring, show (1:ℕ)+1+n = n+2 from by ring,
        show (0:ℕ)+2*n = 2*n from by ring] at h
    exact h
  have hc1 : ((n+2,0,1,2*n,3*M+4-n):Q) [fm]⊢* (n+2,1,0,2*n+1,3*M+3-n) := by
    rw [show 3*M+4-n = (3*M+3-n)+1 from by omega]; step fm; step fm; finish
  have hbk : ((n+2,1,0,2*n+1,3*M+3-n):Q) [fm]⊢* (0,2*n+5,0,2*n+1,3*M+1-2*n) := by
    have h := bankA (n+2) 1 (2*n+1) (3*M+1-2*n)
    rw [show (n+2)+(3*M+1-2*n) = 3*M+3-n from by omega,
        show (1:ℕ)+2*(n+2) = 2*n+5 from by ring] at h
    exact h
  have hre : ((0,2*n+5,0,2*n+1,3*M+1-2*n):Q) [fm]⊢* (0,2*n+5,0,0,3*M+2) := by
    have h := R4c0 (2*n+1) (2*n+5) (3*M+1-2*n)
    rw [show (3*M+1-2*n)+(2*n+1) = 3*M+2 from by omega] at h
    exact h
  have hb3 : ((0,2*n+5,0,0,3*M+2):Q) [fm]⊢* (1,2*n+4*M+7,0,0,0) := by
    have h := baseThree M (2*n+5)
    rw [show (2*n+5)+4*M+2 = 2*n+4*M+7 from by ring] at h
    exact h
  have hfl : ((1,2*n+4*M+7,0,0,0):Q) [fm]⊢* (0,0,4*n+8*M+17,4*n+8*M+15,0) := by
    have h := flush (2*n+4*M+7)
    rw [show 3+2*(2*n+4*M+7) = 4*n+8*M+17 from by ring,
        show 1+2*(2*n+4*M+7) = 4*n+8*M+15 from by ring] at h
    exact h
  exact stepStar_trans hpa (stepStar_trans hop (stepStar_trans hbl
    (stepStar_trans hc1 (stepStar_trans hbk (stepStar_trans hre (stepStar_trans hb3 hfl))))))

/-! ## Invariant and main theorem -/

/-- The closed non-halting region: canonical `(0,0,c,d,0)` with `c,d ≥ 1` and either
`c ≥ d-2` (clean regime) or `d ≡ 2 (mod 3)` (safe deep regime). -/
def P (q : Q) : Prop := ∃ c d, q = ((0,0,c,d,0):Q) ∧ 1 ≤ c ∧ 1 ≤ d ∧ (d ≤ c+2 ∨ d % 3 = 2)

theorem progress : ∀ q, P q → ∃ q', P q' ∧ q [fm]⊢⁺ q' := by
  intro q hq
  obtain ⟨c, d, rfl, hc, hd, hP⟩ := hq
  rcases Nat.lt_or_ge (c+2) (2*d) with hlt | hE
  · rcases Nat.lt_or_ge (c+2) d with hDeep | hSh
    · -- Regime C deep: c ≤ d-3, so d ≡ 2 (mod 3)
      have hmod : d % 3 = 2 := by rcases hP with h | h <;> omega
      obtain ⟨M, rfl⟩ : ∃ M, d = 3*M+5 := ⟨(d-5)/3, by omega⟩
      rcases Nat.even_or_odd c with ⟨n, hn⟩ | ⟨n, hn⟩
      · obtain rfl : c = 2*n := by omega
        exact ⟨_, ⟨4*n+8*M+15, 4*n+8*M+13, rfl, by omega, by omega, by omega⟩,
          macroCDeepEven n M (by omega)⟩
      · obtain rfl : c = 2*n+1 := by omega
        exact ⟨_, ⟨4*n+8*M+17, 4*n+8*M+15, rfl, by omega, by omega, by omega⟩,
          macroCDeepOdd n M (by omega)⟩
    · -- Regime C shallow: d-2 ≤ c ≤ 2d-3
      rcases Nat.even_or_odd c with ⟨n, hn⟩ | ⟨n, hn⟩
      · obtain ⟨j, rfl⟩ : ∃ j, d = n+2+j := ⟨d-n-2, by omega⟩
        obtain rfl : c = 2*n := by omega
        exact ⟨_, ⟨3*n+j+7, 3*n+3*j+5, rfl, by omega, by omega, by omega⟩,
          macroCShEven n j (by omega)⟩
      · obtain ⟨j, rfl⟩ : ∃ j, d = n+2+j := ⟨d-n-2, by omega⟩
        obtain rfl : c = 2*n+1 := by omega
        exact ⟨_, ⟨3*n+j+8, 3*n+3*j+5, rfl, by omega, by omega, by omega⟩,
          macroCShOdd n j (by omega)⟩
  · -- Regime E: c ≥ 2d-2
    obtain ⟨D, rfl⟩ : ∃ D, d = D+1 := ⟨d-1, by omega⟩
    obtain ⟨g, rfl⟩ : ∃ g, c = 2*D+g := ⟨c-2*D, by omega⟩
    exact ⟨_, ⟨3*D+g+6, 3*D+2, rfl, by omega, by omega, by omega⟩, macroE D g⟩

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (0,0,3,1,0)) (by execute fm 1)
  exact progress_nonhalt P progress ⟨3, 1, rfl, by omega, by omega, by omega⟩

end Sz23_694_unofficial_187
