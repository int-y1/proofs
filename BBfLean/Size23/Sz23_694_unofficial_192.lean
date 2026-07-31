import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #192: [14/15, 9/77, 250/7, 11/2, 49/11]

Vector representation:
```
 1 -1 -1  1  0
 0  2  0 -1 -1
 1  0  3 -1  0
-1  0  0  0  1
 0  0  0  2 -1
```

This Fractran program doesn't halt. It is matrix-similar to the proven holdout #187
(identical up to swapping registers `a` and `d`), so the same three-regime base-3
odometer analysis applies. The reachable orbit passes through canonical states
`(a,0,c,0,0)` where the "size" register `a` triples each round (`a ↦ 3a-1`). Each
round opens with `R4` draining `a` into fuel `e`, then `R5` and interleaved `R2,R1,R1`
blocks (each moving `-1` from `e`, `-2` from `c`, `+2` to `d`, `+1` to `a`). Which
register runs out first fixes the regime. When the fuel or the shallow part of `c`
runs out (`a ≤ c+2`) the round lands cleanly with `a` tripling. When `c` runs out with
fuel to spare (the "deep" regime, `a ≥ c+3`) the leftover fuel is banked into `b`,
recycled through `R4/R5`, and drained in base-3 `R5,R2,R2` cycles; this deep step lands
on the boundary `a = c+2`. The deep regime halts exactly when `a ≡ 0 (mod 3)`, but the
clean map always produces `a ≡ 2 (mod 3)`, and deep states are only ever reached right
after a clean step, so every deep state the orbit visits has `a ≡ 2 (mod 3)` and never
halts. The invariant `P = (a ≤ c+2) ∨ (a ≡ 2 mod 3)` (with `a,c ≥ 1`) is therefore
closed under one round, contains the orbit, and `progress_nonhalt` closes the goal.
The first canonical state `(2,0,6,0,0)` needs a 4-step bootstrap.

Author: Claude Code (Opus 4.8)
Tokens used: 102350
-/

namespace Sz23_694_unofficial_192

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+1, b, c, d+1, e⟩
  | ⟨a, b, c, d+1, e+1⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a+1, b, c+3, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c, d+2, e⟩
  | _ => none

/-! ## Phase lemmas -/

/-- Phase A: drain register `a` into register `e` (rule R4), with `b = d = 0`. -/
theorem phaseA : ∀ D c e, ((D,0,c,0,e):Q) [fm]⊢* (0,0,c,0,e+D) := by
  intro D; induction' D with D ih <;> intro c e
  · finish
  · step fm
    rw [show e+(D+1) = (e+1)+D from by ring]
    exact ih c (e+1)

/-- R4 drain with `c = d = 0` (used to recycle `a` back into fuel `e`). -/
theorem R4c0 : ∀ D b e, ((D,b,0,0,e):Q) [fm]⊢* (0,b,0,0,e+D) := by
  intro D; induction' D with D ih <;> intro b e
  · finish
  · step fm
    rw [show e+(D+1) = (e+1)+D from by ring]
    exact ih b (e+1)

/-- One `R2,R1,R1` block: `-1` from `e`, `-2` from `c`, `+2` on `a`, `+1` on `d`. -/
theorem BLOCK : ∀ n a c d e, ((d,0,c+2*n,a+1,n+e):Q) [fm]⊢* (d+2*n,0,c,a+1+n,e) := by
  intro n; induction' n with k ih <;> intro a c d e
  · simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add]; finish
  · rw [show c+2*(k+1) = (c+2*k+1)+1 from by ring, show (k+1)+e = (k+e)+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (a+1) c (d+2) e)
    rw [show a+1+1+k = a+1+(k+1) from by ring, show (d+2)+2*k = d+2*(k+1) from by ring]
    finish

/-- `R3` drain: with `b = e = 0`, drain `d` into `c` (each `d` adds `3` to `c`, `1` to `a`). -/
theorem R3DRAIN : ∀ A c d, ((d,0,c,A,0):Q) [fm]⊢* (d+A,0,c+3*A,0,0) := by
  intro A; induction' A with A ih <;> intro c d
  · simp only [Nat.mul_zero, Nat.add_zero]; finish
  · step fm
    apply stepStar_trans (ih (c+3) (d+1))
    rw [show (c+3)+3*A = c+3*(A+1) from by ring, show (d+1)+A = d+(A+1) from by ring]
    finish

/-- Bank `d` (drain register `d` via `R2`, `c = 0`): each `R2` removes `1` from `d`
and `e`, adds `2` to `b`. -/
theorem bankA : ∀ a b d f, ((d,b,0,a,a+f):Q) [fm]⊢* (d,b+2*a,0,0,f) := by
  intro a; induction' a with a ih <;> intro b d f
  · simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add]; finish
  · rw [show (a+1)+f = (a+f)+1 from by ring]
    step fm
    apply stepStar_trans (ih (b+2) d f)
    rw [show (b+2)+2*a = b+2*(a+1) from by ring]
    finish

/-- Bank `e` (drain register `e` via `R2`, `c = 0`): drains `e = m` into `b`. -/
theorem bankE : ∀ m a b d, ((d,b,0,a+m,m):Q) [fm]⊢* (d,b+2*m,0,a,0) := by
  intro m; induction' m with k ih <;> intro a b d
  · simp only [Nat.add_zero, Nat.mul_zero]; finish
  · rw [show a+(k+1) = (a+k)+1 from by ring]
    step fm
    apply stepStar_trans (ih a (b+2) d)
    rw [show (b+2)+2*k = b+2*(k+1) from by ring]
    finish

/-- Base-3 drain of the fuel: `k` cycles of `R5,R2,R2` (each `-3` on `e`, `+4` on `b`)
then a final `R5,R2`, ending with `d = 1`. -/
theorem baseThree : ∀ k b, ((0,b,0,0,3*k+2):Q) [fm]⊢* (0,b+4*k+2,0,1,0) := by
  intro k; induction' k with k ih <;> intro b
  · simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero]
    step fm; step fm; finish
  · rw [show 3*(k+1)+2 = (3*k+2)+3 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (b+4))
    rw [show (b+4)+4*k+2 = b+4*(k+1)+2 from by ring]
    finish

/-- General `d`/`b` drain (`e = 0`): drain `d` and `b` into `c` and `a`. Each `R3`
refills `c` (`+3`) and `+1` on `a`; each `R1` moves `-1` on `b`, `-1` on `c`, `+1` on
`d`, `+1` on `a`. Proven by bound induction on `5*A+5*B+c`. -/
theorem GDRAIN : ∀ N A B c d, 5*A+5*B+c ≤ N → (B = 0 ∨ 1 ≤ A + c) →
    ((d,B,c,A,0):Q) [fm]⊢* (d+A+2*B,0,c+3*A+2*B,0,0) := by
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

/-- Flush from `(0,B,0,1,0)`: one `R3` then `GDRAIN`, landing on `c = 3+2B`,
`a = 1+2B`. -/
theorem flush : ∀ B, ((0,B,0,1,0):Q) [fm]⊢* (1+2*B,0,3+2*B,0,0) := by
  intro B
  step fm
  have h := GDRAIN (5*0+5*B+3) 0 B 3 1 (by omega) (by omega)
  rw [show (3:ℕ)+3*0+2*B = 3+2*B from by ring, show (1:ℕ)+0+2*B = 1+2*B from by ring] at h
  exact h

/-! ## Canonical → canonical macros -/

/-- Regime E (fuel runs out first, `c = 2D+g ≥ 2(a-1)`, `a = D+1`):
lands on `(3D+2, 3D+g+6)`. -/
theorem macroE : ∀ D g, ((D+1,0,2*D+g,0,0):Q) [fm]⊢⁺ (3*D+2,0,3*D+g+6,0,0) := by
  intro D g
  refine stepStar_stepPlus ?_ (by intro heq; simp only [Prod.mk.injEq] at heq; omega)
  have hpa : ((D+1,0,2*D+g,0,0):Q) [fm]⊢* (0,0,2*D+g,0,D+1) := by
    have h := phaseA (D+1) (2*D+g) 0; rwa [show (0:ℕ)+(D+1) = D+1 from by ring] at h
  have hop : ((0,0,2*D+g,0,D+1):Q) [fm]⊢* (0,0,2*D+g,2,D) := by step fm; finish
  have hbl : ((0,0,2*D+g,2,D):Q) [fm]⊢* (2*D,0,g,D+2,0) := by
    have h := BLOCK D 1 g 0 0
    rw [show g+2*D = 2*D+g from by ring, show (1:ℕ)+1 = 2 from by ring,
        show D+0 = D from by ring, show (1:ℕ)+1+D = D+2 from by ring,
        show (0:ℕ)+2*D = 2*D from by ring] at h
    exact h
  have hdr : ((2*D,0,g,D+2,0):Q) [fm]⊢* (3*D+2,0,3*D+g+6,0,0) := by
    have h := R3DRAIN (D+2) g (2*D)
    rw [show g+3*(D+2) = 3*D+g+6 from by ring, show 2*D+(D+2) = 3*D+2 from by ring] at h
    exact h
  exact stepStar_trans hpa (stepStar_trans hop (stepStar_trans hbl hdr))

/-- Regime C shallow, `c` even (`c = 2n`, `a = n+2+j`, `j ≤ n`): `c` runs out, then
bank the leftover fuel into `b` and flush. Lands on `(3n+3j+5, 3n+j+7)`. -/
theorem macroCShEven : ∀ n j, j ≤ n →
    ((n+2+j,0,2*n,0,0):Q) [fm]⊢⁺ (3*n+3*j+5,0,3*n+j+7,0,0) := by
  intro n j hj
  refine stepStar_stepPlus ?_ (by intro heq; simp only [Prod.mk.injEq] at heq; omega)
  have hpa : ((n+2+j,0,2*n,0,0):Q) [fm]⊢* (0,0,2*n,0,n+2+j) := by
    have h := phaseA (n+2+j) (2*n) 0; rwa [show (0:ℕ)+(n+2+j) = n+2+j from by ring] at h
  have hop : ((0,0,2*n,0,n+2+j):Q) [fm]⊢* (0,0,2*n,2,n+1+j) := by
    rw [show n+2+j = (n+1+j)+1 from by ring]; step fm; finish
  have hbl : ((0,0,2*n,2,n+1+j):Q) [fm]⊢* (2*n,0,0,n+2,1+j) := by
    have h := BLOCK n 1 0 0 (1+j)
    rw [show (0:ℕ)+2*n = 2*n from by ring, show n+(1+j) = n+1+j from by ring,
        show (1:ℕ)+1 = 2 from by ring, show (1:ℕ)+1+n = n+2 from by ring] at h
    exact h
  have hbk : ((2*n,0,0,n+2,1+j):Q) [fm]⊢* (2*n,2*(1+j),0,n+1-j,0) := by
    have h := bankE (1+j) (n+1-j) 0 (2*n)
    rw [show (n+1-j)+(1+j) = n+2 from by omega, show (0:ℕ)+2*(1+j) = 2*(1+j) from by ring] at h
    exact h
  have hfl : ((2*n,2*(1+j),0,n+1-j,0):Q) [fm]⊢* (3*n+3*j+5,0,3*n+j+7,0,0) := by
    have h := GDRAIN (5*(n+1-j)+5*(2*(1+j))+0) (n+1-j) (2*(1+j)) 0 (2*n) (by omega) (by omega)
    rw [show (0:ℕ)+3*(n+1-j)+2*(2*(1+j)) = 3*n+j+7 from by omega,
        show 2*n+(n+1-j)+2*(2*(1+j)) = 3*n+3*j+5 from by omega] at h
    exact h
  exact stepStar_trans hpa (stepStar_trans hop (stepStar_trans hbl (stepStar_trans hbk hfl)))

/-- Regime C shallow, `c` odd (`c = 2n+1`, `a = n+2+j`, `j ≤ n+1`).
Lands on `(3n+3j+5, 3n+j+8)`. -/
theorem macroCShOdd : ∀ n j, j ≤ n+1 →
    ((n+2+j,0,2*n+1,0,0):Q) [fm]⊢⁺ (3*n+3*j+5,0,3*n+j+8,0,0) := by
  intro n j hj
  refine stepStar_stepPlus ?_ (by intro heq; simp only [Prod.mk.injEq] at heq; omega)
  have hpa : ((n+2+j,0,2*n+1,0,0):Q) [fm]⊢* (0,0,2*n+1,0,n+2+j) := by
    have h := phaseA (n+2+j) (2*n+1) 0; rwa [show (0:ℕ)+(n+2+j) = n+2+j from by ring] at h
  have hop : ((0,0,2*n+1,0,n+2+j):Q) [fm]⊢* (0,0,2*n+1,2,n+1+j) := by
    rw [show n+2+j = (n+1+j)+1 from by ring]; step fm; finish
  have hbl : ((0,0,2*n+1,2,n+1+j):Q) [fm]⊢* (2*n,0,1,n+2,1+j) := by
    have h := BLOCK n 1 1 0 (1+j)
    rw [show (1:ℕ)+2*n = 2*n+1 from by ring, show n+(1+j) = n+1+j from by ring,
        show (1:ℕ)+1 = 2 from by ring, show (1:ℕ)+1+n = n+2 from by ring,
        show (0:ℕ)+2*n = 2*n from by ring] at h
    exact h
  have hc1 : ((2*n,0,1,n+2,1+j):Q) [fm]⊢* (2*n+1,1,0,n+2,j) := by
    rw [show 1+j = j+1 from by ring]; step fm; step fm; finish
  have hbk : ((2*n+1,1,0,n+2,j):Q) [fm]⊢* (2*n+1,1+2*j,0,n+2-j,0) := by
    have h := bankE j (n+2-j) 1 (2*n+1)
    rw [show (n+2-j)+j = n+2 from by omega, show (1:ℕ)+2*j = 1+2*j from by ring] at h
    exact h
  have hfl : ((2*n+1,1+2*j,0,n+2-j,0):Q) [fm]⊢* (3*n+3*j+5,0,3*n+j+8,0,0) := by
    have h := GDRAIN (5*(n+2-j)+5*(1+2*j)+0) (n+2-j) (1+2*j) 0 (2*n+1) (by omega) (by omega)
    rw [show (0:ℕ)+3*(n+2-j)+2*(1+2*j) = 3*n+j+8 from by omega,
        show (2*n+1)+(n+2-j)+2*(1+2*j) = 3*n+3*j+5 from by omega] at h
    exact h
  exact stepStar_trans hpa (stepStar_trans hop (stepStar_trans hbl
    (stepStar_trans hc1 (stepStar_trans hbk hfl))))

/-- Regime C deep, `c` even (`c = 2n`, `a = 3M+5`, `2n ≤ 3M+2`): `c` runs out with
fuel to spare; the leftover fuel is banked, recycled through `R4`, and drained in
base-3 `R5,R2,R2` cycles. Lands on the boundary `(4n+8M+13, 4n+8M+15)`. -/
theorem macroCDeepEven : ∀ n M, 2*n ≤ 3*M+2 →
    ((3*M+5,0,2*n,0,0):Q) [fm]⊢⁺ (4*n+8*M+13,0,4*n+8*M+15,0,0) := by
  intro n M hnM
  refine stepStar_stepPlus ?_ (by intro heq; simp only [Prod.mk.injEq] at heq; omega)
  have hpa : ((3*M+5,0,2*n,0,0):Q) [fm]⊢* (0,0,2*n,0,3*M+5) := by
    have h := phaseA (3*M+5) (2*n) 0; rwa [show (0:ℕ)+(3*M+5) = 3*M+5 from by ring] at h
  have hop : ((0,0,2*n,0,3*M+5):Q) [fm]⊢* (0,0,2*n,2,3*M+4) := by
    rw [show 3*M+5 = (3*M+4)+1 from by ring]; step fm; finish
  have hbl : ((0,0,2*n,2,3*M+4):Q) [fm]⊢* (2*n,0,0,n+2,3*M+4-n) := by
    have h := BLOCK n 1 0 0 (3*M+4-n)
    rw [show (0:ℕ)+2*n = 2*n from by ring, show n+(3*M+4-n) = 3*M+4 from by omega,
        show (1:ℕ)+1 = 2 from by ring, show (1:ℕ)+1+n = n+2 from by ring] at h
    exact h
  have hbk : ((2*n,0,0,n+2,3*M+4-n):Q) [fm]⊢* (2*n,2*n+4,0,0,3*M+2-2*n) := by
    have h := bankA (n+2) 0 (2*n) (3*M+2-2*n)
    rw [show (n+2)+(3*M+2-2*n) = 3*M+4-n from by omega,
        show (0:ℕ)+2*(n+2) = 2*n+4 from by ring] at h
    exact h
  have hre : ((2*n,2*n+4,0,0,3*M+2-2*n):Q) [fm]⊢* (0,2*n+4,0,0,3*M+2) := by
    have h := R4c0 (2*n) (2*n+4) (3*M+2-2*n)
    rw [show (3*M+2-2*n)+2*n = 3*M+2 from by omega] at h
    exact h
  have hb3 : ((0,2*n+4,0,0,3*M+2):Q) [fm]⊢* (0,2*n+4*M+6,0,1,0) := by
    have h := baseThree M (2*n+4)
    rw [show (2*n+4)+4*M+2 = 2*n+4*M+6 from by ring] at h
    exact h
  have hfl : ((0,2*n+4*M+6,0,1,0):Q) [fm]⊢* (4*n+8*M+13,0,4*n+8*M+15,0,0) := by
    have h := flush (2*n+4*M+6)
    rw [show 3+2*(2*n+4*M+6) = 4*n+8*M+15 from by ring,
        show 1+2*(2*n+4*M+6) = 4*n+8*M+13 from by ring] at h
    exact h
  exact stepStar_trans hpa (stepStar_trans hop (stepStar_trans hbl
    (stepStar_trans hbk (stepStar_trans hre (stepStar_trans hb3 hfl)))))

/-- Regime C deep, `c` odd (`c = 2n+1`, `a = 3M+5`, `2n ≤ 3M+1`).
Lands on the boundary `(4n+8M+15, 4n+8M+17)`. -/
theorem macroCDeepOdd : ∀ n M, 2*n ≤ 3*M+1 →
    ((3*M+5,0,2*n+1,0,0):Q) [fm]⊢⁺ (4*n+8*M+15,0,4*n+8*M+17,0,0) := by
  intro n M hnM
  refine stepStar_stepPlus ?_ (by intro heq; simp only [Prod.mk.injEq] at heq; omega)
  have hpa : ((3*M+5,0,2*n+1,0,0):Q) [fm]⊢* (0,0,2*n+1,0,3*M+5) := by
    have h := phaseA (3*M+5) (2*n+1) 0; rwa [show (0:ℕ)+(3*M+5) = 3*M+5 from by ring] at h
  have hop : ((0,0,2*n+1,0,3*M+5):Q) [fm]⊢* (0,0,2*n+1,2,3*M+4) := by
    rw [show 3*M+5 = (3*M+4)+1 from by ring]; step fm; finish
  have hbl : ((0,0,2*n+1,2,3*M+4):Q) [fm]⊢* (2*n,0,1,n+2,3*M+4-n) := by
    have h := BLOCK n 1 1 0 (3*M+4-n)
    rw [show (1:ℕ)+2*n = 2*n+1 from by ring, show n+(3*M+4-n) = 3*M+4 from by omega,
        show (1:ℕ)+1 = 2 from by ring, show (1:ℕ)+1+n = n+2 from by ring,
        show (0:ℕ)+2*n = 2*n from by ring] at h
    exact h
  have hc1 : ((2*n,0,1,n+2,3*M+4-n):Q) [fm]⊢* (2*n+1,1,0,n+2,3*M+3-n) := by
    rw [show 3*M+4-n = (3*M+3-n)+1 from by omega]; step fm; step fm; finish
  have hbk : ((2*n+1,1,0,n+2,3*M+3-n):Q) [fm]⊢* (2*n+1,2*n+5,0,0,3*M+1-2*n) := by
    have h := bankA (n+2) 1 (2*n+1) (3*M+1-2*n)
    rw [show (n+2)+(3*M+1-2*n) = 3*M+3-n from by omega,
        show (1:ℕ)+2*(n+2) = 2*n+5 from by ring] at h
    exact h
  have hre : ((2*n+1,2*n+5,0,0,3*M+1-2*n):Q) [fm]⊢* (0,2*n+5,0,0,3*M+2) := by
    have h := R4c0 (2*n+1) (2*n+5) (3*M+1-2*n)
    rw [show (3*M+1-2*n)+(2*n+1) = 3*M+2 from by omega] at h
    exact h
  have hb3 : ((0,2*n+5,0,0,3*M+2):Q) [fm]⊢* (0,2*n+4*M+7,0,1,0) := by
    have h := baseThree M (2*n+5)
    rw [show (2*n+5)+4*M+2 = 2*n+4*M+7 from by ring] at h
    exact h
  have hfl : ((0,2*n+4*M+7,0,1,0):Q) [fm]⊢* (4*n+8*M+15,0,4*n+8*M+17,0,0) := by
    have h := flush (2*n+4*M+7)
    rw [show 3+2*(2*n+4*M+7) = 4*n+8*M+17 from by ring,
        show 1+2*(2*n+4*M+7) = 4*n+8*M+15 from by ring] at h
    exact h
  exact stepStar_trans hpa (stepStar_trans hop (stepStar_trans hbl
    (stepStar_trans hc1 (stepStar_trans hbk (stepStar_trans hre (stepStar_trans hb3 hfl))))))

/-! ## Invariant and main theorem -/

/-- The closed non-halting region: canonical `(a,0,c,0,0)` with `a,c ≥ 1` and either
`a ≤ c+2` (clean regime) or `a ≡ 2 (mod 3)` (safe deep regime). -/
def P (q : Q) : Prop := ∃ c d, q = ((d,0,c,0,0):Q) ∧ 1 ≤ c ∧ 1 ≤ d ∧ (d ≤ c+2 ∨ d % 3 = 2)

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
  apply stepStar_not_halts_not_halts (c₂ := (2,0,6,0,0)) (by execute fm 4)
  exact progress_nonhalt P progress ⟨6, 2, rfl, by omega, by omega, by omega⟩

end Sz23_694_unofficial_192
