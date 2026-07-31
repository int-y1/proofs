import BBfLean.FM
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# sz23_694_unofficial #442: [63/10, 25/363, 14/3, 11/7, 15/2]

Vector representation:
```
-1  2 -1  1  0
 0 -1  2  0 -2
 1 -1  0  1  0
 0  0  0 -1  1
-1  1  1  0  0
```

This Fractran program does NOT halt.

## Orbit structure

The registers `(a,b,c,d,e)` track the primes `(2,3,5,7,11)`. The reachable orbit
runs through the canonical family `(a, 0, 0, 0, e)` (registers `b, c, d` empty), and
the machine can only halt in a state with `a = b = d = 0`. On the canonical family
the machine advances by a clean affine macro depending only on `e mod 2`
(write `e = 2*m + r` with `r ∈ {0,1}`):

* `a' = a + m + 1`
* `e' = 5*m + 4 + r`

The size register `a` grows without bound (roughly `a' ≈ (5/2)·a`, since `e ≈ 3·a`),
and the invariant `2 ≤ a ∧ a ≤ e ∧ e ≤ 4*a - 3` is closed under the macro, so `a`
never returns to `0` and the machine runs forever.

## Proof structure

Each canonical macro-step `(a,0,0,0,e) ⊢⁺ (a',0,0,0,e')` decomposes into reusable
phase lemmas: `descChain` (`R2,R1,R1` super-rounds pulling `a` down while consuming
`e` in pairs), `edrainChain` (`R2` draining the leftover `e` into `c` once `a = 0`),
`shuffleChain` (`R3,R1` moving `c` into `d`), `bdrainChain` (`R3` draining `b` into
`a` and `d`), and `ddrainChain` (`R4` draining `d` back into `e`). `macroEven` and
`macroOdd` assemble these for the two parities of `a`, and `progress_nonhalt` turns
the covered transition table into `¬halts`.

Author: Claude
Tokens used: 206955
-/

namespace Sz23_694_unofficial_442

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b, c+1, d, e⟩ => some ⟨a, b+2, c, d+1, e⟩
  | ⟨a, b+1, c, d, e+2⟩ => some ⟨a, b, c+2, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+1, b, c, d+1, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+1, c+1, d, e⟩
  | _ => none

/-- Descent super-round chain (`R2,R1,R1` repeated): each round consumes two units of
`a` and two of `e`, producing three of `b` and two of `d`. -/
theorem descChain : ∀ j X B D Y,
    (⟨X+2*j, B+1, 0, D, Y+2*j⟩ : Q) [fm]⊢* ⟨X, B+1+3*j, 0, D+2*j, Y⟩ := by
  intro j; induction j with
  | zero =>
    intro X B D Y
    rw [show X+2*0 = X from by ring, show B+1+3*0 = B+1 from by ring,
      show D+2*0 = D from by ring, show Y+2*0 = Y from by ring]; finish
  | succ j ih =>
    intro X B D Y
    rw [show X+2*(j+1) = (X+2*j)+2 from by ring, show Y+2*(j+1) = (Y+2*j)+2 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih X (B+3) (D+2) Y)
    rw [show B+1+3*(j+1) = (B+3)+1+3*j from by ring,
      show D+2*(j+1) = (D+2)+2*j from by ring]; finish

/-- Drain of `e` while `a = 0` (`R2` repeated): moves `K` pairs of `e` into `c`. -/
theorem edrainChain : ∀ K B C D e,
    (⟨0, B+K, C, D, e+2*K⟩ : Q) [fm]⊢* ⟨0, B, C+2*K, D, e⟩ := by
  intro K; induction K with
  | zero =>
    intro B C D e
    rw [show B+0 = B from by ring, show C+2*0 = C from by ring,
      show e+2*0 = e from by ring]; finish
  | succ K ih =>
    intro B C D e
    rw [show e+2*(K+1) = (e+2*K)+2 from by ring]
    step fm
    apply stepStar_trans (ih B (C+2) D e)
    rw [show C+2*(K+1) = (C+2)+2*K from by ring]; finish

/-- Shuffle chain (`R3,R1` repeated): moves all of `c` into `d`, one unit of `b` per
round, while `e = r < 2` keeps `R2` from firing. -/
theorem shuffleChain (r : ℕ) (hr : r ≤ 1) : ∀ C B D,
    (⟨0, B+1, C, D, r⟩ : Q) [fm]⊢* ⟨0, B+1+C, 0, D+2*C, r⟩ := by
  interval_cases r
  · intro C; induction C with
    | zero =>
      intro B D
      rw [show B+1+0 = B+1 from by ring, show D+2*0 = D from by ring]; finish
    | succ C ih =>
      intro B D
      step fm; step fm
      apply stepStar_trans (ih (B+1) (D+2))
      rw [show B+1+(C+1) = (B+1)+1+C from by ring,
        show D+2*(C+1) = (D+2)+2*C from by ring]; finish
  · intro C; induction C with
    | zero =>
      intro B D
      rw [show B+1+0 = B+1 from by ring, show D+2*0 = D from by ring]; finish
    | succ C ih =>
      intro B D
      step fm; step fm
      apply stepStar_trans (ih (B+1) (D+2))
      rw [show B+1+(C+1) = (B+1)+1+C from by ring,
        show D+2*(C+1) = (D+2)+2*C from by ring]; finish

/-- Drain of `b` (`R3` repeated): moves all of `b` into `a` and `d`, with `c = 0` and
`e = r < 2` blocking the higher-priority rules. -/
theorem bdrainChain (r : ℕ) (hr : r ≤ 1) : ∀ B A D,
    (⟨A, B, 0, D, r⟩ : Q) [fm]⊢* ⟨A+B, 0, 0, D+B, r⟩ := by
  interval_cases r
  · intro B; induction B with
    | zero =>
      intro A D
      rw [show A+0 = A from by ring, show D+0 = D from by ring]; finish
    | succ B ih =>
      intro A D
      step fm
      apply stepStar_trans (ih (A+1) (D+1))
      rw [show A+(B+1) = (A+1)+B from by ring, show D+(B+1) = (D+1)+B from by ring]; finish
  · intro B; induction B with
    | zero =>
      intro A D
      rw [show A+0 = A from by ring, show D+0 = D from by ring]; finish
    | succ B ih =>
      intro A D
      step fm
      apply stepStar_trans (ih (A+1) (D+1))
      rw [show A+(B+1) = (A+1)+B from by ring, show D+(B+1) = (D+1)+B from by ring]; finish

/-- Drain of `d` (`R4` repeated): moves all of `d` into `e`. -/
theorem ddrainChain : ∀ D A r,
    (⟨A, 0, 0, D, r⟩ : Q) [fm]⊢* ⟨A, 0, 0, 0, D+r⟩ := by
  intro D; induction D with
  | zero =>
    intro A r
    rw [show 0+r = r from by ring]; finish
  | succ D ih =>
    intro A r
    step fm
    apply stepStar_trans (ih A (r+1))
    rw [show D+1+r = D+(r+1) from by ring]; finish

/-- Canonical advance for even `a = 2*N+2`: `(2N+2,0,0,0,2N+2K+r) ⊢⁺ (3N+K+3,0,0,0,5N+5K+4+r)`.
The auxiliary `S` satisfies `K + S = 3*N+2` (it is the leftover `b` after the drain). -/
theorem macroEven (N K S r : ℕ) (hr : r ≤ 1) (hS : K + S = 3*N+2) :
    (⟨2*N+2, 0, 0, 0, 2*N+2*K+r⟩ : Q) [fm]⊢⁺ ⟨3*N+K+3, 0, 0, 0, 5*N+5*K+4+r⟩ := by
  step fm; step fm
  rw [show (⟨2*N, 3, 0, 1, 2*N+2*K+r⟩ : Q) = ⟨0+2*N, 2+1, 0, 1, (2*K+r)+2*N⟩ from by
    simp only [Prod.mk.injEq, true_and]; omega]
  apply stepStar_trans (descChain N 0 2 1 (2*K+r))
  rw [show (⟨0, 2+1+3*N, 0, 1+2*N, 2*K+r⟩ : Q) = ⟨0, (S+1)+K, 0, 1+2*N, r+2*K⟩ from by
    simp only [Prod.mk.injEq, true_and]; omega]
  apply stepStar_trans (edrainChain K (S+1) 0 (1+2*N) r)
  rw [show (⟨0, S+1, 0+2*K, 1+2*N, r⟩ : Q) = ⟨0, S+1, 2*K, 1+2*N, r⟩ from by
    simp only [Prod.mk.injEq, true_and, and_true]; omega]
  apply stepStar_trans (shuffleChain r hr (2*K) S (1+2*N))
  apply stepStar_trans (bdrainChain r hr (S+1+2*K) 0 ((1+2*N)+2*(2*K)))
  apply stepStar_trans (ddrainChain ((1+2*N)+2*(2*K)+(S+1+2*K)) (0+(S+1+2*K)) r)
  rw [show (⟨0+(S+1+2*K), 0, 0, 0, ((1+2*N)+2*(2*K)+(S+1+2*K))+r⟩ : Q)
      = ⟨3*N+K+3, 0, 0, 0, 5*N+5*K+4+r⟩ from by simp only [Prod.mk.injEq, true_and]; omega]; finish

/-- Canonical advance for odd `a = 2*N+3`: `(2N+3,0,0,0,2N+2+2K+r) ⊢⁺ (3N+K+5,0,0,0,5N+5K+9+r)`.
The auxiliary `S` satisfies `K + S = 3*N+3`. -/
theorem macroOdd (N K S r : ℕ) (hr : r ≤ 1) (hS : K + S = 3*N+3) :
    (⟨2*N+3, 0, 0, 0, 2*N+2+2*K+r⟩ : Q) [fm]⊢⁺ ⟨3*N+K+5, 0, 0, 0, 5*N+5*K+9+r⟩ := by
  step fm; step fm
  rw [show (⟨2*N+1, 3, 0, 1, 2*N+2+2*K+r⟩ : Q) = ⟨1+2*N, 2+1, 0, 1, (2*K+2+r)+2*N⟩ from by
    simp only [Prod.mk.injEq, true_and]; omega]
  apply stepStar_trans (descChain N 1 2 1 (2*K+2+r))
  rw [show (⟨1, 2+1+3*N, 0, 1+2*N, 2*K+2+r⟩ : Q) = ⟨1, (2+3*N)+1, 0, 1+2*N, (2*K+r)+2⟩ from by
    simp only [Prod.mk.injEq, true_and]; omega]
  step fm; step fm
  rw [show (⟨0, (2+3*N)+2, 1, (1+2*N)+1, 2*K+r⟩ : Q) = ⟨0, (S+1)+K, 1, 2+2*N, r+2*K⟩ from by
    simp only [Prod.mk.injEq, true_and]; omega]
  apply stepStar_trans (edrainChain K (S+1) 1 (2+2*N) r)
  apply stepStar_trans (shuffleChain r hr (1+2*K) S (2+2*N))
  apply stepStar_trans (bdrainChain r hr (S+1+(1+2*K)) 0 ((2+2*N)+2*(1+2*K)))
  apply stepStar_trans
    (ddrainChain ((2+2*N)+2*(1+2*K)+(S+1+(1+2*K))) (0+(S+1+(1+2*K))) r)
  rw [show (⟨0+(S+1+(1+2*K)), 0, 0, 0, ((2+2*N)+2*(1+2*K)+(S+1+(1+2*K)))+r⟩ : Q)
      = ⟨3*N+K+5, 0, 0, 0, 5*N+5*K+9+r⟩ from by simp only [Prod.mk.injEq, true_and]; omega]; finish

/-- Opening: `c₀` reaches the first canonical state `(2,0,0,0,4)`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨2, 0, 0, 0, 4⟩ : Q) := by
  execute fm 9

/-- The machine does not halt. -/
theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts bootstrap
  apply progress_nonhalt
    (fun q => ∃ a e, 2 ≤ a ∧ a ≤ e ∧ e ≤ 4*a-3 ∧ q = (⟨a, 0, 0, 0, e⟩ : Q))
  · rintro q ⟨a, e, ha2, hae, heb, rfl⟩
    obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' a
    · -- a even
      obtain ⟨N, rfl⟩ : ∃ N, a = 2*N+2 := ⟨k-1, by omega⟩
      obtain ⟨K, r, hr, hK, rfl⟩ : ∃ K r, r ≤ 1 ∧ K ≤ 3*N+2 ∧ e = 2*N+2*K+r :=
        ⟨(e-2*N)/2, (e-2*N)%2, by omega, by omega, by omega⟩
      obtain ⟨S, hS⟩ : ∃ S, K+S = 3*N+2 := ⟨3*N+2-K, by omega⟩
      exact ⟨⟨3*N+K+3, 0, 0, 0, 5*N+5*K+4+r⟩,
        ⟨3*N+K+3, 5*N+5*K+4+r, by omega, by omega, by omega, rfl⟩,
        macroEven N K S r hr hS⟩
    · -- a odd
      obtain ⟨N, rfl⟩ : ∃ N, a = 2*N+3 := ⟨k-1, by omega⟩
      obtain ⟨K, r, hr, hK, rfl⟩ : ∃ K r, r ≤ 1 ∧ K ≤ 3*N+3 ∧ e = 2*N+2+2*K+r :=
        ⟨(e-2*N-2)/2, (e-2*N-2)%2, by omega, by omega, by omega⟩
      obtain ⟨S, hS⟩ : ∃ S, K+S = 3*N+3 := ⟨3*N+3-K, by omega⟩
      exact ⟨⟨3*N+K+5, 0, 0, 0, 5*N+5*K+9+r⟩,
        ⟨3*N+K+5, 5*N+5*K+9+r, by omega, by omega, by omega, rfl⟩,
        macroOdd N K S r hr hS⟩
  · exact ⟨2, 4, by norm_num, by norm_num, by norm_num, rfl⟩

end Sz23_694_unofficial_442
