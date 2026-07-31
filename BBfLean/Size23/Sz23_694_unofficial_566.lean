import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #566: [77/15, 9/14, 1375/7, 2/11, 49/2]

Vector representation:
```
 0 -1 -1  1  1
-1  2  0 -1  0
 0  0  3 -1  1
 1  0  0  0 -1
-1  0  0  2  0
```

This Fractran program doesn't halt. It is the register relabel of the proven machine
#187 under a 3-cycle on registers `a,d,e`: #566 state `(a,b,c,d,e)` corresponds to #187
state `(d,b,c,e,a)` (equivalently #187's `(a,b,c,d,e)` maps to #566's `(e,b,c,a,d)`), and
`fm₅₆₆ ∘ σ = σ ∘ fm₁₈₇` holds (verified numerically), so every phase lemma and macro
ports verbatim. The reachable orbit passes through canonical states `(0,0,c,0,e)` with
`c,e ≥ 1`; each round drains the accumulator into the fuel register, opens with `R4`, then
runs interleaved blocks that move `-2` from `c` while roughly tripling the size register
`e`. In the clean regime (`c ≥ e-2`) the round always lands with `e ≡ 2 (mod 3)`; the deep
regime (`c ≤ e-3`) would halt only when `e ≡ 0 (mod 3)`, but deep states are only reached
right after a clean step, so every deep state the orbit visits has `e ≡ 2 (mod 3)` and
never halts. The invariant `P = (0,0,c,0,e)` with `c,e ≥ 1` and `(e ≤ c+2 ∨ e ≡ 2 mod 3)`
is closed under one round and contains the orbit; only the 3-step bootstrap
`(1,0,0,0,0) ⊢³ (0,0,6,0,2)` is needed.

Author: Claude (Opus 4.8)
Tokens used: 72363
-/

namespace Sz23_694_unofficial_566

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a, b, c, d+1, e+1⟩
  | ⟨a+1, b, c, d+1, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+3, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a+1, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+2, e⟩
  | _ => none

/-! ## Phase lemmas -/

theorem phaseA : ∀ D c e, ((e,0,c,0,D):Q) [fm]⊢* (e+D,0,c,0,0) := by
  intro D; induction' D with D ih <;> intro c e
  · finish
  · step fm
    rw [show e+(D+1) = (e+1)+D from by ring]
    exact ih c (e+1)

theorem R4c0 : ∀ D b e, ((e,b,0,0,D):Q) [fm]⊢* (e+D,b,0,0,0) := by
  intro D; induction' D with D ih <;> intro b e
  · finish
  · step fm
    rw [show e+(D+1) = (e+1)+D from by ring]
    exact ih b (e+1)

theorem BLOCK : ∀ n a c d e, ((n+e,0,c+2*n,a+1,d):Q) [fm]⊢* (e,0,c,a+1+n,d+2*n) := by
  intro n; induction' n with k ih <;> intro a c d e
  · simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add]; finish
  · rw [show c+2*(k+1) = (c+2*k+1)+1 from by ring, show (k+1)+e = (k+e)+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (a+1) c (d+2) e)
    rw [show a+1+1+k = a+1+(k+1) from by ring, show (d+2)+2*k = d+2*(k+1) from by ring]
    finish

theorem R3DRAIN : ∀ A c d, ((0,0,c,A,d):Q) [fm]⊢* (0,0,c+3*A,0,d+A) := by
  intro A; induction' A with A ih <;> intro c d
  · simp only [Nat.mul_zero, Nat.add_zero]; finish
  · step fm
    apply stepStar_trans (ih (c+3) (d+1))
    rw [show (c+3)+3*A = c+3*(A+1) from by ring, show (d+1)+A = d+(A+1) from by ring]
    finish

theorem bankA : ∀ a b d f, ((a+f,b,0,a,d):Q) [fm]⊢* (f,b+2*a,0,0,d) := by
  intro a; induction' a with a ih <;> intro b d f
  · simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add]; finish
  · rw [show (a+1)+f = (a+f)+1 from by ring]
    step fm
    apply stepStar_trans (ih (b+2) d f)
    rw [show (b+2)+2*a = b+2*(a+1) from by ring]
    finish

theorem bankE : ∀ m a b d, ((m,b,0,a+m,d):Q) [fm]⊢* (0,b+2*m,0,a,d) := by
  intro m; induction' m with k ih <;> intro a b d
  · simp only [Nat.add_zero, Nat.mul_zero]; finish
  · rw [show a+(k+1) = (a+k)+1 from by ring]
    step fm
    apply stepStar_trans (ih a (b+2) d)
    rw [show (b+2)+2*k = b+2*(k+1) from by ring]
    finish

theorem baseThree : ∀ k b, ((3*k+2,b,0,0,0):Q) [fm]⊢* (0,b+4*k+2,0,1,0) := by
  intro k; induction' k with k ih <;> intro b
  · simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero]
    step fm; step fm; finish
  · rw [show 3*(k+1)+2 = (3*k+2)+3 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (b+4))
    rw [show (b+4)+4*k+2 = b+4*(k+1)+2 from by ring]
    finish

theorem GDRAIN : ∀ N A B c d, 5*A+5*B+c ≤ N → (B = 0 ∨ 1 ≤ A + c) →
    ((0,B,c,A,d):Q) [fm]⊢* (0,0,c+3*A+2*B,0,d+A+2*B) := by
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

theorem flush : ∀ B, ((0,B,0,1,0):Q) [fm]⊢* (0,0,3+2*B,0,1+2*B) := by
  intro B
  step fm
  have h := GDRAIN (5*0+5*B+3) 0 B 3 1 (by omega) (by omega)
  rw [show (3:ℕ)+3*0+2*B = 3+2*B from by ring, show (1:ℕ)+0+2*B = 1+2*B from by ring] at h
  exact h

/-! ## Canonical → canonical macros -/

theorem macroE : ∀ D g, ((0,0,2*D+g,0,D+1):Q) [fm]⊢⁺ (0,0,3*D+g+6,0,3*D+2) := by
  intro D g
  refine stepStar_stepPlus ?_ (by intro heq; simp only [Prod.mk.injEq] at heq; omega)
  have hpa : ((0,0,2*D+g,0,D+1):Q) [fm]⊢* (D+1,0,2*D+g,0,0) := by
    have h := phaseA (D+1) (2*D+g) 0; rwa [show (0:ℕ)+(D+1) = D+1 from by ring] at h
  have hop : ((D+1,0,2*D+g,0,0):Q) [fm]⊢* (D,0,2*D+g,2,0) := by step fm; finish
  have hbl : ((D,0,2*D+g,2,0):Q) [fm]⊢* (0,0,g,D+2,2*D) := by
    have h := BLOCK D 1 g 0 0
    rw [
        show (0:ℕ)+2*D = 2*D from by ring, show (1:ℕ)+1 = 2 from by ring,
        show D+0 = D from by ring,show g+2*D = 2*D+g from by ring, show (1:ℕ)+1+D = D+2 from by ring] at h
    exact h
  have hdr : ((0,0,g,D+2,2*D):Q) [fm]⊢* (0,0,3*D+g+6,0,3*D+2) := by
    have h := R3DRAIN (D+2) g (2*D)
    rw [show g+3*(D+2) = 3*D+g+6 from by ring, show 2*D+(D+2) = 3*D+2 from by ring] at h
    exact h
  exact stepStar_trans hpa (stepStar_trans hop (stepStar_trans hbl hdr))

theorem macroCShEven : ∀ n j, j ≤ n →
    ((0,0,2*n,0,n+2+j):Q) [fm]⊢⁺ (0,0,3*n+j+7,0,3*n+3*j+5) := by
  intro n j hj
  refine stepStar_stepPlus ?_ (by intro heq; simp only [Prod.mk.injEq] at heq; omega)
  have hpa : ((0,0,2*n,0,n+2+j):Q) [fm]⊢* (n+2+j,0,2*n,0,0) := by
    have h := phaseA (n+2+j) (2*n) 0; rwa [show (0:ℕ)+(n+2+j) = n+2+j from by ring] at h
  have hop : ((n+2+j,0,2*n,0,0):Q) [fm]⊢* (n+1+j,0,2*n,2,0) := by
    rw [show n+2+j = (n+1+j)+1 from by ring]; step fm; finish
  have hbl : ((n+1+j,0,2*n,2,0):Q) [fm]⊢* (1+j,0,0,n+2,2*n) := by
    have h := BLOCK n 1 0 0 (1+j)
    rw [show (0:ℕ)+2*n = 2*n from by ring, show n+(1+j) = n+1+j from by ring,
        show (1:ℕ)+1 = 2 from by ring, show (1:ℕ)+1+n = n+2 from by ring] at h
    exact h
  have hbk : ((1+j,0,0,n+2,2*n):Q) [fm]⊢* (0,2*(1+j),0,n+1-j,2*n) := by
    have h := bankE (1+j) (n+1-j) 0 (2*n)
    rw [show (n+1-j)+(1+j) = n+2 from by omega, show (0:ℕ)+2*(1+j) = 2*(1+j) from by ring] at h
    exact h
  have hfl : ((0,2*(1+j),0,n+1-j,2*n):Q) [fm]⊢* (0,0,3*n+j+7,0,3*n+3*j+5) := by
    have h := GDRAIN (5*(n+1-j)+5*(2*(1+j))+0) (n+1-j) (2*(1+j)) 0 (2*n) (by omega) (by omega)
    rw [show (0:ℕ)+3*(n+1-j)+2*(2*(1+j)) = 3*n+j+7 from by omega,
        show 2*n+(n+1-j)+2*(2*(1+j)) = 3*n+3*j+5 from by omega] at h
    exact h
  exact stepStar_trans hpa (stepStar_trans hop (stepStar_trans hbl (stepStar_trans hbk hfl)))

theorem macroCShOdd : ∀ n j, j ≤ n+1 →
    ((0,0,2*n+1,0,n+2+j):Q) [fm]⊢⁺ (0,0,3*n+j+8,0,3*n+3*j+5) := by
  intro n j hj
  refine stepStar_stepPlus ?_ (by intro heq; simp only [Prod.mk.injEq] at heq; omega)
  have hpa : ((0,0,2*n+1,0,n+2+j):Q) [fm]⊢* (n+2+j,0,2*n+1,0,0) := by
    have h := phaseA (n+2+j) (2*n+1) 0; rwa [show (0:ℕ)+(n+2+j) = n+2+j from by ring] at h
  have hop : ((n+2+j,0,2*n+1,0,0):Q) [fm]⊢* (n+1+j,0,2*n+1,2,0) := by
    rw [show n+2+j = (n+1+j)+1 from by ring]; step fm; finish
  have hbl : ((n+1+j,0,2*n+1,2,0):Q) [fm]⊢* (1+j,0,1,n+2,2*n) := by
    have h := BLOCK n 1 1 0 (1+j)
    rw [
        show (0:ℕ)+2*n = 2*n from by ring, show n+(1+j) = n+1+j from by ring,
        show (1:ℕ)+1 = 2 from by ring,show (1:ℕ)+2*n = 2*n+1 from by ring, show (1:ℕ)+1+n = n+2 from by ring] at h
    exact h
  have hc1 : ((1+j,0,1,n+2,2*n):Q) [fm]⊢* (j,1,0,n+2,2*n+1) := by
    rw [show 1+j = j+1 from by ring]; step fm; step fm; finish
  have hbk : ((j,1,0,n+2,2*n+1):Q) [fm]⊢* (0,1+2*j,0,n+2-j,2*n+1) := by
    have h := bankE j (n+2-j) 1 (2*n+1)
    rw [show (n+2-j)+j = n+2 from by omega, show (1:ℕ)+2*j = 1+2*j from by ring] at h
    exact h
  have hfl : ((0,1+2*j,0,n+2-j,2*n+1):Q) [fm]⊢* (0,0,3*n+j+8,0,3*n+3*j+5) := by
    have h := GDRAIN (5*(n+2-j)+5*(1+2*j)+0) (n+2-j) (1+2*j) 0 (2*n+1) (by omega) (by omega)
    rw [show (0:ℕ)+3*(n+2-j)+2*(1+2*j) = 3*n+j+8 from by omega,
        show (2*n+1)+(n+2-j)+2*(1+2*j) = 3*n+3*j+5 from by omega] at h
    exact h
  exact stepStar_trans hpa (stepStar_trans hop (stepStar_trans hbl
    (stepStar_trans hc1 (stepStar_trans hbk hfl))))

theorem macroCDeepEven : ∀ n M, 2*n ≤ 3*M+2 →
    ((0,0,2*n,0,3*M+5):Q) [fm]⊢⁺ (0,0,4*n+8*M+15,0,4*n+8*M+13) := by
  intro n M hnM
  refine stepStar_stepPlus ?_ (by intro heq; simp only [Prod.mk.injEq] at heq; omega)
  have hpa : ((0,0,2*n,0,3*M+5):Q) [fm]⊢* (3*M+5,0,2*n,0,0) := by
    have h := phaseA (3*M+5) (2*n) 0; rwa [show (0:ℕ)+(3*M+5) = 3*M+5 from by ring] at h
  have hop : ((3*M+5,0,2*n,0,0):Q) [fm]⊢* (3*M+4,0,2*n,2,0) := by
    rw [show 3*M+5 = (3*M+4)+1 from by ring]; step fm; finish
  have hbl : ((3*M+4,0,2*n,2,0):Q) [fm]⊢* (3*M+4-n,0,0,n+2,2*n) := by
    have h := BLOCK n 1 0 0 (3*M+4-n)
    rw [show (0:ℕ)+2*n = 2*n from by ring, show n+(3*M+4-n) = 3*M+4 from by omega,
        show (1:ℕ)+1 = 2 from by ring, show (1:ℕ)+1+n = n+2 from by ring] at h
    exact h
  have hbk : ((3*M+4-n,0,0,n+2,2*n):Q) [fm]⊢* (3*M+2-2*n,2*n+4,0,0,2*n) := by
    have h := bankA (n+2) 0 (2*n) (3*M+2-2*n)
    rw [show (n+2)+(3*M+2-2*n) = 3*M+4-n from by omega,
        show (0:ℕ)+2*(n+2) = 2*n+4 from by ring] at h
    exact h
  have hre : ((3*M+2-2*n,2*n+4,0,0,2*n):Q) [fm]⊢* (3*M+2,2*n+4,0,0,0) := by
    have h := R4c0 (2*n) (2*n+4) (3*M+2-2*n)
    rw [show (3*M+2-2*n)+2*n = 3*M+2 from by omega] at h
    exact h
  have hb3 : ((3*M+2,2*n+4,0,0,0):Q) [fm]⊢* (0,2*n+4*M+6,0,1,0) := by
    have h := baseThree M (2*n+4)
    rw [show (2*n+4)+4*M+2 = 2*n+4*M+6 from by ring] at h
    exact h
  have hfl : ((0,2*n+4*M+6,0,1,0):Q) [fm]⊢* (0,0,4*n+8*M+15,0,4*n+8*M+13) := by
    have h := flush (2*n+4*M+6)
    rw [show 3+2*(2*n+4*M+6) = 4*n+8*M+15 from by ring,
        show 1+2*(2*n+4*M+6) = 4*n+8*M+13 from by ring] at h
    exact h
  exact stepStar_trans hpa (stepStar_trans hop (stepStar_trans hbl
    (stepStar_trans hbk (stepStar_trans hre (stepStar_trans hb3 hfl)))))

theorem macroCDeepOdd : ∀ n M, 2*n ≤ 3*M+1 →
    ((0,0,2*n+1,0,3*M+5):Q) [fm]⊢⁺ (0,0,4*n+8*M+17,0,4*n+8*M+15) := by
  intro n M hnM
  refine stepStar_stepPlus ?_ (by intro heq; simp only [Prod.mk.injEq] at heq; omega)
  have hpa : ((0,0,2*n+1,0,3*M+5):Q) [fm]⊢* (3*M+5,0,2*n+1,0,0) := by
    have h := phaseA (3*M+5) (2*n+1) 0; rwa [show (0:ℕ)+(3*M+5) = 3*M+5 from by ring] at h
  have hop : ((3*M+5,0,2*n+1,0,0):Q) [fm]⊢* (3*M+4,0,2*n+1,2,0) := by
    rw [show 3*M+5 = (3*M+4)+1 from by ring]; step fm; finish
  have hbl : ((3*M+4,0,2*n+1,2,0):Q) [fm]⊢* (3*M+4-n,0,1,n+2,2*n) := by
    have h := BLOCK n 1 1 0 (3*M+4-n)
    rw [
        show (0:ℕ)+2*n = 2*n from by ring, show n+(3*M+4-n) = 3*M+4 from by omega,
        show (1:ℕ)+1 = 2 from by ring,show (1:ℕ)+2*n = 2*n+1 from by ring, show (1:ℕ)+1+n = n+2 from by ring] at h
    exact h
  have hc1 : ((3*M+4-n,0,1,n+2,2*n):Q) [fm]⊢* (3*M+3-n,1,0,n+2,2*n+1) := by
    rw [show 3*M+4-n = (3*M+3-n)+1 from by omega]; step fm; step fm; finish
  have hbk : ((3*M+3-n,1,0,n+2,2*n+1):Q) [fm]⊢* (3*M+1-2*n,2*n+5,0,0,2*n+1) := by
    have h := bankA (n+2) 1 (2*n+1) (3*M+1-2*n)
    rw [show (n+2)+(3*M+1-2*n) = 3*M+3-n from by omega,
        show (1:ℕ)+2*(n+2) = 2*n+5 from by ring] at h
    exact h
  have hre : ((3*M+1-2*n,2*n+5,0,0,2*n+1):Q) [fm]⊢* (3*M+2,2*n+5,0,0,0) := by
    have h := R4c0 (2*n+1) (2*n+5) (3*M+1-2*n)
    rw [show (3*M+1-2*n)+(2*n+1) = 3*M+2 from by omega] at h
    exact h
  have hb3 : ((3*M+2,2*n+5,0,0,0):Q) [fm]⊢* (0,2*n+4*M+7,0,1,0) := by
    have h := baseThree M (2*n+5)
    rw [show (2*n+5)+4*M+2 = 2*n+4*M+7 from by ring] at h
    exact h
  have hfl : ((0,2*n+4*M+7,0,1,0):Q) [fm]⊢* (0,0,4*n+8*M+17,0,4*n+8*M+15) := by
    have h := flush (2*n+4*M+7)
    rw [show 3+2*(2*n+4*M+7) = 4*n+8*M+17 from by ring,
        show 1+2*(2*n+4*M+7) = 4*n+8*M+15 from by ring] at h
    exact h
  exact stepStar_trans hpa (stepStar_trans hop (stepStar_trans hbl
    (stepStar_trans hc1 (stepStar_trans hbk (stepStar_trans hre (stepStar_trans hb3 hfl))))))

/-! ## Invariant and main theorem -/

def P (q : Q) : Prop := ∃ c d, q = ((0,0,c,0,d):Q) ∧ 1 ≤ c ∧ 1 ≤ d ∧ (d ≤ c+2 ∨ d % 3 = 2)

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
  apply stepStar_not_halts_not_halts (c₂ := (0,0,6,0,2)) (by execute fm 3)
  exact progress_nonhalt P progress ⟨6, 2, rfl, by omega, by omega, by omega⟩

end Sz23_694_unofficial_566
