import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #35: [1/15, 9/14, 4/3, 275/2, 98/55]

Vector representation:
```
 0 -1 -1  0  0
-1  2  0 -1  0
 2 -1  0  0  0
-1  0  2  0  1
 1  0 -1  2 -1
```

This Fractran program doesn't halt.

The machine cycles through canonical "peak" states of the form `⟨A, 0, 0, 0, E⟩`. Each
canonical step drains `A` into `c` and `e` via `R4` (giving `c = 2A`, `e = E + A`), then runs
`R5,R2,R1,R1` rounds that convert `c` into `d` three-at-a-time, and finally drains `d` and `b`
back into `a` via `R2,R3`. The parity of the peak alternates: from an odd peak `A ≡ 2 (mod 3)`
we get `A ↦ 2A + 6`, from an even peak `A ≡ 1 (mod 3)` we get `A ↦ 2A + 3`. Composing the two
gives a clean doubling self-map on odd peaks `⟨A,0,0,0,E⟩ ⊢⁺ ⟨4A+15, 0,0,0, A+E+1⟩`, so `A`
roughly quadruples every two steps and the machine runs forever.

Author: Claude Opus 4.8
Tokens used: 101571
-/

namespace Sz23_694_unofficial_35

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a+1, b, c, d+1, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+2, d, e+1⟩
  | ⟨a, b, c+1, d, e+1⟩ => some ⟨a+1, b, c, d+2, e⟩
  | _ => none

-- Phase 1: drain `a` into `c` and `e` via `R4`: `⟨A,0,c,0,e⟩ ⊢* ⟨0,0,c+2A,0,e+A⟩`.
theorem R4chain : ∀ A c e, (⟨A, 0, c, 0, e⟩ : Q) [fm]⊢* ⟨0, 0, c + 2 * A, 0, e + A⟩ := by
  intro A; induction' A with A ih <;> intro c e
  · ring_nf; finish
  · step fm
    apply stepStar_trans (ih (c + 2) (e + 1)); ring_nf; finish

-- Phase 2: `R5,R2,R1,R1` rounds converting `c` into `d`: each round `c -= 3`, `d += 1`, `e -= 1`.
theorem phase2chain : ∀ k c D f, (⟨0, 0, c + 3 * k, D, f + k⟩ : Q) [fm]⊢* ⟨0, 0, c, D + k, f⟩ := by
  intro k; induction' k with k ih <;> intro c D f
  · ring_nf; finish
  · rw [show c + 3 * (k + 1) = c + 3 * k + 3 from by ring,
        show f + (k + 1) = f + k + 1 from by ring]
    step fm; step fm; step fm; step fm
    apply stepStar_trans (ih c (D + 1) f); ring_nf; finish

-- Convert `b` into `a` via `R3`: each step `a += 2`, `b -= 1`.
theorem R3drain : ∀ b a e, (⟨a, b, 0, 0, e⟩ : Q) [fm]⊢* ⟨a + 2 * b, 0, 0, 0, e⟩ := by
  intro b; induction' b with b ih <;> intro a e
  · ring_nf; finish
  · step fm
    apply stepStar_trans (ih (a + 2) e); ring_nf; finish

-- Phase 3: drain `d` and `b` back into `a` via `R2,R3` (invariant `a + 2b + 3d`).
theorem drain3 : ∀ D b e, (⟨2, b, 0, D, e⟩ : Q) [fm]⊢* ⟨3 * D + 2 * b + 2, 0, 0, 0, e⟩ := by
  intro D; induction' D using Nat.strongRecOn with D ih; intro b e
  rcases D with _ | _ | D'
  · have h := R3drain b 2 e
    rw [show 2 + 2 * b = 3 * 0 + 2 * b + 2 from by ring] at h
    exact h
  · step fm
    have h := R3drain (b + 2) 1 e
    rw [show 1 + 2 * (b + 2) = 3 * 1 + 2 * b + 2 from by ring] at h
    exact h
  · step fm; step fm; step fm
    have h := ih D' (by omega) (b + 3) e
    rw [show 3 * D' + 2 * (b + 3) + 2 = 3 * (D' + 2) + 2 * b + 2 from by ring] at h
    exact h

-- Odd peak step: `⟨6t+5,0,0,0,e⟩ ⊢⁺ ⟨12t+16, 0,0,0, 2t+e+1⟩`.
theorem transOdd : ∀ t e, (⟨6 * t + 5, 0, 0, 0, e⟩ : Q) [fm]⊢⁺ ⟨12 * t + 16, 0, 0, 0, 2 * t + e + 1⟩ := by
  intro t e
  have h1 : (⟨6 * t + 5, 0, 0, 0, e⟩ : Q) [fm]⊢* ⟨0, 0, 12 * t + 10, 0, 6 * t + e + 5⟩ := by
    have h := R4chain (6 * t + 5) 0 e
    rw [show (0 : ℕ) + 2 * (6 * t + 5) = 12 * t + 10 from by ring,
        show e + (6 * t + 5) = 6 * t + e + 5 from by ring] at h
    exact h
  have h2 : (⟨0, 0, 12 * t + 10, 0, 6 * t + e + 5⟩ : Q) [fm]⊢* ⟨0, 0, 1, 4 * t + 3, 2 * t + e + 2⟩ := by
    have h := phase2chain (4 * t + 3) 1 0 (2 * t + e + 2)
    rw [show 1 + 3 * (4 * t + 3) = 12 * t + 10 from by ring,
        show (2 * t + e + 2) + (4 * t + 3) = 6 * t + e + 5 from by ring,
        show (0 : ℕ) + (4 * t + 3) = 4 * t + 3 from by ring] at h
    exact h
  have h3 : (⟨0, 0, 1, 4 * t + 3, 2 * t + e + 2⟩ : Q) [fm]⊢⁺ ⟨2, 1, 0, 4 * t + 4, 2 * t + e + 1⟩ := by
    rw [show 2 * t + e + 2 = (2 * t + e + 1) + 1 from by ring]
    step fm; step fm; step fm; finish
  have h4 : (⟨2, 1, 0, 4 * t + 4, 2 * t + e + 1⟩ : Q) [fm]⊢* ⟨12 * t + 16, 0, 0, 0, 2 * t + e + 1⟩ := by
    have h := drain3 (4 * t + 4) 1 (2 * t + e + 1)
    rw [show 3 * (4 * t + 4) + 2 * 1 + 2 = 12 * t + 16 from by ring] at h
    exact h
  exact stepStar_stepPlus_stepPlus (stepStar_trans h1 h2) (stepPlus_stepStar_stepPlus h3 h4)

-- Even peak step: `⟨6s+4,0,0,0,f⟩ ⊢⁺ ⟨12s+11, 0,0,0, 2s+f+1⟩`.
theorem transEven : ∀ s f, (⟨6 * s + 4, 0, 0, 0, f⟩ : Q) [fm]⊢⁺ ⟨12 * s + 11, 0, 0, 0, 2 * s + f + 1⟩ := by
  intro s f
  have h1 : (⟨6 * s + 4, 0, 0, 0, f⟩ : Q) [fm]⊢* ⟨0, 0, 12 * s + 8, 0, 6 * s + f + 4⟩ := by
    have h := R4chain (6 * s + 4) 0 f
    rw [show (0 : ℕ) + 2 * (6 * s + 4) = 12 * s + 8 from by ring,
        show f + (6 * s + 4) = 6 * s + f + 4 from by ring] at h
    exact h
  have h2 : (⟨0, 0, 12 * s + 8, 0, 6 * s + f + 4⟩ : Q) [fm]⊢* ⟨0, 0, 2, 4 * s + 2, 2 * s + f + 2⟩ := by
    have h := phase2chain (4 * s + 2) 2 0 (2 * s + f + 2)
    rw [show 2 + 3 * (4 * s + 2) = 12 * s + 8 from by ring,
        show (2 * s + f + 2) + (4 * s + 2) = 6 * s + f + 4 from by ring,
        show (0 : ℕ) + (4 * s + 2) = 4 * s + 2 from by ring] at h
    exact h
  have h3 : (⟨0, 0, 2, 4 * s + 2, 2 * s + f + 2⟩ : Q) [fm]⊢⁺ ⟨2, 0, 0, 4 * s + 3, 2 * s + f + 1⟩ := by
    rw [show 2 * s + f + 2 = (2 * s + f + 1) + 1 from by ring]
    step fm; step fm; step fm; step fm; finish
  have h4 : (⟨2, 0, 0, 4 * s + 3, 2 * s + f + 1⟩ : Q) [fm]⊢* ⟨12 * s + 11, 0, 0, 0, 2 * s + f + 1⟩ := by
    have h := drain3 (4 * s + 3) 0 (2 * s + f + 1)
    rw [show 3 * (4 * s + 3) + 2 * 0 + 2 = 12 * s + 11 from by ring] at h
    exact h
  exact stepStar_stepPlus_stepPlus (stepStar_trans h1 h2) (stepPlus_stepStar_stepPlus h3 h4)

-- Two-step doubling macro on odd peaks: `⟨6t+5,0,0,0,e⟩ ⊢⁺ ⟨24t+35, 0,0,0, 6t+e+6⟩`.
theorem mainMacro : ∀ t e, (⟨6 * t + 5, 0, 0, 0, e⟩ : Q) [fm]⊢⁺ ⟨24 * t + 35, 0, 0, 0, 6 * t + e + 6⟩ := by
  intro t e
  have hO := transOdd t e
  have hE := transEven (2 * t + 2) (2 * t + e + 1)
  rw [show 6 * (2 * t + 2) + 4 = 12 * t + 16 from by ring,
      show 12 * (2 * t + 2) + 11 = 24 * t + 35 from by ring,
      show 2 * (2 * t + 2) + (2 * t + e + 1) + 1 = 6 * t + e + 6 from by ring] at hE
  exact stepPlus_stepStar_stepPlus hO (stepPlus_stepStar hE)

-- Canonical family, parameterized by `(t, e)` giving the odd peak `⟨6t+5, 0,0,0, e⟩`.
def Cf : ℕ × ℕ → Q := fun (t, e) => ⟨6 * t + 5, 0, 0, 0, e⟩

theorem main : ∀ i : ℕ × ℕ, ∃ i', (Cf i) [fm]⊢⁺ Cf i' := by
  rintro ⟨t, e⟩
  refine ⟨(4 * t + 5, 6 * t + e + 6), ?_⟩
  rw [show Cf (t, e) = (⟨6 * t + 5, 0, 0, 0, e⟩ : Q) from rfl,
      show Cf (4 * t + 5, 6 * t + e + 6) = (⟨24 * t + 35, 0, 0, 0, 6 * t + e + 6⟩ : Q) from by
        simp only [Cf, Q, Prod.mk.injEq, and_true]; omega]
  exact mainMacro t e

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨5, 0, 0, 0, 0⟩) (by execute fm 8)
  exact progress_nonhalt_simple (fm := fm) Cf (0, 0) main

end Sz23_694_unofficial_35
