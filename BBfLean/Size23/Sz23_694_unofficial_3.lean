import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #3: [1/105, 242/3, 9/143, 5/121, 273/2]

Vector representation:
```
 0 -1 -1 -1  0  0
 1 -1  0  0  2  0
 0  2  0  0 -1 -1
 0  0  1  0 -2  0
-1  1  0  1  0  1
```

This Fractran program doesn't halt.

The machine cycles through canonical states of the form `⟨a, 0, 0, d, e, 0⟩` obeying the
invariant `e = a + 3*d - 1` (with `d ≥ 1`), parameterized as `C (dp, m) = ⟨3*dp+m+3, 0, 0,
dp+1, 6*dp+m+5, 0⟩`. Each canonical step drains `e` into `c` via `R4`, drains `a` and `c`
into `f` via `R5,R1` rounds, and refills `a` and `e` via `R3,R2,R2` rounds; the parity of
`m` (equivalently of `e`) selects a clean drain (`m` odd) or a drain with a small leftover
gadget (`m` even), and `dp` grows or shrinks accordingly while `a` strictly increases every
step. Since every canonical state has a canonical successor, the machine runs forever.

Author: Claude Opus 4.8
Tokens used: ~330k
-/

namespace Sz23_694_unofficial_3

def Q := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d+1, e, f⟩ => some ⟨a, b, c, d, e, f⟩
  | ⟨a, b+1, c, d, e, f⟩ => some ⟨a+1, b, c, d, e+2, f⟩
  | ⟨a, b, c, d, e+1, f+1⟩ => some ⟨a, b+2, c, d, e, f⟩
  | ⟨a, b, c, d, e+2, f⟩ => some ⟨a, b, c+1, d, e, f⟩
  | ⟨a+1, b, c, d, e, f⟩ => some ⟨a, b+1, c, d+1, e, f+1⟩
  | _ => none

-- Drain `e` into `c` via `R4`: each round `e -= 2`, `c += 1`.
theorem chainR4 : ∀ k a c d e, (⟨a, 0, c, d, e + 2 * k, 0⟩ : Q) [fm]⊢* ⟨a, 0, c + k, d, e, 0⟩ := by
  intro k; induction' k with k ih <;> intro a c d e
  · ring_nf; finish
  · rw [show e + 2 * (k + 1) = (e + 2 * k) + 2 from by ring]
    step fm
    apply stepStar_trans (ih a (c + 1) d e); ring_nf; finish

-- Drain `a` and `c` into `f` via `R5,R1` rounds: each round `a -= 1`, `c -= 1`, `f += 1`.
theorem chainR5R1 : ∀ k a d f, (⟨a + k, 0, k, d, 0, f⟩ : Q) [fm]⊢* ⟨a, 0, 0, d, 0, f + k⟩ := by
  intro k; induction' k with k ih <;> intro a d f
  · ring_nf; finish
  · step fm; step fm
    apply stepStar_trans (ih a d (f + 1)); ring_nf; finish

-- Refill via `R3,R2,R2` rounds: each round `a += 2`, `e += 3`, `f -= 1`.
theorem chainR3R2R2 : ∀ k a d e,
    (⟨a, 0, 0, d, e + 1, k⟩ : Q) [fm]⊢* ⟨a + 2 * k, 0, 0, d, e + 1 + 3 * k, 0⟩ := by
  intro k; induction' k with k ih <;> intro a d e
  · ring_nf; finish
  · step fm; step fm; step fm
    apply stepStar_trans (ih (a + 2) d (e + 3)); ring_nf; finish

-- Leftover gadget when `d = 1` (`R5,R1,R3,R1,R2,R4`): `c -= 1`, `d -= 1`, `e -= 1`.
theorem oddGadgetD1 (a c : ℕ) :
    (⟨a + 1, 0, c + 2, 1, 1, 0⟩ : Q) [fm]⊢* ⟨a + 1, 0, c + 1, 0, 0, 0⟩ := by
  rcases c with _ | c <;> execute fm 6

-- Leftover gadget when `d ≥ 2` (`R5,R1,R3,R1,R1`): `a -= 1`, `c -= 3`, `d -= 2`, `e -= 1`.
theorem oddGadgetGe1 (a c p : ℕ) :
    (⟨a + 1, 0, c + 3, p + 2, 1, 0⟩ : Q) [fm]⊢* ⟨a, 0, c, p, 0, 0⟩ := by
  execute fm 5

-- Canonical step for `m = 2*t+1` (`e` even): `C (dp, 2t+1) ⊢⁺ C (dp+1, 3dp+3t+3)`.
theorem transEven (dp t : ℕ) :
    (⟨3 * dp + 2 * t + 4, 0, 0, dp + 1, 6 * dp + 2 * t + 6, 0⟩ : Q) [fm]⊢⁺
      ⟨6 * dp + 3 * t + 9, 0, 0, dp + 2, 9 * dp + 3 * t + 14, 0⟩ := by
  have h1 : (⟨3 * dp + 2 * t + 4, 0, 0, dp + 1, 6 * dp + 2 * t + 6, 0⟩ : Q) [fm]⊢*
      ⟨3 * dp + 2 * t + 4, 0, 3 * dp + t + 3, dp + 1, 0, 0⟩ := by
    have h := chainR4 (3 * dp + t + 3) (3 * dp + 2 * t + 4) 0 (dp + 1) 0
    rw [show (0 : ℕ) + 2 * (3 * dp + t + 3) = 6 * dp + 2 * t + 6 from by ring,
        show (0 : ℕ) + (3 * dp + t + 3) = 3 * dp + t + 3 from by ring] at h
    exact h
  have h2 : (⟨3 * dp + 2 * t + 4, 0, 3 * dp + t + 3, dp + 1, 0, 0⟩ : Q) [fm]⊢*
      ⟨t + 1, 0, 0, dp + 1, 0, 3 * dp + t + 3⟩ := by
    have h := chainR5R1 (3 * dp + t + 3) (t + 1) (dp + 1) 0
    rw [show (t + 1) + (3 * dp + t + 3) = 3 * dp + 2 * t + 4 from by ring,
        show (0 : ℕ) + (3 * dp + t + 3) = 3 * dp + t + 3 from by ring] at h
    exact h
  have h3 : (⟨t + 1, 0, 0, dp + 1, 0, 3 * dp + t + 3⟩ : Q) [fm]⊢⁺
      ⟨t + 1, 0, 0, dp + 2, 2, 3 * dp + t + 4⟩ := by
    step fm; step fm; finish
  have h4 : (⟨t + 1, 0, 0, dp + 2, 2, 3 * dp + t + 4⟩ : Q) [fm]⊢*
      ⟨6 * dp + 3 * t + 9, 0, 0, dp + 2, 9 * dp + 3 * t + 14, 0⟩ := by
    have h := chainR3R2R2 (3 * dp + t + 4) (t + 1) (dp + 2) 1
    rw [show (t + 1) + 2 * (3 * dp + t + 4) = 6 * dp + 3 * t + 9 from by ring,
        show 1 + 1 + 3 * (3 * dp + t + 4) = 9 * dp + 3 * t + 14 from by ring] at h
    exact h
  exact stepStar_stepPlus_stepPlus (stepStar_trans h1 h2)
    (stepPlus_stepStar_stepPlus h3 h4)

-- Canonical step for `m = 2*t`, `dp = 0` (`e` odd, `d = 1`): `C (0, 2t) ⊢⁺ C (0, 3t+3)`.
theorem transOddD1 (t : ℕ) :
    (⟨2 * t + 3, 0, 0, 1, 2 * t + 5, 0⟩ : Q) [fm]⊢⁺ ⟨3 * t + 6, 0, 0, 1, 3 * t + 8, 0⟩ := by
  have h1 : (⟨2 * t + 3, 0, 0, 1, 2 * t + 5, 0⟩ : Q) [fm]⊢* ⟨2 * t + 3, 0, t + 2, 1, 1, 0⟩ := by
    have h := chainR4 (t + 2) (2 * t + 3) 0 1 1
    rw [show 1 + 2 * (t + 2) = 2 * t + 5 from by ring,
        show (0 : ℕ) + (t + 2) = t + 2 from by ring] at h
    exact h
  have h2 : (⟨2 * t + 3, 0, t + 2, 1, 1, 0⟩ : Q) [fm]⊢* ⟨2 * t + 3, 0, t + 1, 0, 0, 0⟩ :=
    oddGadgetD1 (2 * t + 2) t
  have h3 : (⟨2 * t + 3, 0, t + 1, 0, 0, 0⟩ : Q) [fm]⊢* ⟨t + 2, 0, 0, 0, 0, t + 1⟩ := by
    have h := chainR5R1 (t + 1) (t + 2) 0 0
    rw [show (t + 2) + (t + 1) = 2 * t + 3 from by ring,
        show (0 : ℕ) + (t + 1) = t + 1 from by ring] at h
    exact h
  have h4 : (⟨t + 2, 0, 0, 0, 0, t + 1⟩ : Q) [fm]⊢⁺ ⟨t + 2, 0, 0, 1, 2, t + 2⟩ := by
    step fm; step fm; finish
  have h5 : (⟨t + 2, 0, 0, 1, 2, t + 2⟩ : Q) [fm]⊢* ⟨3 * t + 6, 0, 0, 1, 3 * t + 8, 0⟩ := by
    have h := chainR3R2R2 (t + 2) (t + 2) 1 1
    rw [show (t + 2) + 2 * (t + 2) = 3 * t + 6 from by ring,
        show 1 + 1 + 3 * (t + 2) = 3 * t + 8 from by ring] at h
    exact h
  exact stepStar_stepPlus_stepPlus (stepStar_trans h1 (stepStar_trans h2 h3))
    (stepPlus_stepStar_stepPlus h4 h5)

-- Canonical step for `m = 2*t`, `dp = p+1` (`e` odd, `d ≥ 2`): `C (p+1, 2t) ⊢⁺ C (p, 3p+3t+6)`.
theorem transOddGe1 (p t : ℕ) :
    (⟨3 * p + 2 * t + 6, 0, 0, p + 2, 6 * p + 2 * t + 11, 0⟩ : Q) [fm]⊢⁺
      ⟨6 * p + 3 * t + 9, 0, 0, p + 1, 9 * p + 3 * t + 11, 0⟩ := by
  have h1 : (⟨3 * p + 2 * t + 6, 0, 0, p + 2, 6 * p + 2 * t + 11, 0⟩ : Q) [fm]⊢*
      ⟨3 * p + 2 * t + 6, 0, 3 * p + t + 5, p + 2, 1, 0⟩ := by
    have h := chainR4 (3 * p + t + 5) (3 * p + 2 * t + 6) 0 (p + 2) 1
    rw [show 1 + 2 * (3 * p + t + 5) = 6 * p + 2 * t + 11 from by ring,
        show (0 : ℕ) + (3 * p + t + 5) = 3 * p + t + 5 from by ring] at h
    exact h
  have h2 : (⟨3 * p + 2 * t + 6, 0, 3 * p + t + 5, p + 2, 1, 0⟩ : Q) [fm]⊢*
      ⟨3 * p + 2 * t + 5, 0, 3 * p + t + 2, p, 0, 0⟩ :=
    oddGadgetGe1 (3 * p + 2 * t + 5) (3 * p + t + 2) p
  have h3 : (⟨3 * p + 2 * t + 5, 0, 3 * p + t + 2, p, 0, 0⟩ : Q) [fm]⊢*
      ⟨t + 3, 0, 0, p, 0, 3 * p + t + 2⟩ := by
    have h := chainR5R1 (3 * p + t + 2) (t + 3) p 0
    rw [show (t + 3) + (3 * p + t + 2) = 3 * p + 2 * t + 5 from by ring,
        show (0 : ℕ) + (3 * p + t + 2) = 3 * p + t + 2 from by ring] at h
    exact h
  have h4 : (⟨t + 3, 0, 0, p, 0, 3 * p + t + 2⟩ : Q) [fm]⊢⁺ ⟨t + 3, 0, 0, p + 1, 2, 3 * p + t + 3⟩ := by
    step fm; step fm; finish
  have h5 : (⟨t + 3, 0, 0, p + 1, 2, 3 * p + t + 3⟩ : Q) [fm]⊢*
      ⟨6 * p + 3 * t + 9, 0, 0, p + 1, 9 * p + 3 * t + 11, 0⟩ := by
    have h := chainR3R2R2 (3 * p + t + 3) (t + 3) (p + 1) 1
    rw [show (t + 3) + 2 * (3 * p + t + 3) = 6 * p + 3 * t + 9 from by ring,
        show 1 + 1 + 3 * (3 * p + t + 3) = 9 * p + 3 * t + 11 from by ring] at h
    exact h
  exact stepStar_stepPlus_stepPlus (stepStar_trans h1 (stepStar_trans h2 h3))
    (stepPlus_stepStar_stepPlus h4 h5)

-- Canonical family, parameterized by `(dp, m)`.
def Cf : ℕ × ℕ → Q := fun (dp, m) => ⟨3 * dp + m + 3, 0, 0, dp + 1, 6 * dp + m + 5, 0⟩

-- Every canonical state has a canonical successor.
theorem main : ∀ i : ℕ × ℕ, ∃ i', (Cf i) [fm]⊢⁺ Cf i' := by
  rintro ⟨dp, m⟩
  obtain ⟨t, rfl | rfl⟩ := Nat.even_or_odd' m
  · rcases dp with _ | p
    · refine ⟨(0, 3 * t + 3), ?_⟩
      rw [show Cf (0, 2 * t) = (⟨2 * t + 3, 0, 0, 1, 2 * t + 5, 0⟩ : Q) from by
            simp only [Cf, Q, Prod.mk.injEq, and_true, true_and]; omega,
          show Cf (0, 3 * t + 3) = (⟨3 * t + 6, 0, 0, 1, 3 * t + 8, 0⟩ : Q) from by
            simp only [Cf, Q, Prod.mk.injEq, and_true, true_and]; omega]
      exact transOddD1 t
    · refine ⟨(p, 3 * p + 3 * t + 6), ?_⟩
      rw [show Cf (p + 1, 2 * t) = (⟨3 * p + 2 * t + 6, 0, 0, p + 2, 6 * p + 2 * t + 11, 0⟩ : Q) from by
            simp only [Cf, Q, Prod.mk.injEq, and_true, true_and]; omega,
          show Cf (p, 3 * p + 3 * t + 6) = (⟨6 * p + 3 * t + 9, 0, 0, p + 1, 9 * p + 3 * t + 11, 0⟩ : Q) from by
            simp only [Cf, Q, Prod.mk.injEq, and_true, true_and]; omega]
      exact transOddGe1 p t
  · refine ⟨(dp + 1, 3 * dp + 3 * t + 3), ?_⟩
    rw [show Cf (dp, 2 * t + 1) = (⟨3 * dp + 2 * t + 4, 0, 0, dp + 1, 6 * dp + 2 * t + 6, 0⟩ : Q) from by
          simp only [Cf, Q, Prod.mk.injEq, and_true, true_and]; omega,
        show Cf (dp + 1, 3 * dp + 3 * t + 3) = (⟨6 * dp + 3 * t + 9, 0, 0, dp + 2, 9 * dp + 3 * t + 14, 0⟩ : Q) from by
          simp only [Cf, Q, Prod.mk.injEq, and_true, true_and]; omega]
    exact transEven dp t

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨3, 0, 0, 1, 5, 0⟩) (by execute fm 5)
  exact progress_nonhalt_simple (fm := fm) Cf (0, 0) main

end Sz23_694_unofficial_3
