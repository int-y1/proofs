import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #259: [28/15, 9/22, 1225/2, 11/7, 3/11]

Vector representation:
```
 2 -1 -1  1  0
-1  2  0  0 -1
-1  0  2  2  0
 0  0  0 -1  1
 0  1  0  0 -1
```

This Fractran program doesn't halt.

The orbit reaches the canonical family `(0,0,c,d,0)`. One macro-step maps it to
`(0,0,c+4d-1,8d-3,0)`, an autonomous affine "odometer" that grows `c` and `d` by a
factor of `8` each iteration. The macro decomposes into: an `R4` chain moving `d`
into `e`; a parity-dependent `R1`/`R2` interleave that drains the `c`-register into
`a`; an `R2` drain of `e`; then `R3`/`R1` rounds and a final `R3` chain that rebuild
the next `(0,0,c',d',0)`. The invariant `c ≤ d ≤ 2c` is preserved
(`2c' - d' = 2c + 1 > 0`), so the family is closed and the program runs forever.

Author: Claude Code (Opus 4.8)
Tokens used: 155665
-/

namespace Sz23_694_unofficial_259

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+2, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e+1⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c+2, d+2, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b+1, c, d, e⟩
  | _ => none

/-- `R4` chain: move the whole `d`-register into `e`. -/
theorem chainR4 : ∀ n c e, (⟨0, 0, c, n, e⟩ : Q) [fm]⊢* ⟨0, 0, c, 0, e + n⟩ := by
  intro n; induction n with
  | zero => intro c e; rw [Nat.add_zero]; exists 0
  | succ n ih =>
    intro c e
    step fm
    apply stepStar_trans (ih c (e + 1))
    rw [show (e + 1) + n = e + (n + 1) from by ring]; finish

/-- Super-round `R2,R1,R1`: drains 2 from the `c`-register and 1 from `e` per round,
adding 3 to `a` and 2 to the `d`-register. -/
theorem roundR2R1R1 : ∀ k a C D F,
    (⟨a + 1, 0, C + 2 * k, D, F + k⟩ : Q) [fm]⊢* ⟨a + 3 * k + 1, 0, C, D + 2 * k, F⟩ := by
  intro k; induction k with
  | zero => intro a C D F; simp only [Nat.mul_zero, Nat.add_zero]; exists 0
  | succ k ih =>
    intro a C D F
    rw [show C + 2 * (k + 1) = (C + 2 * k) + 2 from by ring,
        show F + (k + 1) = (F + k) + 1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (a + 3) C (D + 2) F)
    rw [show (a + 3) + 3 * k + 1 = a + 3 * (k + 1) + 1 from by ring,
        show (D + 2) + 2 * k = D + 2 * (k + 1) from by ring]; finish

/-- `R2` drain of `e` (with the `c`-register empty). -/
theorem drainR2 : ∀ f a b D,
    (⟨a + f, b, 0, D, f⟩ : Q) [fm]⊢* ⟨a, b + 2 * f, 0, D, 0⟩ := by
  intro f; induction f with
  | zero => intro a b D; simp only [Nat.add_zero, Nat.mul_zero]; exists 0
  | succ f ih =>
    intro a b D
    rw [show a + (f + 1) = (a + f) + 1 from by ring]
    step fm
    apply stepStar_trans (ih a (b + 2) D)
    rw [show (b + 2) + 2 * f = b + 2 * (f + 1) from by ring]; finish

/-- Super-round `R3,R1,R1`: drains 2 from the `b`-register per round, adding 3 to `a`
and 4 to the `d`-register. -/
theorem roundR3R1R1 : ∀ k a b D,
    (⟨a + 1, b + 2 * k, 0, D, 0⟩ : Q) [fm]⊢* ⟨a + 3 * k + 1, b, 0, D + 4 * k, 0⟩ := by
  intro k; induction k with
  | zero => intro a b D; simp only [Nat.mul_zero, Nat.add_zero]; exists 0
  | succ k ih =>
    intro a b D
    rw [show b + 2 * (k + 1) = (b + 2 * k) + 2 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (a + 3) b (D + 4))
    rw [show (a + 3) + 3 * k + 1 = a + 3 * (k + 1) + 1 from by ring,
        show (D + 4) + 4 * k = D + 4 * (k + 1) from by ring]; finish

/-- `R3` chain: drains `a` into the `c`- and `d`-registers. -/
theorem drainR3 : ∀ X c0 D,
    (⟨X, 0, c0, D, 0⟩ : Q) [fm]⊢* ⟨0, 0, c0 + 2 * X, D + 2 * X, 0⟩ := by
  intro X; induction X with
  | zero => intro c0 D; simp only [Nat.mul_zero, Nat.add_zero]; exists 0
  | succ X ih =>
    intro c0 D
    step fm
    apply stepStar_trans (ih (c0 + 2) (D + 2))
    rw [show (c0 + 2) + 2 * X = c0 + 2 * (X + 1) from by ring,
        show (D + 2) + 2 * X = D + 2 * (X + 1) from by ring]; finish

/-- First half of the macro (odd `c = 2m+1`, `d = 2m+1+t`). -/
theorem firstHalfOdd (m t : ℕ) (ht : t ≤ 2 * m + 1) :
    (⟨0, 0, 2 * m + 1, 2 * m + 1 + t, 0⟩ : Q) [fm]⊢⁺
      ⟨2 * m + 2 - t, 2 * m + 2 * t, 0, 2 * m + 1, 0⟩ := by
  have hA : (⟨0, 0, 2 * m + 1, 2 * m + 1 + t, 0⟩ : Q) [fm]⊢*
      ⟨0, 0, 2 * m + 1, 0, 2 * m + 1 + t⟩ := by
    have h := chainR4 (2 * m + 1 + t) (2 * m + 1) 0
    rwa [Nat.zero_add] at h
  have hStep : (⟨0, 0, 2 * m + 1, 0, 2 * m + 1 + t⟩ : Q) [fm]⊢⁺
      ⟨2, 0, 2 * m, 1, 2 * m + t⟩ := by
    rw [show 2 * m + 1 + t = (2 * m + t) + 1 from by ring]
    step fm; step fm; finish
  have hRound : (⟨2, 0, 2 * m, 1, 2 * m + t⟩ : Q) [fm]⊢*
      ⟨3 * m + 2, 0, 0, 2 * m + 1, m + t⟩ := by
    have h := roundR2R1R1 m 1 0 1 (m + t)
    rw [show (1 : ℕ) + 1 = 2 from rfl, show (0 : ℕ) + 2 * m = 2 * m from by ring,
        show (m + t) + m = 2 * m + t from by ring,
        show (1 : ℕ) + 3 * m + 1 = 3 * m + 2 from by ring,
        show (1 : ℕ) + 2 * m = 2 * m + 1 from by ring] at h
    exact h
  have hDrain : (⟨3 * m + 2, 0, 0, 2 * m + 1, m + t⟩ : Q) [fm]⊢*
      ⟨2 * m + 2 - t, 2 * m + 2 * t, 0, 2 * m + 1, 0⟩ := by
    have h := drainR2 (m + t) (2 * m + 2 - t) 0 (2 * m + 1)
    rw [show (2 * m + 2 - t) + (m + t) = 3 * m + 2 from by omega,
        show (0 : ℕ) + 2 * (m + t) = 2 * m + 2 * t from by omega] at h
    exact h
  exact stepStar_stepPlus_stepPlus hA
    (stepPlus_stepStar_stepPlus hStep (stepStar_trans hRound hDrain))

/-- First half of the macro (even `c = 2m+2`, `d = 2m+2+t`). -/
theorem firstHalfEven (m t : ℕ) (ht : t ≤ 2 * m + 2) :
    (⟨0, 0, 2 * m + 2, 2 * m + 2 + t, 0⟩ : Q) [fm]⊢⁺
      ⟨2 * m + 3 - t, 2 * m + 1 + 2 * t, 0, 2 * m + 2, 0⟩ := by
  have hA : (⟨0, 0, 2 * m + 2, 2 * m + 2 + t, 0⟩ : Q) [fm]⊢*
      ⟨0, 0, 2 * m + 2, 0, 2 * m + 2 + t⟩ := by
    have h := chainR4 (2 * m + 2 + t) (2 * m + 2) 0
    rwa [Nat.zero_add] at h
  have hStep : (⟨0, 0, 2 * m + 2, 0, 2 * m + 2 + t⟩ : Q) [fm]⊢⁺
      ⟨2, 0, 2 * m + 1, 1, 2 * m + 1 + t⟩ := by
    rw [show 2 * m + 2 + t = (2 * m + 1 + t) + 1 from by ring]
    step fm; step fm; finish
  have hRound : (⟨2, 0, 2 * m + 1, 1, 2 * m + 1 + t⟩ : Q) [fm]⊢*
      ⟨3 * m + 2, 0, 1, 2 * m + 1, (m + t) + 1⟩ := by
    have h := roundR2R1R1 m 1 1 1 (m + 1 + t)
    rw [show (1 : ℕ) + 1 = 2 from rfl,
        show (m + 1 + t) + m = 2 * m + 1 + t from by ring,
        show (1 : ℕ) + 2 * m = 2 * m + 1 from by ring,
        show (1 : ℕ) + 3 * m + 1 = 3 * m + 2 from by ring,
        show m + 1 + t = (m + t) + 1 from by ring] at h
    exact h
  have hTail : (⟨3 * m + 2, 0, 1, 2 * m + 1, (m + t) + 1⟩ : Q) [fm]⊢*
      ⟨3 * m + 3, 1, 0, 2 * m + 2, m + t⟩ := by
    step fm; step fm; finish
  have hDrain : (⟨3 * m + 3, 1, 0, 2 * m + 2, m + t⟩ : Q) [fm]⊢*
      ⟨2 * m + 3 - t, 2 * m + 1 + 2 * t, 0, 2 * m + 2, 0⟩ := by
    have h := drainR2 (m + t) (2 * m + 3 - t) 1 (2 * m + 2)
    rw [show (2 * m + 3 - t) + (m + t) = 3 * m + 3 from by omega,
        show 1 + 2 * (m + t) = 2 * m + 1 + 2 * t from by omega] at h
    exact h
  exact stepStar_stepPlus_stepPlus hA
    (stepPlus_stepStar_stepPlus hStep (stepStar_trans hRound (stepStar_trans hTail hDrain)))

/-- Second half of the macro: `(A+1, B, 0, D, 0) ⊢* (0, 0, 2(A+1)+3B, 2(A+1)+5B+D, 0)`. -/
theorem secondHalf (A B D : ℕ) :
    (⟨A + 1, B, 0, D, 0⟩ : Q) [fm]⊢*
      ⟨0, 0, 2 * (A + 1) + 3 * B, 2 * (A + 1) + 5 * B + D, 0⟩ := by
  obtain ⟨k, hk | hk⟩ : ∃ k, B = 2 * k ∨ B = 2 * k + 1 := ⟨B / 2, by omega⟩
  · subst hk
    have h1 := roundR3R1R1 k A 0 D
    rw [Nat.zero_add] at h1
    have h2 := drainR3 (A + 3 * k + 1) 0 (D + 4 * k)
    have h := stepStar_trans h1 h2
    rw [show (0 : ℕ) + 2 * (A + 3 * k + 1) = 2 * (A + 1) + 3 * (2 * k) from by ring,
        show (D + 4 * k) + 2 * (A + 3 * k + 1) = 2 * (A + 1) + 5 * (2 * k) + D from by ring] at h
    exact h
  · subst hk
    have h1 := roundR3R1R1 k A 1 D
    rw [show (1 : ℕ) + 2 * k = 2 * k + 1 from by ring] at h1
    have hTail : (⟨A + 3 * k + 1, 1, 0, D + 4 * k, 0⟩ : Q) [fm]⊢*
        ⟨A + 3 * k + 2, 0, 1, D + 4 * k + 3, 0⟩ := by
      step fm; step fm; finish
    have h2 := drainR3 (A + 3 * k + 2) 1 (D + 4 * k + 3)
    have h := stepStar_trans h1 (stepStar_trans hTail h2)
    rw [show (1 : ℕ) + 2 * (A + 3 * k + 2) = 2 * (A + 1) + 3 * (2 * k + 1) from by ring,
        show (D + 4 * k + 3) + 2 * (A + 3 * k + 2)
          = 2 * (A + 1) + 5 * (2 * k + 1) + D from by ring] at h
    exact h

/-- The full canonical macro-step: `(0,0,c,d,0) ⊢⁺ (0,0,c+4d-1,8d-3,0)`. -/
theorem macroStep (c d : ℕ) (hc : 1 ≤ c) (hcd : c ≤ d) (hd2 : d ≤ 2 * c) :
    (⟨0, 0, c, d, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, c + 4 * d - 1, 8 * d - 3, 0⟩ := by
  obtain ⟨m, hm | hm⟩ : ∃ m, c = 2 * m ∨ c = 2 * m + 1 := ⟨c / 2, by omega⟩
  · subst hm
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    obtain ⟨t, rfl⟩ : ∃ t, d = 2 * k + 2 + t := ⟨d - (2 * (k + 1)), by omega⟩
    have ht : t ≤ 2 * k + 2 := by omega
    rw [show 2 * (k + 1) + 4 * (2 * k + 2 + t) - 1
          = 2 * (2 * k + 3 - t) + 3 * (2 * k + 1 + 2 * t) from by omega,
        show 8 * (2 * k + 2 + t) - 3
          = 2 * (2 * k + 3 - t) + 5 * (2 * k + 1 + 2 * t) + (2 * k + 2) from by omega,
        show (2 * (k + 1) : ℕ) = 2 * k + 2 from by ring]
    have hf := firstHalfEven k t ht
    have hs := secondHalf (2 * k + 2 - t) (2 * k + 1 + 2 * t) (2 * k + 2)
    rw [show (2 * k + 2 - t) + 1 = 2 * k + 3 - t from by omega] at hs
    exact stepPlus_stepStar_stepPlus hf hs
  · subst hm
    obtain ⟨t, rfl⟩ : ∃ t, d = 2 * m + 1 + t := ⟨d - (2 * m + 1), by omega⟩
    have ht : t ≤ 2 * m + 1 := by omega
    rw [show 2 * m + 1 + 4 * (2 * m + 1 + t) - 1
          = 2 * (2 * m + 2 - t) + 3 * (2 * m + 2 * t) from by omega,
        show 8 * (2 * m + 1 + t) - 3
          = 2 * (2 * m + 2 - t) + 5 * (2 * m + 2 * t) + (2 * m + 1) from by omega]
    have hf := firstHalfOdd m t ht
    have hs := secondHalf (2 * m + 1 - t) (2 * m + 2 * t) (2 * m + 1)
    rw [show (2 * m + 1 - t) + 1 = 2 * m + 2 - t from by omega] at hs
    exact stepPlus_stepStar_stepPlus hf hs

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨0, 0, 2, 2, 0⟩ : Q)) (by execute fm 1)
  refine progress_nonhalt (fm := fm)
    (P := fun q => ∃ c d, q = (⟨0, 0, c, d, 0⟩ : Q) ∧ 1 ≤ c ∧ c ≤ d ∧ d ≤ 2 * c) ?_ ?_
  · rintro q ⟨c, d, rfl, hc, hcd, hd2⟩
    exact ⟨⟨0, 0, c + 4 * d - 1, 8 * d - 3, 0⟩,
      ⟨c + 4 * d - 1, 8 * d - 3, rfl, by omega, by omega, by omega⟩,
      macroStep c d hc hcd hd2⟩
  · exact ⟨2, 2, rfl, by omega, by omega, by omega⟩

end Sz23_694_unofficial_259
