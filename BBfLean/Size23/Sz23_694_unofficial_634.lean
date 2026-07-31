import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #634: [9/10, 5929/2, 44/21, 5/11, 3/5]

Vector representation:
```
-1  2 -1  0  0
-1  0  0  2  2
 2 -1  0 -1  1
 0  0  1  0 -1
 0  1 -1  0  0
```

This Fractran program doesn't halt.

The orbit reaches the canonical family `(0,0,0,d,e)` with `1 ≤ d ≤ e ≤ 2d`. One
macro-step maps it to `(0,0,0,d+4e-1,8e-3)`, an autonomous affine "odometer" that
grows `e` by a factor of `8` each iteration. The macro first moves `e` into the
`c`-register (`R4` chain), then a single `R5` opens a `b`-register; an `R3,R1,R1`
super-round drains that `c`-register while building `b` and rebuilding the shrinking
pair, and finally an `R3,R2,R2` super-round drains `b` while regrowing `(d,e)` into
the next canonical `(0,0,0,d',e')`. The invariant `d ≤ e ≤ 2d` is preserved
(`2d' - e' = 2d + 1 > 0` and `e' - d' = 4e - d - 2 ≥ 0`), so the family is closed and
the program runs forever. This machine is a fraction-order swap of the proven #621
(rules `44/21` and `5929/2` exchange priority): the net canonical macro is identical,
so the top-level `macroStep`/`nonhalt` port verbatim, but the internal phase lemmas
are re-derived because the orbit path differs.

Author: Claude (Opus 4.8)
Tokens used: 79014
-/

namespace Sz23_694_unofficial_634

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b, c+1, d, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+2, e+2⟩
  | ⟨a, b+1, c, d+1, e⟩ => some ⟨a+2, b, c, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b+1, c, d, e⟩
  | _ => none

/-- `R4` chain: move the whole `e`-register into `c`. -/
theorem chainR4 : ∀ n c d, (⟨0, 0, c, d, n⟩ : Q) [fm]⊢* ⟨0, 0, c + n, d, 0⟩ := by
  intro n; induction n with
  | zero => intro c d; rw [Nat.add_zero]; exists 0
  | succ n ih =>
    intro c d
    step fm
    apply stepStar_trans (ih (c + 1) d)
    rw [show (c + 1) + n = c + (n + 1) from by ring]; finish

/-- Super-round `R3,R1,R1`: drains 2 from the `c`-register and 1 from the `d`-register
per round, adding 3 to `b` and 1 to `e`. -/
theorem roundC : ∀ k b C D e,
    (⟨0, b + 1, C + 2 * k, D + k, e⟩ : Q) [fm]⊢* ⟨0, b + 1 + 3 * k, C, D, e + k⟩ := by
  intro k; induction k with
  | zero => intro b C D e; simp only [Nat.mul_zero, Nat.add_zero]; exists 0
  | succ k ih =>
    intro b C D e
    rw [show C + 2 * (k + 1) = (C + 2 * k) + 1 + 1 from by ring,
        show D + (k + 1) = (D + k) + 1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (b + 3) C D (e + 1))
    rw [show b + 1 + 3 * (k + 1) = (b + 3) + 1 + 3 * k from by ring,
        show e + (k + 1) = (e + 1) + k from by ring]; finish

/-- Super-round `R3,R2,R2`: drains 1 from the `b`-register per round, adding 3 to `d`
and 5 to `e`. Requires the `d`-register to stay positive (it grows). -/
theorem roundE : ∀ k b d e,
    (⟨0, b + k, 0, d + 1, e⟩ : Q) [fm]⊢* ⟨0, b, 0, d + 1 + 3 * k, e + 5 * k⟩ := by
  intro k; induction k with
  | zero => intro b d e; simp only [Nat.add_zero, Nat.mul_zero]; exists 0
  | succ k ih =>
    intro b d e
    rw [show b + (k + 1) = (b + k) + 1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih b (d + 3) (e + 5))
    rw [show d + 1 + 3 * (k + 1) = (d + 3) + 1 + 3 * k from by ring,
        show e + 5 * (k + 1) = (e + 5) + 5 * k from by ring]; finish

/-- Even-`c` tail `R3,R1,R2`: clear the final unit of the `c`-register. -/
theorem etail : ∀ b d e, (⟨0, b + 1, 1, d + 1, e⟩ : Q) [fm]⊢* ⟨0, b + 2, 0, d + 2, e + 3⟩ := by
  intro b d e; step fm; step fm; step fm; finish

/-- The core macro on `(0,0,C,d,0)`: `(0,0,C,d,0) ⊢⁺ (0,0,0,4C+d-1,8C-3)`. -/
theorem Cwork (C d : ℕ) (h1 : 1 ≤ d) (h2 : d ≤ C) (h3 : C ≤ 2 * d) :
    (⟨0, 0, C, d, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 4 * C + d - 1, 8 * C - 3⟩ := by
  obtain ⟨m, hm | hm⟩ : ∃ m, C = 2 * m + 1 ∨ C = 2 * m + 2 := ⟨(C - 1) / 2, by omega⟩
  · -- odd C = 2m+1
    subst hm
    obtain ⟨s, rfl⟩ : ∃ s, d = m + 1 + s := ⟨d - (m + 1), by omega⟩
    have hp5 : (⟨0, 0, 2 * m + 1, m + 1 + s, 0⟩ : Q) [fm]⊢⁺ ⟨0, 1, 2 * m, m + 1 + s, 0⟩ := by
      step fm; finish
    have hrc := roundC m 0 0 (1 + s) 0
    simp only [Nat.zero_add] at hrc
    rw [show (1 + s) + m = m + 1 + s from by ring] at hrc
    -- hrc : (0,1,2m,m+1+s,0) ⊢* (0,1+3m,0,1+s,m)
    have hre := roundE (1 + 3 * m) 0 s m
    simp only [Nat.zero_add] at hre
    rw [show s + 1 = 1 + s from by ring] at hre
    -- hre : (0,1+3m,0,1+s,m) ⊢* (0,0,0,s+1+3*(1+3m),m+5*(1+3m))
    have hrest := stepStar_trans hrc hre
    rw [show 4 * (2 * m + 1) + (m + 1 + s) - 1 = 1 + s + 3 * (1 + 3 * m) from by omega,
        show 8 * (2 * m + 1) - 3 = m + 5 * (1 + 3 * m) from by omega]
    exact stepPlus_stepStar_stepPlus hp5 hrest
  · -- even C = 2m+2
    subst hm
    obtain ⟨s, rfl⟩ : ∃ s, d = m + 1 + s := ⟨d - (m + 1), by omega⟩
    have hp5 : (⟨0, 0, 2 * m + 2, m + 1 + s, 0⟩ : Q) [fm]⊢⁺ ⟨0, 1, 2 * m + 1, m + 1 + s, 0⟩ := by
      rw [show 2 * m + 2 = (2 * m + 1) + 1 from by ring]
      step fm; finish
    have hrc := roundC m 0 1 (1 + s) 0
    simp only [Nat.zero_add] at hrc
    rw [show (1 : ℕ) + 2 * m = 2 * m + 1 from by ring,
        show (1 + s) + m = m + 1 + s from by ring] at hrc
    -- hrc : (0,1,2m+1,m+1+s,0) ⊢* (0,1+3m,1,1+s,m)
    have het := etail (3 * m) s m
    rw [show 3 * m + 1 = 1 + 3 * m from by ring, show s + 1 = 1 + s from by ring] at het
    -- het : (0,1+3m,1,1+s,m) ⊢* (0,3m+2,0,s+2,m+3)
    have hre := roundE (3 * m + 2) 0 (s + 1) (m + 3)
    simp only [Nat.zero_add] at hre
    rw [show (s + 1) + 1 = s + 2 from by ring] at hre
    -- hre : (0,3m+2,0,s+2,m+3) ⊢* (0,0,0,...)
    have hrest := stepStar_trans hrc (stepStar_trans het hre)
    rw [show 4 * (2 * m + 2) + (m + 1 + s) - 1 = (s + 1) + 1 + 3 * (3 * m + 2) from by omega,
        show 8 * (2 * m + 2) - 3 = (m + 3) + 5 * (3 * m + 2) from by omega]
    exact stepPlus_stepStar_stepPlus hp5 hrest

/-- The full canonical macro-step on the `(0,0,0,d,e)` family. -/
theorem macroStep (d e : ℕ) (h1 : 1 ≤ d) (h2 : d ≤ e) (h3 : e ≤ 2 * d) :
    (⟨0, 0, 0, d, e⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, d + 4 * e - 1, 8 * e - 3⟩ := by
  have hc := chainR4 e 0 d
  rw [Nat.zero_add] at hc
  -- hc : (0,0,0,d,e) ⊢* (0,0,e,d,0)
  have hw := Cwork e d h1 h2 h3
  rw [show 4 * e + d - 1 = d + 4 * e - 1 from by omega] at hw
  exact stepStar_stepPlus_stepPlus hc hw

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := (⟨0, 0, 0, 2, 2⟩ : Q)) (by execute fm 1)
  refine progress_nonhalt (fm := fm)
    (P := fun q => ∃ d e, q = (⟨0, 0, 0, d, e⟩ : Q) ∧ 1 ≤ d ∧ d ≤ e ∧ e ≤ 2 * d) ?_ ?_
  · rintro q ⟨d, e, rfl, hd, hde, he2⟩
    exact ⟨⟨0, 0, 0, d + 4 * e - 1, 8 * e - 3⟩,
      ⟨d + 4 * e - 1, 8 * e - 3, rfl, by omega, by omega, by omega⟩,
      macroStep d e hd hde he2⟩
  · exact ⟨2, 2, rfl, by omega, by omega, by omega⟩

end Sz23_694_unofficial_634
