import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #621: [9/10, 44/21, 5929/2, 5/11, 3/5]

Vector representation:
```
-1  2 -1  0  0
 2 -1  0 -1  1
-1  0  0  2  2
 0  0  1  0 -1
 0  1 -1  0  0
```

This Fractran program doesn't halt.

The orbit reaches the canonical family `(0,0,0,d,e)` with `1 ≤ d ≤ e ≤ 2d`. One
macro-step maps it to `(0,0,0,d+4e-1,8e-3)`, an autonomous affine "odometer" that
grows `e` by a factor of `8` each iteration. The macro first moves `e` into the
`c`-register (`P4` chain), then a `P2,P1,P1` super-round drains that register while a
`P3,P2,P2` super-round rebuilds the growing pair; a final `P3` chain produces the next
`(0,0,0,d',e')`. The invariant `d ≤ e ≤ 2d` is preserved (`2d' - e' = 2d + 1 > 0` and
`e' - d' = 4e - d - 2 ≥ 0`), so the family is closed and the program runs forever.
This machine is a register-relabelling of the proven #259, but a fraction-order swap
flips the `P1`/`P2` priority, so the internal phase lemmas are re-derived here.

Author: Claude (Opus 4.8)
Tokens used: 155472
-/

namespace Sz23_694_unofficial_621

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b, c+1, d, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b+1, c, d+1, e⟩ => some ⟨a+2, b, c, d, e+1⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+2, e+2⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b+1, c, d, e⟩
  | _ => none

/-- `P4` chain: move the whole `e`-register into `c`. -/
theorem chainP4 : ∀ n c d, (⟨0, 0, c, d, n⟩ : Q) [fm]⊢* ⟨0, 0, c + n, d, 0⟩ := by
  intro n; induction n with
  | zero => intro c d; rw [Nat.add_zero]; exists 0
  | succ n ih =>
    intro c d
    step fm
    apply stepStar_trans (ih (c + 1) d)
    rw [show (c + 1) + n = c + (n + 1) from by ring]; finish

/-- Super-round `P2,P1,P1`: drains 2 from the `c`-register and 1 from the `d`-register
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

/-- `P2` chain: drain the `d`-register into `a` and `e`. -/
theorem chainP2 : ∀ F A B E,
    (⟨A, B + F, 0, F, E⟩ : Q) [fm]⊢* ⟨A + 2 * F, B, 0, 0, E + F⟩ := by
  intro F; induction F with
  | zero => intro A B E; simp only [Nat.add_zero, Nat.mul_zero]; exists 0
  | succ F ih =>
    intro A B E
    rw [show B + (F + 1) = (B + F) + 1 from by ring]
    step fm
    apply stepStar_trans (ih (A + 2) B (E + 1))
    rw [show A + 2 * (F + 1) = (A + 2) + 2 * F from by ring,
        show E + (F + 1) = (E + 1) + F from by ring]; finish

/-- Super-round `P3,P2,P2`: drains 2 from the `b`-register per round, adding 3 to `a`
and 4 to `e`. -/
theorem roundB : ∀ k a b D,
    (⟨a + 1, b + 2 * k, 0, 0, D⟩ : Q) [fm]⊢* ⟨a + 3 * k + 1, b, 0, 0, D + 4 * k⟩ := by
  intro k; induction k with
  | zero => intro a b D; simp only [Nat.mul_zero, Nat.add_zero]; exists 0
  | succ k ih =>
    intro a b D
    rw [show b + 2 * (k + 1) = (b + 2 * k) + 1 + 1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (a + 3) b (D + 4))
    rw [show a + 3 * (k + 1) + 1 = (a + 3) + 3 * k + 1 from by ring,
        show D + 4 * (k + 1) = (D + 4) + 4 * k from by ring]; finish

/-- `P3` chain: drain `a` into the `d`- and `e`-registers. -/
theorem drainP3 : ∀ X D E,
    (⟨X, 0, 0, D, E⟩ : Q) [fm]⊢* ⟨0, 0, 0, D + 2 * X, E + 2 * X⟩ := by
  intro X; induction X with
  | zero => intro D E; simp only [Nat.mul_zero, Nat.add_zero]; exists 0
  | succ X ih =>
    intro D E
    step fm
    apply stepStar_trans (ih (D + 2) (E + 2))
    rw [show D + 2 * (X + 1) = (D + 2) + 2 * X from by ring,
        show E + 2 * (X + 1) = (E + 2) + 2 * X from by ring]; finish

/-- Even-`c` tail: `P2,P1` clearing the last unit of the `c`-register. -/
theorem etail : ∀ b D e, (⟨0, b + 1, 1, D + 1, e⟩ : Q) [fm]⊢* ⟨1, b + 2, 0, D, e + 1⟩ := by
  intro b D e; step fm; step fm; finish

/-- Odd-`b` tail: `P3,P2` clearing the last unit of the `b`-register. -/
theorem btail : ∀ a E, (⟨a + 1, 1, 0, 0, E⟩ : Q) [fm]⊢* ⟨a + 2, 0, 0, 1, E + 3⟩ := by
  intro a E; step fm; step fm; finish

/-- Drain the `b`-register (with `c = d = 0`) via `roundB` plus an odd tail, ending in a
`P3` chain. Uniform in the parity of `b`. -/
theorem finishB : ∀ a b E,
    (⟨a + 1, b, 0, 0, E⟩ : Q) [fm]⊢* ⟨0, 0, 0, 2 * a + 3 * b + 2, 2 * a + 5 * b + E + 2⟩ := by
  intro a b E
  obtain ⟨n, hn | hn⟩ : ∃ n, b = 2 * n ∨ b = 2 * n + 1 := ⟨b / 2, by omega⟩
  · subst hn
    have h1 := roundB n a 0 E
    rw [Nat.zero_add] at h1
    have h2 := drainP3 (a + 3 * n + 1) 0 (E + 4 * n)
    have h := stepStar_trans h1 h2
    rw [show (0 : ℕ) + 2 * (a + 3 * n + 1) = 2 * a + 3 * (2 * n) + 2 from by ring,
        show (E + 4 * n) + 2 * (a + 3 * n + 1) = 2 * a + 5 * (2 * n) + E + 2 from by ring] at h
    exact h
  · subst hn
    have h1 := roundB n a 1 E
    rw [show (1 : ℕ) + 2 * n = 2 * n + 1 from by ring] at h1
    have h2 := btail (a + 3 * n) (E + 4 * n)
    rw [show a + 3 * n + 1 = (a + 3 * n) + 1 from by ring] at h1
    have h3 := drainP3 (a + 3 * n + 2) 1 (E + 4 * n + 3)
    have h := stepStar_trans h1 (stepStar_trans h2 h3)
    rw [show (1 : ℕ) + 2 * (a + 3 * n + 2) = 2 * a + 3 * (2 * n + 1) + 2 from by ring,
        show (E + 4 * n + 3) + 2 * (a + 3 * n + 2)
          = 2 * a + 5 * (2 * n + 1) + E + 2 from by ring] at h
    exact h

/-- The core macro on `(0,0,c,d,0)`: `(0,0,c,d,0) ⊢⁺ (0,0,0,4c+d-1,8c-3)`. -/
theorem Cwork (c d : ℕ) (h1 : 1 ≤ d) (h2 : d ≤ c) (h3 : c ≤ 2 * d) :
    (⟨0, 0, c, d, 0⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 4 * c + d - 1, 8 * c - 3⟩ := by
  obtain ⟨m, hm | hm⟩ : ∃ m, c = 2 * m + 1 ∨ c = 2 * m + 2 := ⟨(c - 1) / 2, by omega⟩
  · -- odd c = 2m+1
    subst hm
    obtain ⟨s, rfl⟩ : ∃ s, d = m + 1 + s := ⟨d - (m + 1), by omega⟩
    obtain ⟨BB, hBB⟩ : ∃ BB, 3 * m + 1 = (s + 1) + BB := ⟨3 * m - s, by omega⟩
    have hp5 : (⟨0, 0, 2 * m + 1, m + 1 + s, 0⟩ : Q) [fm]⊢⁺ ⟨0, 1, 2 * m, m + 1 + s, 0⟩ := by
      step fm; finish
    have hrc := roundC m 0 0 (s + 1) 0
    simp only [Nat.zero_add] at hrc
    rw [show (s + 1) + m = m + 1 + s from by ring] at hrc
    -- hrc : (0,1,2m,m+1+s,0) ⊢* (0,1+3m,0,s+1,m)
    have hcp := chainP2 (s + 1) 0 BB m
    rw [show BB + (s + 1) = 1 + 3 * m from by omega, Nat.zero_add,
        show m + (s + 1) = m + s + 1 from by ring] at hcp
    -- hcp : (0,1+3m,0,s+1,m) ⊢* (2*(s+1),BB,0,0,m+s+1)
    have hfb := finishB (2 * s + 1) BB (m + s + 1)
    rw [show (2 * s + 1) + 1 = 2 * (s + 1) from by ring] at hfb
    have hrest := stepStar_trans hrc (stepStar_trans hcp hfb)
    rw [show 4 * (2 * m + 1) + (m + 1 + s) - 1
          = 2 * (2 * s + 1) + 3 * BB + 2 from by omega,
        show 8 * (2 * m + 1) - 3
          = 2 * (2 * s + 1) + 5 * BB + (m + s + 1) + 2 from by omega]
    exact stepPlus_stepStar_stepPlus hp5 hrest
  · -- even c = 2m+2
    subst hm
    obtain ⟨s, rfl⟩ : ∃ s, d = m + 1 + s := ⟨d - (m + 1), by omega⟩
    obtain ⟨BB, hBB⟩ : ∃ BB, 3 * m + 2 = s + BB := ⟨3 * m + 2 - s, by omega⟩
    have hp5 : (⟨0, 0, 2 * m + 2, m + 1 + s, 0⟩ : Q) [fm]⊢⁺ ⟨0, 1, 2 * m + 1, m + 1 + s, 0⟩ := by
      rw [show 2 * m + 2 = (2 * m + 1) + 1 from by ring]
      step fm; finish
    have hrc := roundC m 0 1 (s + 1) 0
    simp only [Nat.zero_add] at hrc
    rw [show (1 : ℕ) + 2 * m = 2 * m + 1 from by ring,
        show (s + 1) + m = m + 1 + s from by ring] at hrc
    -- hrc : (0,1,2m+1,m+1+s,0) ⊢* (0,1+3m,1,s+1,m)
    have het := etail (3 * m) s m
    rw [show 3 * m + 1 = 1 + 3 * m from by ring] at het
    -- het : (0,1+3m,1,s+1,m) ⊢* (1,3m+2,0,s,m+1)
    have hcp := chainP2 s 1 BB (m + 1)
    rw [show BB + s = 3 * m + 2 from by omega,
        show (m + 1) + s = m + 1 + s from by ring] at hcp
    -- hcp : (1,3m+2,0,s,m+1) ⊢* (1+2s,BB,0,0,m+1+s)
    have hfb := finishB (2 * s) BB (m + 1 + s)
    rw [show (2 * s) + 1 = 1 + 2 * s from by ring] at hfb
    have hrest := stepStar_trans hrc (stepStar_trans het (stepStar_trans hcp hfb))
    rw [show 4 * (2 * m + 2) + (m + 1 + s) - 1
          = 2 * (2 * s) + 3 * BB + 2 from by omega,
        show 8 * (2 * m + 2) - 3
          = 2 * (2 * s) + 5 * BB + (m + 1 + s) + 2 from by omega]
    exact stepPlus_stepStar_stepPlus hp5 hrest

/-- The full canonical macro-step on the `(0,0,0,d,e)` family. -/
theorem macroStep (d e : ℕ) (h1 : 1 ≤ d) (h2 : d ≤ e) (h3 : e ≤ 2 * d) :
    (⟨0, 0, 0, d, e⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, d + 4 * e - 1, 8 * e - 3⟩ := by
  have hc := chainP4 e 0 d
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

end Sz23_694_unofficial_621
