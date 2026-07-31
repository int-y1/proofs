import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #225: [2/15, 3/77, 343/2, 65/7, 11/13, 7/5]

Vector representation:
```
 1 -1 -1  0  0  0
 0  1  0 -1 -1  0
-1  0  0  3  0  0
 0  0  1 -1  0  1
 0  0  0  0  1 -1
 0  0 -1  1  0  0
```

This Fractran program doesn't halt.

The orbit settles into the canonical family `(0, b+1, 0, d+1, 0, 0)` with the clean
deterministic recurrence `b ↦ b+1`, `d ↦ 2*d+3*b+2`; the size register `d` grows
exponentially while the counter `b` increments by one each cycle. Each cycle
decomposes into four register-transfer chains — draining `b` into `d`/`f` (R4,R1,R3
blocks), draining `d` into `c`/`f` (R4), draining `f` into `e` (R5) — followed by one
opening R6 and a hard interleaved `c`/`e` drain (R1,R2,R3). That final drain is
governed by the strict monovariant `4*a+3*b+2*c+d+3*e` together with the two conserved
quantities `3*a+2*b+c+d+e` and `b-c+e` (invariant under R1/R2/R3), which between them
pin the next canonical state exactly, so the machine is a plain exponential non-halter.

Author: Claude (Opus 4.8)
Tokens used: 189384
-/

namespace Sz23_694_unofficial_225

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e, f⟩ => some ⟨a+1, b, c, d, e, f⟩
  | ⟨a, b, c, d+1, e+1, f⟩ => some ⟨a, b+1, c, d, e, f⟩
  | ⟨a+1, b, c, d, e, f⟩ => some ⟨a, b, c, d+3, e, f⟩
  | ⟨a, b, c, d+1, e, f⟩ => some ⟨a, b, c+1, d, e, f+1⟩
  | ⟨a, b, c, d, e, f+1⟩ => some ⟨a, b, c, d, e+1, f⟩
  | ⟨a, b, c+1, d, e, f⟩ => some ⟨a, b, c, d+1, e, f⟩
  | _ => none

/-- Canonical family, parameterized by `(b, d)`: state `(0, b+1, 0, d+1, 0, 0)`. -/
def Cf : ℕ × ℕ → Q := fun p => (0, p.1 + 1, 0, p.2 + 1, 0, 0)

/-- Next index in the family: `b ↦ b+1`, `d ↦ 2*d+3*b+2`. -/
def nxt : ℕ × ℕ → ℕ × ℕ := fun p => (p.1 + 1, 2 * p.2 + 3 * p.1 + 2)

/-- Phase A: `n` blocks of `R4,R1,R3` drain `b` into `d` and `f`. -/
theorem phaseA : ∀ n d F, (0, n, 0, d + 1, 0, F) [fm]⊢* (0, 0, 0, d + 1 + 2 * n, 0, F + n) := by
  intro n
  induction' n with n ih <;> intro d F
  · rw [show d + 1 + 2 * 0 = d + 1 from by ring, show F + 0 = F from by ring]; finish
  · step fm; step fm; step fm
    rw [show d + 1 + 2 * (n + 1) = (d + 2) + 1 + 2 * n from by ring,
        show F + (n + 1) = (F + 1) + n from by ring]
    exact ih (d + 2) (F + 1)

/-- Phase B: `D` iterations of `R4` drain `d` into `c` and `f`. -/
theorem phaseB : ∀ D c F, (0, 0, c, D, 0, F) [fm]⊢* (0, 0, c + D, 0, 0, F + D) := by
  intro D
  induction' D with D ih <;> intro c F
  · rw [show c + 0 = c from by ring, show F + 0 = F from by ring]; finish
  · step fm
    rw [show c + (D + 1) = (c + 1) + D from by ring, show F + (D + 1) = (F + 1) + D from by ring]
    exact ih (c + 1) (F + 1)

/-- Phase C: `F` iterations of `R5` drain `f` into `e`. -/
theorem phaseC : ∀ F c e, (0, 0, c, 0, e, F) [fm]⊢* (0, 0, c, 0, e + F, 0) := by
  intro F
  induction' F with F ih <;> intro c e
  · rw [show e + 0 = e from by ring]; finish
  · step fm
    rw [show e + (F + 1) = (e + 1) + F from by ring]
    exact ih c (e + 1)

/-- Phase D: the interleaved `c`/`e` drain (rules R1, R2, R3). Strong induction on the
strict monovariant `4*a+3*b+2*c+d+3*e`; the conserved `hJ = 3*a+2*b+c+d+e` and
`hQ = b+e = c+Bf` pin the end state `(0, Bf, 0, Df, 0, 0)`, and the progress guard
`1 ≤ a ∨ 1 ≤ b ∨ 1 ≤ d` (re-established after every rule) rules out the states where
R4 or R6 would fire prematurely or the machine would halt. -/
theorem phaseD : ∀ N a b c d e Bf Df, 4 * a + 3 * b + 2 * c + d + 3 * e = N →
    3 * a + 2 * b + c + d + e = 2 * Bf + Df → b + e = c + Bf →
    (1 ≤ a ∨ 1 ≤ b ∨ 1 ≤ d) → 1 ≤ Bf →
    (a, b, c, d, e, 0) [fm]⊢* (0, Bf, 0, Df, 0, 0) := by
  intro N
  induction' N using Nat.strongRecOn with N ih
  intro a b c d e Bf Df hN hJ hQ hP hBf
  rcases Nat.eq_zero_or_pos e with rfl | he
  · -- e = 0
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · -- c = 0
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · -- terminal: a = c = e = 0
        have hb : b = Bf := by omega
        have hd : d = Df := by omega
        subst hb; subst hd; finish
      · -- a ≥ 1, c = e = 0: R3
        obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
        step fm
        exact ih (4 * a + 3 * b + 2 * 0 + (d + 3) + 3 * 0) (by omega)
          a b 0 (d + 3) 0 Bf Df rfl (by omega) (by omega) (by omega) hBf
    · -- c ≥ 1, e = 0: R1 (b ≥ 1 from hQ)
      obtain ⟨c, rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
      obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      step fm
      exact ih (4 * (a + 1) + 3 * b + 2 * c + d + 3 * 0) (by omega)
        (a + 1) b c d 0 Bf Df rfl (by omega) (by omega) (by omega) hBf
  · -- e ≥ 1
    obtain ⟨e, rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · -- c = 0
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · -- c = 0, d = 0: R3 (a ≥ 1 from hJ/hQ)
        have ha : 1 ≤ a := by omega
        obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
        step fm
        exact ih (4 * a + 3 * b + 2 * 0 + 3 + 3 * (e + 1)) (by omega)
          a b 0 3 (e + 1) Bf Df rfl (by omega) (by omega) (by omega) hBf
      · -- c = 0, d ≥ 1: R2
        obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
        step fm
        exact ih (4 * a + 3 * (b + 1) + 2 * 0 + d + 3 * e) (by omega)
          a (b + 1) 0 d e Bf Df rfl (by omega) (by omega) (by omega) hBf
    · -- c ≥ 1
      rcases Nat.eq_zero_or_pos b with rfl | hb
      · -- b = 0, c ≥ 1
        rcases Nat.eq_zero_or_pos d with rfl | hd
        · -- b = 0, c ≥ 1, d = 0: R3 (a ≥ 1 from hP)
          have ha : 1 ≤ a := by omega
          obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
          step fm
          exact ih (4 * a + 3 * 0 + 2 * c + 3 + 3 * (e + 1)) (by omega)
            a 0 c 3 (e + 1) Bf Df rfl (by omega) (by omega) (by omega) hBf
        · -- b = 0, c ≥ 1, d ≥ 1: R2
          obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
          step fm
          exact ih (4 * a + 3 * 1 + 2 * c + d + 3 * e) (by omega)
            a 1 c d e Bf Df rfl (by omega) (by omega) (by omega) hBf
      · -- b ≥ 1, c ≥ 1: R1
        obtain ⟨c, rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
        obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
        step fm
        exact ih (4 * (a + 1) + 3 * b + 2 * c + d + 3 * (e + 1)) (by omega)
          (a + 1) b c d (e + 1) Bf Df rfl (by omega) (by omega) (by omega) hBf

/-- The canonical macro-step. -/
theorem cycle : ∀ p : ℕ × ℕ, (Cf p) [fm]⊢⁺ Cf (nxt p) := by
  intro ⟨b, d⟩
  show (0, b + 1, 0, d + 1, 0, 0) [fm]⊢⁺ (0, (b + 1) + 1, 0, (2 * d + 3 * b + 2) + 1, 0, 0)
  have hA := phaseA (b + 1) d 0
  rw [show d + 1 + 2 * (b + 1) = d + 2 * b + 3 from by ring, show 0 + (b + 1) = b + 1 from by ring]
    at hA
  have hB := phaseB (d + 2 * b + 3) 0 (b + 1)
  rw [show 0 + (d + 2 * b + 3) = d + 2 * b + 3 from by ring,
      show (b + 1) + (d + 2 * b + 3) = d + 3 * b + 4 from by ring] at hB
  have hC := phaseC (d + 3 * b + 4) (d + 2 * b + 3) 0
  rw [show 0 + (d + 3 * b + 4) = d + 3 * b + 4 from by ring] at hC
  apply stepStar_stepPlus_stepPlus hA
  apply stepStar_stepPlus_stepPlus hB
  apply stepStar_stepPlus_stepPlus hC
  rw [show d + 2 * b + 3 = (d + 2 * b + 2) + 1 from by ring]
  apply step_stepStar_stepPlus
    (show (0, 0, (d + 2 * b + 2) + 1, 0, d + 3 * b + 4, 0) [fm]⊢
      (0, 0, d + 2 * b + 2, 1, d + 3 * b + 4, 0) from by rfl)
  exact phaseD (4 * 0 + 3 * 0 + 2 * (d + 2 * b + 2) + 1 + 3 * (d + 3 * b + 4))
    0 0 (d + 2 * b + 2) 1 (d + 3 * b + 4) (b + 2) (2 * d + 3 * b + 3)
    rfl (by omega) (by omega) (by omega) (by omega)

theorem nonhalt : ¬halts fm c₀ := by
  refine stepStar_not_halts_not_halts (c₂ := (0, 1, 0, 4, 0, 0)) ?_ ?_
  · execute fm 15
  · exact progress_nonhalt_simple Cf (0, 3) (fun p => ⟨nxt p, cycle p⟩)

end Sz23_694_unofficial_225
