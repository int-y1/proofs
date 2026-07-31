import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #226: [2/15, 3/77, 65/7, 343/2, 11/13, 7/5]

Vector representation:
```
 1 -1 -1  0  0  0
 0  1  0 -1 -1  0
 0  0  1 -1  0  1
-1  0  0  3  0  0
 0  0  0  0  1 -1
 0  0 -1  1  0  0
```

This Fractran program doesn't halt.

The orbit settles into the canonical family `(0, 0, c+1, 0, e+1, 0)` with the clean
deterministic recurrence `c ↦ c+e+1`, `e ↦ 2*e+2` (i.e. the true registers `C=c+1`,
`E=e+1` follow `C ↦ C+E`, `E ↦ 2E+1`), so the size register doubles every cycle. This
machine is the fraction-3/fraction-4 swap of the (proven) #225: here `d → c,f` outranks
`a → d+3`, which turns the drain into a deeply interleaved computation using rules
R1..R4 with `a` growing large as a scratch reservoir. Each cycle is one opening R6
(`c → d`), then a hard drain to `(0,0,C+E,0,0,2E+1)`, then an R5 chain draining `f` into
`e`. The drain is governed by the strict monovariant `Ψ = 4a+5b+d+5e` (it drops by
exactly one on every R1..R4 step, so it terminates), the two conserved quantities
`J = 3a+2b+c+d+e` and `J2 = 3a+3b+d+2e+f` (which pin the exact next canonical state),
and the monotone invariant `Z : 2e+1 ≤ 3a+3c+2d` (non-decreasing under every drain
rule) which forbids the machine from ever getting stuck or escaping to R5/R6 mid-drain.

Author: Claude (Opus 4.8)
Tokens used: 262755
-/

namespace Sz23_694_unofficial_226

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e, f⟩ => some ⟨a+1, b, c, d, e, f⟩
  | ⟨a, b, c, d+1, e+1, f⟩ => some ⟨a, b+1, c, d, e, f⟩
  | ⟨a, b, c, d+1, e, f⟩ => some ⟨a, b, c+1, d, e, f+1⟩
  | ⟨a+1, b, c, d, e, f⟩ => some ⟨a, b, c, d+3, e, f⟩
  | ⟨a, b, c, d, e, f+1⟩ => some ⟨a, b, c, d, e+1, f⟩
  | ⟨a, b, c+1, d, e, f⟩ => some ⟨a, b, c, d+1, e, f⟩
  | _ => none

/-- Phase C: `F` iterations of R5 drain `f` into `e`. -/
theorem phaseC : ∀ F c e, (0, 0, c, 0, e, F) [fm]⊢* (0, 0, c, 0, e + F, 0) := by
  intro F
  induction' F with F ih <;> intro c e
  · rw [show e + 0 = e from by ring]; finish
  · step fm
    rw [show e + (F + 1) = (e + 1) + F from by ring]
    exact ih c (e + 1)

/-- The main drain (rules R1..R4). Strong induction on the strict monovariant
`Ψ = 4a+5b+d+5e`; the conserved `J = 3a+2b+c+d+e = Cf` and `J2 = 3a+3b+d+2e+f = Ff`
pin the terminal `(0,0,Cf,0,0,Ff)`, while the monotone invariant `2e+1 ≤ 3a+3c+2d`
together with the progress guard rules out stuck states and any R5/R6 firing. -/
theorem phaseDrain : ∀ N a b c d e f Cf Ff,
    4 * a + 5 * b + d + 5 * e = N →
    3 * a + 2 * b + c + d + e = Cf →
    3 * a + 3 * b + d + 2 * e + f = Ff →
    2 * e + 1 ≤ 3 * a + 3 * c + 2 * d →
    ((a = 0 ∧ d = 0) → (1 ≤ b ∧ 1 ≤ c) ∨ (b = 0 ∧ e = 0)) →
    (a, b, c, d, e, f) [fm]⊢* (0, 0, Cf, 0, 0, Ff) := by
  intro N
  induction' N using Nat.strongRecOn with N ih
  intro a b c d e f Cf Ff hN hJ hJ2 hZ hG
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · -- Ψ = 0 ⟹ a = b = d = e = 0; `J` and `J2` fix `c = Cf`, `f = Ff`.
    obtain rfl : a = 0 := by omega
    obtain rfl : b = 0 := by omega
    obtain rfl : d = 0 := by omega
    obtain rfl : e = 0 := by omega
    obtain rfl : Cf = c := by omega
    obtain rfl : Ff = f := by omega
    finish
  · by_cases hbc : 1 ≤ b ∧ 1 ≤ c
    · -- R1
      obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      obtain ⟨c, rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
      step fm
      exact ih (4 * (a + 1) + 5 * b + d + 5 * e) (by omega) (a + 1) b c d e f Cf Ff
        rfl (by omega) (by omega) (by omega) (by omega)
    · have hbc2 : b = 0 ∨ c = 0 := by omega
      rcases Nat.eq_zero_or_pos d with rfl | hdpos
      · rcases Nat.eq_zero_or_pos a with rfl | hapos
        · -- a = 0, d = 0: the guard forces `b = 0 ∧ e = 0`, contradicting Ψ ≥ 1.
          exfalso
          have := hG ⟨rfl, rfl⟩
          omega
        · -- a ≥ 1, d = 0: R4
          obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
          rcases hbc2 with rfl | rfl
          · step fm
            exact ih (4 * a + 5 * 0 + 3 + 5 * e) (by omega) a 0 c 3 e f Cf Ff
              rfl (by omega) (by omega) (by omega) (by omega)
          · step fm
            exact ih (4 * a + 5 * b + 3 + 5 * e) (by omega) a b 0 3 e f Cf Ff
              rfl (by omega) (by omega) (by omega) (by omega)
      · obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
        rcases Nat.eq_zero_or_pos e with rfl | hepos
        · -- e = 0, d ≥ 1: R3
          rcases hbc2 with rfl | rfl
          · step fm
            exact ih (4 * a + 5 * 0 + d + 5 * 0) (by omega) a 0 (c + 1) d 0 (f + 1) Cf Ff
              rfl (by omega) (by omega) (by omega) (by omega)
          · step fm
            exact ih (4 * a + 5 * b + d + 5 * 0) (by omega) a b 1 d 0 (f + 1) Cf Ff
              rfl (by omega) (by omega) (by omega) (by omega)
        · -- e ≥ 1, d ≥ 1: R2
          obtain ⟨e, rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
          rcases hbc2 with rfl | rfl
          · step fm
            exact ih (4 * a + 5 * 1 + d + 5 * e) (by omega) a 1 c d e f Cf Ff
              rfl (by omega) (by omega) (by omega) (by omega)
          · step fm
            exact ih (4 * a + 5 * (b + 1) + d + 5 * e) (by omega) a (b + 1) 0 d e f Cf Ff
              rfl (by omega) (by omega) (by omega) (by omega)

/-- The canonical macro-step: `(c, e) ↦ (c+e+1, 2*e+2)`. -/
theorem cycle (c e : ℕ) (hce : 2 * e + 1 ≤ 3 * c) :
    (0, 0, c + 1, 0, e + 1, 0) [fm]⊢⁺ (0, 0, c + e + 2, 0, 2 * e + 3, 0) := by
  have hR6 : (0, 0, c + 1, 0, e + 1, 0) [fm]⊢ (0, 0, c, 1, e + 1, 0) := by rfl
  have hDr := phaseDrain (5 * e + 6) 0 0 c 1 (e + 1) 0 (c + e + 2) (2 * e + 3)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have hC := phaseC (2 * e + 3) (c + e + 2) 0
  rw [show 0 + (2 * e + 3) = 2 * e + 3 from by ring] at hC
  exact step_stepStar_stepPlus hR6 (stepStar_trans hDr hC)

theorem nonhalt : ¬halts fm c₀ := by
  refine stepStar_not_halts_not_halts (c₂ := (0, 0, 3, 0, 3, 0)) ?_ ?_
  · execute fm 7
  · refine progress_nonhalt (fun q => ∃ c e, q = (0, 0, c + 1, 0, e + 1, 0) ∧ 2 * e + 1 ≤ 3 * c)
      ?_ ⟨2, 2, rfl, by omega⟩
    rintro q ⟨c, e, rfl, hP⟩
    exact ⟨(0, 0, c + e + 2, 0, 2 * e + 3, 0),
      ⟨c + e + 1, 2 * e + 2, rfl, by omega⟩, cycle c e hP⟩

end Sz23_694_unofficial_226
