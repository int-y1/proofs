import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #481: [7/15, 2/77, 27/2, 143/3, 5/13, 3/11]

Vector representation:
```
 0 -1 -1  1  0  0
 1  0  0 -1 -1  0
-1  3  0  0  0  0
 0 -1  0  0  1  1
 0  0  1  0  0 -1
 0  1  0  0 -1  0
```

This Fractran program doesn't halt.

This machine is in the same cluster as #476 and #480: it has the identical six rules,
so the high-level dynamics are unchanged. The orbit settles into the canonical family
`(0, 0, 0, 0, e, f)` with the clean deterministic recurrence `e ↦ e + f`,
`f ↦ 2*f + 1`; the register `f` doubles each cycle (staying `2^k - 1`) while `e`
accumulates it, so the machine grows exponentially. The difference from #480 is that the
`a→b+3` rule (R3) is promoted above the `b→e,f` rule (R4) in priority, which reshapes the
internal drain (whenever `a ≥ 1` blocks the `b→e,f` conversion) yet leaves the macro map
intact. Each cycle decomposes into three parts: a transfer chain draining `f` into `c`
(R5), one opening R6, and a hard interleaved drain over rules R1–R4 that converts `(c, e)`
back into `(e, f)`. That drain is governed by the strict monovariant `4*a + b + 5*c + 5*d`
(which drops by exactly one per step), the two conserved quantities
`3*a + b + c + 2*d + e` (pins the next `e = e + f`) and `3*a + b + 2*c + 3*d + f`
(pins the next `f = 2*f + 1`, forced odd), and the preserved invariant
`c + 1 ≤ b + 3*a + 3*e` together with `c = 0 ∨ f = 0`. The invariant kills the would-be
halting states (it forces `c = 0` whenever `a = b = e = 0`), and the odd parity of the
pinned final `f` rules out the remaining stuck state, so the machine is a plain
exponential non-halter that never reaches a dead configuration.

Author: Claude (Opus 4.8)
Tokens used: 80775
-/

namespace Sz23_694_unofficial_481

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e, f⟩ => some ⟨a, b, c, d+1, e, f⟩
  | ⟨a, b, c, d+1, e+1, f⟩ => some ⟨a+1, b, c, d, e, f⟩
  | ⟨a+1, b, c, d, e, f⟩ => some ⟨a, b+3, c, d, e, f⟩
  | ⟨a, b+1, c, d, e, f⟩ => some ⟨a, b, c, d, e+1, f+1⟩
  | ⟨a, b, c, d, e, f+1⟩ => some ⟨a, b, c+1, d, e, f⟩
  | ⟨a, b, c, d, e+1, f⟩ => some ⟨a, b+1, c, d, e, f⟩
  | _ => none

/-- Phase A: `F` iterations of `R5` drain `f` into `c`. -/
theorem phaseA : ∀ F c e,
    ((0:ℕ), (0:ℕ), c, (0:ℕ), e, F) [fm]⊢* ((0:ℕ), (0:ℕ), c + F, (0:ℕ), e, (0:ℕ)) := by
  intro F
  induction' F with F ih <;> intro c e
  · rw [show c + 0 = c from by ring]; finish
  · step fm
    rw [show c + (F + 1) = (c + 1) + F from by ring]
    exact ih (c + 1) e

/-- The interleaved drain over rules R1–R4. Strong induction on the strict monovariant
`4*a+b+5*c+5*d`; the conserved `hJ = 3*a+b+c+2*d+e` and `hK = 3*a+b+2*c+3*d+f = 2*G+1`
pin the end state `(0,0,0,0,Ef,2*G+1)`, while the preserved invariant `c+1 ≤ b+3*a+3*e`
(kills `a=b=e=0` with `c≥1`) and `c=0 ∨ f=0` (with the odd parity of `2*G+1`) rule out
the states where R5/R6 would fire or the machine would halt. Because R3 (`a→b+3`) now
outranks R4 (`b→e,f`), the `b≥1` branch dispatches on `a` first. -/
theorem phaseD : ∀ N a b c d e f Ef G,
    4 * a + b + 5 * c + 5 * d = N →
    3 * a + b + c + 2 * d + e = Ef →
    3 * a + b + 2 * c + 3 * d + f = 2 * G + 1 →
    c + 1 ≤ b + 3 * a + 3 * e →
    (c = 0 ∨ f = 0) →
    (a, b, c, d, e, f) [fm]⊢* ((0:ℕ), (0:ℕ), (0:ℕ), (0:ℕ), Ef, 2 * G + 1) := by
  intro N
  induction' N using Nat.strongRecOn with N ih
  intro a b c d e f Ef G hN hJ hK hINV hP1
  rcases Nat.eq_zero_or_pos b with hb0 | hbpos
  · subst hb0
    rcases Nat.eq_zero_or_pos e with he0 | hepos
    · subst he0
      rcases Nat.eq_zero_or_pos a with ha0 | hapos
      · exfalso; omega
      · obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
        rcases Nat.eq_zero_or_pos d with hd0 | hdpos
        · subst hd0
          step fm
          exact ih (4 * a + 3 + 5 * c + 5 * 0) (by omega) a 3 c 0 0 f Ef G
            (by omega) (by omega) (by omega) (by omega) (by omega)
        · obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
          step fm
          exact ih (4 * a + 3 + 5 * c + 5 * (d + 1)) (by omega) a 3 c (d + 1) 0 f Ef G
            (by omega) (by omega) (by omega) (by omega) (by omega)
    · obtain ⟨e, rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
      rcases Nat.eq_zero_or_pos d with hd0 | hdpos
      · subst hd0
        rcases Nat.eq_zero_or_pos a with ha0 | hapos
        · subst ha0
          rcases Nat.eq_zero_or_pos c with hc0 | hcpos
          · subst hc0
            rw [show e + 1 = Ef from by omega, show f = 2 * G + 1 from by omega]
            finish
          · exfalso; rcases hP1 with h | h
            · omega
            · omega
        · obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
          step fm
          exact ih (4 * a + 3 + 5 * c + 5 * 0) (by omega) a 3 c 0 (e + 1) f Ef G
            (by omega) (by omega) (by omega) (by omega) (by omega)
      · obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
        step fm
        exact ih (4 * (a + 1) + 0 + 5 * c + 5 * d) (by omega) (a + 1) 0 c d e f Ef G
          (by omega) (by omega) (by omega) (by omega) (by omega)
  · obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    rcases Nat.eq_zero_or_pos c with hc0 | hcpos
    · subst hc0
      rcases Nat.eq_zero_or_pos d with hd0 | hdpos
      · subst hd0
        rcases Nat.eq_zero_or_pos a with ha0 | hapos
        · subst ha0
          step fm
          exact ih (4 * 0 + b + 5 * 0 + 5 * 0) (by omega) 0 b 0 0 (e + 1) (f + 1) Ef G
            (by omega) (by omega) (by omega) (by omega) (by omega)
        · obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
          step fm
          exact ih (4 * a + (b + 4) + 5 * 0 + 5 * 0) (by omega) a (b + 4) 0 0 e f Ef G
            (by omega) (by omega) (by omega) (by omega) (by omega)
      · obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
        rcases Nat.eq_zero_or_pos e with he0 | hepos
        · subst he0
          rcases Nat.eq_zero_or_pos a with ha0 | hapos
          · subst ha0
            step fm
            exact ih (4 * 0 + b + 5 * 0 + 5 * (d + 1)) (by omega) 0 b 0 (d + 1) 1 (f + 1) Ef G
              (by omega) (by omega) (by omega) (by omega) (by omega)
          · obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
            step fm
            exact ih (4 * a + (b + 4) + 5 * 0 + 5 * (d + 1)) (by omega) a (b + 4) 0 (d + 1) 0 f Ef G
              (by omega) (by omega) (by omega) (by omega) (by omega)
        · obtain ⟨e, rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
          step fm
          exact ih (4 * (a + 1) + (b + 1) + 5 * 0 + 5 * d) (by omega) (a + 1) (b + 1) 0 d e f Ef G
            (by omega) (by omega) (by omega) (by omega) (by omega)
    · obtain ⟨c, rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
      step fm
      exact ih (4 * a + b + 5 * c + 5 * (d + 1)) (by omega) a b c (d + 1) e f Ef G
        (by omega) (by omega) (by omega) (by omega) (by omega)

/-- The canonical macro-step: `e ↦ e + f`, `f ↦ 2*f + 1`, valid while `F + 3 ≤ 3*E`. -/
theorem cycle : ∀ E F, F + 3 ≤ 3 * E → 1 ≤ F →
    ((0:ℕ), (0:ℕ), (0:ℕ), (0:ℕ), E, F) [fm]⊢⁺ ((0:ℕ), (0:ℕ), (0:ℕ), (0:ℕ), E + F, 2 * F + 1) := by
  intro E F hEF hF
  obtain ⟨Ep, rfl⟩ : ∃ Ep, E = Ep + 1 := ⟨E - 1, by omega⟩
  have hA := phaseA F 0 (Ep + 1)
  rw [show (0:ℕ) + F = F from by ring] at hA
  refine stepStar_stepPlus_stepPlus hA ?_
  refine step_stepStar_stepPlus
    (show ((0:ℕ), (0:ℕ), F, (0:ℕ), Ep + 1, (0:ℕ)) [fm]⊢ ((0:ℕ), (1:ℕ), F, (0:ℕ), Ep, (0:ℕ))
      from by rfl) ?_
  exact phaseD (5 * F + 1) 0 1 F 0 Ep 0 ((Ep + 1) + F) F
    (by ring) (by omega) (by omega) (by omega) (by omega)

theorem nonhalt : ¬halts fm c₀ := by
  refine stepStar_not_halts_not_halts (c₂ := ((0:ℕ), (0:ℕ), (0:ℕ), (0:ℕ), 3, 3)) ?_ ?_
  · execute fm 4
  · apply progress_nonhalt
      (fun q => ∃ E F, q = ((0:ℕ), (0:ℕ), (0:ℕ), (0:ℕ), E, F) ∧ F + 3 ≤ 3 * E ∧ 1 ≤ F)
    · intro q hP
      obtain ⟨E, F, hq, hEF, hF⟩ := hP
      subst hq
      exact ⟨((0:ℕ), (0:ℕ), (0:ℕ), (0:ℕ), E + F, 2 * F + 1),
        ⟨E + F, 2 * F + 1, rfl, by omega, by omega⟩, cycle E F hEF hF⟩
    · exact ⟨3, 3, rfl, by omega, by omega⟩

end Sz23_694_unofficial_481
