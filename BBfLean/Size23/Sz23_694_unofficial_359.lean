import BBfLean.FM
import Mathlib.Tactic.Ring
import BBfLean.Size23.Sz23_694_unofficial_218

/-!
# sz23_694_unofficial #359: [5/6, 1/10, 196/5, 121/2, 3/7, 5/11]

Vector representation:
```
-1 -1  1  0  0
-1  0 -1  0  0
 2  0 -1  2  0
-1  0  0  0  2
 0  1  0 -1  0
 0  0  1  0 -1
```

This Fractran program may be a Cryptid.

It has the same high-level macro table as #218 — see that file for the canonical family,
the growth engine, and the Collatz-like positivity invariant that is the reason both are
Cryptids.  The two differ only in their starting counter, which is `1` higher here, so
their orbits never meet and they remain separate open questions.

What does transfer is an implication: `nonhalt_218_imp_nonhalt` below says that if #218
never halts then neither does this machine.  The phase and macro lemmas are retained
because that proof needs them on this side.

Author: Claude, Claude Opus 5
-/

namespace Sz23_694_unofficial_359

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a+1, b, c+1, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+2, b, c, d+2, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d, e+2⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+1, d, e⟩
  | _ => none

/-- Opening: `c₀` reaches the first canonical state `(0,0,0,2,5)` (size `D = 2`,
counter `E = 5`) via `R4, R6, R3, R4, R4`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 0, 2, 5⟩ : Q) := by
  execute fm 5

/-- Register-transfer drain (`R5` repeated): move register `d` into `b`. -/
theorem ddrain : ∀ D C e, (⟨0, C, 0, D, e⟩ : Q) [fm]⊢* ⟨0, C+D, 0, 0, e⟩ := by
  intro D; induction D with
  | zero => intro C e; rw [show C+0 = C from by ring]; finish
  | succ D ih =>
    intro C e
    step fm
    apply stepStar_trans (ih (C+1) e)
    rw [show (C+1)+D = C+(D+1) from by ring]; finish

/-- Growth super-round (`R3, R1, R1`): with `c ≥ 1` and `a = 0`, every two units
of `b` are consumed, adding `2` to `d` and `1` to `c`. -/
theorem grind : ∀ K A D e, (⟨0, 2*K, A+1, D, e⟩ : Q) [fm]⊢* ⟨0, 0, A+1+K, D+2*K, e⟩ := by
  intro K; induction K with
  | zero => intro A D e; rw [show 2*0 = 0 from by ring, show A+1+0 = A+1 from by ring,
      show D+2*0 = D from by ring]; finish
  | succ K ih =>
    intro A D e
    rw [show 2*(K+1) = 2*K+1+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (A+1) (D+2) e)
    rw [show (A+1)+1+K = A+1+(K+1) from by ring, show (D+2)+2*K = D+2*(K+1) from by ring]; finish

/-- Drain super-round (`R3, R2, R2`): with `a = b = 0`, every three units of `c`
are consumed, adding `2` to `d`. -/
theorem tdrain : ∀ q A D e, (⟨0, 0, A+3*q, D, e⟩ : Q) [fm]⊢* ⟨0, 0, A, D+2*q, e⟩ := by
  intro q; induction q with
  | zero => intro A D e; rw [show A+3*0 = A from by ring, show D+2*0 = D from by ring]; finish
  | succ q ih =>
    intro A D e
    rw [show A+3*(q+1) = (A+3*q)+3 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih A (D+2) e)
    rw [show (D+2)+2*q = D+2*(q+1) from by ring]; finish

/-- Macro-step for `D ≡ 0 (mod 6)`: `(0,0,0,6m,e+1) ⊢⁺ (0,0,0,8m+2,e+4)`. -/
theorem macro0 : ∀ m e, (⟨0, 0, 0, 6*m, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 8*m+2, e+4⟩ := by
  intro m e
  apply stepStar_stepPlus_stepPlus (ddrain (6*m) 0 (e+1))
  rw [show (0:ℕ)+6*m = 2*(3*m) from by ring]
  step fm
  apply stepStar_trans (grind (3*m) 0 0 e)
  rw [show (0:ℕ)+1+3*m = 1+3*m from by ring, show (0:ℕ)+2*(3*m) = 6*m from by ring]
  apply stepStar_trans (tdrain m 1 (6*m) e)
  rw [show (6*m)+2*m = 8*m from by ring]
  step fm; step fm; step fm; finish

/-- Macro-step for `D ≡ 2 (mod 6)`: `(0,0,0,6m+2,e+1) ⊢⁺ (0,0,0,8m+4,e+2)`. -/
theorem macro1 : ∀ m e, (⟨0, 0, 0, 6*m+2, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 8*m+4, e+2⟩ := by
  intro m e
  apply stepStar_stepPlus_stepPlus (ddrain (6*m+2) 0 (e+1))
  rw [show (0:ℕ)+(6*m+2) = 2*(3*m+1) from by ring]
  step fm
  apply stepStar_trans (grind (3*m+1) 0 0 e)
  rw [show (0:ℕ)+1+(3*m+1) = 2+3*m from by ring, show (0:ℕ)+2*(3*m+1) = 6*m+2 from by ring]
  apply stepStar_trans (tdrain m 2 (6*m+2) e)
  rw [show (6*m+2)+2*m = 8*m+2 from by ring]
  step fm; step fm; step fm; finish

/-- Macro-step for `D ≡ 4 (mod 6)`: `(0,0,0,6m+4,e+1) ⊢⁺ (0,0,0,8m+6,e)`. -/
theorem macro2 : ∀ m e, (⟨0, 0, 0, 6*m+4, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 8*m+6, e⟩ := by
  intro m e
  apply stepStar_stepPlus_stepPlus (ddrain (6*m+4) 0 (e+1))
  rw [show (0:ℕ)+(6*m+4) = 2*(3*m+2) from by ring]
  step fm
  apply stepStar_trans (grind (3*m+2) 0 0 e)
  rw [show (0:ℕ)+1+(3*m+2) = 0+3*(m+1) from by ring, show (0:ℕ)+2*(3*m+2) = 6*m+4 from by ring]
  apply stepStar_trans (tdrain (m+1) 0 (6*m+4) e)
  rw [show (6*m+4)+2*(m+1) = 8*m+6 from by ring]; finish

/-!
## Relation to #218

#218 has the same high-level macro table as this machine, over the same canonical family
with size `S` and counter `C`.  The two differ only in where their bootstraps land: this
machine's counter starts `1` above #218's at the same size.

Because the counter increment depends on the size alone, that gap of `1` is preserved by
every macro-step, so #218's counter is always `1` below this machine's.  Hence #218
running forever forces this machine to run forever — the counter here can never be the
first to reach `0`.  The converse does not follow, and the two orbits never meet, so this
is an implication and not an equivalence.
-/

/-- Machine #218. -/
abbrev fm218 := Sz23_694_unofficial_218.fm

/-- The start configuration of #218. -/
abbrev c218₀ := Sz23_694_unofficial_218.c₀

/-- A canonical state of #218 whose counter has hit `0` is dead. -/
theorem halts218_of_counter_zero : ∀ S, halts fm218 (⟨0, 0, 0, S, 0⟩ : Sz23_694_unofficial_218.Q) := by
  intro S
  have h := Sz23_694_unofficial_218.ddrain S 0 0
  rw [show (0:ℕ)+S = S from by ring] at h
  exact stepStar_halts h (halted_halts (by rcases S with _ | S <;> rfl))

/-- **If #218 never halts then neither does this machine.** -/
theorem nonhalt_218_imp_nonhalt : ¬halts fm218 c218₀ → ¬halts fm c₀ := by
  intro h218
  have hstart : ¬halts fm218 (⟨0, 0, 0, 2*(0)+2, 3+1⟩ : Sz23_694_unofficial_218.Q) := fun hc ↦
    h218 (stepStar_halts Sz23_694_unofficial_218.bootstrap hc)
  apply stepStar_not_halts_not_halts bootstrap
  refine progress_nonhalt
    (fun q ↦ ∃ m e, q = (⟨0, 0, 0, 2*(m)+2, e+1+1⟩ : Q) ∧
      ¬halts fm218 (⟨0, 0, 0, 2*(m)+2, e+1⟩ : Sz23_694_unofficial_218.Q)) ?_ ⟨0, 3, rfl, hstart⟩
  rintro q ⟨m, e, rfl, hm⟩
  obtain ⟨t, h0 | h1 | h2 ⟩ : ∃ t, m = 3*t ∨ m = 3*t+1 ∨ m = 3*t+2 := ⟨m/3, by omega⟩
  · subst h0
    have hlo := Sz23_694_unofficial_218.macro1 t e
    rw [show 6*t+2 = 2*(3*t)+2 from by ring, show 8*t+4 = 2*(4*t+1)+2 from by ring, show e+2 = e+1+1 from by ring] at hlo
    have hhi := macro1 t (e+1)
    rw [show 6*t+2 = 2*(3*t)+2 from by ring, show 8*t+4 = 2*(4*t+1)+2 from by ring, show e+1+2 = e+1+1+1 from by ring] at hhi
    exact ⟨_, ⟨4*t+1, e+1, rfl, fun hc ↦ hm (stepPlus_halts hlo hc)⟩, hhi⟩
  · subst h1
    rcases e with _ | f
    · have hz := Sz23_694_unofficial_218.macro2 t 0
      rw [show 6*t+4 = 2*(3*t+1)+2 from by ring] at hz
      exact absurd (stepPlus_halts hz (halts218_of_counter_zero (8*t+6))) hm
    · have hlo := Sz23_694_unofficial_218.macro2 t (f+1)
      rw [show 6*t+4 = 2*(3*t+1)+2 from by ring, show 8*t+6 = 2*(4*t+2)+2 from by ring] at hlo
      have hhi := macro2 t (f+1+1)
      rw [show 6*t+4 = 2*(3*t+1)+2 from by ring, show 8*t+6 = 2*(4*t+2)+2 from by ring] at hhi
      exact ⟨_, ⟨4*t+2, f, rfl, fun hc ↦ hm (stepPlus_halts hlo hc)⟩, hhi⟩
  · subst h2
    have hlo := Sz23_694_unofficial_218.macro0 (t+1) e
    rw [show 6*(t+1) = 2*(3*t+2)+2 from by ring, show 8*(t+1)+2 = 2*(4*t+4)+2 from by ring, show e+4 = e+3+1 from by ring] at hlo
    have hhi := macro0 (t+1) (e+1)
    rw [show 6*(t+1) = 2*(3*t+2)+2 from by ring, show 8*(t+1)+2 = 2*(4*t+4)+2 from by ring, show e+1+4 = e+3+1+1 from by ring] at hhi
    exact ⟨_, ⟨4*t+4, e+3, rfl, fun hc ↦ hm (stepPlus_halts hlo hc)⟩, hhi⟩

end Sz23_694_unofficial_359
