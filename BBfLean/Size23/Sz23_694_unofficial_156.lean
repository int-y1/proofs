import BBfLean.FM
import Mathlib.Tactic.Ring
import BBfLean.Size23.Sz23_694_unofficial_77

/-!
# sz23_694_unofficial #156: [14/15, 1/18, 11/3, 63/2, 5/7, 3/11]

Vector representation:
```
 1 -1 -1  1  0
-1 -2  0  0  0
 0 -1  0  0  1
-1  2  0  1  0
 0  0  1 -1  0
 0  1  0  0 -1
```

This Fractran program may be a Cryptid.

It has the same high-level macro table as #77 — see that file for the canonical family,
the growth engine, and the Collatz-like positivity invariant that is the reason both are
Cryptids.  The two differ only in their starting counter, which is `1` higher here, so
their orbits never meet and they remain separate open questions.

What does transfer is an implication: `nonhalt_77_imp_nonhalt` below says that if #77
never halts then neither does this machine.  The phase and macro lemmas are retained
because that proof needs them on this side.

Author: Claude Opus 4.8, Claude Opus 5
-/

namespace Sz23_694_unofficial_156

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+1, b, c, d+1, e⟩
  | ⟨a+1, b+2, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+2, c, d+1, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b+1, c, d, e⟩
  | _ => none

/-- Register-transfer drain (`R5` repeated): with `a = b = 0`, every unit of `d` is
moved into `c`. -/
theorem drain5 : ∀ D c e, (⟨0, 0, c, D, e⟩ : Q) [fm]⊢* ⟨0, 0, c+D, 0, e⟩ := by
  intro D; induction D with
  | zero => intro c e; rw [show c+0 = c from by ring]; finish
  | succ D ih =>
    intro c e
    step fm
    apply stepStar_trans (ih (c+1) e)
    rw [show (c+1)+D = c+(D+1) from by ring]; finish

/-- Growth super-round (`R4,R1,R1` repeated): with `b = 0` and `a ≥ 1`, every two
units of `c` add one to `a` and three to `d`. -/
theorem phaseA : ∀ k c a d e, (⟨a+1, 0, c+2*k, d, e⟩ : Q) [fm]⊢* ⟨a+1+k, 0, c, d+3*k, e⟩ := by
  intro k; induction k with
  | zero => intro c a d e; simp only [Nat.mul_zero, Nat.add_zero]; finish
  | succ k ih =>
    intro c a d e
    rw [show c+2*(k+1) = (c+2*k)+1+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih c (a+1) (d+3) e)
    rw [show a+1+1+k = a+1+(k+1) from by ring, show d+3+3*k = d+3*(k+1) from by ring]
    finish

/-- Carry drain super-round (`R4,R2` repeated): with `b = c = 0`, every two units of
`a` add one to `d`. -/
theorem phaseB : ∀ k A d e, (⟨A+2*k, 0, 0, d, e⟩ : Q) [fm]⊢* ⟨A, 0, 0, d+k, e⟩ := by
  intro k; induction k with
  | zero => intro A d e; simp only [Nat.mul_zero, Nat.add_zero]; finish
  | succ k ih =>
    intro A d e
    rw [show A+2*(k+1) = (A+2*k)+1+1 from by ring]
    step fm; step fm
    apply stepStar_trans (ih A (d+1) e)
    rw [show (d+1)+k = d+(k+1) from by ring]; finish

/-- Macro-step for `D ≡ 1 (mod 4)` (`D = 4j+1`): `(0,0,0,4j+1,f+1) ⊢⁺ (0,0,0,7j+2,f+2)`. -/
theorem macro1 : ∀ j f, (⟨0, 0, 0, 4*j+1, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 7*j+2, f+2⟩ := by
  intro j f
  apply stepStar_stepPlus_stepPlus (drain5 (4*j+1) 0 (f+1))
  simp only [Nat.zero_add]
  step fm; step fm
  rw [show (4*j:ℕ) = 0+2*(2*j) from by ring]
  apply stepStar_trans (phaseA (2*j) 0 0 1 f)
  simp only [Nat.zero_add]
  apply stepStar_trans (phaseB j 1 (1+3*(2*j)) f)
  step fm; step fm; step fm
  rw [show (1+3*(2*j))+j+1 = 7*j+2 from by ring]; finish

/-- Macro-step for `D ≡ 2 (mod 4)` (`D = 4j+2`): `(0,0,0,4j+2,f+1) ⊢⁺ (0,0,0,7j+4,f+3)`. -/
theorem macro2 : ∀ j f, (⟨0, 0, 0, 4*j+2, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 7*j+4, f+3⟩ := by
  intro j f
  apply stepStar_stepPlus_stepPlus (drain5 (4*j+2) 0 (f+1))
  simp only [Nat.zero_add]
  step fm; step fm
  rw [show (4*j+1:ℕ) = 1+2*(2*j) from by ring]
  apply stepStar_trans (phaseA (2*j) 1 0 1 f)
  rw [show (0+1+2*j:ℕ) = 2*j+1 from by ring]
  step fm; step fm; step fm
  rw [show (2*j+1:ℕ) = 1+2*j from by ring]
  apply stepStar_trans (phaseB j 1 ((1+3*(2*j))+2) (f+1))
  step fm; step fm; step fm
  rw [show ((1+3*(2*j))+2)+j+1 = 7*j+4 from by ring]; finish

/-- Macro-step for `D ≡ 3 (mod 4)` (`D = 4j+3`): `(0,0,0,4j+3,f+1) ⊢⁺ (0,0,0,7j+5,f)`. -/
theorem macro3 : ∀ j f, (⟨0, 0, 0, 4*j+3, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 7*j+5, f⟩ := by
  intro j f
  apply stepStar_stepPlus_stepPlus (drain5 (4*j+3) 0 (f+1))
  simp only [Nat.zero_add]
  step fm; step fm
  rw [show (4*j+2:ℕ) = 0+2*(2*j+1) from by ring]
  apply stepStar_trans (phaseA (2*j+1) 0 0 1 f)
  rw [show (0+1+(2*j+1):ℕ) = 0+2*(j+1) from by ring]
  apply stepStar_trans (phaseB (j+1) 0 (1+3*(2*j+1)) f)
  rw [show (1+3*(2*j+1))+(j+1) = 7*j+5 from by ring]; finish

/-- Macro-step for `D ≡ 0 (mod 4)` (`D = 4j+4`): `(0,0,0,4j+4,f+1) ⊢⁺ (0,0,0,7j+7,f+1)`. -/
theorem macro0 : ∀ j f, (⟨0, 0, 0, 4*j+4, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 7*j+7, f+1⟩ := by
  intro j f
  apply stepStar_stepPlus_stepPlus (drain5 (4*j+4) 0 (f+1))
  simp only [Nat.zero_add]
  step fm; step fm
  rw [show (4*j+3:ℕ) = 1+2*(2*j+1) from by ring]
  apply stepStar_trans (phaseA (2*j+1) 1 0 1 f)
  rw [show (0+1+(2*j+1):ℕ) = 2*j+2 from by ring]
  step fm; step fm; step fm
  rw [show (2*j+2:ℕ) = 0+2*(j+1) from by ring]
  apply stepStar_trans (phaseB (j+1) 0 ((1+3*(2*j+1))+2) (f+1))
  rw [show ((1+3*(2*j+1))+2)+(j+1) = 7*j+7 from by ring]; finish

/-- Opening: `c₀` reaches the first canonical state `(0,0,0,1,2)`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 0, 1, 2⟩ : Q) := by
  execute fm 3

/-!
## Relation to #77

#77 has the same high-level macro table as this machine, over the same canonical family
with size `S` and counter `C`.  The two differ only in where their bootstraps land: this
machine's counter starts `1` above #77's at the same size.

Because the counter increment depends on the size alone, that gap of `1` is preserved by
every macro-step, so #77's counter is always `1` below this machine's.  Hence #77
running forever forces this machine to run forever — the counter here can never be the
first to reach `0`.  The converse does not follow, and the two orbits never meet, so this
is an implication and not an equivalence.
-/

/-- Machine #77. -/
abbrev fm77 := Sz23_694_unofficial_77.fm

/-- The start configuration of #77. -/
abbrev c77₀ := Sz23_694_unofficial_77.c₀

/-- A canonical state of #77 whose counter has hit `0` is dead. -/
theorem halts77_of_counter_zero : ∀ S, halts fm77 (⟨0, 0, S, 0, 0⟩ : Sz23_694_unofficial_77.Q) := by
  intro S
  exact halted_halts (by rcases S with _ | S <;> rfl)

/-- **If #77 never halts then neither does this machine.** -/
theorem nonhalt_77_imp_nonhalt : ¬halts fm77 c77₀ → ¬halts fm c₀ := by
  intro h77
  have hstart : ¬halts fm77 (⟨0, 0, 0+1, 0, 0+1⟩ : Sz23_694_unofficial_77.Q) := fun hc ↦
    h77 (stepStar_halts Sz23_694_unofficial_77.bootstrap hc)
  apply stepStar_not_halts_not_halts bootstrap
  refine progress_nonhalt
    (fun q ↦ ∃ m e, q = (⟨0, 0, 0, m+1, e+1+1⟩ : Q) ∧
      ¬halts fm77 (⟨0, 0, m+1, 0, e+1⟩ : Sz23_694_unofficial_77.Q)) ?_ ⟨0, 0, rfl, hstart⟩
  rintro q ⟨m, e, rfl, hm⟩
  obtain ⟨t, h0 | h1 | h2 | h3 ⟩ : ∃ t, m = 4*t ∨ m = 4*t+1 ∨ m = 4*t+2 ∨ m = 4*t+3 := ⟨m/4, by omega⟩
  · subst h0
    have hlo := Sz23_694_unofficial_77.macro1 t e
    rw [show 7*t+2 = 7*t+1+1 from by ring, show e+2 = e+1+1 from by ring] at hlo
    have hhi := macro1 t (e+1)
    rw [show 7*t+2 = 7*t+1+1 from by ring, show e+1+2 = e+1+1+1 from by ring] at hhi
    exact ⟨_, ⟨7*t+1, e+1, rfl, fun hc ↦ hm (stepPlus_halts hlo hc)⟩, hhi⟩
  · subst h1
    have hlo := Sz23_694_unofficial_77.macro2 t e
    rw [show 4*t+2 = 4*t+1+1 from by ring, show 7*t+4 = 7*t+3+1 from by ring, show e+3 = e+2+1 from by ring] at hlo
    have hhi := macro2 t (e+1)
    rw [show 4*t+2 = 4*t+1+1 from by ring, show 7*t+4 = 7*t+3+1 from by ring, show e+1+3 = e+2+1+1 from by ring] at hhi
    exact ⟨_, ⟨7*t+3, e+2, rfl, fun hc ↦ hm (stepPlus_halts hlo hc)⟩, hhi⟩
  · subst h2
    rcases e with _ | f
    · have hz := Sz23_694_unofficial_77.macro3 t 0
      rw [show 4*t+3 = 4*t+2+1 from by ring] at hz
      exact absurd (stepPlus_halts hz (halts77_of_counter_zero (7*t+5))) hm
    · have hlo := Sz23_694_unofficial_77.macro3 t (f+1)
      rw [show 4*t+3 = 4*t+2+1 from by ring, show 7*t+5 = 7*t+4+1 from by ring] at hlo
      have hhi := macro3 t (f+1+1)
      rw [show 4*t+3 = 4*t+2+1 from by ring, show 7*t+5 = 7*t+4+1 from by ring] at hhi
      exact ⟨_, ⟨7*t+4, f, rfl, fun hc ↦ hm (stepPlus_halts hlo hc)⟩, hhi⟩
  · subst h3
    have hlo := Sz23_694_unofficial_77.macro0 t e
    rw [show 4*t+4 = 4*t+3+1 from by ring, show 7*t+7 = 7*t+6+1 from by ring] at hlo
    have hhi := macro0 t (e+1)
    rw [show 4*t+4 = 4*t+3+1 from by ring, show 7*t+7 = 7*t+6+1 from by ring] at hhi
    exact ⟨_, ⟨7*t+6, e, rfl, fun hc ↦ hm (stepPlus_halts hlo hc)⟩, hhi⟩

end Sz23_694_unofficial_156
