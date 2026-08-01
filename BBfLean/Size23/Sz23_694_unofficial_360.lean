import BBfLean.FM
import Mathlib.Tactic.Ring
import BBfLean.Size23.Sz23_694_unofficial_220

/-!
# sz23_694_unofficial #360: [5/6, 1/10, 28/5, 121/2, 9/7, 5/11]

Vector representation:
```
-1 -1  1  0  0
-1  0 -1  0  0
 2  0 -1  1  0
-1  0  0  0  2
 0  2  0 -1  0
 0  0  1  0 -1
```

This Fractran program may be a Cryptid.

It has the same high-level macro table as #220 — see that file for the canonical family,
the growth engine, and the Collatz-like positivity invariant that is the reason both are
Cryptids.  The two differ only in their starting counter, which is `1` higher here, so
their orbits never meet and they remain separate open questions.

What does transfer is an implication: `nonhalt_220_imp_nonhalt` below says that if #220
never halts then neither does this machine.  The phase and macro lemmas are retained
because that proof needs them on this side.

Author: Claude, Claude Opus 5
-/

namespace Sz23_694_unofficial_360

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a+1, b, c+1, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+2, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d, e+2⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+1, d, e⟩
  | _ => none

/-- Opening: `c₀` reaches the first canonical state `(0,0,0,1,5)`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 0, 1, 5⟩ : Q) := by
  execute fm 5

/-- Register-transfer drain (`R5` repeated): with `a = c = 0`, move register `d`
into `b` two units at a time. -/
theorem phaseA : ∀ D B E, (⟨0, B, 0, D, E⟩ : Q) [fm]⊢* ⟨0, B+2*D, 0, 0, E⟩ := by
  intro D
  induction D with
  | zero => intro B E; rw [show B+2*0 = B from by ring]; finish
  | succ D ih =>
    intro B E
    step fm
    apply stepStar_trans (ih (B+2) E)
    rw [show (B+2)+2*D = B+2*(D+1) from by ring]; finish

/-- Growth chain (`R1,R1,R3` repeated): each two units of `b` are pumped into `c`
while `d` climbs by one, keeping `a = 2`. -/
theorem phaseC : ∀ K C D E, (⟨2, 2*K, C, D, E⟩ : Q) [fm]⊢* ⟨2, 0, C+K, D+K, E⟩ := by
  intro K
  induction K with
  | zero => intro C D E; rw [show 2*0 = 0 from by ring, show C+0 = C from by ring,
      show D+0 = D from by ring]; finish
  | succ K ih =>
    intro C D E
    rw [show 2*(K+1) = 2*K+1+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (C+1) (D+1) E)
    rw [show (C+1)+K = C+(K+1) from by ring, show (D+1)+K = D+(K+1) from by ring]; finish

/-- Three-step drain (`R2,R2,R3` repeated): with `a = 2` and `b = 0`, every three
units of `c` are consumed while `d` climbs by one. -/
theorem phaseD : ∀ K C D E, (⟨2, 0, C+3*K, D, E⟩ : Q) [fm]⊢* ⟨2, 0, C, D+K, E⟩ := by
  intro K
  induction K with
  | zero => intro C D E; rw [show C+3*0 = C from by ring, show D+0 = D from by ring]; finish
  | succ K ih =>
    intro C D E
    rw [show C+3*(K+1) = C+3*K+2+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih C (D+1) E)
    rw [show (D+1)+K = D+(K+1) from by ring]; finish

/-- Macro-step for `d ≡ 0 (mod 3)`: `(0,0,0,3m+3,E+1) ⊢⁺ (0,0,0,4m+5,E+4)`. -/
theorem macro0 : ∀ m E, (⟨0, 0, 0, 3*m+3, E+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 4*m+5, E+4⟩ := by
  intro m E
  apply stepStar_stepPlus_stepPlus (phaseA (3*m+3) 0 (E+1))
  rw [show (0:ℕ)+2*(3*m+3) = 2*(3*m+3) from by ring]
  step fm; step fm
  apply stepStar_trans (phaseC (3*m+3) 0 1 E)
  rw [show 0+(3*m+3) = 0+3*(m+1) from by ring, show 1+(3*m+3) = 3*m+4 from by ring]
  apply stepStar_trans (phaseD (m+1) 0 (3*m+4) E)
  rw [show (3*m+4)+(m+1) = 4*m+5 from by ring]
  step fm; step fm
  finish

/-- Macro-step for `d ≡ 1 (mod 3)`: `(0,0,0,3m+1,E+1) ⊢⁺ (0,0,0,4m+2,E+2)`. -/
theorem macro1 : ∀ m E, (⟨0, 0, 0, 3*m+1, E+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 4*m+2, E+2⟩ := by
  intro m E
  apply stepStar_stepPlus_stepPlus (phaseA (3*m+1) 0 (E+1))
  rw [show (0:ℕ)+2*(3*m+1) = 2*(3*m+1) from by ring]
  step fm; step fm
  apply stepStar_trans (phaseC (3*m+1) 0 1 E)
  rw [show 0+(3*m+1) = 1+3*m from by ring, show 1+(3*m+1) = 3*m+2 from by ring]
  apply stepStar_trans (phaseD m 1 (3*m+2) E)
  rw [show (3*m+2)+m = 4*m+2 from by ring]
  step fm; step fm
  finish

/-- Macro-step for `d ≡ 2 (mod 3)`: `(0,0,0,3m+2,E+1) ⊢⁺ (0,0,0,4m+3,E)`. -/
theorem macro2 : ∀ m E, (⟨0, 0, 0, 3*m+2, E+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 4*m+3, E⟩ := by
  intro m E
  apply stepStar_stepPlus_stepPlus (phaseA (3*m+2) 0 (E+1))
  rw [show (0:ℕ)+2*(3*m+2) = 2*(3*m+2) from by ring]
  step fm; step fm
  apply stepStar_trans (phaseC (3*m+2) 0 1 E)
  rw [show 0+(3*m+2) = 2+3*m from by ring, show 1+(3*m+2) = 3*m+3 from by ring]
  apply stepStar_trans (phaseD m 2 (3*m+3) E)
  rw [show (3*m+3)+m = 4*m+3 from by ring]
  step fm; step fm
  finish

/-!
## Relation to #220

#220 has the same high-level macro table as this machine, over the same canonical family
with size `S` and counter `C`.  The two differ only in where their bootstraps land: this
machine's counter starts `1` above #220's at the same size.

Because the counter increment depends on the size alone, that gap of `1` is preserved by
every macro-step, so #220's counter is always `1` below this machine's.  Hence #220
running forever forces this machine to run forever — the counter here can never be the
first to reach `0`.  The converse does not follow, and the two orbits never meet, so this
is an implication and not an equivalence.
-/

/-- Machine #220. -/
abbrev fm220 := Sz23_694_unofficial_220.fm

/-- The start configuration of #220. -/
abbrev c220₀ := Sz23_694_unofficial_220.c₀

/-- A canonical state of #220 whose counter has hit `0` is dead. -/
theorem halts220_of_counter_zero : ∀ S, halts fm220 (⟨0, 0, 0, 0, S⟩ : Sz23_694_unofficial_220.Q) := by
  intro S
  have h := Sz23_694_unofficial_220.phaseA S 0 0
  rw [show (0:ℕ)+2*S = 2*S from by ring] at h
  exact stepStar_halts h (halted_halts (by rcases S with _ | S <;> rfl))

/-- **If #220 never halts then neither does this machine.** -/
theorem nonhalt_220_imp_nonhalt : ¬halts fm220 c220₀ → ¬halts fm c₀ := by
  intro h220
  have hstart : ¬halts fm220 (⟨0, 0, 0, 3+1, 0+1⟩ : Sz23_694_unofficial_220.Q) := fun hc ↦
    h220 (stepStar_halts Sz23_694_unofficial_220.bootstrap hc)
  apply stepStar_not_halts_not_halts bootstrap
  refine progress_nonhalt
    (fun q ↦ ∃ m e, q = (⟨0, 0, 0, m+1, e+1+1⟩ : Q) ∧
      ¬halts fm220 (⟨0, 0, 0, e+1, m+1⟩ : Sz23_694_unofficial_220.Q)) ?_ ⟨0, 3, rfl, hstart⟩
  rintro q ⟨m, e, rfl, hm⟩
  obtain ⟨t, h0 | h1 | h2 ⟩ : ∃ t, m = 3*t ∨ m = 3*t+1 ∨ m = 3*t+2 := ⟨m/3, by omega⟩
  · subst h0
    have hlo := Sz23_694_unofficial_220.macro1 e t
    rw [show 4*t+2 = 4*t+1+1 from by ring, show e+2 = e+1+1 from by ring] at hlo
    have hhi := macro1 t (e+1)
    rw [show 4*t+2 = 4*t+1+1 from by ring, show e+1+2 = e+1+1+1 from by ring] at hhi
    exact ⟨_, ⟨4*t+1, e+1, rfl, fun hc ↦ hm (stepPlus_halts hlo hc)⟩, hhi⟩
  · subst h1
    rcases e with _ | f
    · have hz := Sz23_694_unofficial_220.macro2 0 t
      rw [show 3*t+2 = 3*t+1+1 from by ring] at hz
      exact absurd (stepPlus_halts hz (halts220_of_counter_zero (4*t+3))) hm
    · have hlo := Sz23_694_unofficial_220.macro2 (f+1) t
      rw [show 3*t+2 = 3*t+1+1 from by ring, show 4*t+3 = 4*t+2+1 from by ring] at hlo
      have hhi := macro2 t (f+1+1)
      rw [show 3*t+2 = 3*t+1+1 from by ring, show 4*t+3 = 4*t+2+1 from by ring] at hhi
      exact ⟨_, ⟨4*t+2, f, rfl, fun hc ↦ hm (stepPlus_halts hlo hc)⟩, hhi⟩
  · subst h2
    have hlo := Sz23_694_unofficial_220.macro0 e t
    rw [show 3*t+3 = 3*t+2+1 from by ring, show 4*t+5 = 4*t+4+1 from by ring, show e+4 = e+3+1 from by ring] at hlo
    have hhi := macro0 t (e+1)
    rw [show 3*t+3 = 3*t+2+1 from by ring, show 4*t+5 = 4*t+4+1 from by ring, show e+1+4 = e+3+1+1 from by ring] at hhi
    exact ⟨_, ⟨4*t+4, e+3, rfl, fun hc ↦ hm (stepPlus_halts hlo hc)⟩, hhi⟩

end Sz23_694_unofficial_360
