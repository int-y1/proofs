import BBfLean.FM
import Mathlib.Tactic.Ring
import BBfLean.Size23.Sz23_694_unofficial_304

/-!
# sz23_694_unofficial #592: [9/10, 1/18, 14/3, 121/2, 5/7, 3/11]

Vector representation:
```
-1  2 -1  0  0
-1 -2  0  0  0
 1 -1  0  1  0
-1  0  0  0  2
 0  0  1 -1  0
 0  1  0  0 -1
```

This Fractran program may be a Cryptid.

It has the same high-level macro table as #304 — see that file for the canonical family,
the growth engine, and the Collatz-like positivity invariant that is the reason both are
Cryptids.  The two differ only in their starting counter, which is `1` higher here, so
their orbits never meet and they remain separate open questions.

What does transfer is an implication: `nonhalt_304_imp_nonhalt` below says that if #304
never halts then neither does this machine.  The phase and macro lemmas are retained
because that proof needs them on this side.

Author: Claude, Claude Opus 5
-/

namespace Sz23_694_unofficial_592

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b, c+1, d, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a+1, b+2, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+1, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d, e+2⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b+1, c, d, e⟩
  | _ => none

/-- Opening: `c₀` reaches the first canonical state `(0,0,0,1,3)` (index `d = 1`,
counter `e = 3`) via `R4, R6, R3, R4`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 0, 1, 3⟩ : Q) := by
  execute fm 4

/-- Register-transfer (`R5` repeated): move register `d` into `c`. -/
theorem transferR5 : ∀ D C e, (⟨0, 0, C, D, e⟩ : Q) [fm]⊢* ⟨0, 0, C+D, 0, e⟩ := by
  intro D; induction D with
  | zero => intro C e; rw [show C+0 = C from by ring]; finish
  | succ D ih =>
    intro C e
    step fm
    apply stepStar_trans (ih (C+1) e)
    rw [show (C+1)+D = C+(D+1) from by ring]; finish

/-- Growth chain (`R3` then `R1` repeated): with `b = D+1`, each unit of register
`c` is moved into `b` (net `+1`) and `d` while `b` keeps its running value. -/
theorem growth : ∀ N D e, (⟨0, D+1, N, D, e⟩ : Q) [fm]⊢* ⟨0, D+N+1, 0, D+N, e⟩ := by
  intro N; induction N with
  | zero => intro D e; rw [show D+0 = D from by ring]; finish
  | succ N ih =>
    intro D e
    step fm; step fm
    apply stepStar_trans (ih (D+1) e)
    rw [show D+1+N = D+(N+1) from by ring]; finish

/-- Drain super-round (`R3` then `R2`): with `c = 0`, every three units of `b` are
consumed while `d` gains one, leaving the remainder `A` in `b`. -/
theorem drain : ∀ q A D e, (⟨0, A + 3*q, 0, D, e⟩ : Q) [fm]⊢* ⟨0, A, 0, D+q, e⟩ := by
  intro q; induction q with
  | zero => intro A D e; rw [show A+3*0 = A from by ring, show D+0 = D from by ring]; finish
  | succ q ih =>
    intro A D e
    rw [show A+3*(q+1) = (A+3*q+2)+1 from by ring]
    step fm; step fm
    apply stepStar_trans (ih A (D+1) e)
    rw [show (D+1)+q = D+(q+1) from by ring]; finish

/-- Macro-step for `d ≡ 0 (mod 3)`: `(0,0,0,3m+3,e+1) ⊢⁺ (0,0,0,4m+5,e+2)`. -/
theorem macro0 : ∀ m e, (⟨0, 0, 0, 3*m+3, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 4*m+5, e+2⟩ := by
  intro m e
  apply stepStar_stepPlus_stepPlus (transferR5 (3*m+3) 0 (e+1))
  rw [show (0:ℕ)+(3*m+3) = 3*m+3 from by ring]
  step fm
  apply stepStar_trans (growth (3*m+3) 0 e)
  rw [show (0:ℕ)+(3*m+3)+1 = 1+3*(m+1) from by ring,
      show (0:ℕ)+(3*m+3) = 3*m+3 from by ring]
  apply stepStar_trans (drain (m+1) 1 (3*m+3) e)
  step fm; step fm
  rw [show (3*m+3)+(m+1)+1 = 4*m+5 from by ring]; finish

/-- Macro-step for `d ≡ 1 (mod 3)`: `(0,0,0,3m+1,e+1) ⊢⁺ (0,0,0,4m+3,e+4)`. -/
theorem macro1 : ∀ m e, (⟨0, 0, 0, 3*m+1, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 4*m+3, e+4⟩ := by
  intro m e
  apply stepStar_stepPlus_stepPlus (transferR5 (3*m+1) 0 (e+1))
  rw [show (0:ℕ)+(3*m+1) = 3*m+1 from by ring]
  step fm
  apply stepStar_trans (growth (3*m+1) 0 e)
  rw [show (0:ℕ)+(3*m+1)+1 = 2+3*m from by ring,
      show (0:ℕ)+(3*m+1) = 3*m+1 from by ring]
  apply stepStar_trans (drain m 2 (3*m+1) e)
  step fm; step fm; step fm; step fm
  rw [show (3*m+1)+m+1+1 = 4*m+3 from by ring]; finish

/-- Macro-step for `d ≡ 2 (mod 3)`: `(0,0,0,3m+2,e+1) ⊢⁺ (0,0,0,4m+3,e)`. -/
theorem macro2 : ∀ m e, (⟨0, 0, 0, 3*m+2, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 4*m+3, e⟩ := by
  intro m e
  apply stepStar_stepPlus_stepPlus (transferR5 (3*m+2) 0 (e+1))
  rw [show (0:ℕ)+(3*m+2) = 3*m+2 from by ring]
  step fm
  apply stepStar_trans (growth (3*m+2) 0 e)
  rw [show (0:ℕ)+(3*m+2)+1 = 0+3*(m+1) from by ring,
      show (0:ℕ)+(3*m+2) = 3*m+2 from by ring]
  apply stepStar_trans (drain (m+1) 0 (3*m+2) e)
  rw [show (3*m+2)+(m+1) = 4*m+3 from by ring]; finish

/-!
## Relation to #304

#304 has the same high-level macro table as this machine, over the same canonical family
with size `S` and counter `C`.  The two differ only in where their bootstraps land: this
machine's counter starts `1` above #304's at the same size.

Because the counter increment depends on the size alone, that gap of `1` is preserved by
every macro-step, so #304's counter is always `1` below this machine's.  Hence #304
running forever forces this machine to run forever — the counter here can never be the
first to reach `0`.  The converse does not follow, and the two orbits never meet, so this
is an implication and not an equivalence.
-/

/-- Machine #304. -/
abbrev fm304 := Sz23_694_unofficial_304.fm

/-- The start configuration of #304. -/
abbrev c304₀ := Sz23_694_unofficial_304.c₀

/-- A canonical state of #304 whose counter has hit `0` is dead. -/
theorem halts304_of_counter_zero : ∀ S, halts fm304 (⟨0, 0, 0, S, 0⟩ : Sz23_694_unofficial_304.Q) := by
  intro S
  have h := Sz23_694_unofficial_304.transferR5 S 0 0
  rw [show (0:ℕ)+S = S from by ring] at h
  exact stepStar_halts h (halted_halts (by rcases S with _ | S <;> rfl))

/-- **If #304 never halts then neither does this machine.** -/
theorem nonhalt_304_imp_nonhalt : ¬halts fm304 c304₀ → ¬halts fm c₀ := by
  intro h304
  have hstart : ¬halts fm304 (⟨0, 0, 0, 0+1, 1+1⟩ : Sz23_694_unofficial_304.Q) := fun hc ↦
    h304 (stepStar_halts Sz23_694_unofficial_304.bootstrap hc)
  apply stepStar_not_halts_not_halts bootstrap
  refine progress_nonhalt
    (fun q ↦ ∃ m e, q = (⟨0, 0, 0, m+1, e+1+1⟩ : Q) ∧
      ¬halts fm304 (⟨0, 0, 0, m+1, e+1⟩ : Sz23_694_unofficial_304.Q)) ?_ ⟨0, 1, rfl, hstart⟩
  rintro q ⟨m, e, rfl, hm⟩
  obtain ⟨t, h0 | h1 | h2 ⟩ : ∃ t, m = 3*t ∨ m = 3*t+1 ∨ m = 3*t+2 := ⟨m/3, by omega⟩
  · subst h0
    have hlo := Sz23_694_unofficial_304.macro1 t e
    rw [show 4*t+3 = 4*t+2+1 from by ring, show e+4 = e+3+1 from by ring] at hlo
    have hhi := macro1 t (e+1)
    rw [show 4*t+3 = 4*t+2+1 from by ring, show e+1+4 = e+3+1+1 from by ring] at hhi
    exact ⟨_, ⟨4*t+2, e+3, rfl, fun hc ↦ hm (stepPlus_halts hlo hc)⟩, hhi⟩
  · subst h1
    rcases e with _ | f
    · have hz := Sz23_694_unofficial_304.macro2 t 0
      rw [show 3*t+2 = 3*t+1+1 from by ring] at hz
      exact absurd (stepPlus_halts hz (halts304_of_counter_zero (4*t+3))) hm
    · have hlo := Sz23_694_unofficial_304.macro2 t (f+1)
      rw [show 3*t+2 = 3*t+1+1 from by ring, show 4*t+3 = 4*t+2+1 from by ring] at hlo
      have hhi := macro2 t (f+1+1)
      rw [show 3*t+2 = 3*t+1+1 from by ring, show 4*t+3 = 4*t+2+1 from by ring] at hhi
      exact ⟨_, ⟨4*t+2, f, rfl, fun hc ↦ hm (stepPlus_halts hlo hc)⟩, hhi⟩
  · subst h2
    have hlo := Sz23_694_unofficial_304.macro0 t e
    rw [show 3*t+3 = 3*t+2+1 from by ring, show 4*t+5 = 4*t+4+1 from by ring, show e+2 = e+1+1 from by ring] at hlo
    have hhi := macro0 t (e+1)
    rw [show 3*t+3 = 3*t+2+1 from by ring, show 4*t+5 = 4*t+4+1 from by ring, show e+1+2 = e+1+1+1 from by ring] at hhi
    exact ⟨_, ⟨4*t+4, e+1, rfl, fun hc ↦ hm (stepPlus_halts hlo hc)⟩, hhi⟩

end Sz23_694_unofficial_592
