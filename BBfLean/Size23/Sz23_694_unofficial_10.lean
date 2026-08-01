import BBfLean.FM
import Mathlib.Tactic.Ring
import BBfLean.Size23.Sz23_694_unofficial_47

/-!
# sz23_694_unofficial #10: [1/12, 9/10, 14/3, 121/2, 5/7, 3/11]

Vector representation:
```
-2 -1  0  0  0
-1  2 -1  0  0
 1 -1  0  1  0
-1  0  0  0  2
 0  0  1 -1  0
 0  1  0  0 -1
```

This Fractran program may be a Cryptid.

It has the same high-level macro table as #47 — see that file for the canonical family,
the growth engine, and the Collatz-like positivity invariant that is the reason both are
Cryptids.  The two differ only in their starting counter, which is `1` higher here, so
their orbits never meet and they remain separate open questions.

What does transfer is an implication: `nonhalt_47_imp_nonhalt` below says that if #47
never halts then neither does this machine.  The phase and macro lemmas are retained
because that proof needs them on this side.

Author: Claude Opus 4.8, Claude Opus 5
-/

namespace Sz23_694_unofficial_10

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+2, b+1, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a+1, b, c+1, d, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+1, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d, e+2⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b+1, c, d, e⟩
  | _ => none

/-- Opening: `c₀` reaches the first canonical state `(0,0,0,0,2)` (index `c = 0`,
counter `e = 2`) via a single `R4`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 0, 0, 2⟩ : Q) := by
  execute fm 1

/-- Growth chain (`R2` then `R3` repeated): with `a = 1`, each unit of register
`c` is moved into `b` and `d` while `a` returns to `1`. -/
theorem chainB : ∀ N B D e, (⟨1, B, N, D, e⟩ : Q) [fm]⊢* ⟨1, B+N, 0, D+N, e⟩ := by
  intro N; induction N with
  | zero => intro B D e; rw [show B+0 = B from by ring, show D+0 = D from by ring]; finish
  | succ N ih =>
    intro B D e
    step fm; step fm
    apply stepStar_trans (ih (B+1) (D+1) e)
    rw [show B+1+N = B+(N+1) from by ring, show D+1+N = D+(N+1) from by ring]; finish

/-- Drain super-round (`R3`, `R1`, `R3`): with the `c` register empty, every three
units of `b` are consumed, adding `2` to `d`, while `a` returns to `1`. -/
theorem bdrain : ∀ q b D e, (⟨1, b+3*q, 0, D, e⟩ : Q) [fm]⊢* ⟨1, b, 0, D+2*q, e⟩ := by
  intro q; induction q with
  | zero => intro b D e; rw [show b+3*0 = b from by ring, show D+2*0 = D from by ring]; finish
  | succ q ih =>
    intro b D e
    rw [show b+3*(q+1) = (b+3*q)+3 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih b (D+2) e)
    rw [show (D+2)+2*q = D+2*(q+1) from by ring]; finish

/-- Register-transfer drain (`R5` repeated): move register `d` into `c`. -/
theorem ddrain : ∀ D C e, (⟨0, 0, C, D, e⟩ : Q) [fm]⊢* ⟨0, 0, C+D, 0, e⟩ := by
  intro D; induction D with
  | zero => intro C e; rw [show C+0 = C from by ring]; finish
  | succ D ih =>
    intro C e
    step fm
    apply stepStar_trans (ih (C+1) e)
    rw [show (C+1)+D = C+(D+1) from by ring]; finish

/-- Macro-step for `c ≡ 0 (mod 3)`: `(0,0,3q,0,e+1) ⊢⁺ (0,0,5q+1,0,e+2)`. -/
theorem macro0 : ∀ q e, (⟨0, 0, 3*q, 0, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 5*q+1, 0, e+2⟩ := by
  intro q e
  step fm; step fm
  apply stepStar_trans (chainB (3*q) 0 1 e)
  apply stepStar_trans (bdrain q 0 (1+3*q) e)
  step fm
  apply stepStar_trans (ddrain ((1+3*q)+2*q) 0 (e+2))
  rw [show (0:ℕ)+((1+3*q)+2*q) = 5*q+1 from by ring]; finish

/-- Macro-step for `c ≡ 1 (mod 3)`: `(0,0,3q+1,0,e+1) ⊢⁺ (0,0,5q+3,0,e+4)`. -/
theorem macro1 : ∀ q e, (⟨0, 0, 3*q+1, 0, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 5*q+3, 0, e+4⟩ := by
  intro q e
  step fm; step fm
  apply stepStar_trans (chainB (3*q+1) 0 1 e)
  rw [show (0:ℕ)+(3*q+1) = 1+3*q from by ring]
  apply stepStar_trans (bdrain q 1 (1+(3*q+1)) e)
  step fm; step fm; step fm
  apply stepStar_trans (ddrain ((1+(3*q+1))+2*q+1) 0 (e+4))
  rw [show (0:ℕ)+((1+(3*q+1))+2*q+1) = 5*q+3 from by ring]; finish

/-- Macro-step for `c ≡ 2 (mod 3)`: `(0,0,3q+2,0,e+1) ⊢⁺ (0,0,5q+4,0,e)`. -/
theorem macro2 : ∀ q e, (⟨0, 0, 3*q+2, 0, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 5*q+4, 0, e⟩ := by
  intro q e
  step fm; step fm
  apply stepStar_trans (chainB (3*q+2) 0 1 e)
  rw [show (0:ℕ)+(3*q+2) = 2+3*q from by ring]
  apply stepStar_trans (bdrain q 2 (1+(3*q+2)) e)
  step fm; step fm
  apply stepStar_trans (ddrain ((1+(3*q+2))+2*q+1) 0 e)
  rw [show (0:ℕ)+((1+(3*q+2))+2*q+1) = 5*q+4 from by ring]; finish

/-!
## Relation to #47

#47 has the same high-level macro table as this machine, over the same canonical family
with size `S` and counter `C`.  The two differ only in where their bootstraps land: this
machine's counter starts `1` above #47's at the same size.

Because the counter increment depends on the size alone, that gap of `1` is preserved by
every macro-step, so #47's counter is always `1` below this machine's.  Hence #47
running forever forces this machine to run forever — the counter here can never be the
first to reach `0`.  The converse does not follow, and the two orbits never meet, so this
is an implication and not an equivalence.
-/

/-- Machine #47. -/
abbrev fm47 := Sz23_694_unofficial_47.fm

/-- The start configuration of #47. -/
abbrev c47₀ := Sz23_694_unofficial_47.c₀

/-- A canonical state of #47 whose counter has hit `0` is dead. -/
theorem halts47_of_counter_zero : ∀ S, halts fm47 (⟨0, 0, 0, S, 0⟩ : Sz23_694_unofficial_47.Q) := by
  intro S
  have h := Sz23_694_unofficial_47.drain5 S 0 0
  rw [show (0:ℕ)+S = S from by ring] at h
  exact stepStar_halts h (halted_halts (by rcases S with _ | S <;> rfl))

/-- **If #47 never halts then neither does this machine.** -/
theorem nonhalt_47_imp_nonhalt : ¬halts fm47 c47₀ → ¬halts fm c₀ := by
  intro h47
  have hstart : ¬halts fm47 (⟨0, 0, 0, 1, 1+1⟩ : Sz23_694_unofficial_47.Q) := fun hc ↦
    h47 (stepStar_halts Sz23_694_unofficial_47.bootstrap hc)
  apply stepStar_not_halts_not_halts (stepStar_trans bootstrap (stepPlus_stepStar (by
    have h := macro0 0 1
    rw [show 3*0 = 0 from by ring, show 1+1 = 2 from by ring,
        show 5*0+1 = 1 from by ring, show 1+2 = 1+1+1 from by ring] at h
    exact h)))
  refine progress_nonhalt
    (fun q ↦ ∃ m e, q = (⟨0, 0, m, 0, e+1+1⟩ : Q) ∧
      ¬halts fm47 (⟨0, 0, 0, m, e+1⟩ : Sz23_694_unofficial_47.Q)) ?_ ⟨1, 1, rfl, hstart⟩
  rintro q ⟨m, e, rfl, hm⟩
  obtain ⟨t, h0 | h1 | h2 ⟩ : ∃ t, m = 3*t ∨ m = 3*t+1 ∨ m = 3*t+2 := ⟨m/3, by omega⟩
  · subst h0
    have hlo := Sz23_694_unofficial_47.macro0 t e
    rw [show e+2 = e+1+1 from by ring] at hlo
    have hhi := macro0 t (e+1)
    rw [show e+1+2 = e+1+1+1 from by ring] at hhi
    exact ⟨_, ⟨5*t+1, e+1, rfl, fun hc ↦ hm (stepPlus_halts hlo hc)⟩, hhi⟩
  · subst h1
    have hlo := Sz23_694_unofficial_47.macro1 t e
    rw [show e+4 = e+3+1 from by ring] at hlo
    have hhi := macro1 t (e+1)
    rw [show e+1+4 = e+3+1+1 from by ring] at hhi
    exact ⟨_, ⟨5*t+3, e+3, rfl, fun hc ↦ hm (stepPlus_halts hlo hc)⟩, hhi⟩
  · subst h2
    rcases e with _ | f
    · have hz := Sz23_694_unofficial_47.macro2 t 0
      exact absurd (stepPlus_halts hz (halts47_of_counter_zero (5*t+4))) hm
    · have hlo := Sz23_694_unofficial_47.macro2 t (f+1)
      have hhi := macro2 t (f+1+1)
      exact ⟨_, ⟨5*t+4, f, rfl, fun hc ↦ hm (stepPlus_halts hlo hc)⟩, hhi⟩

end Sz23_694_unofficial_10
