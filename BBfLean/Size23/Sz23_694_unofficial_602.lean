import BBfLean.FM
import Mathlib.Tactic.Ring
import BBfLean.Size23.Sz23_694_unofficial_323

/-!
# sz23_694_unofficial #602: [9/10, 1/6, 14/3, 1331/2, 5/7, 3/11]

Vector representation:
```
-1  2 -1  0  0
-1 -1  0  0  0
 1 -1  0  1  0
-1  0  0  0  3
 0  0  1 -1  0
 0  1  0  0 -1
```

This Fractran program may be a Cryptid.

It has the same high-level macro table as #323 — see that file for the canonical family,
the growth engine, and the Collatz-like positivity invariant that is the reason both are
Cryptids.  The two differ only in their starting counter, which is `2` higher here, so
their orbits never meet and they remain separate open questions.

What does transfer is an implication: `nonhalt_323_imp_nonhalt` below says that if #323
never halts then neither does this machine.  The phase and macro lemmas are retained
because that proof needs them on this side.

Author: Claude, Claude Opus 5
-/

namespace Sz23_694_unofficial_602

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b, c+1, d, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+1, b, c, d+1, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d, e+3⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b+1, c, d, e⟩
  | _ => none

/-- Opening: `c₀` reaches the first canonical state `(0,0,0,1,5)` (index `D = 1`,
counter `e = 5`). -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 0, 1, 5⟩ : Q) := by
  execute fm 4

/-- Register-transfer (`R5` repeated): move register `d` into `c`. -/
theorem ddrain : ∀ D C e, (⟨0, 0, C, D, e⟩ : Q) [fm]⊢* ⟨0, 0, C+D, 0, e⟩ := by
  intro D; induction D with
  | zero => intro C e; rw [show C+0 = C from by ring]; finish
  | succ D ih =>
    intro C e
    step fm
    apply stepStar_trans (ih (C+1) e)
    rw [show (C+1)+D = C+(D+1) from by ring]; finish

/-- Ascending chain (`R3` then `R1` repeated): with the counter idle, every unit
of register `c` is pumped into `b` and `d`, doubling into `b`. -/
theorem ascend : ∀ N A d f, (⟨0, A+1, N, d, f⟩ : Q) [fm]⊢* ⟨0, A+1+N, 0, d+N, f⟩ := by
  intro N; induction N with
  | zero => intro A d f; rw [show A+1+0 = A+1 from by ring, show d+0 = d from by ring]; finish
  | succ N ih =>
    intro A d f
    step fm; step fm
    apply stepStar_trans (ih (A+1) (d+1) f)
    rw [show (A+1)+1+N = A+1+(N+1) from by ring, show (d+1)+N = d+(N+1) from by ring]; finish

/-- Draining super-round, even length (`R3`, `R2` repeated): with `c` empty, every
two units of `b` are consumed, adding `1` to `d`. -/
theorem drainE : ∀ q d f, (⟨0, 2*q, 0, d, f⟩ : Q) [fm]⊢* ⟨0, 0, 0, d+q, f⟩ := by
  intro q; induction q with
  | zero => intro d f; rw [show d+0 = d from by ring]; finish
  | succ q ih =>
    intro d f
    rw [show 2*(q+1) = (2*q+1)+1 from by ring]
    step fm; step fm
    apply stepStar_trans (ih (d+1) f)
    rw [show (d+1)+q = d+(q+1) from by ring]; finish

/-- Draining super-round, odd length: the `R3,R2` chain plus a closing `R3,R4`
that returns `+3` to the counter `e`. -/
theorem drainO : ∀ q d f, (⟨0, 2*q+1, 0, d, f⟩ : Q) [fm]⊢* ⟨0, 0, 0, d+q+1, f+3⟩ := by
  intro q; induction q with
  | zero =>
    intro d f
    rw [show 2*0+1 = 0+1 from by ring]
    step fm; step fm
    rw [show d+1 = d+0+1 from by ring]; finish
  | succ q ih =>
    intro d f
    rw [show 2*(q+1)+1 = (2*q+1)+1+1 from by ring]
    step fm; step fm
    apply stepStar_trans (ih (d+1) f)
    rw [show (d+1)+q+1 = d+(q+1)+1 from by ring]; finish

/-- Macro-step for `D` even: `(0,0,0,2m,e+1) ⊢⁺ (0,0,0,3m+1,e+3)`. -/
theorem macro_even : ∀ m e, (⟨0, 0, 0, 2*m, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 3*m+1, e+3⟩ := by
  intro m e
  apply stepStar_stepPlus_stepPlus (ddrain (2*m) 0 (e+1))
  rw [show (0:ℕ)+2*m = 2*m from by ring]
  step fm
  apply stepStar_trans (ascend (2*m) 0 0 e)
  rw [show (0:ℕ)+1+2*m = 2*m+1 from by ring, show (0:ℕ)+2*m = 2*m from by ring]
  apply stepStar_trans (drainO m (2*m) e)
  rw [show 2*m+m+1 = 3*m+1 from by ring]; finish

/-- Macro-step for `D` odd: `(0,0,0,2m+1,e+1) ⊢⁺ (0,0,0,3m+2,e)`. -/
theorem macro_odd : ∀ m e, (⟨0, 0, 0, 2*m+1, e+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 3*m+2, e⟩ := by
  intro m e
  apply stepStar_stepPlus_stepPlus (ddrain (2*m+1) 0 (e+1))
  rw [show (0:ℕ)+(2*m+1) = 2*m+1 from by ring]
  step fm
  apply stepStar_trans (ascend (2*m+1) 0 0 e)
  rw [show (0:ℕ)+1+(2*m+1) = 2*(m+1) from by ring, show (0:ℕ)+(2*m+1) = 2*m+1 from by ring]
  apply stepStar_trans (drainE (m+1) (2*m+1) e)
  rw [show (2*m+1)+(m+1) = 3*m+2 from by ring]; finish

/-!
## Relation to #323

#323 has the *same* macro table as this machine — `macro_even` and `macro_odd` are
identical statements on both sides, over the same canonical family `(0,0,0,S,C)` with size
`S` and counter `C`.  The two differ only in where their bootstraps land: #323 reaches
`(S,C) = (1,3)` and this machine reaches `(1,5)`.

Because the counter increment depends on the size alone, that gap of `2` is preserved by
every macro-step, so #323's counter is always `2` below this machine's at the same size.
Hence #323 running forever forces this machine to run forever — the counter here can never
be the first to reach `0`.  The converse does not follow, and the two orbits never meet, so
this is an implication and not an equivalence.
-/

/-- Machine #323. -/
abbrev fm323 := Sz23_694_unofficial_323.fm

/-- The start configuration of #323. -/
abbrev c323₀ := Sz23_694_unofficial_323.c₀

/-- A canonical state of #323 whose counter has hit `0` is dead: the size register drains
into `c` and then no rule applies. -/
theorem halts323_of_counter_zero : ∀ S, halts fm323 (⟨0, 0, 0, S, 0⟩ : Sz23_694_unofficial_323.Q) := by
  intro S
  have h := Sz23_694_unofficial_323.ddrain S 0 0
  rw [show (0:ℕ)+S = S from by ring] at h
  exact stepStar_halts h (halted_halts (by rcases S with _ | S <;> rfl))

/-- **If #323 never halts then neither does this machine.**  The two run the same macro
table with this machine's counter permanently `2` higher, so #323's counter is the one that
would reach `0` first. -/
theorem nonhalt_323_imp_nonhalt : ¬halts fm323 c323₀ → ¬halts fm c₀ := by
  intro h323
  have hstart : ¬halts fm323 (⟨0, 0, 0, 1, 2+1⟩ : Sz23_694_unofficial_323.Q) := fun hc ↦
    h323 (stepStar_halts Sz23_694_unofficial_323.bootstrap hc)
  apply stepStar_not_halts_not_halts bootstrap
  refine progress_nonhalt
    (fun q ↦ ∃ m e, q = (⟨0, 0, 0, m, e+3⟩ : Q) ∧
      ¬halts fm323 (⟨0, 0, 0, m, e+1⟩ : Sz23_694_unofficial_323.Q)) ?_ ⟨1, 2, rfl, hstart⟩
  rintro q ⟨m, e, rfl, hm⟩
  obtain ⟨k, hk | hk⟩ : ∃ k, m = 2*k ∨ m = 2*k+1 := ⟨m/2, by omega⟩
  · subst hk
    refine ⟨⟨0, 0, 0, 3*k+1, (e+2)+3⟩, ⟨3*k+1, e+2, rfl, ?_⟩, ?_⟩
    · exact fun hc ↦ hm (stepPlus_halts (Sz23_694_unofficial_323.macro_even k e) hc)
    · have h := macro_even k (e+2)
      rw [show (e+2)+1 = e+3 from by ring] at h
      exact h
  · subst hk
    obtain ⟨f, rfl⟩ : ∃ f, e = f+1 := by
      rcases e with _ | f
      · exact absurd (stepPlus_halts (Sz23_694_unofficial_323.macro_odd k 0)
          (halts323_of_counter_zero (3*k+2))) hm
      · exact ⟨f, rfl⟩
    refine ⟨⟨0, 0, 0, 3*k+2, f+3⟩, ⟨3*k+2, f, rfl, ?_⟩, ?_⟩
    · exact fun hc ↦ hm (stepPlus_halts (Sz23_694_unofficial_323.macro_odd k (f+1)) hc)
    · have h := macro_odd k (f+3)
      rw [show (f+3)+1 = (f+1)+3 from by ring] at h
      exact h

end Sz23_694_unofficial_602
