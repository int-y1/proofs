import BBfLean.FM
import Mathlib.Tactic.Ring
import BBfLean.Size23.Sz23_694_unofficial_48

/-!
# sz23_694_unofficial #160: [14/15, 1/6, 121/3, 63/2, 5/7, 3/11]

Vector representation:
```
 1 -1 -1  1  0
-1 -1  0  0  0
 0 -1  0  0  2
-1  2  0  1  0
 0  0  1 -1  0
 0  1  0  0 -1
```

This Fractran program may be a Cryptid.

It has the same high-level macro table as #48 — see that file for the canonical family,
the growth engine, and the Collatz-like positivity invariant that is the reason both are
Cryptids.  The two differ only in their starting counter, which is `2` higher here, so
their orbits never meet and they remain separate open questions.

What does transfer is an implication: `nonhalt_48_imp_nonhalt` below says that if #48
never halts then neither does this machine.  The phase and macro lemmas are retained
because that proof needs them on this side.

Author: Claude Opus 4.8, Claude Opus 5
-/

namespace Sz23_694_unofficial_160

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+1, b, c, d+1, e⟩
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d, e+2⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+2, c, d+1, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b+1, c, d, e⟩
  | _ => none

/-- Register-transfer drain (`R5` repeated): with `a = b = 0`, every unit of `d`
is moved into `c`. -/
theorem drain5 : ∀ d c e, (⟨0, 0, c, d, e⟩ : Q) [fm]⊢* ⟨0, 0, c+d, 0, e⟩ := by
  intro d; induction d with
  | zero => intro c e; rw [show c+0 = c from by ring]; finish
  | succ d ih =>
    intro c e
    step fm
    apply stepStar_trans (ih (c+1) e)
    rw [show (c+1)+d = c+(d+1) from by ring]; finish

/-- Growth super-round (`R1,R4,R1` repeated): with `b = 1`, every two units of `c`
add one to `a` and three to `d`. -/
theorem growSR : ∀ g a c d e, (⟨a, 1, c+2*g, d, e⟩ : Q) [fm]⊢* ⟨a+g, 1, c, d+3*g, e⟩ := by
  intro g; induction g with
  | zero =>
    intro a c d e
    rw [show c+2*0 = c from by ring, show a+0 = a from by ring, show d+3*0 = d from by ring]
    finish
  | succ g ih =>
    intro a c d e
    rw [show c+2*(g+1) = (c+2*g)+2 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (a+1) c (d+3) e)
    rw [show a+1+g = a+(g+1) from by ring, show (d+3)+3*g = d+3*(g+1) from by ring]
    finish

/-- Carry drain super-round (`R4,R2,R2` repeated): with `b = c = 0`, every three
units of `a` add one to `d`. -/
theorem drainDB : ∀ g a d e, (⟨a+3*g, 0, 0, d, e⟩ : Q) [fm]⊢* ⟨a, 0, 0, d+g, e⟩ := by
  intro g; induction g with
  | zero => intro a d e; rw [show a+3*0 = a from by ring, show d+0 = d from by ring]; finish
  | succ g ih =>
    intro a d e
    rw [show a+3*(g+1) = (a+3*g)+3 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih a (d+1) e)
    rw [show (d+1)+g = d+(g+1) from by ring]; finish

/-- Register-transfer drain (`R3` repeated): with `a = c = 0`, every unit of `b`
is moved into `e`, adding two. -/
theorem drainR3 : ∀ b d e, (⟨0, b, 0, d, e⟩ : Q) [fm]⊢* ⟨0, 0, 0, d, e+2*b⟩ := by
  intro b; induction b with
  | zero => intro d e; rw [show e+2*0 = e from by ring]; finish
  | succ b ih =>
    intro d e
    step fm
    apply stepStar_trans (ih d (e+2))
    rw [show (e+2)+2*b = e+2*(b+1) from by ring]; finish

/-- Macro-step for `d ≡ 1 (mod 6)` (`d = 6k+1`): `(0,0,0,6k+1,f+1) ⊢⁺ (0,0,0,10k+2,f+4)`. -/
theorem macro1 : ∀ k f, (⟨0, 0, 0, 6*k+1, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 10*k+2, f+4⟩ := by
  intro k f
  apply stepStar_stepPlus_stepPlus (drain5 (6*k+1) 0 (f+1))
  simp only [Nat.zero_add]
  step fm
  rw [show 6*k+1 = 1+2*(3*k) from by ring]
  apply stepStar_trans (growSR (3*k) 0 1 0 f)
  rw [show 0+3*k = 3*k from by ring, show 0+3*(3*k) = 9*k from by ring]
  step fm
  rw [show 3*k+1 = 1+3*k from by ring]
  apply stepStar_trans (drainDB k 1 (9*k+1) f)
  step fm
  apply stepStar_trans (drainR3 2 (9*k+1+k+1) f)
  rw [show 9*k+1+k+1 = 10*k+2 from by ring, show f+2*2 = f+4 from by ring]
  finish

/-- Macro-step for `d ≡ 2 (mod 6)` (`d = 6k+2`): `(0,0,0,6k+2,f+1) ⊢⁺ (0,0,0,10k+3,f)`. -/
theorem macro2 : ∀ k f, (⟨0, 0, 0, 6*k+2, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 10*k+3, f⟩ := by
  intro k f
  apply stepStar_stepPlus_stepPlus (drain5 (6*k+2) 0 (f+1))
  simp only [Nat.zero_add]
  step fm
  rw [show 6*k+2 = 0+2*(3*k+1) from by ring]
  apply stepStar_trans (growSR (3*k+1) 0 0 0 f)
  rw [show 0+(3*k+1) = 3*k+1 from by ring, show 0+3*(3*k+1) = 9*k+3 from by ring]
  step fm
  rw [show 3*k = 0+3*k from by ring]
  apply stepStar_trans (drainDB k 0 (9*k+3) f)
  rw [show 9*k+3+k = 10*k+3 from by ring]
  finish

/-- Macro-step for `d ≡ 3 (mod 6)` (`d = 6k+3`): `(0,0,0,6k+3,f+1) ⊢⁺ (0,0,0,10k+5,f+2)`. -/
theorem macro3 : ∀ k f, (⟨0, 0, 0, 6*k+3, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 10*k+5, f+2⟩ := by
  intro k f
  apply stepStar_stepPlus_stepPlus (drain5 (6*k+3) 0 (f+1))
  simp only [Nat.zero_add]
  step fm
  rw [show 6*k+3 = 1+2*(3*k+1) from by ring]
  apply stepStar_trans (growSR (3*k+1) 0 1 0 f)
  rw [show 0+(3*k+1) = 3*k+1 from by ring, show 0+3*(3*k+1) = 9*k+3 from by ring]
  step fm
  rw [show 3*k+2 = 2+3*k from by ring]
  apply stepStar_trans (drainDB k 2 (9*k+4) f)
  step fm; step fm
  apply stepStar_trans (drainR3 1 (9*k+4+k+1) f)
  rw [show 9*k+4+k+1 = 10*k+5 from by ring, show f+2*1 = f+2 from by ring]
  finish

/-- Macro-step for `d ≡ 4 (mod 6)` (`d = 6k+4`): `(0,0,0,6k+4,f+1) ⊢⁺ (0,0,0,10k+7,f+4)`. -/
theorem macro4 : ∀ k f, (⟨0, 0, 0, 6*k+4, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 10*k+7, f+4⟩ := by
  intro k f
  apply stepStar_stepPlus_stepPlus (drain5 (6*k+4) 0 (f+1))
  simp only [Nat.zero_add]
  step fm
  rw [show 6*k+4 = 0+2*(3*k+2) from by ring]
  apply stepStar_trans (growSR (3*k+2) 0 0 0 f)
  rw [show 0+(3*k+2) = 3*k+2 from by ring, show 0+3*(3*k+2) = 9*k+6 from by ring]
  step fm
  rw [show 3*k+1 = 1+3*k from by ring]
  apply stepStar_trans (drainDB k 1 (9*k+6) f)
  step fm
  apply stepStar_trans (drainR3 2 (9*k+6+k+1) f)
  rw [show 9*k+6+k+1 = 10*k+7 from by ring, show f+2*2 = f+4 from by ring]
  finish

/-- Macro-step for `d ≡ 5 (mod 6)` (`d = 6k+5`): `(0,0,0,6k+5,f+1) ⊢⁺ (0,0,0,10k+8,f)`. -/
theorem macro5 : ∀ k f, (⟨0, 0, 0, 6*k+5, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 10*k+8, f⟩ := by
  intro k f
  apply stepStar_stepPlus_stepPlus (drain5 (6*k+5) 0 (f+1))
  simp only [Nat.zero_add]
  step fm
  rw [show 6*k+5 = 1+2*(3*k+2) from by ring]
  apply stepStar_trans (growSR (3*k+2) 0 1 0 f)
  rw [show 0+(3*k+2) = 3*k+2 from by ring, show 0+3*(3*k+2) = 9*k+6 from by ring]
  step fm
  rw [show 3*k+3 = 0+3*(k+1) from by ring]
  apply stepStar_trans (drainDB (k+1) 0 (9*k+7) f)
  rw [show 9*k+7+(k+1) = 10*k+8 from by ring]
  finish

/-- Macro-step for `d ≡ 0 (mod 6)` (`d = 6k+6`): `(0,0,0,6k+6,f+1) ⊢⁺ (0,0,0,10k+10,f+2)`. -/
theorem macro0 : ∀ k f, (⟨0, 0, 0, 6*k+6, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 0, 0, 10*k+10, f+2⟩ := by
  intro k f
  apply stepStar_stepPlus_stepPlus (drain5 (6*k+6) 0 (f+1))
  simp only [Nat.zero_add]
  step fm
  rw [show 6*k+6 = 0+2*(3*k+3) from by ring]
  apply stepStar_trans (growSR (3*k+3) 0 0 0 f)
  rw [show 0+(3*k+3) = 3*k+3 from by ring, show 0+3*(3*k+3) = 9*k+9 from by ring]
  step fm
  rw [show 3*k+2 = 2+3*k from by ring]
  apply stepStar_trans (drainDB k 2 (9*k+9) f)
  step fm; step fm
  apply stepStar_trans (drainR3 1 (9*k+9+k+1) f)
  rw [show 9*k+9+k+1 = 10*k+10 from by ring, show f+2*1 = f+2 from by ring]
  finish

/-- Opening: `c₀` reaches the first canonical state `(0,0,0,1,4)`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 0, 0, 1, 4⟩ : Q) := by
  execute fm 3

/-!
## Relation to #48

#48 has the same high-level macro table as this machine, over the same canonical family
with size `S` and counter `C`.  The two differ only in where their bootstraps land: this
machine's counter starts `2` above #48's at the same size.

Because the counter increment depends on the size alone, that gap of `2` is preserved by
every macro-step, so #48's counter is always `2` below this machine's.  Hence #48
running forever forces this machine to run forever — the counter here can never be the
first to reach `0`.  The converse does not follow, and the two orbits never meet, so this
is an implication and not an equivalence.
-/

/-- Machine #48. -/
abbrev fm48 := Sz23_694_unofficial_48.fm

/-- The start configuration of #48. -/
abbrev c48₀ := Sz23_694_unofficial_48.c₀

/-- A canonical state of #48 whose counter has hit `0` is dead. -/
theorem halts48_of_counter_zero : ∀ S, halts fm48 (⟨0, 0, S, 0, 0⟩ : Sz23_694_unofficial_48.Q) := by
  intro S
  exact halted_halts (by rcases S with _ | S <;> rfl)

/-- **If #48 never halts then neither does this machine.** -/
theorem nonhalt_48_imp_nonhalt : ¬halts fm48 c48₀ → ¬halts fm c₀ := by
  intro h48
  have hstart : ¬halts fm48 (⟨0, 0, 0+1, 0, 1+1⟩ : Sz23_694_unofficial_48.Q) := fun hc ↦
    h48 (stepStar_halts Sz23_694_unofficial_48.bootstrap hc)
  apply stepStar_not_halts_not_halts bootstrap
  refine progress_nonhalt
    (fun q ↦ ∃ m e, q = (⟨0, 0, 0, m+1, e+2+1⟩ : Q) ∧
      ¬halts fm48 (⟨0, 0, m+1, 0, e+1⟩ : Sz23_694_unofficial_48.Q)) ?_ ⟨0, 1, rfl, hstart⟩
  rintro q ⟨m, e, rfl, hm⟩
  obtain ⟨t, h0 | h1 | h2 | h3 | h4 | h5 ⟩ : ∃ t, m = 6*t ∨ m = 6*t+1 ∨ m = 6*t+2 ∨ m = 6*t+3 ∨ m = 6*t+4 ∨ m = 6*t+5 := ⟨m/6, by omega⟩
  · subst h0
    have hlo := Sz23_694_unofficial_48.macro1 (2*t) e
    rw [show 3*(2*t)+1 = 6*t+1 from by ring, show 5*(2*t)+2 = 10*t+1+1 from by ring, show e+4 = e+3+1 from by ring] at hlo
    have hhi := macro1 t (e+2)
    rw [show 10*t+2 = 10*t+1+1 from by ring, show e+2+4 = e+3+2+1 from by ring] at hhi
    exact ⟨_, ⟨10*t+1, e+3, rfl, fun hc ↦ hm (stepPlus_halts hlo hc)⟩, hhi⟩
  · subst h1
    rcases e with _ | f
    · have hz := Sz23_694_unofficial_48.macro2 (2*t) 0
      rw [show 3*(2*t)+2 = 6*t+1+1 from by ring] at hz
      exact absurd (stepPlus_halts hz (halts48_of_counter_zero (5*(2*t)+3))) hm
    · have hlo := Sz23_694_unofficial_48.macro2 (2*t) (f+1)
      rw [show 3*(2*t)+2 = 6*t+1+1 from by ring, show 5*(2*t)+3 = 10*t+2+1 from by ring] at hlo
      have hhi := macro2 t (f+1+2)
      rw [show 6*t+2 = 6*t+1+1 from by ring, show 10*t+3 = 10*t+2+1 from by ring, show f+1+2 = f+2+1 from by ring] at hhi
      exact ⟨_, ⟨10*t+2, f, rfl, fun hc ↦ hm (stepPlus_halts hlo hc)⟩, hhi⟩
  · subst h2
    have hlo := Sz23_694_unofficial_48.macro0 (2*t) e
    rw [show 3*(2*t)+3 = 6*t+2+1 from by ring, show 5*(2*t)+5 = 10*t+4+1 from by ring, show e+2 = e+1+1 from by ring] at hlo
    have hhi := macro3 t (e+2)
    rw [show 6*t+3 = 6*t+2+1 from by ring, show 10*t+5 = 10*t+4+1 from by ring, show e+2+2 = e+1+2+1 from by ring] at hhi
    exact ⟨_, ⟨10*t+4, e+1, rfl, fun hc ↦ hm (stepPlus_halts hlo hc)⟩, hhi⟩
  · subst h3
    have hlo := Sz23_694_unofficial_48.macro1 (2*t+1) e
    rw [show 3*(2*t+1)+1 = 6*t+3+1 from by ring, show 5*(2*t+1)+2 = 10*t+6+1 from by ring, show e+4 = e+3+1 from by ring] at hlo
    have hhi := macro4 t (e+2)
    rw [show 6*t+4 = 6*t+3+1 from by ring, show 10*t+7 = 10*t+6+1 from by ring, show e+2+4 = e+3+2+1 from by ring] at hhi
    exact ⟨_, ⟨10*t+6, e+3, rfl, fun hc ↦ hm (stepPlus_halts hlo hc)⟩, hhi⟩
  · subst h4
    rcases e with _ | f
    · have hz := Sz23_694_unofficial_48.macro2 (2*t+1) 0
      rw [show 3*(2*t+1)+2 = 6*t+4+1 from by ring] at hz
      exact absurd (stepPlus_halts hz (halts48_of_counter_zero (5*(2*t+1)+3))) hm
    · have hlo := Sz23_694_unofficial_48.macro2 (2*t+1) (f+1)
      rw [show 3*(2*t+1)+2 = 6*t+4+1 from by ring, show 5*(2*t+1)+3 = 10*t+7+1 from by ring] at hlo
      have hhi := macro5 t (f+1+2)
      rw [show 6*t+5 = 6*t+4+1 from by ring, show 10*t+8 = 10*t+7+1 from by ring, show f+1+2 = f+2+1 from by ring] at hhi
      exact ⟨_, ⟨10*t+7, f, rfl, fun hc ↦ hm (stepPlus_halts hlo hc)⟩, hhi⟩
  · subst h5
    have hlo := Sz23_694_unofficial_48.macro0 (2*t+1) e
    rw [show 3*(2*t+1)+3 = 6*t+5+1 from by ring, show 5*(2*t+1)+5 = 10*t+9+1 from by ring, show e+2 = e+1+1 from by ring] at hlo
    have hhi := macro0 t (e+2)
    rw [show 6*t+6 = 6*t+5+1 from by ring, show 10*t+10 = 10*t+9+1 from by ring, show e+2+2 = e+1+2+1 from by ring] at hhi
    exact ⟨_, ⟨10*t+9, e+1, rfl, fun hc ↦ hm (stepPlus_halts hlo hc)⟩, hhi⟩

end Sz23_694_unofficial_160
