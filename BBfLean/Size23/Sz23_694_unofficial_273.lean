import BBfLean.FM
import Mathlib.Tactic.Ring
import BBfLean.Size23.Sz23_694_unofficial_159

/-!
# sz23_694_unofficial #273: [35/6, 1/10, 121/2, 28/5, 3/7, 5/11]

Vector representation:
```
-1 -1  1  1  0
-1  0 -1  0  0
-1  0  0  0  2
 2  0 -1  1  0
 0  1  0 -1  0
 0  0  1  0 -1
```

This Fractran program may be a Cryptid.

It has the same high-level macro table as #159 — see that file for the canonical family,
the growth engine, and the Collatz-like positivity invariant that is the reason both are
Cryptids.  The two differ only in their starting counter, which is `1` higher here, so
their orbits never meet and they remain separate open questions.

What does transfer is an implication: `nonhalt_159_imp_nonhalt` below says that if #159
never halts then neither does this machine.  The phase and macro lemmas are retained
because that proof needs them on this side.

Author: Claude Opus 4.8, Claude Opus 5
-/

namespace Sz23_694_unofficial_273

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c+1, d+1, e⟩
  | ⟨a+1, b, c+1, d, e⟩ => some ⟨a, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d, e+2⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+2, b, c, d+1, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+1, d, e⟩
  | _ => none

/-- Register-transfer drain (`R5` repeated): with `a = c = 0`, every unit of `d` is
moved into `b`. -/
theorem drain5 : ∀ d c f, (⟨0, c,0, d, f⟩ : Q) [fm]⊢* ⟨0, c+d,0, 0, f⟩ := by
  intro d; induction d with
  | zero => intro c f; rw [show c+0 = c from by ring]; finish
  | succ d ih =>
    intro c f
    step fm
    apply stepStar_trans (ih (c+1) f)
    rw [show (c+1)+d = c+(d+1) from by ring]; finish

/-- Size-drain super-round (`R3,R1,R1` repeated): with `a = 0`, every round removes
two units of `b`, adds one to `c` and three to `d`. -/
theorem grind : ∀ p a c d f, (⟨0, c+2*p,a+1, d, f⟩ : Q) [fm]⊢* ⟨0, c,a+1+p, d+3*p, f⟩ := by
  intro p; induction p with
  | zero =>
    intro a c d f
    rw [show c+2*0 = c from by ring, show a+1+0 = a+1 from by ring, show d+3*0 = d from by ring]
    finish
  | succ p ih =>
    intro a c d f
    rw [show c+2*(p+1) = (c+2*p)+1+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (a+1) c (d+3) f)
    rw [show a+1+1+p = a+1+(p+1) from by ring, show (d+3)+3*p = d+3*(p+1) from by ring]
    finish

/-- Odd-`b` finish (`R3,R1,R2`): consume the final unit of `b`, moving it to `d`. -/
theorem oddtail : ∀ a d f, (⟨0, 1,a+1, d, f⟩ : Q) [fm]⊢* ⟨0, 0,a, d+2, f⟩ := by
  intro a d f
  step fm; step fm; step fm; finish

/-- Carry-drain super-round (`R4,R3,R3` repeated): with `a = b = 0`, every three
units of `c` add one to `d`. -/
theorem bdrain : ∀ k a d f, (⟨0, 0,a+3*k, d, f⟩ : Q) [fm]⊢* ⟨0, 0,a, d+k, f⟩ := by
  intro k; induction k with
  | zero => intro a d f; rw [show a+3*0 = a from by ring, show d+0 = d from by ring]; finish
  | succ k ih =>
    intro a d f
    rw [show a+3*(k+1) = (a+3*k)+2+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih a (d+1) f)
    rw [show (d+1)+k = d+(k+1) from by ring]; finish

/-- Macro-step for `b ≡ 0 (mod 6)` (`b = 6j+6`): `e += 3`. -/
theorem macro_c0 : ∀ j f, (⟨0, 6*j+6,0, 0, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 10*j+11,0, 0, f+4⟩ := by
  intro j f
  step fm
  rw [show 6*j+6 = 0+2*(3*j+3) from by ring]
  apply stepStar_trans (grind (3*j+3) 0 0 0 f)
  rw [show 0+1+(3*j+3) = 1+3*(j+1) from by ring, show 0+3*(3*j+3) = 9*j+9 from by ring]
  apply stepStar_trans (bdrain (j+1) 1 (9*j+9) f)
  step fm; step fm; step fm
  apply stepStar_trans (drain5 ((9*j+9)+(j+1)+1) 0 (f+4))
  rw [show 0+((9*j+9)+(j+1)+1) = 10*j+11 from by ring]; finish

/-- Macro-step for `b ≡ 1 (mod 6)` (`b = 6j+1`): `e -= 1`. -/
theorem macro_c1 : ∀ j f, (⟨0, 6*j+1,0, 0, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 10*j+2,0, 0, f⟩ := by
  intro j f
  step fm
  rw [show 6*j+1 = 1+2*(3*j) from by ring]
  apply stepStar_trans (grind (3*j) 0 1 0 f)
  rw [show 0+1+3*j = 3*j+1 from by ring, show 0+3*(3*j) = 9*j from by ring]
  apply stepStar_trans (oddtail (3*j) (9*j) f)
  rw [show (3*j:ℕ) = 0+3*j from by ring]
  apply stepStar_trans (bdrain j 0 ((9*j)+2) f)
  apply stepStar_trans (drain5 ((9*j+2)+j) 0 f)
  rw [show 0+((9*j+2)+j) = 10*j+2 from by ring]; finish

/-- Macro-step for `b ≡ 2 (mod 6)` (`b = 6j+2`): `e += 1`. -/
theorem macro_c2 : ∀ j f, (⟨0, 6*j+2,0, 0, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 10*j+4,0, 0, f+2⟩ := by
  intro j f
  step fm
  rw [show 6*j+2 = 0+2*(3*j+1) from by ring]
  apply stepStar_trans (grind (3*j+1) 0 0 0 f)
  rw [show 0+1+(3*j+1) = 2+3*j from by ring, show 0+3*(3*j+1) = 9*j+3 from by ring]
  apply stepStar_trans (bdrain j 2 (9*j+3) f)
  step fm; step fm; step fm
  apply stepStar_trans (drain5 ((9*j+3)+j+1) 0 (f+2))
  rw [show 0+((9*j+3)+j+1) = 10*j+4 from by ring]; finish

/-- Macro-step for `b ≡ 3 (mod 6)` (`b = 6j+3`): `e += 3`. -/
theorem macro_c3 : ∀ j f, (⟨0, 6*j+3,0, 0, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 10*j+6,0, 0, f+4⟩ := by
  intro j f
  step fm
  rw [show 6*j+3 = 1+2*(3*j+1) from by ring]
  apply stepStar_trans (grind (3*j+1) 0 1 0 f)
  rw [show 0+1+(3*j+1) = (3*j+1)+1 from by ring, show 0+3*(3*j+1) = 9*j+3 from by ring]
  apply stepStar_trans (oddtail (3*j+1) (9*j+3) f)
  rw [show 3*j+1 = 1+3*j from by ring, show (9*j+3)+2 = 9*j+5 from by ring]
  apply stepStar_trans (bdrain j 1 (9*j+5) f)
  step fm; step fm; step fm
  apply stepStar_trans (drain5 ((9*j+5)+j+1) 0 (f+4))
  rw [show 0+((9*j+5)+j+1) = 10*j+6 from by ring]; finish

/-- Macro-step for `b ≡ 4 (mod 6)` (`b = 6j+4`): `e -= 1`. -/
theorem macro_c4 : ∀ j f, (⟨0, 6*j+4,0, 0, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 10*j+7,0, 0, f⟩ := by
  intro j f
  step fm
  rw [show 6*j+4 = 0+2*(3*j+2) from by ring]
  apply stepStar_trans (grind (3*j+2) 0 0 0 f)
  rw [show 0+1+(3*j+2) = 0+3*(j+1) from by ring, show 0+3*(3*j+2) = 9*j+6 from by ring]
  apply stepStar_trans (bdrain (j+1) 0 (9*j+6) f)
  apply stepStar_trans (drain5 ((9*j+6)+(j+1)) 0 f)
  rw [show 0+((9*j+6)+(j+1)) = 10*j+7 from by ring]; finish

/-- Macro-step for `b ≡ 5 (mod 6)` (`b = 6j+5`): `e += 1`. -/
theorem macro_c5 : ∀ j f, (⟨0, 6*j+5,0, 0, f+1⟩ : Q) [fm]⊢⁺ ⟨0, 10*j+9,0, 0, f+2⟩ := by
  intro j f
  step fm
  rw [show 6*j+5 = 1+2*(3*j+2) from by ring]
  apply stepStar_trans (grind (3*j+2) 0 1 0 f)
  rw [show 0+1+(3*j+2) = (3*j+2)+1 from by ring, show 0+3*(3*j+2) = 9*j+6 from by ring]
  apply stepStar_trans (oddtail (3*j+2) (9*j+6) f)
  rw [show 3*j+2 = 2+3*j from by ring, show (9*j+6)+2 = 9*j+8 from by ring]
  apply stepStar_trans (bdrain j 2 (9*j+8) f)
  step fm; step fm; step fm
  apply stepStar_trans (drain5 ((9*j+8)+j+1) 0 (f+2))
  rw [show 0+((9*j+8)+j+1) = 10*j+9 from by ring]; finish

/-- Opening: `c₀` reaches the first canonical state `(0,1,0,0,5)`. -/
theorem bootstrap : c₀ [fm]⊢* (⟨0, 1, 0, 0, 5⟩ : Q) := by
  execute fm 6

/-!
## Relation to #159

#159 has the same high-level macro table as this machine, over the same canonical family
with size `S` and counter `C`.  The two differ only in where their bootstraps land: this
machine's counter starts `1` above #159's at the same size.

Because the counter increment depends on the size alone, that gap of `1` is preserved by
every macro-step, so #159's counter is always `1` below this machine's.  Hence #159
running forever forces this machine to run forever — the counter here can never be the
first to reach `0`.  The converse does not follow, and the two orbits never meet, so this
is an implication and not an equivalence.
-/

/-- Machine #159. -/
abbrev fm159 := Sz23_694_unofficial_159.fm

/-- The start configuration of #159. -/
abbrev c159₀ := Sz23_694_unofficial_159.c₀

/-- A canonical state of #159 whose counter has hit `0` is dead. -/
theorem halts159_of_counter_zero : ∀ S, halts fm159 (⟨0, 0, S, 0, 0⟩ : Sz23_694_unofficial_159.Q) := by
  intro S
  exact halted_halts (by rcases S with _ | S <;> rfl)

/-- **If #159 never halts then neither does this machine.** -/
theorem nonhalt_159_imp_nonhalt : ¬halts fm159 c159₀ → ¬halts fm c₀ := by
  intro h159
  have hstart : ¬halts fm159 (⟨0, 0, 0+1, 0, 3+1⟩ : Sz23_694_unofficial_159.Q) := fun hc ↦
    h159 (stepStar_halts Sz23_694_unofficial_159.bootstrap hc)
  apply stepStar_not_halts_not_halts bootstrap
  refine progress_nonhalt
    (fun q ↦ ∃ m e, q = (⟨0, m+1, 0, 0, e+1+1⟩ : Q) ∧
      ¬halts fm159 (⟨0, 0, m+1, 0, e+1⟩ : Sz23_694_unofficial_159.Q)) ?_ ⟨0, 3, rfl, hstart⟩
  rintro q ⟨m, e, rfl, hm⟩
  obtain ⟨t, h0 | h1 | h2 | h3 | h4 | h5 ⟩ : ∃ t, m = 6*t ∨ m = 6*t+1 ∨ m = 6*t+2 ∨ m = 6*t+3 ∨ m = 6*t+4 ∨ m = 6*t+5 := ⟨m/6, by omega⟩
  · subst h0
    rcases e with _ | f
    · have hz := Sz23_694_unofficial_159.macro_c1 t 0
      exact absurd (stepPlus_halts hz (halts159_of_counter_zero (10*t+2))) hm
    · have hlo := Sz23_694_unofficial_159.macro_c1 t (f+1)
      rw [show 10*t+2 = 10*t+1+1 from by ring] at hlo
      have hhi := macro_c1 t (f+1+1)
      rw [show 10*t+2 = 10*t+1+1 from by ring] at hhi
      exact ⟨_, ⟨10*t+1, f, rfl, fun hc ↦ hm (stepPlus_halts hlo hc)⟩, hhi⟩
  · subst h1
    have hlo := Sz23_694_unofficial_159.macro_c2 t e
    rw [show 6*t+2 = 6*t+1+1 from by ring, show 10*t+4 = 10*t+3+1 from by ring, show e+2 = e+1+1 from by ring] at hlo
    have hhi := macro_c2 t (e+1)
    rw [show 6*t+2 = 6*t+1+1 from by ring, show 10*t+4 = 10*t+3+1 from by ring, show e+1+2 = e+1+1+1 from by ring] at hhi
    exact ⟨_, ⟨10*t+3, e+1, rfl, fun hc ↦ hm (stepPlus_halts hlo hc)⟩, hhi⟩
  · subst h2
    have hlo := Sz23_694_unofficial_159.macro_c3 t e
    rw [show 6*t+3 = 6*t+2+1 from by ring, show 10*t+6 = 10*t+5+1 from by ring, show e+4 = e+3+1 from by ring] at hlo
    have hhi := macro_c3 t (e+1)
    rw [show 6*t+3 = 6*t+2+1 from by ring, show 10*t+6 = 10*t+5+1 from by ring, show e+1+4 = e+3+1+1 from by ring] at hhi
    exact ⟨_, ⟨10*t+5, e+3, rfl, fun hc ↦ hm (stepPlus_halts hlo hc)⟩, hhi⟩
  · subst h3
    rcases e with _ | f
    · have hz := Sz23_694_unofficial_159.macro_c4 t 0
      rw [show 6*t+4 = 6*t+3+1 from by ring] at hz
      exact absurd (stepPlus_halts hz (halts159_of_counter_zero (10*t+7))) hm
    · have hlo := Sz23_694_unofficial_159.macro_c4 t (f+1)
      rw [show 6*t+4 = 6*t+3+1 from by ring, show 10*t+7 = 10*t+6+1 from by ring] at hlo
      have hhi := macro_c4 t (f+1+1)
      rw [show 6*t+4 = 6*t+3+1 from by ring, show 10*t+7 = 10*t+6+1 from by ring] at hhi
      exact ⟨_, ⟨10*t+6, f, rfl, fun hc ↦ hm (stepPlus_halts hlo hc)⟩, hhi⟩
  · subst h4
    have hlo := Sz23_694_unofficial_159.macro_c5 t e
    rw [show 6*t+5 = 6*t+4+1 from by ring, show 10*t+9 = 10*t+8+1 from by ring, show e+2 = e+1+1 from by ring] at hlo
    have hhi := macro_c5 t (e+1)
    rw [show 6*t+5 = 6*t+4+1 from by ring, show 10*t+9 = 10*t+8+1 from by ring, show e+1+2 = e+1+1+1 from by ring] at hhi
    exact ⟨_, ⟨10*t+8, e+1, rfl, fun hc ↦ hm (stepPlus_halts hlo hc)⟩, hhi⟩
  · subst h5
    have hlo := Sz23_694_unofficial_159.macro_c0 t e
    rw [show 6*t+6 = 6*t+5+1 from by ring, show 10*t+11 = 10*t+10+1 from by ring, show e+4 = e+3+1 from by ring] at hlo
    have hhi := macro_c0 t (e+1)
    rw [show 6*t+6 = 6*t+5+1 from by ring, show 10*t+11 = 10*t+10+1 from by ring, show e+1+4 = e+3+1+1 from by ring] at hhi
    exact ⟨_, ⟨10*t+10, e+3, rfl, fun hc ↦ hm (stepPlus_halts hlo hc)⟩, hhi⟩

end Sz23_694_unofficial_273
