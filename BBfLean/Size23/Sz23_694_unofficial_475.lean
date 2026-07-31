import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #475: [7/15, 117/77, 3250/7, 11/13, 7/2]

Vector representation:
```
 0 -1 -1  1  0  0
 0  2  0 -1 -1  1
 1  0  3 -1  0  1
 0  0  0  0  1 -1
-1  0  0  1  0  0
```

This Fractran program doesn't halt.

This machine is a register relabeling of the already-proven #229 (permutation
`(a,b,c,d,e,f) ↦ (f,b,c,a,d,e)` on the primes `2 3 5 7 11 13`), so its orbit
enjoys the same dynamics. After a two-step bootstrap the orbit settles into a
canonical family `(a, 0, c, 0, 0, f)` and one macro-cycle maps it to
`(a+f, 0, c+f+3, 0, 0, 2f+1)`, so `f` doubles each cycle: an exponentially
growing orbit that never reaches a dead state. Parameterizing the family by
`(E, g, F)` as `(F+1, 0, E+g+3, 0, 0, E+1)`, the macro sends
`(E, g, F) ↦ (2E+2, g+2, E+F+1)`. Each macro decomposes into: a drain of `f`
into `e` (rule 4), a single rule-5 step, and a "middle" phase using only rules
1/2/3. The middle is a Collatz-like race (register `b` swells when `c` depletes,
then drains) but always terminates: it conserves the quantities tracked by `T`,
keeps the invariants `a+c ≥ d+1` and `a+b ≥ 1 ∨ d = 0`, and strictly decreases
`4a+4b+c+5d`, so it drains to the unique canonical successor state.

Author: Claude (Opus 4.8)
Tokens used: 73580
-/

namespace Sz23_694_unofficial_475

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e, f⟩ => some ⟨a, b, c, d+1, e, f⟩
  | ⟨a, b, c, d+1, e+1, f⟩ => some ⟨a, b+2, c, d, e, f+1⟩
  | ⟨a, b, c, d+1, e, f⟩ => some ⟨a+1, b, c+3, d, e, f+1⟩
  | ⟨a, b, c, d, e, f+1⟩ => some ⟨a, b, c, d, e+1, f⟩
  | ⟨a+1, b, c, d, e, f⟩ => some ⟨a, b, c, d+1, e, f⟩
  | _ => none

/-- The conserved target of the middle drain phase. -/
def T (a b c d e f : ℕ) : Q := ⟨ a+b+d+f, 0, 3*a+2*b+c+d,0, 0, a+b+2*d+e⟩

theorem T_R1 (a b c d e f : ℕ) : T a (b+1) (c+1) d e f = T (a+1) b c d e f := by
  simp only [T, Prod.mk.injEq, true_and]; omega

theorem T_R2 (a b c d e f : ℕ) : T (a+1) b c (d+1) e f = T a (b+2) c d (e+1) f := by
  simp only [T, Prod.mk.injEq, true_and]; omega

theorem T_R3 (a b c e f : ℕ) : T (a+1) b c 0 e f = T a b (c+3) 0 (e+1) (f+1) := by
  simp only [T, Prod.mk.injEq, true_and]; omega

/-- Phase A: drain register `f` into `e` via rule 4. -/
theorem phaseA : ∀ e c d f, (⟨ f, 0, c,0, d, e⟩ : Q) [fm]⊢* ⟨ f, 0, c,0, d+e, 0⟩ := by
  intro e; induction' e with e ih <;> intro c d f
  · finish
  · step fm
    apply stepStar_trans (ih c (d+1) f)
    rw [show d + (e+1) = (d+1) + e from by ring]; finish

/-- The middle drain phase, by strong induction on `μ = 4a+4b+c+5d`. -/
theorem drain (N : ℕ) : ∀ a b c d e f, 4*a+4*b+c+5*d = N → a+c ≥ d+1 → (a+b ≥ 1 ∨ d = 0) →
    (⟨ f, b, c,a, d, e⟩ : Q) [fm]⊢* T a b c d e f := by
  induction' N using Nat.strongRecOn with N IH
  intro a b c d e f hN hcd hbd
  rcases a with _ | A
  · -- a = 0, so c ≥ d+1
    rcases d with _ | D
    · -- d = 0, c ≥ 1
      rcases c with _ | C
      · omega
      · rcases b with _ | B
        · -- target
          exists 0
          simp only [stepNat, Nat.repeat, Option.some.injEq, T, Prod.mk.injEq, true_and]
          omega
        · -- R1
          step fm
          rw [T_R1]
          exact IH (4*1+4*B+C+5*0) (by omega) 1 B C 0 e f rfl (by omega) (by omega)
    · -- d = D+1, need b ≥ 1 and c ≥ 1
      rcases b with _ | B
      · omega
      · rcases c with _ | C
        · omega
        · step fm
          rw [T_R1]
          exact IH (4*1+4*B+C+5*(D+1)) (by omega) 1 B C (D+1) e f rfl (by omega) (by omega)
  · -- a = A+1
    rcases d with _ | D
    · -- d = 0
      rcases b with _ | B
      · -- b = 0: R3
        step fm
        rw [T_R3]
        exact IH (4*A+4*0+(c+3)+5*0) (by omega) A 0 (c+3) 0 (e+1) (f+1) rfl (by omega) (by omega)
      · rcases c with _ | C
        · -- c = 0: R3
          step fm
          rw [T_R3]
          exact IH (4*A+4*(B+1)+(0+3)+5*0) (by omega) A (B+1) (0+3) 0 (e+1) (f+1) rfl
            (by omega) (by omega)
        · -- R1
          step fm
          rw [T_R1]
          exact IH (4*(A+2)+4*B+C+5*0) (by omega) (A+2) B C 0 e f rfl (by omega) (by omega)
    · -- d = D+1
      rcases b with _ | B
      · -- b = 0: R2
        step fm
        rw [T_R2]
        exact IH (4*A+4*(0+2)+c+5*D) (by omega) A (0+2) c D (e+1) f rfl (by omega) (by omega)
      · rcases c with _ | C
        · -- c = 0: R2
          step fm
          rw [T_R2]
          exact IH (4*A+4*((B+1)+2)+0+5*D) (by omega) A ((B+1)+2) 0 D (e+1) f rfl
            (by omega) (by omega)
        · -- R1
          step fm
          rw [T_R1]
          exact IH (4*(A+2)+4*B+C+5*(D+1)) (by omega) (A+2) B C (D+1) e f rfl (by omega) (by omega)

/-- Canonical family, parameterized by `(E, g, F)`. -/
def Cf : ℕ × ℕ × ℕ → Q := fun ⟨E, g, F⟩ ↦ ⟨ F+1, 0, E+g+3,0, 0, E+1⟩

/-- The macro-cycle: one canonical state to the next. -/
theorem macroStep (E g F : ℕ) : (Cf ⟨E, g, F⟩) [fm]⊢⁺ Cf ⟨2*E+2, g+2, E+F+1⟩ := by
  simp only [Cf]
  have hA : (⟨ F+1, 0, E+g+3,0, 0, E+1⟩ : Q) [fm]⊢* ⟨ F+1, 0, E+g+3,0, E+1, 0⟩ := by
    have h := phaseA (E+1) (E+g+3) 0 (F+1)
    rw [show (0:ℕ) + (E+1) = E+1 from by ring] at h
    exact h
  have hR5 : (⟨ F+1, 0, E+g+3,0, E+1, 0⟩ : Q) [fm]⊢ ⟨ F, 0, E+g+3,1, E+1, 0⟩ := by rfl
  have hD := drain (4*1+4*0+(E+g+3)+5*(E+1)) 1 0 (E+g+3) (E+1) 0 F rfl (by omega) (by omega)
  rw [show (⟨ (E+F+1)+1, 0, (2*E+2)+(g+2)+3,0, 0, (2*E+2)+1⟩ : Q)
      = T 1 0 (E+g+3) (E+1) 0 F from by simp only [T, Prod.mk.injEq, true_and]; omega]
  exact stepStar_stepPlus_stepPlus hA (step_stepStar_stepPlus hR5 hD)

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := Cf ⟨0, 0, 0⟩) (by unfold c₀ Cf; execute fm 2)
  exact progress_nonhalt_simple Cf ⟨0, 0, 0⟩ (fun ⟨E, g, F⟩ ↦ ⟨⟨2*E+2, g+2, E+F+1⟩, macroStep E g F⟩)

end Sz23_694_unofficial_475
