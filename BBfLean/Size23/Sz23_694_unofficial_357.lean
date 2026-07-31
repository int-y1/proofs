import BBfLean.FM
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# sz23_694_unofficial #357: [5/18, 16/35, 77/2, 3/7, 14/11]

Vector representation:
```
-1 -2  1  0  0
 4  0 -1 -1  0
-1  0  0  1  1
 0  1  0 -1  0
 1  0  0  1 -1
```

This Fractran program doesn't halt.

## Orbit structure

Writing states as `(a,b,c,d,e)`, the orbit is a base-`10`/`12` odometer that
recurs through the canonical "reset" family `(0, B, 0, 0, E)` with `B` odd.  The
quantity `M = a+b+3c+d` is invariant except that rule `R5` increases it by `2`,
so it acts as a clean step counter; along the reset family `M = B`.  From a reset
`(0,B,0,0,E)` the machine performs `k = ⌊B/10⌋` "normal" digit steps
`(0,b,4c,0,e) ⊢⁺ (0,b-10,4(c+1),0,e-1)` (register `c`, always a multiple of `4`,
counts them), leaving `(0,R,4k,0,E-k)` with `R = B mod 10 ∈ {1,3,5,7,9}`.  A
"carry" then drains `c` back into a large `a` (each `R3,R2` pair adds `+3` to `a`),
which an `R3`-descent and an `R4`-drain convert into the next reset
`(0, B', 0, 0, E')` with `B' = B + 2 + 2k` and `E' = E + 15k + 3(R-1)/2 ≥ E`.
Thus `B` (and hence `M`) grows without bound (like `(6/5)ⁿ`), the invariant
`B ≤ E` is preserved, and the halting condition `a=d=e=0` is never met.

## What is proven

`runToReset` proves, by strong induction on `B`, that every reset state
`(0,B,0,0,E)` with `B` odd, `B ≥ 11`, `B ≤ E` reaches another such reset state,
so `progress_nonhalt` on that family (entered from `c₀` after a 92-step bootstrap)
gives a complete non-halting proof.

Author: Claude
Tokens used: 199018
-/

namespace Sz23_694_unofficial_357

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+2, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a+4, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+1, e+1⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a+1, b, c, d+1, e⟩
  | _ => none

/-- One `R3,R2` drain pair: moves one unit of `c` into `a` (`+3`) and `e` (`+1`). -/
theorem dpair (a C e : ℕ) : (⟨a+1,1,C+1,0,e⟩:Q) [fm]⊢⁺ ⟨a+4,1,C,0,e+1⟩ := by
  apply step_stepPlus_stepPlus (show (⟨a+1,1,C+1,0,e⟩:Q) [fm]⊢ ⟨a,1,C+1,1,e+1⟩ from rfl)
  exact step_stepPlus (show (⟨a,1,C+1,1,e+1⟩:Q) [fm]⊢ ⟨a+4,1,C,0,e+1⟩ from by cases a <;> rfl)

/-- Drain of `c`: `(a+1,1,C,0,e) ⊢* (a+1+3C,1,0,0,e+C)`. -/
theorem drain (C : ℕ) : ∀ a e, (⟨a+1,1,C,0,e⟩:Q) [fm]⊢* ⟨a+1+3*C,1,0,0,e+C⟩ := by
  induction' C with C ih <;> intro a e
  · rw [show a+1+3*0 = a+1 from by ring, Nat.add_zero]; exists 0
  · have p := dpair a C e
    have q := ih (a+3) (e+1)
    rw [show a+4 = a+3+1 from by ring] at p
    have h := stepPlus_stepStar_stepPlus p q
    rw [show a+3+1+3*C = a+1+3*(C+1) from by ring, show e+1+C = e+(C+1) from by ring] at h
    exact stepPlus_stepStar h

/-- `R3`-descent: drain `a` into `d` and `e`. -/
theorem descent (A : ℕ) : ∀ d E, (⟨A,1,0,d,E⟩:Q) [fm]⊢* ⟨0,1,0,d+A,E+A⟩ := by
  induction' A with A ih <;> intro d E
  · rw [Nat.add_zero, Nat.add_zero]; exists 0
  · have s : (⟨A+1,1,0,d,E⟩:Q) [fm]⊢ ⟨A,1,0,d+1,E+1⟩ := rfl
    have q := ih (d+1) (E+1)
    have h := stepStar_trans (step_stepStar s) q
    rw [show d+1+A = d+(A+1) from by ring, show E+1+A = E+(A+1) from by ring] at h
    exact h

/-- `R4`-drain: drain `d` into `b`. -/
theorem ddrain (d : ℕ) : ∀ b E, (⟨0,b,0,d,E⟩:Q) [fm]⊢* ⟨0,b+d,0,0,E⟩ := by
  induction' d with d ih <;> intro b E
  · rw [Nat.add_zero]; exists 0
  · have s : (⟨0,b,0,d+1,E⟩:Q) [fm]⊢ ⟨0,b+1,0,d,E⟩ := rfl
    have q := ih (b+1) E
    have h := stepStar_trans (step_stepStar s) q
    rw [show b+1+d = b+(d+1) from by ring] at h
    exact h

/-- Peak → reset: descent then `d`-drain. -/
theorem peakToReset (A E : ℕ) : (⟨A,1,0,0,E⟩:Q) [fm]⊢* ⟨0,A+1,0,0,E+A⟩ := by
  have h1 := descent A 0 E
  have h2 := ddrain A 1 (E+A)
  rw [Nat.zero_add] at h1
  have h := stepStar_trans h1 h2
  rw [show 1+A = A+1 from by ring] at h
  exact h

/-- Drain-start → reset: `(a+1,1,C,0,e) ⊢* (0, a+1+3C+1, 0, 0, e+C+(a+1+3C))`. -/
theorem drainToReset (a C e : ℕ) :
    (⟨a+1,1,C,0,e⟩:Q) [fm]⊢* ⟨0, a+1+3*C+1, 0, 0, e+C+(a+1+3*C)⟩ :=
  stepStar_trans (drain C a e) (peakToReset (a+1+3*C) (e+C))

/-- One normal digit step: `(0,B0+10,C,0,e+1) ⊢* (0,B0,C+4,0,e)`. -/
theorem normStep (B0 C e : ℕ) : (⟨0,B0+10,C,0,e+1⟩:Q) [fm]⊢* ⟨0,B0,C+4,0,e⟩ := by
  apply stepStar_trans (step_stepStar
    (show (⟨0,B0+10,C,0,e+1⟩:Q)[fm]⊢⟨1,B0+10,C,1,e⟩ from by cases C <;> rfl))
  apply stepStar_trans (step_stepStar (show (⟨1,B0+10,C,1,e⟩:Q)[fm]⊢⟨0,B0+8,C+1,1,e⟩ from rfl))
  apply stepStar_trans (step_stepStar (show (⟨0,B0+8,C+1,1,e⟩:Q)[fm]⊢⟨4,B0+8,C,0,e⟩ from rfl))
  apply stepStar_trans (step_stepStar (show (⟨4,B0+8,C,0,e⟩:Q)[fm]⊢⟨3,B0+6,C+1,0,e⟩ from rfl))
  apply stepStar_trans (step_stepStar (show (⟨3,B0+6,C+1,0,e⟩:Q)[fm]⊢⟨2,B0+4,C+2,0,e⟩ from rfl))
  apply stepStar_trans (step_stepStar (show (⟨2,B0+4,C+2,0,e⟩:Q)[fm]⊢⟨1,B0+2,C+3,0,e⟩ from rfl))
  exact step_stepStar (show (⟨1,B0+2,C+3,0,e⟩:Q)[fm]⊢⟨0,B0,C+4,0,e⟩ from rfl)

/-- Carry for `R = 1`. -/
theorem carry1 (c e : ℕ) :
    (⟨0,1,4*(c+1),0,e+1⟩:Q) [fm]⊢⁺ ⟨0,12*c+15,0,0,e+16*c+17⟩ := by
  have pref : (⟨0,1,4*(c+1),0,e+1⟩:Q) [fm]⊢⁺ ⟨5,1,4*c+3,0,e⟩ := by
    apply step_stepPlus_stepPlus (show (⟨0,1,4*(c+1),0,e+1⟩:Q)[fm]⊢⟨1,1,4*(c+1),1,e⟩ from rfl)
    exact step_stepPlus (show (⟨1,1,4*(c+1),1,e⟩:Q)[fm]⊢⟨5,1,4*c+3,0,e⟩ from rfl)
  have h := drainToReset 4 (4*c+3) e
  rw [show (4:ℕ)+1+3*(4*c+3)+1 = 12*c+15 from by ring,
      show e+(4*c+3)+((4:ℕ)+1+3*(4*c+3)) = e+16*c+17 from by ring] at h
  exact stepPlus_stepStar_stepPlus pref h

/-- Carry for `R = 3`. -/
theorem carry3 (c e : ℕ) :
    (⟨0,3,4*(c+1),0,e+1⟩:Q) [fm]⊢⁺ ⟨0,12*c+17,0,0,e+16*c+20⟩ := by
  have pref : (⟨0,3,4*(c+1),0,e+1⟩:Q) [fm]⊢⁺ ⟨4,1,4*c+4,0,e⟩ := by
    apply step_stepPlus_stepPlus (show (⟨0,3,4*(c+1),0,e+1⟩:Q)[fm]⊢⟨1,3,4*(c+1),1,e⟩ from rfl)
    apply step_stepPlus_stepPlus (show (⟨1,3,4*(c+1),1,e⟩:Q)[fm]⊢⟨0,1,4*c+5,1,e⟩ from rfl)
    exact step_stepPlus (show (⟨0,1,4*c+5,1,e⟩:Q)[fm]⊢⟨4,1,4*c+4,0,e⟩ from rfl)
  have h := drainToReset 3 (4*c+4) e
  rw [show (3:ℕ)+1+3*(4*c+4)+1 = 12*c+17 from by ring,
      show e+(4*c+4)+((3:ℕ)+1+3*(4*c+4)) = e+16*c+20 from by ring] at h
  exact stepPlus_stepStar_stepPlus pref h

/-- Carry for `R = 5`. -/
theorem carry5 (c e : ℕ) :
    (⟨0,5,4*(c+1),0,e+1⟩:Q) [fm]⊢⁺ ⟨0,12*c+19,0,0,e+16*c+23⟩ := by
  have pref : (⟨0,5,4*(c+1),0,e+1⟩:Q) [fm]⊢⁺ ⟨3,1,4*c+5,0,e⟩ := by
    apply step_stepPlus_stepPlus (show (⟨0,5,4*(c+1),0,e+1⟩:Q)[fm]⊢⟨1,5,4*(c+1),1,e⟩ from rfl)
    apply step_stepPlus_stepPlus (show (⟨1,5,4*(c+1),1,e⟩:Q)[fm]⊢⟨0,3,4*c+5,1,e⟩ from rfl)
    apply step_stepPlus_stepPlus (show (⟨0,3,4*c+5,1,e⟩:Q)[fm]⊢⟨4,3,4*c+4,0,e⟩ from rfl)
    exact step_stepPlus (show (⟨4,3,4*c+4,0,e⟩:Q)[fm]⊢⟨3,1,4*c+5,0,e⟩ from rfl)
  have h := drainToReset 2 (4*c+5) e
  rw [show (2:ℕ)+1+3*(4*c+5)+1 = 12*c+19 from by ring,
      show e+(4*c+5)+((2:ℕ)+1+3*(4*c+5)) = e+16*c+23 from by ring] at h
  exact stepPlus_stepStar_stepPlus pref h

/-- Carry for `R = 7`. -/
theorem carry7 (c e : ℕ) :
    (⟨0,7,4*(c+1),0,e+1⟩:Q) [fm]⊢⁺ ⟨0,12*c+21,0,0,e+16*c+26⟩ := by
  have pref : (⟨0,7,4*(c+1),0,e+1⟩:Q) [fm]⊢⁺ ⟨2,1,4*c+6,0,e⟩ := by
    apply step_stepPlus_stepPlus (show (⟨0,7,4*(c+1),0,e+1⟩:Q)[fm]⊢⟨1,7,4*(c+1),1,e⟩ from rfl)
    apply step_stepPlus_stepPlus (show (⟨1,7,4*(c+1),1,e⟩:Q)[fm]⊢⟨0,5,4*c+5,1,e⟩ from rfl)
    apply step_stepPlus_stepPlus (show (⟨0,5,4*c+5,1,e⟩:Q)[fm]⊢⟨4,5,4*c+4,0,e⟩ from rfl)
    apply step_stepPlus_stepPlus (show (⟨4,5,4*c+4,0,e⟩:Q)[fm]⊢⟨3,3,4*c+5,0,e⟩ from rfl)
    exact step_stepPlus (show (⟨3,3,4*c+5,0,e⟩:Q)[fm]⊢⟨2,1,4*c+6,0,e⟩ from rfl)
  have h := drainToReset 1 (4*c+6) e
  rw [show (1:ℕ)+1+3*(4*c+6)+1 = 12*c+21 from by ring,
      show e+(4*c+6)+((1:ℕ)+1+3*(4*c+6)) = e+16*c+26 from by ring] at h
  exact stepPlus_stepStar_stepPlus pref h

/-- Carry for `R = 9`. -/
theorem carry9 (c e : ℕ) :
    (⟨0,9,4*(c+1),0,e+1⟩:Q) [fm]⊢⁺ ⟨0,12*c+23,0,0,e+16*c+29⟩ := by
  have pref : (⟨0,9,4*(c+1),0,e+1⟩:Q) [fm]⊢⁺ ⟨1,1,4*c+7,0,e⟩ := by
    apply step_stepPlus_stepPlus (show (⟨0,9,4*(c+1),0,e+1⟩:Q)[fm]⊢⟨1,9,4*(c+1),1,e⟩ from rfl)
    apply step_stepPlus_stepPlus (show (⟨1,9,4*(c+1),1,e⟩:Q)[fm]⊢⟨0,7,4*c+5,1,e⟩ from rfl)
    apply step_stepPlus_stepPlus (show (⟨0,7,4*c+5,1,e⟩:Q)[fm]⊢⟨4,7,4*c+4,0,e⟩ from rfl)
    apply step_stepPlus_stepPlus (show (⟨4,7,4*c+4,0,e⟩:Q)[fm]⊢⟨3,5,4*c+5,0,e⟩ from rfl)
    apply step_stepPlus_stepPlus (show (⟨3,5,4*c+5,0,e⟩:Q)[fm]⊢⟨2,3,4*c+6,0,e⟩ from rfl)
    exact step_stepPlus (show (⟨2,3,4*c+6,0,e⟩:Q)[fm]⊢⟨1,1,4*c+7,0,e⟩ from rfl)
  have h := drainToReset 0 (4*c+7) e
  rw [show (0:ℕ)+1+3*(4*c+7)+1 = 12*c+23 from by ring,
      show e+(4*c+7)+((0:ℕ)+1+3*(4*c+7)) = e+16*c+29 from by ring] at h
  exact stepPlus_stepStar_stepPlus pref h

/-- Reset → reset macro (strong induction on `B`). -/
theorem runToReset : ∀ B, Odd B → ∀ c e, 11 ≤ B + 12*c → B + 4*c ≤ e →
    ∃ B' E', (⟨0,B,4*c,0,e⟩:Q) [fm]⊢⁺ ⟨0,B',0,0,E'⟩ ∧ Odd B' ∧ 11 ≤ B' ∧ B' ≤ E' := by
  intro B
  induction' B using Nat.strongRecOn with B ih
  intro hodd c e h1 h2
  by_cases hB : 11 ≤ B
  · obtain ⟨B0, rfl⟩ : ∃ B0, B = B0 + 10 := ⟨B - 10, by omega⟩
    obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    have hodd0 : Odd B0 := by rcases hodd with ⟨r, hr⟩; exact ⟨r - 5, by omega⟩
    obtain ⟨B', E', hstep, hoB', hB', hBE'⟩ :=
      ih B0 (by omega) hodd0 (c+1) e' (by omega) (by omega)
    refine ⟨B', E', ?_, hoB', hB', hBE'⟩
    have hns := normStep B0 (4*c) e'
    rw [show 4*c+4 = 4*(c+1) from by ring] at hns
    exact stepStar_stepPlus_stepPlus hns hstep
  · obtain ⟨r, rfl⟩ := hodd
    have hr : r ≤ 4 := by omega
    have hc : 1 ≤ c := by omega
    obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    interval_cases r
    · exact ⟨12*c'+15, e'+16*c'+17, carry1 c' e', ⟨6*c'+7, by ring⟩, by omega, by omega⟩
    · exact ⟨12*c'+17, e'+16*c'+20, carry3 c' e', ⟨6*c'+8, by ring⟩, by omega, by omega⟩
    · exact ⟨12*c'+19, e'+16*c'+23, carry5 c' e', ⟨6*c'+9, by ring⟩, by omega, by omega⟩
    · exact ⟨12*c'+21, e'+16*c'+26, carry7 c' e', ⟨6*c'+10, by ring⟩, by omega, by omega⟩
    · exact ⟨12*c'+23, e'+16*c'+29, carry9 c' e', ⟨6*c'+11, by ring⟩, by omega, by omega⟩

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨0,11,0,0,31⟩) (by execute fm 92)
  apply progress_nonhalt (fm := fm)
    (P := fun q ↦ ∃ B E, q = ⟨0,B,0,0,E⟩ ∧ Odd B ∧ 11 ≤ B ∧ B ≤ E)
  · rintro q ⟨B, E, rfl, hoB, hB, hBE⟩
    obtain ⟨B', E', hstep, hoB', hB', hBE'⟩ := runToReset B hoB 0 E (by omega) (by omega)
    refine ⟨⟨0,B',0,0,E'⟩, ⟨B', E', rfl, hoB', hB', hBE'⟩, ?_⟩
    simpa using hstep
  · exact ⟨11, 31, rfl, ⟨5, rfl⟩, by omega, by omega⟩

end Sz23_694_unofficial_357
