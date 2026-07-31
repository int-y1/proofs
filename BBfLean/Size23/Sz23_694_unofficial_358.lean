import BBfLean.FM
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# sz23_694_unofficial #358: [5/18, 77/2, 16/35, 3/7, 14/11]

Vector representation:
```
-1 -2  1  0  0
-1  0  0  1  1
 4  0 -1 -1  0
 0  1  0 -1  0
 1  0  0  1 -1
```

This Fractran program doesn't halt.

## Orbit structure

Writing states as `(a,b,c,d,e)`, this machine is the priority-swapped sibling of
#357: rules `R2 = (a+1 ↦ d+1,e+1)` and `R3 = (c+1,d+1 ↦ a+4)` trade places, so
now the `a`-drain `R2` outranks the `c,d`-drain `R3`.  The quantity
`M = a+b+3c+d` is still invariant except that `R5` increases it by `2`, so it acts
as a clean step counter; along the recurring "reset" family `(0,B,0,0,E)` (with `B`
odd) it equals `B`.  Despite the different low-level path, the reset→reset macro is
*identical* to #357: from `(0,B,0,0,E)` the machine performs `k = ⌊B/10⌋` base-10
digit steps `(0,b,4c,0,e) ⊢⁺ (0,b-10,4(c+1),0,e-1)`, then a carry that drains `c`
back into `b` (each `R3` unit becomes `+3` to `d`, `+4` to `e`, and finally `R4`
pours `d` into `b`), yielding `(0,B',0,0,E')` with `B' = B + 2 + 2k` and
`E' = E + 15k + 3(R-1)/2 ≥ E`, where `R = B mod 10 ∈ {1,3,5,7,9}`.  Thus `B` (hence
`M`) grows without bound (like `(6/5)ⁿ`), the invariant `B ≤ E` is preserved, and
the halting condition `a=d=e=0` is never met.

## What is proven

`runToReset` proves, by strong induction on `B`, that every reset state
`(0,B,0,0,E)` with `B` odd, `B ≥ 11`, `B ≤ E` reaches another such reset state, so
`progress_nonhalt` on that family (entered from `c₀` after a 92-step bootstrap)
gives a complete non-halting proof.

Author: Claude
Tokens used: 113609
-/

namespace Sz23_694_unofficial_358

def Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+2, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+1, e+1⟩
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a+4, b, c, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a+1, b, c, d+1, e⟩
  | _ => none

/-- `R2`-drain: with `b = 1`, drain `a` into `d` and `e`. -/
theorem adrain : ∀ A K d e, (⟨A,1,K,d,e⟩:Q) [fm]⊢* ⟨0,1,K,d+A,e+A⟩ := by
  intro A; induction' A with A ih <;> intro K d e
  · rw [Nat.add_zero, Nat.add_zero]; exists 0
  · have s : (⟨A+1,1,K,d,e⟩:Q) [fm]⊢ ⟨A,1,K,d+1,e+1⟩ := rfl
    have h := stepStar_trans (step_stepStar s) (ih K (d+1) (e+1))
    rw [show d+1+A = d+(A+1) from by ring, show e+1+A = e+(A+1) from by ring] at h
    exact h

/-- Drain of `c`: each unit becomes `+3` to `d`, `+4` to `e` (via `R3` then `R2×4`). -/
theorem cdrain : ∀ K d e, (⟨0,1,K,d+1,e⟩:Q) [fm]⊢* ⟨0,1,0,d+1+3*K,e+4*K⟩ := by
  intro K; induction' K with K ih <;> intro d e
  · rw [show d+1+3*0 = d+1 from by ring, show e+4*0 = e from by ring]; exists 0
  · have s : (⟨0,1,K+1,d+1,e⟩:Q) [fm]⊢ ⟨4,1,K,d,e⟩ := rfl
    have p := stepStar_trans (step_stepStar s) (adrain 4 K d e)
    -- p : (0,1,K+1,d+1,e) ⊢* (0,1,K,d+4,e+4)
    rw [show d+4 = (d+3)+1 from by ring] at p
    have h := stepStar_trans p (ih (d+3) (e+4))
    rw [show (d+3)+1+3*K = d+1+3*(K+1) from by ring,
        show (e+4)+4*K = e+4*(K+1) from by ring] at h
    exact h

/-- `R4`-drain: drain `d` into `b`. -/
theorem bdrain : ∀ d b E, (⟨0,b,0,d,E⟩:Q) [fm]⊢* ⟨0,b+d,0,0,E⟩ := by
  intro d; induction' d with d ih <;> intro b E
  · rw [Nat.add_zero]; exists 0
  · have s : (⟨0,b,0,d+1,E⟩:Q) [fm]⊢ ⟨0,b+1,0,d,E⟩ := rfl
    have h := stepStar_trans (step_stepStar s) (ih (b+1) E)
    rw [show b+1+d = b+(d+1) from by ring] at h
    exact h

/-- Prefix for `R = 1`. -/
theorem pref1 (K e : ℕ) : (⟨0,1,K,0,e+1⟩:Q) [fm]⊢⁺ ⟨0,1,K,1+1,e+1⟩ := by
  apply step_stepPlus_stepPlus (show (⟨0,1,K,0,e+1⟩:Q)[fm]⊢⟨1,1,K,1,e⟩ from by cases K <;> rfl)
  exact step_stepPlus (show (⟨1,1,K,1,e⟩:Q)[fm]⊢⟨0,1,K,1+1,e+1⟩ from rfl)

/-- Prefix for `R = 3`. -/
theorem pref3 (K e : ℕ) : (⟨0,3,K,0,e+1⟩:Q) [fm]⊢⁺ ⟨0,1,K,3+1,e+4⟩ := by
  apply step_stepStar_stepPlus (show (⟨0,3,K,0,e+1⟩:Q)[fm]⊢⟨1,3,K,1,e⟩ from by cases K <;> rfl)
  apply stepStar_trans (step_stepStar (show (⟨1,3,K,1,e⟩:Q)[fm]⊢⟨0,1,K+1,1,e⟩ from rfl))
  apply stepStar_trans (step_stepStar (show (⟨0,1,K+1,1,e⟩:Q)[fm]⊢⟨4,1,K,0,e⟩ from rfl))
  have h := adrain 4 K 0 e
  rw [show (0:ℕ)+4 = 3+1 from by ring] at h
  exact h

/-- Prefix for `R = 5`. -/
theorem pref5 (K e : ℕ) : (⟨0,5,K,0,e+1⟩:Q) [fm]⊢⁺ ⟨0,1,K+1,2+1,e+3⟩ := by
  apply step_stepStar_stepPlus (show (⟨0,5,K,0,e+1⟩:Q)[fm]⊢⟨1,5,K,1,e⟩ from by cases K <;> rfl)
  apply stepStar_trans (step_stepStar (show (⟨1,5,K,1,e⟩:Q)[fm]⊢⟨0,3,K+1,1,e⟩ from rfl))
  apply stepStar_trans (step_stepStar (show (⟨0,3,K+1,1,e⟩:Q)[fm]⊢⟨4,3,K,0,e⟩ from rfl))
  apply stepStar_trans (step_stepStar (show (⟨4,3,K,0,e⟩:Q)[fm]⊢⟨3,1,K+1,0,e⟩ from rfl))
  have h := adrain 3 (K+1) 0 e
  rw [show (0:ℕ)+3 = 2+1 from by ring] at h
  exact h

/-- Prefix for `R = 7`. -/
theorem pref7 (K e : ℕ) : (⟨0,7,K,0,e+1⟩:Q) [fm]⊢⁺ ⟨0,1,K+2,1+1,e+2⟩ := by
  apply step_stepStar_stepPlus (show (⟨0,7,K,0,e+1⟩:Q)[fm]⊢⟨1,7,K,1,e⟩ from by cases K <;> rfl)
  apply stepStar_trans (step_stepStar (show (⟨1,7,K,1,e⟩:Q)[fm]⊢⟨0,5,K+1,1,e⟩ from rfl))
  apply stepStar_trans (step_stepStar (show (⟨0,5,K+1,1,e⟩:Q)[fm]⊢⟨4,5,K,0,e⟩ from rfl))
  apply stepStar_trans (step_stepStar (show (⟨4,5,K,0,e⟩:Q)[fm]⊢⟨3,3,K+1,0,e⟩ from rfl))
  apply stepStar_trans (step_stepStar (show (⟨3,3,K+1,0,e⟩:Q)[fm]⊢⟨2,1,K+2,0,e⟩ from rfl))
  have h := adrain 2 (K+2) 0 e
  rw [show (0:ℕ)+2 = 1+1 from by ring] at h
  exact h

/-- Prefix for `R = 9`. -/
theorem pref9 (K e : ℕ) : (⟨0,9,K,0,e+1⟩:Q) [fm]⊢⁺ ⟨0,1,K+3,0+1,e+1⟩ := by
  apply step_stepPlus_stepPlus (show (⟨0,9,K,0,e+1⟩:Q)[fm]⊢⟨1,9,K,1,e⟩ from by cases K <;> rfl)
  apply step_stepPlus_stepPlus (show (⟨1,9,K,1,e⟩:Q)[fm]⊢⟨0,7,K+1,1,e⟩ from rfl)
  apply step_stepPlus_stepPlus (show (⟨0,7,K+1,1,e⟩:Q)[fm]⊢⟨4,7,K,0,e⟩ from rfl)
  apply step_stepPlus_stepPlus (show (⟨4,7,K,0,e⟩:Q)[fm]⊢⟨3,5,K+1,0,e⟩ from rfl)
  apply step_stepPlus_stepPlus (show (⟨3,5,K+1,0,e⟩:Q)[fm]⊢⟨2,3,K+2,0,e⟩ from rfl)
  apply step_stepPlus_stepPlus (show (⟨2,3,K+2,0,e⟩:Q)[fm]⊢⟨1,1,K+3,0,e⟩ from rfl)
  exact step_stepPlus (show (⟨1,1,K+3,0,e⟩:Q)[fm]⊢⟨0,1,K+3,0+1,e+1⟩ from rfl)

/-- Carry for `R = 1`. -/
theorem carry1 (c e : ℕ) :
    (⟨0,1,4*(c+1),0,e+1⟩:Q) [fm]⊢⁺ ⟨0,12*c+15,0,0,e+16*c+17⟩ := by
  have h := stepStar_trans (cdrain (4*(c+1)) 1 (e+1))
    (bdrain (1+1+3*(4*(c+1))) 1 ((e+1)+4*(4*(c+1))))
  rw [show 1+(1+1+3*(4*(c+1))) = 12*c+15 from by ring,
      show (e+1)+4*(4*(c+1)) = e+16*c+17 from by ring] at h
  exact stepPlus_stepStar_stepPlus (pref1 (4*(c+1)) e) h

/-- Carry for `R = 3`. -/
theorem carry3 (c e : ℕ) :
    (⟨0,3,4*(c+1),0,e+1⟩:Q) [fm]⊢⁺ ⟨0,12*c+17,0,0,e+16*c+20⟩ := by
  have h := stepStar_trans (cdrain (4*(c+1)) 3 (e+4))
    (bdrain (3+1+3*(4*(c+1))) 1 ((e+4)+4*(4*(c+1))))
  rw [show 1+(3+1+3*(4*(c+1))) = 12*c+17 from by ring,
      show (e+4)+4*(4*(c+1)) = e+16*c+20 from by ring] at h
  exact stepPlus_stepStar_stepPlus (pref3 (4*(c+1)) e) h

/-- Carry for `R = 5`. -/
theorem carry5 (c e : ℕ) :
    (⟨0,5,4*(c+1),0,e+1⟩:Q) [fm]⊢⁺ ⟨0,12*c+19,0,0,e+16*c+23⟩ := by
  have h := stepStar_trans (cdrain (4*(c+1)+1) 2 (e+3))
    (bdrain (2+1+3*(4*(c+1)+1)) 1 ((e+3)+4*(4*(c+1)+1)))
  rw [show 1+(2+1+3*(4*(c+1)+1)) = 12*c+19 from by ring,
      show (e+3)+4*(4*(c+1)+1) = e+16*c+23 from by ring] at h
  exact stepPlus_stepStar_stepPlus (pref5 (4*(c+1)) e) h

/-- Carry for `R = 7`. -/
theorem carry7 (c e : ℕ) :
    (⟨0,7,4*(c+1),0,e+1⟩:Q) [fm]⊢⁺ ⟨0,12*c+21,0,0,e+16*c+26⟩ := by
  have h := stepStar_trans (cdrain (4*(c+1)+2) 1 (e+2))
    (bdrain (1+1+3*(4*(c+1)+2)) 1 ((e+2)+4*(4*(c+1)+2)))
  rw [show 1+(1+1+3*(4*(c+1)+2)) = 12*c+21 from by ring,
      show (e+2)+4*(4*(c+1)+2) = e+16*c+26 from by ring] at h
  exact stepPlus_stepStar_stepPlus (pref7 (4*(c+1)) e) h

/-- Carry for `R = 9`. -/
theorem carry9 (c e : ℕ) :
    (⟨0,9,4*(c+1),0,e+1⟩:Q) [fm]⊢⁺ ⟨0,12*c+23,0,0,e+16*c+29⟩ := by
  have h := stepStar_trans (cdrain (4*(c+1)+3) 0 (e+1))
    (bdrain (0+1+3*(4*(c+1)+3)) 1 ((e+1)+4*(4*(c+1)+3)))
  rw [show 1+(0+1+3*(4*(c+1)+3)) = 12*c+23 from by ring,
      show (e+1)+4*(4*(c+1)+3) = e+16*c+29 from by ring] at h
  exact stepPlus_stepStar_stepPlus (pref9 (4*(c+1)) e) h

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

end Sz23_694_unofficial_358
