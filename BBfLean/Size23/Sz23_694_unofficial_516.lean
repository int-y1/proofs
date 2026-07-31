import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #516: [7/30, 12/77, 11/2, 25/11, 154/5]

Vector representation:
```
-1 -1 -1  1  0
 2  1  0 -1 -1
-1  0  0  0  1
 0  0  2  0 -1
 1  0 -1  1  1
```

This Fractran program doesn't halt.

The orbit visits canonical states `(0, D, 0, 0, A)` with `A = D + 1 + s` for some
slack `s ≥ 0`, and the "size" register `D` evolves by the deterministic, strictly
increasing recurrence `D ↦ ⌊3D/2⌋ + 1`. This machine has the same five rules as
#513 but with the `11/2` ("`a → e`") and `12/77` ("`d,e → a²,b`") rules swapped in
priority, so `d,e → a²,b` now fires whenever `d,e ≥ 1`; the internal orbit is
therefore genuinely different from #513 and the phases were re-derived directly.
Each macro first drains `e` into `c` via `R4` (giving `c = 2A`), fires `R5`, then
repeatedly runs the super-round `R5,R1,Rde,R1,R1`, which drains `b = D` by 2 and `c`
by 4 while growing `d` by 3 per round. After ⌊D/2⌋ rounds a short residue-specific
opening plus a period-3 drain cycle empties the remaining `c`, and a final phase
transfers `d` into `b` (the size register) and then drains the leading register back
into `e`, landing on the next canonical state: even `D = 2k ↦ (0, 3k+1, 0, 0, 3k+3)`,
odd `D = 2k+1 ↦ (0, 3k+2, 0, 0, 3k+3)`. Since every canonical state maps totally to a
strictly larger canonical state, the machine never halts.

Author: Claude (Opus 4.8)
Tokens used: 134601
-/

namespace Sz23_694_unofficial_516

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c+1, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b, c, d+1, e+1⟩ => some ⟨a+2, b+1, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b, c+2, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a+1, b, c, d+1, e+1⟩
  | _ => none

/-! ## Robust single-step lemmas -/

/-- `R1` (first arm; fires for any successors). -/
theorem sR1 : ∀ a b c d e, (⟨a+1, b+1, c+1, d, e⟩ : Q) [fm]⊢ ⟨a, b, c, d+1, e⟩ := by
  intro a b c d e; rfl

/-- `R4` from a `a=d=0` state (drains one `e` into `c+2`). -/
theorem sR4 : ∀ b c e, (⟨0, b, c, 0, e+1⟩ : Q) [fm]⊢ ⟨0, b, c+2, 0, e⟩ := by
  intro b c e; rfl

/-- `R5` from a `a=e=0` state (robust to symbolic `d`). -/
theorem sR5 : ∀ b c d, (⟨0, b, c+1, d, 0⟩ : Q) [fm]⊢ ⟨1, b, c, d+1, 1⟩ := by
  intro b c d; rcases d with _ | d <;> rfl

/-- `Rde` (`d,e → a+2,b+1`) with `a=0`. -/
theorem sRdeA0 : ∀ b c d e, (⟨0, b, c, d+1, e+1⟩ : Q) [fm]⊢ ⟨2, b+1, c, d, e⟩ := by
  intro b c d e; rfl

/-- `Rde` with `b=0` (robust to symbolic `a`). -/
theorem sRdeB0 : ∀ a c d e, (⟨a, 0, c, d+1, e+1⟩ : Q) [fm]⊢ ⟨a+2, 1, c, d, e⟩ := by
  intro a c d e; rcases a with _ | a <;> rfl

/-- `Rde` with `c=0` (robust to symbolic `a,b`). -/
theorem sRdeC0 : ∀ a b d e, (⟨a, b, 0, d+1, e+1⟩ : Q) [fm]⊢ ⟨a+2, b+1, 0, d, e⟩ := by
  intro a b d e; rcases a with _ | a <;> rcases b with _ | b <;> rfl

/-- `R3` (`a → e`) from a `b=e=0` state (robust to symbolic `c,d`). -/
theorem sR3b0e0 : ∀ a c d, (⟨a+1, 0, c, d, 0⟩ : Q) [fm]⊢ ⟨a, 0, c, d, 1⟩ := by
  intro a c d; rcases c with _ | c <;> rcases d with _ | d <;> rfl

/-- `R3` from a `c=e=0` state (robust to symbolic `b,d`). -/
theorem sR3c0e0 : ∀ a b d, (⟨a+1, b, 0, d, 0⟩ : Q) [fm]⊢ ⟨a, b, 0, d, 1⟩ := by
  intro a b d; rcases b with _ | b <;> rcases d with _ | d <;> rfl

/-- `R3` from a `c=d=0` state (robust to symbolic `b,e`). -/
theorem sR3c0d0 : ∀ a b e, (⟨a+1, b, 0, 0, e⟩ : Q) [fm]⊢ ⟨a, b, 0, 0, e+1⟩ := by
  intro a b e; rcases b with _ | b <;> rcases e with _ | e <;> rfl

/-! ## Phase lemmas -/

/-- Phase R4: drain `e` into `c` (each unit of `e` adds 2 to `c`). -/
theorem phaseR4 : ∀ e b c, (⟨0, b, c, 0, e⟩ : Q) [fm]⊢* ⟨0, b, c + 2*e, 0, 0⟩ := by
  intro e
  induction' e with e ih <;> intro b c
  · finish
  · refine stepStar_trans (step_stepStar (sR4 b c e)) ?_
    rw [show c + 2*(e+1) = (c+2) + 2*e from by ring]
    exact ih b (c+2)

/-- One super-round `R5,R1,Rde,R1,R1`: drains `b` by 2, `c` by 4, grows `d` by 3. -/
theorem sr : ∀ b c d, (⟨0, b+2, c+4, d, 0⟩ : Q) [fm]⊢* ⟨0, b, c, d+3, 0⟩ := by
  intro b c d
  refine stepStar_trans (step_stepStar (sR5 (b+2) (c+3) d)) ?_
  refine stepStar_trans (step_stepStar (sR1 0 (b+1) (c+2) (d+1) 1)) ?_
  refine stepStar_trans (step_stepStar (sRdeA0 (b+1) (c+2) (d+1) 0)) ?_
  refine stepStar_trans (step_stepStar (sR1 1 (b+1) (c+1) (d+1) 0)) ?_
  exact step_stepStar (sR1 0 b c (d+2) 0)

/-- Bulk super-rounds: `j` rounds. -/
theorem bulk : ∀ j b c d, (⟨0, b+2*j, c+4*j, d, 0⟩ : Q) [fm]⊢* ⟨0, b, c, d+3*j, 0⟩ := by
  intro j
  induction' j with j ih <;> intro b c d
  · simp only [Nat.mul_zero, Nat.add_zero]; finish
  · rw [show b+2*(j+1) = (b+2*j)+2 from by ring, show c+4*(j+1) = (c+4*j)+4 from by ring,
        show d+3*(j+1) = (d+3)+3*j from by ring]
    exact stepStar_trans (sr (b+2*j) (c+4*j) d) (ih b c (d+3))

/-- Even opening `R5,Rde,R1`: `(0,0,c+2,d,0) ⊢* (2,0,c,d+1,0)`. -/
theorem evenOpen : ∀ c d, (⟨0, 0, c+2, d, 0⟩ : Q) [fm]⊢* ⟨2, 0, c, d+1, 0⟩ := by
  intro c d
  refine stepStar_trans (step_stepStar (sR5 0 (c+1) d)) ?_
  refine stepStar_trans (step_stepStar (sRdeB0 1 (c+1) d 0)) ?_
  exact step_stepStar (sR1 2 0 c d 0)

/-- Even `c`-drain cycle `R3,Rde,R1`: empties `c`, holding `(2,0,·,d+1,0)`. -/
theorem evenCdrain : ∀ c d, (⟨2, 0, c, d+1, 0⟩ : Q) [fm]⊢* ⟨2, 0, 0, d+1, 0⟩ := by
  intro c
  induction' c with c ih <;> intro d
  · finish
  · refine stepStar_trans (step_stepStar (sR3b0e0 1 (c+1) (d+1))) ?_
    refine stepStar_trans (step_stepStar (sRdeB0 1 (c+1) d 0)) ?_
    refine stepStar_trans (step_stepStar (sR1 2 0 c d 0)) ?_
    exact ih d

/-- Odd opening `R5,R1`: `(0,1,c+2,d,0) ⊢* (0,0,c,d+2,1)`. -/
theorem oddOpen : ∀ c d, (⟨0, 1, c+2, d, 0⟩ : Q) [fm]⊢* ⟨0, 0, c, d+2, 1⟩ := by
  intro c d
  refine stepStar_trans (step_stepStar (sR5 1 (c+1) d)) ?_
  exact step_stepStar (sR1 0 0 c (d+1) 1)

/-- Odd `c`-drain cycle `Rde,R1,R3`: empties `c`, holding `(0,0,·,d+1,1)`. -/
theorem oddCdrain : ∀ c d, (⟨0, 0, c, d+1, 1⟩ : Q) [fm]⊢* ⟨0, 0, 0, d+1, 1⟩ := by
  intro c
  induction' c with c ih <;> intro d
  · finish
  · refine stepStar_trans (step_stepStar (sRdeA0 0 (c+1) d 0)) ?_
    refine stepStar_trans (step_stepStar (sR1 1 0 c d 0)) ?_
    refine stepStar_trans (step_stepStar (sR3b0e0 0 c (d+1))) ?_
    exact ih d

/-- Final transfer `R3,Rde`: move `d` into `b` (each unit adds 1 to `a` and `b`). -/
theorem dtransfer : ∀ d a b, (⟨a+1, b, 0, d, 0⟩ : Q) [fm]⊢* ⟨a+1+d, b+d, 0, 0, 0⟩ := by
  intro d
  induction' d with d ih <;> intro a b
  · simp only [Nat.add_zero]; finish
  · refine stepStar_trans (step_stepStar (sR3c0e0 a b (d+1))) ?_
    refine stepStar_trans (step_stepStar (sRdeC0 a b d 0)) ?_
    rw [show a+1+(d+1) = (a+1)+1+d from by ring, show b+(d+1) = (b+1)+d from by ring]
    exact ih (a+1) (b+1)

/-- Final drain `R3`: drain the leading register into `e`. -/
theorem adrain : ∀ a b e, (⟨a, b, 0, 0, e⟩ : Q) [fm]⊢* ⟨0, b, 0, 0, e+a⟩ := by
  intro a
  induction' a with a ih <;> intro b e
  · simp only [Nat.add_zero]; finish
  · refine stepStar_trans (step_stepStar (sR3c0d0 a b e)) ?_
    rw [show e+(a+1) = (e+1)+a from by ring]
    exact ih b (e+1)

/-! ## Canonical→canonical macros -/

/-- Even-`D` macro: `(0,2k,0,0,2k+1+s) ⊢* (0,3k+1,0,0,3k+3)`. -/
theorem evenMacro : ∀ k s, (⟨0, 2*k, 0, 0, 2*k+1+s⟩ : Q) [fm]⊢* ⟨0, 3*k+1, 0, 0, 3*k+3⟩ := by
  intro k s
  have h1 := phaseR4 (2*k+1+s) (2*k) 0
  rw [show (0:ℕ)+2*(2*k+1+s) = (2+2*s)+4*k from by ring] at h1
  have h2 := bulk k 0 (2+2*s) 0
  rw [show (0:ℕ)+2*k = 2*k from by ring, show (0:ℕ)+3*k = 3*k from by ring] at h2
  have h3 := evenOpen (2*s) (3*k)
  rw [show 2*s+2 = 2+2*s from by ring] at h3
  have h4 := evenCdrain (2*s) (3*k)
  have h5 := dtransfer (3*k+1) 1 0
  rw [show 1+1+(3*k+1) = 3*k+3 from by ring, show (0:ℕ)+(3*k+1) = 3*k+1 from by ring] at h5
  have h6 := adrain (3*k+3) (3*k+1) 0
  rw [show (0:ℕ)+(3*k+3) = 3*k+3 from by ring] at h6
  exact stepStar_trans h1 (stepStar_trans h2 (stepStar_trans h3
    (stepStar_trans h4 (stepStar_trans h5 h6))))

/-- Odd-`D` macro: `(0,2k+1,0,0,2k+2+s) ⊢* (0,3k+2,0,0,3k+3)`. -/
theorem oddMacro : ∀ k s, (⟨0, 2*k+1, 0, 0, 2*k+2+s⟩ : Q) [fm]⊢* ⟨0, 3*k+2, 0, 0, 3*k+3⟩ := by
  intro k s
  have h1 := phaseR4 (2*k+2+s) (2*k+1) 0
  rw [show (0:ℕ)+2*(2*k+2+s) = (4+2*s)+4*k from by ring] at h1
  have h2 := bulk k 1 (4+2*s) 0
  rw [show 1+2*k = 2*k+1 from by ring, show (0:ℕ)+3*k = 3*k from by ring] at h2
  have h3 := oddOpen (2+2*s) (3*k)
  rw [show (2+2*s)+2 = 4+2*s from by ring] at h3
  have h4 := oddCdrain (2+2*s) (3*k+1)
  rw [show (3*k+1)+1 = 3*k+2 from by ring] at h4
  have h5 := sRdeA0 0 0 (3*k+1) 0
  rw [show (3*k+1)+1 = 3*k+2 from by ring] at h5
  have h6 := dtransfer (3*k+1) 1 1
  rw [show 1+1+(3*k+1) = 3*k+3 from by ring, show 1+(3*k+1) = 3*k+2 from by ring] at h6
  have h7 := adrain (3*k+3) (3*k+2) 0
  rw [show (0:ℕ)+(3*k+3) = 3*k+3 from by ring] at h7
  exact stepStar_trans h1 (stepStar_trans h2 (stepStar_trans h3 (stepStar_trans h4
    (stepStar_trans (step_stepStar h5) (stepStar_trans h6 h7)))))

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ⟨0, 1, 0, 0, 3⟩) (by execute fm 10)
  apply progress_nonhalt (fun q => ∃ D s, 1 ≤ D ∧ q = (⟨0, D, 0, 0, D+1+s⟩ : Q))
  · rintro q ⟨D, s, hD, rfl⟩
    obtain ⟨k, hk | hk⟩ : ∃ k, D = 2*k ∨ D = 2*k + 1 := ⟨D/2, by omega⟩
    · subst hk
      refine ⟨⟨0, 3*k+1, 0, 0, 3*k+3⟩, ⟨3*k+1, 1, by omega, rfl⟩, ?_⟩
      exact stepStar_stepPlus (evenMacro k s) (by intro h; simp only [Prod.mk.injEq] at h; omega)
    · subst hk
      refine ⟨⟨0, 3*k+2, 0, 0, 3*k+3⟩, ⟨3*k+2, 0, by omega, rfl⟩, ?_⟩
      exact stepStar_stepPlus (oddMacro k s) (by intro h; simp only [Prod.mk.injEq] at h; omega)
  · exact ⟨1, 1, by omega, rfl⟩

end Sz23_694_unofficial_516
