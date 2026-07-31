import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #376: [5/6, 2/385, 2401/2, 33/7, 4/3]

Vector representation:
```
-1 -1  1  0  0
 1  0 -1 -1 -1
-1  0  0  4  0
 0  1  0 -1  1
 2 -1  0  0  0
```

This Fractran program doesn't halt. The reachable orbit passes through canonical
states `(0,0,0,C,D)` with `C % 3 ∈ {1,2}`. From such a state, `R4` drains `d=C` into
`b` and `e` (giving `(0,C,0,0,D+C)`), then `R5,R1` super-rounds convert `b` into `c`
at ratio `2/3`, and a short residue-specific tail lands on `(a,0,c',4,E)` with `c'=2k`
(`r=1`) or `2k+1` (`r=2`) where `C=3k+r` and `E=D+C`. A final drain uses the invariant
`4a+3c+d` (conserved by `R2` and the `R3` refill of `d`): each `R2` moves one unit of
`c` into `a` while spending one `e`, and `R3` recycles `a` into `d`, ending at
`(0,0,0,C',D')`. Writing `C=3k+r`, this yields `C ↦ 6k+7` (`r=2`) or `6k+8` (`r=1`),
`D ↦ D+k+1`. In both cases the new residue is again in `{1,2}` (`r=2 ↦ 1`, `r=1 ↦ 2`),
so the residue alternates `1,2,1,2,…` and is never `0`; both `C` and `D` grow without
bound, so the machine never reaches a dead state. The orbit's first canonical state is
`(0,0,0,4,0)` (`C=4`).

Author: Claude
Tokens used: 96994
-/

namespace Sz23_694_unofficial_376

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c+1, d+1, e+1⟩ => some ⟨a+1, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+4, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+1, c, d, e+1⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a+2, b, c, d, e⟩
  | _ => none

/-! ## Elementary step lemmas (respecting rule priority) -/

/-- R1: `a,b ≥ 1`, transfer one unit `a,b → c`. -/
theorem s_R1 (a b c d e : ℕ) : ((a+1,b+1,c,d,e) : Q) [fm]⊢ (a,b,c+1,d,e) := rfl

/-- R2 (with `b = 0`): `c,d,e ≥ 1`, transfer one unit `c,d,e → a`. -/
theorem s_R2 (a c d e : ℕ) : ((a,0,c+1,d+1,e+1) : Q) [fm]⊢ (a+1,0,c,d,e) := by
  rcases a with _|a <;> rfl

/-- R3 with `c = 0`: `a ≥ 1`, `d += 4`. -/
theorem s_R3_c0 (a d e : ℕ) : ((a+1,0,0,d,e) : Q) [fm]⊢ (a,0,0,d+4,e) := rfl

/-- R3 with `d = 0`: `a ≥ 1`, `d := 4`. -/
theorem s_R3_d0 (a c e : ℕ) : ((a+1,0,c,0,e) : Q) [fm]⊢ (a,0,c,4,e) := by
  rcases c with _|c <;> rfl

/-- R4 (with `a = 0`, `c = 0`): `d ≥ 1`, transfer `d → b` and `e += 1`. -/
theorem s_R4 (b d e : ℕ) : ((0,b,0,d+1,e) : Q) [fm]⊢ (0,b+1,0,d,e+1) := rfl

/-- R5 (with `a = 0`, `d = 0`): `b ≥ 1`, `a += 2`. -/
theorem s_R5 (b c e : ℕ) : ((0,b+1,c,0,e) : Q) [fm]⊢ (2,b,c,0,e) := by
  rcases c with _|c <;> rfl

/-! ## Phase lemmas -/

/-- Phase A: `R4` drains `d` into `b` and `e` (needs `a = 0`, `c = 0`). -/
theorem phaseA : ∀ d b e, ((0,b,0,d,e) : Q) [fm]⊢* (0,b+d,0,0,e+d) := by
  intro d; induction' d with d ih <;> intro b e
  · rw [show b+0 = b from by ring, show e+0 = e from by ring]; finish
  · refine stepStar_trans (step_stepStar (s_R4 b d e)) ?_
    have h := ih (b+1) (e+1)
    rw [show b+(d+1) = (b+1)+d from by ring, show e+(d+1) = (e+1)+d from by ring]
    exact h

/-- Phase B super-round: `R5,R1,R1` converts 3 of `b` into 2 of `c`. -/
theorem superB (b c e : ℕ) : ((0,b+3,c,0,e) : Q) [fm]⊢* (0,b,c+2,0,e) := by
  refine stepStar_trans (step_stepStar (s_R5 (b+2) c e)) ?_
  refine stepStar_trans (step_stepStar (s_R1 1 (b+1) c 0 e)) ?_
  refine stepStar_trans (step_stepStar (s_R1 0 b (c+1) 0 e)) ?_
  finish

/-- Phase B: `q` super-rounds converting `b` into `c` (ratio `2/3`). -/
theorem phaseB_rounds : ∀ q b c e, ((0,b+3*q,c,0,e) : Q) [fm]⊢* (0,b,c+2*q,0,e) := by
  intro q; induction' q with q ih <;> intro b c e
  · rw [show b+3*0 = b from by ring, show c+2*0 = c from by ring]; finish
  · rw [show b+3*(q+1) = (b+3*q)+3 from by ring, show c+2*(q+1) = (c+2)+2*q from by ring]
    exact stepStar_trans (superB (b+3*q) c e) (ih b (c+2) e)

/-- Tail for residue `r = 2`: `b = 2` leftover becomes one more `c` and refills `d = 4`. -/
theorem tail2 (k E : ℕ) : ((0,2,2*k,0,E) : Q) [fm]⊢* (0,0,2*k+1,4,E) := by
  refine stepStar_trans (step_stepStar (s_R5 1 (2*k) E)) ?_
  refine stepStar_trans (step_stepStar (s_R1 1 0 (2*k) 0 E)) ?_
  refine stepStar_trans (step_stepStar (s_R3_d0 0 (2*k+1) E)) ?_
  finish

/-- Tail for residue `r = 1`: `b = 1` leftover leaves `a = 1` and refills `d = 4`. -/
theorem tail1 (k E : ℕ) : ((0,1,2*k,0,E) : Q) [fm]⊢* (1,0,2*k,4,E) := by
  refine stepStar_trans (step_stepStar (s_R5 0 (2*k) E)) ?_
  refine stepStar_trans (step_stepStar (s_R3_d0 1 (2*k) E)) ?_
  finish

/-- Final drain of remaining `a` (via `R3`, `c = 0`). -/
theorem drainA : ∀ a d e, ((a,0,0,d,e) : Q) [fm]⊢* (0,0,0,d+4*a,e) := by
  intro a; induction' a with a ih <;> intro d e
  · rw [show d+4*0 = d from by ring]; finish
  · refine stepStar_trans (step_stepStar (s_R3_c0 a d e)) ?_
    have h := ih (d+4) e
    rw [show d+4*(a+1) = (d+4)+4*a from by ring]
    exact h

/-- Main drain: the invariant `4a+3c+d` is conserved by `R2` and the `R3` refill of
`d`; each `R2` moves one `c` into `a` (spending one `e`), ending at `(0,0,0,4a+3c+d,e)`. -/
theorem drain : ∀ c a d e, (a ≥ 1 ∨ d ≥ 1) →
    ((a,0,c,d,e+c) : Q) [fm]⊢* (0,0,0,4*a+3*c+d,e) := by
  intro c; induction' c with c ih <;> intro a d e hpre
  · rw [show e+0 = e from by ring, show 4*a+3*0+d = d+4*a from by ring]
    exact drainA a d e
  · rcases d with _ | d
    · rcases hpre with ha | hd
      · obtain ⟨a', rfl⟩ : ∃ a', a = a'+1 := ⟨a-1, by omega⟩
        refine stepStar_trans (step_stepStar (s_R3_d0 a' (c+1) (e+(c+1)))) ?_
        rw [show e+(c+1) = (e+c)+1 from by ring]
        refine stepStar_trans (step_stepStar (s_R2 a' c 3 (e+c))) ?_
        have h := ih (a'+1) 3 e (by omega)
        rw [show 4*(a'+1)+3*(c+1)+0 = 4*(a'+1)+3*c+3 from by ring]
        exact h
      · exact absurd hd (by omega)
    · rw [show e+(c+1) = (e+c)+1 from by ring]
      refine stepStar_trans (step_stepStar (s_R2 a c d (e+c))) ?_
      have h := ih (a+1) d e (by omega)
      rw [show 4*a+3*(c+1)+(d+1) = 4*(a+1)+3*c+d from by ring]
      exact h

/-! ## Canonical → canonical macros, dispatched on `C mod 3` -/

/-- `C = 3k+2  ⟶  6k+7`, `D ⟶ D+k+1`. -/
theorem macro2 (k D : ℕ) : ((0,0,0,3*k+2,D) : Q) [fm]⊢⁺ (0,0,0,6*k+7,D+k+1) := by
  have hA := phaseA (3*k+2) 0 D
  rw [show (0:ℕ)+(3*k+2) = 3*k+2 from by ring, show D+(3*k+2) = D+3*k+2 from by ring] at hA
  have hB := phaseB_rounds k 2 0 (D+3*k+2)
  rw [show 2+3*k = 3*k+2 from by ring, show (0:ℕ)+2*k = 2*k from by ring] at hB
  have hT := tail2 k (D+3*k+2)
  have hD := drain (2*k+1) 0 4 (D+k+1) (Or.inr (by omega))
  rw [show (D+k+1)+(2*k+1) = D+3*k+2 from by ring,
      show 4*0+3*(2*k+1)+4 = 6*k+7 from by ring] at hD
  have chain : ((0,0,0,3*k+2,D) : Q) [fm]⊢* (0,0,0,6*k+7,D+k+1) :=
    stepStar_trans hA (stepStar_trans hB (stepStar_trans hT hD))
  exact stepStar_stepPlus chain (by intro h; simp only [Prod.mk.injEq] at h; omega)

/-- `C = 3k+1  ⟶  6k+8`, `D ⟶ D+k+1`. -/
theorem macro1 (k D : ℕ) : ((0,0,0,3*k+1,D) : Q) [fm]⊢⁺ (0,0,0,6*k+8,D+k+1) := by
  have hA := phaseA (3*k+1) 0 D
  rw [show (0:ℕ)+(3*k+1) = 3*k+1 from by ring, show D+(3*k+1) = D+3*k+1 from by ring] at hA
  have hB := phaseB_rounds k 1 0 (D+3*k+1)
  rw [show 1+3*k = 3*k+1 from by ring, show (0:ℕ)+2*k = 2*k from by ring] at hB
  have hT := tail1 k (D+3*k+1)
  have hD := drain (2*k) 1 4 (D+k+1) (Or.inl (by omega))
  rw [show (D+k+1)+2*k = D+3*k+1 from by ring,
      show 4*1+3*(2*k)+4 = 6*k+8 from by ring] at hD
  have chain : ((0,0,0,3*k+1,D) : Q) [fm]⊢* (0,0,0,6*k+8,D+k+1) :=
    stepStar_trans hA (stepStar_trans hB (stepStar_trans hT hD))
  exact stepStar_stepPlus chain (by intro h; simp only [Prod.mk.injEq] at h; omega)

/-! ## Main theorem -/

theorem nonhalt : ¬halts fm c₀ := by
  apply stepStar_not_halts_not_halts (c₂ := ((0,0,0,4,0) : Q)) (by execute fm 1)
  apply progress_nonhalt (fm := fm)
    (P := fun q ↦ ∃ C D, q = ((0,0,0,C,D) : Q) ∧ (C % 3 = 1 ∨ C % 3 = 2))
  · intro q hq
    obtain ⟨C, D, rfl, hC⟩ := hq
    rcases hC with h | h
    · obtain ⟨k, rfl⟩ : ∃ k, C = 3*k+1 := ⟨C/3, by omega⟩
      exact ⟨(0,0,0,6*k+8,D+k+1), ⟨6*k+8, D+k+1, rfl, Or.inr (by omega)⟩, macro1 k D⟩
    · obtain ⟨k, rfl⟩ : ∃ k, C = 3*k+2 := ⟨C/3, by omega⟩
      exact ⟨(0,0,0,6*k+7,D+k+1), ⟨6*k+7, D+k+1, rfl, Or.inl (by omega)⟩, macro2 k D⟩
  · exact ⟨4, 0, rfl, Or.inl (by omega)⟩

end Sz23_694_unofficial_376
