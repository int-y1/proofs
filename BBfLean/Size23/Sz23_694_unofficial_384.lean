import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #384: [5/6, 3/385, 2401/3, 22/7, 9/2]

Vector representation:
```
-1 -1  1  0  0
 0  1 -1 -1 -1
 0 -1  0  4  0
 1  0  0 -1  1
-1  2  0  0  0
```

This Fractran program doesn't halt. It is the `a ↔ b` register relabelling of #376.
The reachable orbit passes through canonical states `(0,0,0,C,D)` with `C % 3 ∈ {1,2}`.
From such a state, `R4` drains `d=C` into `a` and `e` (giving `(C,0,0,0,D+C)`), then
`R5,R1,R1` super-rounds convert `a` into `c` at ratio `2/3`, and a short residue-specific
tail lands on `(0,b',c',4,D+C)` with `c'=2k` (`r=1`) or `2k+1` (`r=2`) where `C=3k+r`.
A final drain uses the invariant `4b+3c+d` (conserved by `R2`, the `c,d,e → b` rule, and
the `R3` refill of `d`): each `R2` moves one unit of `c` into `b` while spending one `e`,
and `R3` recycles `b` into `d`, ending at `(0,0,0,C',D')`. Writing `C=3k+r`, this yields
`C ↦ 6k+7` (`r=2`) or `6k+8` (`r=1`), `D ↦ D+k+1`. In both cases the new residue is again
in `{1,2}` (`r=2 ↦ 1`, `r=1 ↦ 2`), so the residue alternates `1,2,1,2,…` and is never `0`;
both `C` and `D` grow without bound, so the machine never reaches a dead state. The orbit's
first canonical state is `(0,0,0,8,0)` (`C=8`).

Author: Claude
Tokens used: 82723
-/

namespace Sz23_694_unofficial_384

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b+1, c, d, e⟩ => some ⟨a, b, c+1, d, e⟩
  | ⟨a, b, c+1, d+1, e+1⟩ => some ⟨a, b+1, c, d, e⟩
  | ⟨a, b+1, c, d, e⟩ => some ⟨a, b, c, d+4, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a+1, b, c, d, e+1⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+2, c, d, e⟩
  | _ => none

/-! ## Elementary step lemmas (respecting rule priority) -/

/-- R1: `a,b ≥ 1`, transfer one unit `a,b → c`. -/
theorem s_R1 (a b c d e : ℕ) : ((a+1,b+1,c,d,e) : Q) [fm]⊢ (a,b,c+1,d,e) := rfl

/-- R2 (with `a = 0`): `c,d,e ≥ 1`, transfer one unit `c,d,e → b`. -/
theorem s_R2 (b c d e : ℕ) : ((0,b,c+1,d+1,e+1) : Q) [fm]⊢ (0,b+1,c,d,e) := rfl

/-- R3 with `c = 0` (and `a = 0`): `b ≥ 1`, `d += 4`. -/
theorem s_R3_c0 (b d e : ℕ) : ((0,b+1,0,d,e) : Q) [fm]⊢ (0,b,0,d+4,e) := rfl

/-- R3 with `d = 0` (and `a = 0`): `b ≥ 1`, `d := 4`. -/
theorem s_R3_d0 (b c e : ℕ) : ((0,b+1,c,0,e) : Q) [fm]⊢ (0,b,c,4,e) := by
  rcases c with _|c <;> rfl

/-- R4 (with `b = 0`, `c = 0`): `d ≥ 1`, transfer `d → a` and `e += 1`. -/
theorem s_R4 (a d e : ℕ) : ((a,0,0,d+1,e) : Q) [fm]⊢ (a+1,0,0,d,e+1) := by
  rcases a with _|a <;> rfl

/-- R5 (with `b = 0`, `d = 0`): `a ≥ 1`, `b += 2`. -/
theorem s_R5 (a c e : ℕ) : ((a+1,0,c,0,e) : Q) [fm]⊢ (a,2,c,0,e) := by
  rcases c with _|c <;> rfl

/-! ## Phase lemmas -/

/-- Phase A: `R4` drains `d` into `a` and `e` (needs `b = 0`, `c = 0`). -/
theorem phaseA : ∀ d a e, ((a,0,0,d,e) : Q) [fm]⊢* (a+d,0,0,0,e+d) := by
  intro d; induction' d with d ih <;> intro a e
  · rw [show a+0 = a from by ring, show e+0 = e from by ring]; finish
  · refine stepStar_trans (step_stepStar (s_R4 a d e)) ?_
    have h := ih (a+1) (e+1)
    rw [show a+(d+1) = (a+1)+d from by ring, show e+(d+1) = (e+1)+d from by ring]
    exact h

/-- Phase B super-round: `R5,R1,R1` converts 3 of `a` into 2 of `c`. -/
theorem superB (a c e : ℕ) : ((a+3,0,c,0,e) : Q) [fm]⊢* (a,0,c+2,0,e) := by
  refine stepStar_trans (step_stepStar (s_R5 (a+2) c e)) ?_
  refine stepStar_trans (step_stepStar (s_R1 (a+1) 1 c 0 e)) ?_
  refine stepStar_trans (step_stepStar (s_R1 a 0 (c+1) 0 e)) ?_
  finish

/-- Phase B: `q` super-rounds converting `a` into `c` (ratio `2/3`). -/
theorem phaseB_rounds : ∀ q a c e, ((a+3*q,0,c,0,e) : Q) [fm]⊢* (a,0,c+2*q,0,e) := by
  intro q; induction' q with q ih <;> intro a c e
  · rw [show a+3*0 = a from by ring, show c+2*0 = c from by ring]; finish
  · rw [show a+3*(q+1) = (a+3*q)+3 from by ring, show c+2*(q+1) = (c+2)+2*q from by ring]
    exact stepStar_trans (superB (a+3*q) c e) (ih a (c+2) e)

/-- Tail for residue `r = 2`: `a = 2` leftover becomes one more `c` and refills `d = 4`. -/
theorem tail2 (k E : ℕ) : ((2,0,2*k,0,E) : Q) [fm]⊢* (0,0,2*k+1,4,E) := by
  refine stepStar_trans (step_stepStar (s_R5 1 (2*k) E)) ?_
  refine stepStar_trans (step_stepStar (s_R1 0 1 (2*k) 0 E)) ?_
  refine stepStar_trans (step_stepStar (s_R3_d0 0 (2*k+1) E)) ?_
  finish

/-- Tail for residue `r = 1`: `a = 1` leftover leaves `b = 1` and refills `d = 4`. -/
theorem tail1 (k E : ℕ) : ((1,0,2*k,0,E) : Q) [fm]⊢* (0,1,2*k,4,E) := by
  refine stepStar_trans (step_stepStar (s_R5 0 (2*k) E)) ?_
  refine stepStar_trans (step_stepStar (s_R3_d0 1 (2*k) E)) ?_
  finish

/-- Final drain of remaining `b` (via `R3`, `c = 0`). -/
theorem drainB : ∀ b d e, ((0,b,0,d,e) : Q) [fm]⊢* (0,0,0,d+4*b,e) := by
  intro b; induction' b with b ih <;> intro d e
  · rw [show d+4*0 = d from by ring]; finish
  · refine stepStar_trans (step_stepStar (s_R3_c0 b d e)) ?_
    have h := ih (d+4) e
    rw [show d+4*(b+1) = (d+4)+4*b from by ring]
    exact h

/-- Main drain: the invariant `4b+3c+d` is conserved by `R2` and the `R3` refill of
`d`; each `R2` moves one `c` into `b` (spending one `e`), ending at `(0,0,0,4b+3c+d,e)`. -/
theorem drain : ∀ c b d e, (b ≥ 1 ∨ d ≥ 1) →
    ((0,b,c,d,e+c) : Q) [fm]⊢* (0,0,0,4*b+3*c+d,e) := by
  intro c; induction' c with c ih <;> intro b d e hpre
  · rw [show e+0 = e from by ring, show 4*b+3*0+d = d+4*b from by ring]
    exact drainB b d e
  · rcases d with _ | d
    · rcases hpre with hb | hd
      · obtain ⟨b', rfl⟩ : ∃ b', b = b'+1 := ⟨b-1, by omega⟩
        refine stepStar_trans (step_stepStar (s_R3_d0 b' (c+1) (e+(c+1)))) ?_
        rw [show e+(c+1) = (e+c)+1 from by ring]
        refine stepStar_trans (step_stepStar (s_R2 b' c 3 (e+c))) ?_
        have h := ih (b'+1) 3 e (by omega)
        rw [show 4*(b'+1)+3*(c+1)+0 = 4*(b'+1)+3*c+3 from by ring]
        exact h
      · exact absurd hd (by omega)
    · rw [show e+(c+1) = (e+c)+1 from by ring]
      refine stepStar_trans (step_stepStar (s_R2 b c d (e+c))) ?_
      have h := ih (b+1) d e (by omega)
      rw [show 4*b+3*(c+1)+(d+1) = 4*(b+1)+3*c+d from by ring]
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
  apply stepStar_not_halts_not_halts (c₂ := ((0,0,0,8,0) : Q)) (by execute fm 3)
  apply progress_nonhalt (fm := fm)
    (P := fun q ↦ ∃ C D, q = ((0,0,0,C,D) : Q) ∧ (C % 3 = 1 ∨ C % 3 = 2))
  · intro q hq
    obtain ⟨C, D, rfl, hC⟩ := hq
    rcases hC with h | h
    · obtain ⟨k, rfl⟩ : ∃ k, C = 3*k+1 := ⟨C/3, by omega⟩
      exact ⟨(0,0,0,6*k+8,D+k+1), ⟨6*k+8, D+k+1, rfl, Or.inr (by omega)⟩, macro1 k D⟩
    · obtain ⟨k, rfl⟩ : ∃ k, C = 3*k+2 := ⟨C/3, by omega⟩
      exact ⟨(0,0,0,6*k+7,D+k+1), ⟨6*k+7, D+k+1, rfl, Or.inl (by omega)⟩, macro2 k D⟩
  · exact ⟨8, 0, rfl, Or.inr (by omega)⟩

end Sz23_694_unofficial_384
