import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #191: [14/15, 9/77, 25/7, 11/2, 189/11]

Vector representation:
```
 1 -1 -1  1  0
 0  2  0 -1 -1
 0  0  2 -1  0
-1  0  0  0  1
 0  3  0  1 -1
```

This Fractran program doesn't halt.

## Orbit structure

From `c₀` the orbit settles (after `465` steps) into the canonical family
`C m = (2m+98, 0, 2m+100, 0, 0)` (only registers `1` and `3` nonzero). Each
canonical value maps to the next by `m ↦ 6m+250`, i.e. the tracked size register
grows by a factor of about `6` per macro-step, so the orbit escapes to infinity
and the program does not halt.

Each macro `C m ⊢⁺ C (6m+250)` decomposes into two digestions. Both start by
draining register `1` into register `5` (rule `R4`), then open register `4` with
`R5` and a triple `R1`; the bulk is an interleaved `R2,R1,R1` sweep that transfers
register `3` into `1`/`4`, followed by an `R2` sweep growing register `2`, an
`R3,R1,R1` sweep draining `2` back into `1`, and finally an `R3` drain refilling
register `3` for the next canonical state. The second digestion additionally
re-drains register `1` and runs an `R5,R2` sweep, reflecting the `c<a` vs `c>a`
alternation of the two half-steps `m ↦ (2m+?)` composed into the clean `m ↦ 6m+250`.

Author: Claude Opus 4.8
Tokens used: 186497
-/

namespace Sz23_694_unofficial_191

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b+1, c+1, d, e⟩ => some ⟨a+1, b, c, d+1, e⟩
  | ⟨a, b, c, d+1, e+1⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b, c+2, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d, e+1⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a, b+3, c, d+1, e⟩
  | _ => none

/-- Prove a `Q` tuple equality from componentwise equalities. -/
theorem qeq {a a' b b' c c' d d' e e' : ℕ}
    (ha : a=a') (hb : b=b') (hc : c=c') (hd : d=d') (he : e=e') :
    ((a,b,c,d,e):Q) = (a',b',c',d',e') := by subst ha hb hc hd he; rfl

/-- Reconcile two `Q` tuples that are componentwise equal (linear arithmetic). -/
macro "recon" : tactic =>
  `(tactic| exact qeq (by omega) (by omega) (by omega) (by omega) (by omega))

/-- Cast a `⊢*` fact along tuple equalities. -/
theorem cast_ss {X X' Y Y' : Q} (h : X [fm]⊢* Y) (hx : X' = X) (hy : Y = Y') :
    X' [fm]⊢* Y' := by subst hx; subst hy; exact h

/-- Cast a `⊢⁺` fact along tuple equalities. -/
theorem cast_sp {X X' Y Y' : Q} (h : X [fm]⊢⁺ Y) (hx : X' = X) (hy : Y = Y') :
    X' [fm]⊢⁺ Y' := by subst hx; subst hy; exact h

/-! ## Generic phase lemmas -/

/-- Drain register `1` into `5` via `R4` (valid while `b = 0`). -/
theorem adrainB0 : ∀ k, ∀ c e, ((k,0,c,0,e):Q) [fm]⊢* (0,0,c,0,e+k) := by
  intro k; induction' k with k ih <;> intro c e
  · finish
  · step fm
    apply stepStar_trans (ih c (e+1)); ring_nf; finish

/-- Drain register `1` into `5` via `R4` (valid while `c = 0`). -/
theorem adrainC0 : ∀ k, ∀ b e, ((k,b,0,0,e):Q) [fm]⊢* (0,b,0,0,e+k) := by
  intro k; induction' k with k ih <;> intro b e
  · finish
  · step fm
    apply stepStar_trans (ih b (e+1)); ring_nf; finish

/-- Opening: `R5` then three `R1`. -/
theorem opening : ∀ c e, ((0,0,c+3,0,e+1):Q) [fm]⊢* (3,0,c,4,e) := by
  intro c e
  step fm; step fm; step fm; step fm; finish

/-- Main sweep: rounds of `R2,R1,R1`, moving register `3` into `1`/`4`. -/
theorem mainround : ∀ k, ∀ A C D E, ((A,0,C+2*k,D+1,E+k):Q) [fm]⊢* (A+2*k,0,C,D+1+k,E) := by
  intro k; induction' k with k ih <;> intro A C D E
  · finish
  · rw [show C+2*(k+1) = (C+2*k)+1+1 from by ring, show E+(k+1) = (E+k)+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (A+2) C (D+1) E); ring_nf; finish

/-- `R2`-only sweep growing register `2` (valid while `c = 0`). -/
theorem r2drain : ∀ k, ∀ A B D E, ((A,B,0,D+k,E+k):Q) [fm]⊢* (A,B+2*k,0,D,E) := by
  intro k; induction' k with k ih <;> intro A B D E
  · finish
  · rw [show D+(k+1) = (D+k)+1 from by ring, show E+(k+1) = (E+k)+1 from by ring]
    step fm
    apply stepStar_trans (ih A (B+2) D E); ring_nf; finish

/-- `R3,R1,R1` sweep draining register `2` back into `1` (valid while `e = 0`). -/
theorem r3r1r1 : ∀ k, ∀ A B D, ((A,B+2*k,0,D+1,0):Q) [fm]⊢* (A+2*k,B,0,D+1+k,0) := by
  intro k; induction' k with k ih <;> intro A B D
  · finish
  · rw [show B+2*(k+1) = (B+2*k)+1+1 from by ring]
    step fm; step fm; step fm
    apply stepStar_trans (ih (A+2) B (D+1)); ring_nf; finish

/-- `R3` drain of register `4` into `3` (valid while `b = 0`, `e = 0`). -/
theorem r3drain : ∀ k, ∀ A C, ((A,0,C,k,0):Q) [fm]⊢* (A,0,C+2*k,0,0) := by
  intro k; induction' k with k ih <;> intro A C
  · finish
  · step fm
    apply stepStar_trans (ih A (C+2)); ring_nf; finish

/-- `R5,R2` sweep growing register `2` (valid while `a = 0`, `c = 0`). -/
theorem r5r2 : ∀ k, ∀ B E, ((0,B,0,0,E+2*k):Q) [fm]⊢* (0,B+5*k,0,0,E) := by
  intro k; induction' k with k ih <;> intro B E
  · finish
  · rw [show E+2*(k+1) = (E+2*k)+1+1 from by ring]
    step fm; step fm
    apply stepStar_trans (ih (B+5) E); ring_nf; finish

/-! ## The canonical macro -/

theorem bigMacroStar (m : ℕ) :
    ((2*m+98,0,2*m+100,0,0):Q) [fm]⊢* (12*m+598,0,12*m+600,0,0) := by
  -- S0 -> S1
  have h1 : ((2*m+98,0,2*m+100,0,0):Q) [fm]⊢* (0,0,2*m+100,0,2*m+98) :=
    cast_ss (adrainB0 (2*m+98) (2*m+100) 0) (by recon) (by recon)
  -- S1 -> S2
  have h2 : ((0,0,2*m+100,0,2*m+98):Q) [fm]⊢* (3,0,2*m+97,4,2*m+97) :=
    cast_ss (opening (2*m+97) (2*m+97)) (by recon) (by recon)
  -- S2 -> S3
  have h3 : ((3,0,2*m+97,4,2*m+97):Q) [fm]⊢* (2*m+99,0,1,m+52,m+49) :=
    cast_ss (mainround (m+48) 3 1 3 (m+49)) (by recon) (by recon)
  -- S3 -> S4 (R2)
  have h4 : ((2*m+99,0,1,m+52,m+49):Q) [fm]⊢* (2*m+99,2,1,m+51,m+48) := by
    step fm; finish
  -- S4 -> S5 (R1)
  have h5 : ((2*m+99,2,1,m+51,m+48):Q) [fm]⊢* (2*m+100,1,0,m+52,m+48) := by
    step fm; finish
  -- S5 -> S6
  have h6 : ((2*m+100,1,0,m+52,m+48):Q) [fm]⊢* (2*m+100,2*m+97,0,4,0) :=
    cast_ss (r2drain (m+48) (2*m+100) 1 4 0) (by recon) (by recon)
  -- S6 -> S7
  have h7 : ((2*m+100,2*m+97,0,4,0):Q) [fm]⊢* (4*m+196,1,0,m+52,0) :=
    cast_ss (r3r1r1 (m+48) (2*m+100) 1 3) (by recon) (by recon)
  -- S7 -> S8 (R3)
  have h8 : ((4*m+196,1,0,m+52,0):Q) [fm]⊢* (4*m+196,1,2,m+51,0) := by
    step fm; finish
  -- S8 -> S9 (R1)
  have h9 : ((4*m+196,1,2,m+51,0):Q) [fm]⊢* (4*m+197,0,1,m+52,0) := by
    step fm; finish
  -- S9 -> S10
  have h10 : ((4*m+197,0,1,m+52,0):Q) [fm]⊢* (4*m+197,0,2*m+105,0,0) :=
    cast_ss (r3drain (m+52) (4*m+197) 1) (by recon) (by recon)
  -- S10 -> S11
  have h11 : ((4*m+197,0,2*m+105,0,0):Q) [fm]⊢* (0,0,2*m+105,0,4*m+197) :=
    cast_ss (adrainB0 (4*m+197) (2*m+105) 0) (by recon) (by recon)
  -- S11 -> S12
  have h12 : ((0,0,2*m+105,0,4*m+197):Q) [fm]⊢* (3,0,2*m+102,4,4*m+196) :=
    cast_ss (opening (2*m+102) (4*m+196)) (by recon) (by recon)
  -- S12 -> S13
  have h13 : ((3,0,2*m+102,4,4*m+196):Q) [fm]⊢* (2*m+105,0,0,m+55,3*m+145) :=
    cast_ss (mainround (m+51) 3 0 3 (3*m+145)) (by recon) (by recon)
  -- S13 -> S14
  have h14 : ((2*m+105,0,0,m+55,3*m+145):Q) [fm]⊢* (2*m+105,2*m+110,0,0,2*m+90) :=
    cast_ss (r2drain (m+55) (2*m+105) 0 0 (2*m+90)) (by recon) (by recon)
  -- S14 -> S15
  have h15 : ((2*m+105,2*m+110,0,0,2*m+90):Q) [fm]⊢* (0,2*m+110,0,0,4*m+195) :=
    cast_ss (adrainC0 (2*m+105) (2*m+110) (2*m+90)) (by recon) (by recon)
  -- S15 -> S16
  have h16 : ((0,2*m+110,0,0,4*m+195):Q) [fm]⊢* (0,12*m+595,0,0,1) :=
    cast_ss (r5r2 (2*m+97) (2*m+110) 1) (by recon) (by recon)
  -- S16 -> S17 (R5)
  have h17 : ((0,12*m+595,0,0,1):Q) [fm]⊢* (0,12*m+598,0,1,0) := by
    step fm; finish
  -- S17 -> S18
  have h18 : ((0,12*m+598,0,1,0):Q) [fm]⊢* (12*m+598,0,0,6*m+300,0) :=
    cast_ss (r3r1r1 (6*m+299) 0 0 0) (by recon) (by recon)
  -- S18 -> S19
  have h19 : ((12*m+598,0,0,6*m+300,0):Q) [fm]⊢* (12*m+598,0,12*m+600,0,0) :=
    cast_ss (r3drain (6*m+300) (12*m+598) 0) (by recon) (by recon)
  exact stepStar_trans h1 (stepStar_trans h2 (stepStar_trans h3 (stepStar_trans h4
    (stepStar_trans h5 (stepStar_trans h6 (stepStar_trans h7 (stepStar_trans h8
    (stepStar_trans h9 (stepStar_trans h10 (stepStar_trans h11 (stepStar_trans h12
    (stepStar_trans h13 (stepStar_trans h14 (stepStar_trans h15 (stepStar_trans h16
    (stepStar_trans h17 (stepStar_trans h18 h19)))))))))))))))))

theorem bigMacro (m : ℕ) :
    ((2*m+98,0,2*m+100,0,0):Q) [fm]⊢⁺ (12*m+598,0,12*m+600,0,0) :=
  stepStar_stepPlus (bigMacroStar m) (by intro h; injection h with h1 _; omega)

def C (m : ℕ) : Q := (2*m+98, 0, 2*m+100, 0, 0)

theorem nonhalt : ¬halts fm c₀ := by
  have b1 : c₀ [fm]⊢* ((5,2,10,4,12):Q) := by execute fm 90
  have b2 : ((5,2,10,4,12):Q) [fm]⊢* (2,1,18,3,30) := by execute fm 90
  have b3 : ((2,1,18,3,30):Q) [fm]⊢* (1,97,1,1,0) := by execute fm 90
  have b4 : ((1,97,1,1,0):Q) [fm]⊢* (61,37,1,31,0) := by execute fm 90
  have b5 : ((61,37,1,31,0):Q) [fm]⊢* (98,0,70,15,0) := by execute fm 90
  have b6 : ((98,0,70,15,0):Q) [fm]⊢* (98,0,100,0,0) := by execute fm 15
  apply stepStar_not_halts_not_halts (c₂ := ((98,0,100,0,0):Q))
    (stepStar_trans b1 (stepStar_trans b2 (stepStar_trans b3
      (stepStar_trans b4 (stepStar_trans b5 b6)))))
  apply progress_nonhalt_simple (fm := fm) (C := C) (i₀ := 0)
  intro m
  refine ⟨6*m+250, ?_⟩
  show ((2*m+98,0,2*m+100,0,0):Q) [fm]⊢⁺ ((2*(6*m+250)+98,0,2*(6*m+250)+100,0,0):Q)
  exact cast_sp (bigMacro m) rfl (by recon)

end Sz23_694_unofficial_191
