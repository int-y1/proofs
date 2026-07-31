import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #665: [9/35, 121/5, 10/33, 7/2, 135/7]

Vector representation:
```
 0  2 -1 -1  0
 0  0 -1  0  2
 1 -1  1  0 -1
-1  0  0  1  0
 0  3  1 -1  0
```

This Fractran program doesn't halt.

## Orbit structure

This machine has exactly the same five rules as the proven cluster member #660, but with
two rules swapped in the fraction order: #665 prefers consuming register `3` (rule
`⟨c+1⟩ ↦ ⟨e+2⟩`) over the `⟨b,e⟩ ↦ ⟨a,c⟩` rule. That priority flip does not change the
canonical family or the affine index map — the macro *table* ports verbatim — but it does
route the internal orbit through a different sequence of phases, so every phase lemma had
to be re-derived for #665's priority.

From `c₀` the orbit settles (after `465` steps) into the canonical family
`C n = (100·6ⁿ − 2, 0, 0, 0, 100·6ⁿ)` (only registers `1` and `5` nonzero). Each canonical
value maps to the next by `D ↦ 6D`, so the tracked register grows by a factor of `6` per
macro-step and the orbit escapes to infinity: the program does not halt. Each macro
`(A,0,0,0,E) ⊢⁺ (5A+E+8,0,0,0,5A+E+10)` factors through an `R4` drain of register `1` into
`4`, a diagonal `R1,R3` sweep that drains `min(d,e)`, a `R3,R2` drain that empties register
`2` back into `1` and `5`, and (in the second half) a `R5,R1` doubling sweep — all
re-derived directly against #665's rule order.

Author: Claude
Tokens used: 81407
-/

namespace Sz23_694_unofficial_665

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b, c, d, e+2⟩
  | ⟨a, b+1, c, d, e+1⟩ => some ⟨a+1, b, c+1, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+3, c+1, d, e⟩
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

/-! ## Generic phase lemmas for #665's rule order. -/

/-- `R4` drain of register `1` into register `4` (`b = 0`, `e` a spectator). -/
theorem drainA : ∀ k, ∀ d e, ((k,0,0,d,e):Q) [fm]⊢* (0,0,0,d+k,e) := by
  intro k; induction' k with k ih <;> intro d e
  · finish
  · step fm
    apply stepStar_trans (ih (d+1) e); ring_nf; finish

/-- `R4` drain of register `1` into register `4` (`e = 0`, `b` a spectator). -/
theorem drainA0 : ∀ k, ∀ b d, ((k,b,0,d,0):Q) [fm]⊢* (0,b,0,d+k,0) := by
  intro k; induction' k with k ih <;> intro b d
  · finish
  · step fm
    apply stepStar_trans (ih b (d+1)); ring_nf; finish

/-- Diagonal `R1,R3` sweep: drains `k` off both registers `4` and `5`. -/
theorem diag : ∀ k, ∀ a b d e, ((a,b,1,d+k,e+k):Q) [fm]⊢* (a+k,b+k,1,d,e) := by
  intro k; induction' k with k ih <;> intro a b d e
  · finish
  · step fm; step fm
    apply stepStar_trans (ih (a+1) (b+1) d e); ring_nf; finish

/-- `R3,R2` drain: empties register `2` into registers `1` and `5`. -/
theorem bdrain : ∀ b, ∀ a e, ((a,b,0,0,e+1):Q) [fm]⊢* (a+b,0,0,0,e+1+b) := by
  intro b; induction' b with b ih <;> intro a e
  · finish
  · step fm; step fm
    apply stepStar_trans (ih (a+1) (e+1)); ring_nf; finish

/-- `R5,R1` doubling sweep on register `4`. -/
theorem s51 : ∀ k, ∀ a b, ((0,b,0,a+2*k,0):Q) [fm]⊢* (0,b+5*k,0,a,0) := by
  intro k; induction' k with k ih <;> intro a b
  · finish
  · rw [show a+2*(k+1) = (a+2*k)+1+1 from by ring]
    step fm; step fm
    apply stepStar_trans (ih a (b+5)); ring_nf; finish

/-! ## The canonical family and macro `(n+8,…,n+10) ⊢⁺ (6n+58,…,6n+60)`. -/

theorem bigMacroStar (n : ℕ) :
    ((n+8,0,0,0,n+10):Q) [fm]⊢* (6*n+58,0,0,0,6*n+60) := by
  have h1 : ((n+8,0,0,0,n+10):Q) [fm]⊢* (0,0,0,n+8,n+10) :=
    cast_ss (drainA (n+8) 0 (n+10)) (by recon) (by recon)
  have h2 : ((0,0,0,n+8,n+10):Q) [fm]⊢* (0,3,1,n+7,n+10) := by
    step fm; finish
  have h3 : ((0,3,1,n+7,n+10):Q) [fm]⊢* (n+7,n+10,1,0,3) :=
    cast_ss (diag (n+7) 0 3 0 3) (by recon) (by recon)
  have h4 : ((n+7,n+10,1,0,3):Q) [fm]⊢* (n+7,n+10,0,0,5) := by
    step fm; finish
  have h5 : ((n+7,n+10,0,0,5):Q) [fm]⊢* (2*n+17,0,0,0,n+15) :=
    cast_ss (bdrain (n+10) (n+7) 4) (by recon) (by recon)
  have h6 : ((2*n+17,0,0,0,n+15):Q) [fm]⊢* (0,0,0,2*n+17,n+15) :=
    cast_ss (drainA (2*n+17) 0 (n+15)) (by recon) (by recon)
  have h7 : ((0,0,0,2*n+17,n+15):Q) [fm]⊢* (0,3,1,2*n+16,n+15) := by
    step fm; finish
  have h8 : ((0,3,1,2*n+16,n+15):Q) [fm]⊢* (n+15,n+18,1,n+1,0) :=
    cast_ss (diag (n+15) 0 3 (n+1) 0) (by recon) (by recon)
  have h9 : ((n+15,n+18,1,n+1,0):Q) [fm]⊢* (n+15,n+20,0,n,0) := by
    step fm; finish
  have h10 : ((n+15,n+20,0,n,0):Q) [fm]⊢* (0,n+20,0,2*n+15,0) :=
    cast_ss (drainA0 (n+15) (n+20) n) (by recon) (by recon)
  have h11 : ((0,n+20,0,2*n+15,0):Q) [fm]⊢* (0,6*n+55,0,1,0) :=
    cast_ss (s51 (n+7) 1 (n+20)) (by recon) (by recon)
  have h12 : ((0,6*n+55,0,1,0):Q) [fm]⊢* (0,6*n+58,1,0,0) := by
    step fm; finish
  have h13a : ((0,6*n+58,1,0,0):Q) [fm]⊢* (0,6*n+58,0,0,2) := by
    step fm; finish
  have h13b : ((0,6*n+58,0,0,2):Q) [fm]⊢* (6*n+58,0,0,0,6*n+60) :=
    cast_ss (bdrain (6*n+58) 0 1) (by recon) (by recon)
  apply stepStar_trans h1; apply stepStar_trans h2; apply stepStar_trans h3
  apply stepStar_trans h4; apply stepStar_trans h5; apply stepStar_trans h6
  apply stepStar_trans h7; apply stepStar_trans h8; apply stepStar_trans h9
  apply stepStar_trans h10; apply stepStar_trans h11; apply stepStar_trans h12
  exact stepStar_trans h13a h13b

theorem bigMacro (n : ℕ) :
    ((n+8,0,0,0,n+10):Q) [fm]⊢⁺ (6*n+58,0,0,0,6*n+60) := by
  apply stepStar_stepPlus (bigMacroStar n)
  intro h; simp only [Prod.mk.injEq] at h; omega

def C (n : ℕ) : Q := (100 * 6^n - 2, 0, 0, 0, 100 * 6^n)

theorem nonhalt : ¬halts fm c₀ := by
  have boot : c₀ [fm]⊢* ((98,0,0,0,100):Q) := by
    have b1 : c₀ [fm]⊢* ((22,0,0,9,20):Q) := by execute fm 155
    have b2 : ((22,0,0,9,20):Q) [fm]⊢* (21,77,1,0,21) := by execute fm 155
    have b3 : ((21,77,1,0,21):Q) [fm]⊢* (98,0,0,0,100) := by execute fm 155
    exact stepStar_trans b1 (stepStar_trans b2 b3)
  apply stepStar_not_halts_not_halts (c₂ := ((98,0,0,0,100):Q)) boot
  apply progress_nonhalt_simple (fm := fm) (C := C) (i₀ := 0)
  intro n
  refine ⟨n+1, ?_⟩
  have hge : 1 ≤ 6^n := Nat.one_le_pow _ _ (by norm_num)
  have hsucc : 100 * 6^(n+1) = 6 * (100 * 6^n) := by rw [pow_succ]; ring
  show ((100*6^n-2,0,0,0,100*6^n):Q) [fm]⊢⁺ ((100*6^(n+1)-2,0,0,0,100*6^(n+1)):Q)
  exact cast_sp (bigMacro (100*6^n - 10)) (by recon) (by recon)

end Sz23_694_unofficial_665
