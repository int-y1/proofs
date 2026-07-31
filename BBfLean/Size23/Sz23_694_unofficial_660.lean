import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #660: [9/35, 10/33, 121/5, 7/2, 135/7]

Vector representation:
```
 0  2 -1 -1  0
 1 -1  1  0 -1
 0  0 -1  0  2
-1  0  0  1  0
 0  3  1 -1  0
```

This Fractran program doesn't halt.

## Orbit structure

This machine is a pure register relabelling of the proven cluster member #632: the
permutation `σ : (a,b,c,d,e) ↦ (e,b,c,a,d)` conjugates the two steppers exactly, i.e.
`fm₆₆₀ ∘ σ = σ ∘ fm₆₃₂` as total functions. Every phase and macro lemma therefore ports
verbatim by applying `σ` positionally to every register tuple; only the bootstrap has to
be re-derived, because the two machines start from the same state `(1,0,0,0,0)` which is
not related by `σ` (so #660 runs a genuinely different concrete orbit up to the first
canonical state).

From `c₀` the orbit settles (after `465` steps) into the canonical family
`C n = (100·6ⁿ − 2, 0, 0, 0, 100·6ⁿ)` (only registers `1` and `5` nonzero — the `σ`-image
of #632's `(0,0,0,D,D−2)`). Each canonical value maps to the next by `D ↦ 6D`, so the
tracked register grows by a factor of `6` per macro-step and the orbit escapes to
infinity: the program does not halt. Each macro `C n ⊢⁺ C (n+1)` factors through the
same register-transfer chains as #632 (an `R4` drain, the interleaved `R1,R2` sweeps, an
`R5,R1` doubling sweep, and the parity-split `drainB` sweep), relabelled by `σ`.

Author: Claude
Tokens used: 70546
-/

namespace Sz23_694_unofficial_660

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a, b, c+1, d+1, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b+1, c, d, e+1⟩ => some ⟨a+1, b, c+1, d, e⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b, c, d, e+2⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b, c, d+1, e⟩
  | ⟨a, b, c, d+1, e⟩ => some ⟨a, b+3, c+1, d, e⟩
  | _ => none

/-- Prove a `Q` tuple equality from componentwise equalities. -/
theorem qeq {a a' b b' c c' d d' e e' : ℕ}
    (ha : a=a') (hb : b=b') (hc : c=c') (hd : d=d') (he : e=e') :
    ((e,b,c,a,d):Q) = (e',b',c',a',d') := by subst ha hb hc hd he; rfl

/-- Reconcile two `Q` tuples that are componentwise equal (linear arithmetic). -/
macro "recon" : tactic =>
  `(tactic| exact qeq (by omega) (by omega) (by omega) (by omega) (by omega))

/-- Cast a `⊢*` fact along tuple equalities. -/
theorem cast_ss {X X' Y Y' : Q} (h : X [fm]⊢* Y) (hx : X' = X) (hy : Y = Y') :
    X' [fm]⊢* Y' := by subst hx; subst hy; exact h

/-- Cast a `⊢⁺` fact along tuple equalities. -/
theorem cast_sp {X X' Y Y' : Q} (h : X [fm]⊢⁺ Y) (hx : X' = X) (hy : Y = Y') :
    X' [fm]⊢⁺ Y' := by subst hx; subst hy; exact h

/-! ## Generic phase lemmas ported from #632 via `σ : (a,b,c,d,e) ↦ (e,b,c,a,d)`. -/

theorem rdB0 : ∀ k, ∀ a d, ((k,0,0,a,d):Q) [fm]⊢* (0,0,0,a+k,d) := by
  intro k; induction' k with k ih <;> intro a d
  · finish
  · step fm
    apply stepStar_trans (ih (a+1) d); ring_nf; finish

theorem rdD0 : ∀ k, ∀ a b, ((k,b,0,a,0):Q) [fm]⊢* (0,b,0,a+k,0) := by
  intro k; induction' k with k ih <;> intro a b
  · finish
  · step fm
    apply stepStar_trans (ih (a+1) b); ring_nf; finish

theorem unit13 (A b d e : ℕ) : ((e,b,1,A+1,d+1):Q) [fm]⊢* (e+1,b+1,1,A,d) := by
  step fm; step fm; finish

theorem s13 : ∀ k, ∀ a b d e, ((e,b,1,a+k,d+k):Q) [fm]⊢* (e+k,b+k,1,a,d) := by
  intro k; induction' k with k ih <;> intro a b d e
  · finish
  · refine stepStar_trans (cast_ss (unit13 (a+k) b (d+k) e) (by recon) rfl) ?_
    exact cast_ss (ih a (b+1) d (e+1)) rfl (by recon)

theorem s51 : ∀ k, ∀ a b, ((0,b,0,a+2*k,0):Q) [fm]⊢* (0,b+5*k,0,a,0) := by
  intro k; induction' k with k ih <;> intro a b
  · finish
  · rw [show a+2*(k+1) = (a+2*k)+1+1 from by ring]
    step fm; step fm
    apply stepStar_trans (ih a (b+5)); ring_nf; finish

theorem s21drain : ∀ d, ∀ b c e, ((e,b+d,c,0,d):Q) [fm]⊢* (e+d,b,c+d,0,0) := by
  intro d; induction' d with d ih <;> intro b c e
  · finish
  · rw [show b+(d+1) = (b+d)+1 from by ring]
    step fm
    apply stepStar_trans (ih b (c+1) (e+1)); ring_nf; finish

theorem cdrain : ∀ c, ∀ d e, ((e,0,c,0,d):Q) [fm]⊢* (e,0,0,0,d+2*c) := by
  intro c; induction' c with c ih <;> intro d e
  · finish
  · step fm
    apply stepStar_trans (ih (d+2) e); ring_nf; finish

theorem round3 (b c e : ℕ) : ((e,b+2,c+1,0,0):Q) [fm]⊢* (e+2,b,c+2,0,0) := by
  step fm; step fm; step fm; finish

theorem roundK : ∀ k, ∀ b c e, ((e,2*k+b,c+1,0,0):Q) [fm]⊢* (e+2*k,b,c+1+k,0,0) := by
  intro k; induction' k with k ih <;> intro b c e
  · exact cast_ss (show ((e,b,c+1,0,0):Q) [fm]⊢* (e,b,c+1,0,0) from by finish)
      (by recon) (by recon)
  · apply stepStar_trans (cast_ss (round3 (2*k+b) c e) (by recon) rfl)
    exact cast_ss (ih b (c+1) (e+2)) (by recon) (by recon)

theorem tail1 (c e : ℕ) : ((e,1,c+1,0,0):Q) [fm]⊢* (e+1,0,0,0,2*c+3) := by
  step fm; step fm; step fm
  exact cast_ss (cdrain c 3 (e+1)) rfl (by recon)

theorem drainB : ∀ b c e, ((e,b,c+1,0,0):Q) [fm]⊢* (e+b,0,0,0,b+2*c+2) := by
  intro b c e
  obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' b
  · subst hk
    apply stepStar_trans (cast_ss (roundK k 0 c e) (by recon) rfl)
    exact cast_ss (cdrain (c+1+k) 0 (e+2*k)) rfl (by recon)
  · subst hk
    apply stepStar_trans (cast_ss (roundK k 1 c e) (by recon) rfl)
    exact cast_ss (tail1 (c+k) (e+2*k)) (by recon) (by recon)

/-! ## The canonical regions and macro `P(D) ⊢⁺ P(6D)`, with `D = n+10`. -/

theorem region1 (n : ℕ) : ((n+7,n+10,1,0,3):Q) [fm]⊢* (2*n+17,0,0,0,n+15) := by
  apply stepStar_trans (cast_ss (s21drain 3 (n+7) 1 (n+7)) (by recon) rfl)
  exact cast_ss (drainB (n+7) 3 (n+10)) (by recon) (by recon)

theorem region2 (n : ℕ) : ((0,6*n+58,1,0,0):Q) [fm]⊢* (6*n+58,0,0,0,6*n+60) := by
  exact cast_ss (drainB (6*n+58) 0 0) (by recon) (by recon)

theorem bigMacroStar (n : ℕ) :
    ((n+8,0,0,0,n+10):Q) [fm]⊢* (6*n+58,0,0,0,6*n+60) := by
  have h1 : ((n+8,0,0,0,n+10):Q) [fm]⊢* (0,0,0,n+8,n+10) :=
    cast_ss (rdB0 (n+8) 0 (n+10)) (by recon) (by recon)
  have h2 : ((0,0,0,n+8,n+10):Q) [fm]⊢* (0,3,1,n+7,n+10) := by
    step fm; finish
  have h3 : ((0,3,1,n+7,n+10):Q) [fm]⊢* (n+7,n+10,1,0,3) :=
    cast_ss (s13 (n+7) 0 3 3 0) (by recon) (by recon)
  have h4 : ((n+7,n+10,1,0,3):Q) [fm]⊢* (2*n+17,0,0,0,n+15) := region1 n
  have h6 : ((2*n+17,0,0,0,n+15):Q) [fm]⊢* (0,0,0,2*n+17,n+15) :=
    cast_ss (rdB0 (2*n+17) 0 (n+15)) (by recon) (by recon)
  have h7 : ((0,0,0,2*n+17,n+15):Q) [fm]⊢* (0,3,1,2*n+16,n+15) := by
    step fm; finish
  have h8 : ((0,3,1,2*n+16,n+15):Q) [fm]⊢* (n+15,n+18,1,n+1,0) :=
    cast_ss (s13 (n+15) (n+1) 3 0 0) (by recon) (by recon)
  have h9 : ((n+15,n+18,1,n+1,0):Q) [fm]⊢* (n+15,n+20,0,n,0) := by
    step fm; finish
  have h10 : ((n+15,n+20,0,n,0):Q) [fm]⊢* (0,n+20,0,2*n+15,0) :=
    cast_ss (rdD0 (n+15) n (n+20)) (by recon) (by recon)
  have h11 : ((0,n+20,0,2*n+15,0):Q) [fm]⊢* (0,6*n+55,0,1,0) :=
    cast_ss (s51 (n+7) 1 (n+20)) (by recon) (by recon)
  have h12 : ((0,6*n+55,0,1,0):Q) [fm]⊢* (0,6*n+58,1,0,0) := by
    step fm; finish
  have h13 : ((0,6*n+58,1,0,0):Q) [fm]⊢* (6*n+58,0,0,0,6*n+60) := region2 n
  apply stepStar_trans h1; apply stepStar_trans h2; apply stepStar_trans h3
  apply stepStar_trans h4; apply stepStar_trans h6; apply stepStar_trans h7
  apply stepStar_trans h8; apply stepStar_trans h9; apply stepStar_trans h10
  apply stepStar_trans h11; exact stepStar_trans h12 h13

theorem bigMacro (n : ℕ) :
    ((n+8,0,0,0,n+10):Q) [fm]⊢⁺ (6*n+58,0,0,0,6*n+60) := by
  apply stepStar_stepPlus (bigMacroStar n)
  intro h; simp only [Prod.mk.injEq] at h; omega

def C (n : ℕ) : Q := (100 * 6^n - 2, 0, 0, 0, 100 * 6^n)

theorem nonhalt : ¬halts fm c₀ := by
  have boot : c₀ [fm]⊢* ((98,0,0,0,100):Q) := by
    have b1 : c₀ [fm]⊢* ((22,0,0,9,20):Q) := by execute fm 155
    have b2 : ((22,0,0,9,20):Q) [fm]⊢* (28,70,15,0,0) := by execute fm 155
    have b3 : ((28,70,15,0,0):Q) [fm]⊢* (98,0,0,0,100) := by execute fm 155
    exact stepStar_trans b1 (stepStar_trans b2 b3)
  apply stepStar_not_halts_not_halts (c₂ := ((98,0,0,0,100):Q)) boot
  apply progress_nonhalt_simple (fm := fm) (C := C) (i₀ := 0)
  intro n
  refine ⟨n+1, ?_⟩
  have hge : 1 ≤ 6^n := Nat.one_le_pow _ _ (by norm_num)
  have hsucc : 100 * 6^(n+1) = 6 * (100 * 6^n) := by rw [pow_succ]; ring
  show ((100*6^n-2,0,0,0,100*6^n):Q) [fm]⊢⁺ ((100*6^(n+1)-2,0,0,0,100*6^(n+1)):Q)
  exact cast_sp (bigMacro (100*6^n - 10)) (by recon) (by recon)

end Sz23_694_unofficial_660
