import BBfLean.FM
import Mathlib.Tactic.Ring

/-!
# sz23_694_unofficial #632: [9/10, 55/21, 49/5, 2/11, 135/2]

Vector representation:
```
-1  2 -1  0  0
 0 -1  1 -1  1
 0  0 -1  2  0
 1  0  0  0 -1
-1  3  1  0  0
```

This Fractran program doesn't halt.

## Orbit structure

This machine shares its rule set with the proven cluster member #623 exactly, but
with the fractions `55/21` and `49/5` swapped in the ordering. Since these two rules
compete precisely when registers `2`, `3`, and `4` are all positive, the swap flips
their *priority* and the internal dynamics of the growth sweeps are genuinely
different (the conjugacy would be the identity, yet `fm₆₃₂` and `fm₆₂₃` differ on those
states). From `c₀` the orbit still settles (after `464` steps) into the same canonical
family `C n = (0,0,0,D,D-2)` with `D = 100·6ⁿ` (only registers `4` and `5` nonzero),
and each canonical value maps to the next by `D ↦ 6D`, so the tracked register grows
by a factor of `6` per macro-step and the orbit escapes to infinity: the program does
not halt.

Each macro `C n ⊢⁺ C (n+1)` factors through the secondary state `S(D)=(0,0,0,D+5,2D-3)`.
The register-transfer chains (`R4` drains, the interleaved `R1,R5` sweep `s13`, and the
`R5,R1` doubling sweep `s51`) port verbatim from #623. What changes are the two `s23`
sweeps: because `55/21` now outranks `49/5`, the sweep repeatedly fires `55/21` whenever
register `4` is positive (moving `2→3` and `4→5`), refilling register `4` by `2` via
`49/5` only when it empties. Net over the phase the "size" register `4` still ends at
`D+5` (resp. `6D`) while register `5` (the counter `2D-3`, always odd) doubles-plus-one,
so the orbit forever avoids the machine's only halting configuration.

Author: Claude
Tokens used: 110156
-/

namespace Sz23_694_unofficial_632

abbrev Q := ℕ × ℕ × ℕ × ℕ × ℕ
def c₀ : Q := ⟨1, 0, 0, 0, 0⟩
def fm : Q → Option Q := fun q ↦ match q with
  | ⟨a+1, b, c+1, d, e⟩ => some ⟨a, b+2, c, d, e⟩
  | ⟨a, b+1, c, d+1, e⟩ => some ⟨a, b, c+1, d, e+1⟩
  | ⟨a, b, c+1, d, e⟩ => some ⟨a, b, c, d+2, e⟩
  | ⟨a, b, c, d, e+1⟩ => some ⟨a+1, b, c, d, e⟩
  | ⟨a+1, b, c, d, e⟩ => some ⟨a, b+3, c+1, d, e⟩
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

/-! ## Generic phase lemmas ported from #623 (identical micro-steps). -/

/-- `R4` drain of register `5` into `1` (valid while `b = c = 0`). -/
theorem rdB0 : ∀ k, ∀ a d, ((a,0,0,d,k):Q) [fm]⊢* (a+k,0,0,d,0) := by
  intro k; induction' k with k ih <;> intro a d
  · finish
  · step fm
    apply stepStar_trans (ih (a+1) d); ring_nf; finish

/-- `R4` drain of register `5` into `1` (valid while `c = d = 0`). -/
theorem rdD0 : ∀ k, ∀ a b, ((a,b,0,0,k):Q) [fm]⊢* (a+k,b,0,0,0) := by
  intro k; induction' k with k ih <;> intro a b
  · finish
  · step fm
    apply stepStar_trans (ih (a+1) b); ring_nf; finish

/-- One `R1,R2` round (kept generic in a bare head variable so the match reduces). -/
theorem unit13 (A b d e : ℕ) : ((A+1,b,1,d+1,e):Q) [fm]⊢* (A,b+1,1,d,e+1) := by
  step fm; step fm; finish

/-- Interleaved `R1,R2` sweep transferring register `4` into `2`/`5` (keeps `c = 1`). -/
theorem s13 : ∀ k, ∀ a b d e, ((a+k,b,1,d+k,e):Q) [fm]⊢* (a,b+k,1,d,e+k) := by
  intro k; induction' k with k ih <;> intro a b d e
  · finish
  · refine stepStar_trans (cast_ss (unit13 (a+k) b (d+k) e) (by recon) rfl) ?_
    exact cast_ss (ih a (b+1) d (e+1)) rfl (by recon)

/-- `R5,R1` sweep draining register `1` by `2` while growing `2` by `5` per round. -/
theorem s51 : ∀ k, ∀ a b, ((a+2*k,b,0,0,0):Q) [fm]⊢* (a,b+5*k,0,0,0) := by
  intro k; induction' k with k ih <;> intro a b
  · finish
  · rw [show a+2*(k+1) = (a+2*k)+1+1 from by ring]
    step fm; step fm
    apply stepStar_trans (ih a (b+5)); ring_nf; finish

/-! ## New phase lemmas for #632 (the `55/21 > 49/5` priority sweeps). -/

/-- `R2` drain of register `4` into `3`/`5` (valid while `a = 0`, `b ≥ d`). -/
theorem s21drain : ∀ d, ∀ b c e, ((0,b+d,c,d,e):Q) [fm]⊢* (0,b,c+d,0,e+d) := by
  intro d; induction' d with d ih <;> intro b c e
  · finish
  · rw [show b+(d+1) = (b+d)+1 from by ring]
    step fm
    apply stepStar_trans (ih b (c+1) (e+1)); ring_nf; finish

/-- Drain register `3` into `4` by `R3` (valid while `a = b = 0`). -/
theorem cdrain : ∀ c, ∀ d e, ((0,0,c,d,e):Q) [fm]⊢* (0,0,0,d+2*c,e) := by
  intro c; induction' c with c ih <;> intro d e
  · finish
  · step fm
    apply stepStar_trans (ih (d+2) e); ring_nf; finish

/-- One super-round `R3,R2,R2`: consume `2` of register `2`, grow `3` by `1`, `5` by `2`. -/
theorem round3 (b c e : ℕ) : ((0,b+2,c+1,0,e):Q) [fm]⊢* (0,b,c+2,0,e+2) := by
  step fm; step fm; step fm; finish

/-- Iterated `round3`: consume `2k` of register `2`, grow `3` by `k`, `5` by `2k`. -/
theorem roundK : ∀ k, ∀ b c e, ((0,2*k+b,c+1,0,e):Q) [fm]⊢* (0,b,c+1+k,0,e+2*k) := by
  intro k; induction' k with k ih <;> intro b c e
  · exact cast_ss (show ((0,b,c+1,0,e):Q) [fm]⊢* (0,b,c+1,0,e) from by finish)
      (by recon) (by recon)
  · apply stepStar_trans (cast_ss (round3 (2*k+b) c e) (by recon) rfl)
    exact cast_ss (ih b (c+1) (e+2)) (by recon) (by recon)

/-- Odd tail: with `b = 1` left, finish the sweep. -/
theorem tail1 (c e : ℕ) : ((0,1,c+1,0,e):Q) [fm]⊢* (0,0,0,2*c+3,e+1) := by
  step fm; step fm; step fm
  exact cast_ss (cdrain c 3 (e+1)) rfl (by recon)

/-- The full `s23`-type sweep for #632: drain register `2` (parity split). -/
theorem drainB : ∀ b c e, ((0,b,c+1,0,e):Q) [fm]⊢* (0,0,0,b+2*c+2,e+b) := by
  intro b c e
  obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' b
  · subst hk
    apply stepStar_trans (cast_ss (roundK k 0 c e) (by recon) rfl)
    exact cast_ss (cdrain (c+1+k) 0 (e+2*k)) rfl (by recon)
  · subst hk
    apply stepStar_trans (cast_ss (roundK k 1 c e) (by recon) rfl)
    exact cast_ss (tail1 (c+k) (e+2*k)) (by recon) (by recon)

/-! ## The canonical regions and macro `P(D) ⊢⁺ P(6D)`, with `D = n+10`. -/

/-- `P(D) ⊢* S(D)`: the first sweep (`d = 3` present, drained by `R2` then `drainB`). -/
theorem region1 (n : ℕ) : ((0,n+10,1,3,n+7):Q) [fm]⊢* (0,0,0,n+15,2*n+17) := by
  apply stepStar_trans (cast_ss (s21drain 3 (n+7) 1 (n+7)) (by recon) rfl)
  exact cast_ss (drainB (n+7) 3 (n+10)) (by recon) (by recon)

/-- The closing sweep `(0,6n+58,1,0,0) ⊢* P(6D)`. -/
theorem region2 (n : ℕ) : ((0,6*n+58,1,0,0):Q) [fm]⊢* (0,0,0,6*n+60,6*n+58) := by
  exact cast_ss (drainB (6*n+58) 0 0) (by recon) (by recon)

theorem bigMacroStar (n : ℕ) :
    ((0,0,0,n+10,n+8):Q) [fm]⊢* (0,0,0,6*n+60,6*n+58) := by
  have h1 : ((0,0,0,n+10,n+8):Q) [fm]⊢* (n+8,0,0,n+10,0) :=
    cast_ss (rdB0 (n+8) 0 (n+10)) (by recon) (by recon)
  have h2 : ((n+8,0,0,n+10,0):Q) [fm]⊢* (n+7,3,1,n+10,0) := by
    step fm; finish
  have h3 : ((n+7,3,1,n+10,0):Q) [fm]⊢* (0,n+10,1,3,n+7) :=
    cast_ss (s13 (n+7) 0 3 3 0) (by recon) (by recon)
  have h4 : ((0,n+10,1,3,n+7):Q) [fm]⊢* (0,0,0,n+15,2*n+17) := region1 n
  have h6 : ((0,0,0,n+15,2*n+17):Q) [fm]⊢* (2*n+17,0,0,n+15,0) :=
    cast_ss (rdB0 (2*n+17) 0 (n+15)) (by recon) (by recon)
  have h7 : ((2*n+17,0,0,n+15,0):Q) [fm]⊢* (2*n+16,3,1,n+15,0) := by
    step fm; finish
  have h8 : ((2*n+16,3,1,n+15,0):Q) [fm]⊢* (n+1,n+18,1,0,n+15) :=
    cast_ss (s13 (n+15) (n+1) 3 0 0) (by recon) (by recon)
  have h9 : ((n+1,n+18,1,0,n+15):Q) [fm]⊢* (n,n+20,0,0,n+15) := by
    step fm; finish
  have h10 : ((n,n+20,0,0,n+15):Q) [fm]⊢* (2*n+15,n+20,0,0,0) :=
    cast_ss (rdD0 (n+15) n (n+20)) (by recon) (by recon)
  have h11 : ((2*n+15,n+20,0,0,0):Q) [fm]⊢* (1,6*n+55,0,0,0) :=
    cast_ss (s51 (n+7) 1 (n+20)) (by recon) (by recon)
  have h12 : ((1,6*n+55,0,0,0):Q) [fm]⊢* (0,6*n+58,1,0,0) := by
    step fm; finish
  have h13 : ((0,6*n+58,1,0,0):Q) [fm]⊢* (0,0,0,6*n+60,6*n+58) := region2 n
  apply stepStar_trans h1; apply stepStar_trans h2; apply stepStar_trans h3
  apply stepStar_trans h4; apply stepStar_trans h6; apply stepStar_trans h7
  apply stepStar_trans h8; apply stepStar_trans h9; apply stepStar_trans h10
  apply stepStar_trans h11; exact stepStar_trans h12 h13

theorem bigMacro (n : ℕ) :
    ((0,0,0,n+10,n+8):Q) [fm]⊢⁺ (0,0,0,6*n+60,6*n+58) := by
  apply stepStar_stepPlus (bigMacroStar n)
  intro h; simp only [Prod.mk.injEq] at h; omega

def C (n : ℕ) : Q := (0, 0, 0, 100 * 6^n, 100 * 6^n - 2)

theorem nonhalt : ¬halts fm c₀ := by
  have boot : c₀ [fm]⊢* ((0,0,0,100,98):Q) := by
    have b1 : c₀ [fm]⊢* ((14,0,0,15,1):Q) := by execute fm 80
    have b2 : ((14,0,0,15,1):Q) [fm]⊢* (15,0,0,20,16) := by execute fm 80
    have b3 : ((15,0,0,20,16):Q) [fm]⊢* (27,30,0,0,0) := by execute fm 80
    have b4 : ((27,30,0,0,0):Q) [fm]⊢* (0,98,1,0,0) := by execute fm 27
    have b5 : ((0,98,1,0,0):Q) [fm]⊢* (0,0,0,100,98) :=
      cast_ss (drainB 98 0 0) (by recon) (by recon)
    exact stepStar_trans b1 (stepStar_trans b2 (stepStar_trans b3 (stepStar_trans b4 b5)))
  apply stepStar_not_halts_not_halts (c₂ := ((0,0,0,100,98):Q)) boot
  apply progress_nonhalt_simple (fm := fm) (C := C) (i₀ := 0)
  intro n
  refine ⟨n+1, ?_⟩
  have hge : 1 ≤ 6^n := Nat.one_le_pow _ _ (by norm_num)
  have hsucc : 100 * 6^(n+1) = 6 * (100 * 6^n) := by rw [pow_succ]; ring
  show ((0,0,0,100*6^n, 100*6^n-2):Q) [fm]⊢⁺ ((0,0,0,100*6^(n+1), 100*6^(n+1)-2):Q)
  exact cast_sp (bigMacro (100*6^n - 10)) (by recon) (by recon)

end Sz23_694_unofficial_632
